import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 116554675683404) (lf 119311039013063) (lf 119311039013063)) (node (lf 958563) (lf 8191327227616722354196) (lf 958563) (lf 958563))) (node (node (lf 79791760605864921497911300) (lf 1106006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 94565114150956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 76974069186572) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 7305658340891777351716) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 136347495235608) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 16643981388) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7674521149379438624776) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 7969876242132420296752) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 125354795368476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 666609717644263436) (lf 127008828350631) (lf 127008828350631)) (lf 3244369))) (node (node (node (lf 1597573) (lf 1138712) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 116554675683368) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 136347495776332) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007219) (lf 7969741119849947774998) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 16643981323) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 9372062976718496792620) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 999890384593862694) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243140798) (lf 972878685588357156) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 105557411676184) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 15435874400) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393488019486) (lf 7674593206973476683784) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522861) (lf 972885284000301124) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1035913683047907356) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 9371981919621785370682) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273269289) (lf 747674510937079820) (lf 57731273269289) (lf 57731273269289)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 85767678558219) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1117009263874359380) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 101165136936982) (lf 8121147495) (lf 8121147495))) (node (node (lf 385031) (lf 102263910301754) (lf 385031) (lf 385031)) (node (lf 106114751766673) (lf 12482953274) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106505241) (lf 134702925938750) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 136347495530520) (lf 1237015) (lf 1237015)) (node (lf 140200551866543) (lf 1026922976333217846) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181492323) (lf 972878683709308936) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7674737351848366751806) (lf 3244351) (lf 3244351))) (node (node (lf 12953313437) (lf 442408) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 9371972915721065496640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 7969669061156398088212) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 1105927) (lf 11543863340) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 136350985551916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 9371981942711529554020) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 7969930271034297679894) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 9060483158) (lf 1695903) (lf 1695903)) (node (lf 1573049) (lf 139650862661696) (lf 1573049) (lf 1573049)) (node (lf 16644776148) (lf 630578721601978376) (lf 16644776148) (lf 16644776148)) (node (lf 3211543) (lf 8191327237512327004198) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 900805692213231644) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 136347495530550) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260036) (lf 8781623031379431981064) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 999917871512141912) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 5100716072) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 1026930672914841672) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361574202983892762670) (lf 7231916391796985692180) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1035937872303685672) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1144030862041055308) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 6125057705276382412822) (lf 974931) (lf 974931))) (node (node (lf 900799099506311300) (lf 786443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 954857685445673004) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 1103478675795738646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134156258083004) (lf 828755800930730020) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1204243) (lf 12885426200) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 891809490222497840) (lf 3211559) (lf 3211559))) (node (node (lf 14832345243) (lf 139648446742556) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 1035930175722324026) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295)) (lf 3424597))) (node (node (node (lf 1204363) (lf 116557561364504) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 6443155496) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 1026937269984608340) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859795) (lf 7305676347593705472022) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 102263909990454) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 622646) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 134701583761450) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 882795693897973796) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 1144016568389681176) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587295) (lf 6494019600652427411464) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 999907981276201030) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404162) (lf 8412616123096857378880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 828759097855049740) (lf 66527500509225) (lf 66527500509225)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 327691) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 1144050653250650152) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 136347495694422) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 7674728322658879438870) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 109960223260744) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 12483117114) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332377) (lf 134703328591940) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 972878685722574886) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1035944469373550616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019871287689374) (lf 1026926274868150326) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007363) (lf 7305793433487435923464) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7969885260326791331908) (lf 3375425) (lf 3375425))) (node (node (lf 12886196380) (lf 622632) (lf 12886196380) (lf 12886196380)) (node (lf 8486430125394151096454) (lf 954873077803089992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 6493992585651732906004) (lf 7315693645) (lf 7315693645)) (lf 3309929))) (node (node (node (lf 581639) (lf 1138742) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 837764093791649836) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 9372063008604333998182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 8191327228716233981974) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 125351037239307) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 13422559304) (lf 16644571321) (lf 16644571321)) (node (lf 14967087259) (lf 828743704423596040) (lf 14967087259) (lf 14967087259)) (node (lf 3326231) (lf 8781650069469870669862) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 1116978477548240924) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526449) (lf 1144030862041055286) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 6051198665889813790732) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342663)) (node (node (lf 12013854883) (lf 126450682740776) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 1026930672914923592) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 882806691967041556) (lf 17114718415) (lf 17114718415)) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 116553870311464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 7114326092) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007667) (lf 7453223278585886048278) (lf 1007667) (lf 1007667))) (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1116987273641639980) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 134702523777060) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529086) (lf 7010555471708161441828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 704536) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 139652204838996) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 7010501413119470108680) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 909831590682116158) (lf 3326247) (lf 3326247))) (node (node (lf 12684861589) (lf 900805692481929244) (lf 12684861589) (lf 12684861589)) (node (lf 55531042086981) (lf 954865382027067450) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 6051225687487578062860) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359063))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 139646433148968) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 1144030862041071700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 991349) (lf 7305703369191469744150) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 9060483126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365801) (lf 15301640246) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348821) (lf 1103503966308384816) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 954873077803057176) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216672799) (lf 15435907174) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 7674638242969750470664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 972891881070067792) (lf 3424567) (lf 3424567))) (node (node (lf 1564831) (lf 1144000075715575836) (lf 1564831) (lf 1564831)) (node (lf 1026937276696404100) (lf 1116998268757835840) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196222757367775272) (lf 972878683977744396) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 109960223064104) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1117019159478976598) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 8191246163922941165590) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 126452897726540) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 12885524544) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 118755511042136) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303))) (node (node (lf 10604437638) (lf 126450683002904) (lf 10604437638) (lf 10604437638)) (node (lf 175926223028272) (lf 109956934729782) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 7674737322161552801800) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506497) (lf 972885278631592004) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 15301640232) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 109958276939848) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 6494001592850987663380) (lf 1941677) (lf 1941677)) (lf 3441003))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 900814489246040108) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 666609718516678668) (lf 114912791167120) (lf 114912791167120)) (node (lf 1040507) (lf 6493992588950267789338) (lf 1040507) (lf 1040507))) (node (node (lf 5435957257) (lf 136347495694347) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 136352864600136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967005339) (lf 7969660047360073564168) (lf 14967005339) (lf 14967005339)) (node (lf 3195163) (lf 101166479114282) (lf 3195163) (lf 3195163))) (node (node (lf 12550643867) (lf 8486276978811053899804) (lf 12550643867) (lf 12550643867)) (node (lf 5033730115) (lf 126450683084854) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 1351717) (lf 1116994970222805032) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 999900282278887444) (lf 16040960177) (lf 16040960177)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 7114162216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 125351439925324) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 6494001593950499291158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 1106026) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 134702523793446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310257855) (lf 855785095276511268) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 868376) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 868438) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 738665112659066888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 104465953521726) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 9371846795140289593372) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904068) (lf 1116994970223116346) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 7969732107153134878732) (lf 57731273498697) (lf 57731273498697)) (lf 3539287))) (node (node (node (lf 872488965) (lf 10470088732) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 139646433230888) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1117009263874277460) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 855785094336987158) (lf 2007269) (lf 2007269))) (node (node (lf 774704907278172292) (lf 139646432886795) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681310224) (lf 17046683702) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 16443179112) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 7969786164642314584102) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747794) (lf 1117002666804314136) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691405471) (lf 17046683754) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401323098192) (lf 855785093397463048) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 1071975470918910040) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 837764092583575592) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 8191327223218675843084) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 11543511084) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1144039658134208608) (lf 14966972619) (lf 14966972619)) (node (lf 139654621749478) (lf 7969903249436533407766) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 125357211287616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048106303450790821912) (lf 6124949611188743929864) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178773) (lf 7969885243834116915238) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 1144040757645852696) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421873) (lf 116553870311478) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076771388835266596) (lf 7969930263337716285448) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 972886378143219782) (lf 3195205) (lf 3195205))) (node (node (lf 3422871587) (lf 17046683688) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 954873078608461896) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 8191102047635353419796) (lf 69826438324303) (lf 69826438324303)) (lf 3260783))) (node (node (node (lf 40133852274697) (lf 622603) (lf 40133852274697) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 954857684640301100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1103478675124649996) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 6272640672762163413028) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 85767678558232) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 786508) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060556288154) (lf 6124994647185017716744) (lf 122060556288154) (lf 122060556288154)) (node (lf 3375389) (lf 972878686393663536) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 10469605404) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 1144040757645852726) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 7453151215494289850380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457357)) (node (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 9150620998433449492552) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973843120) (lf 7674737328758622568468) (lf 15973843120) (lf 15973843120)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 109956934729768) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1035944469373550668) (lf 114912455614601) (lf 114912455614601)) (node (lf 958547) (lf 972858890352525332) (lf 958547) (lf 958547))) (node (node (lf 79791760605869319544422404) (lf 704523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 1116987273641558060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1103464382010146836) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 7674593222366639472676) (lf 1941725) (lf 1941725))) (node (node (lf 1450129) (lf 11543085080) (lf 1450129) (lf 1450129)) (node (lf 102816351084699) (lf 17046683724) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7969669054559328321544) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873654468620) (lf 126454307012636) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15235342531) (lf 900822185156345914) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383)) (lf 3342673))) (node (node (node (lf 1204359) (lf 9060139032) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1026937269984591912) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 139646433312844) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 8191102048734865047574) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 12482723894) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 134701315325990) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203706269886) (lf 101166076461092) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7748434236364146507923) (lf 139646432886808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 868448) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424395685918) (lf 7969741112153366380552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 107764488405060) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1116978477548535836) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 1116994970223198266) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 828755799320117260) (lf 66527500738633) (lf 66527500738633)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1026906483658555403) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1144040757645852712) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7969849206241004863510) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 102263910383674) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 12483035194) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882073) (lf 1103490773510832196) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 891813892429758502) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 116554004594712) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551866527) (lf 1035930175722176566) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 891817186803892286) (lf 3277119) (lf 3277119))) (node (node (lf 12953297041) (lf 12482723880) (lf 12953297041) (lf 12953297041)) (node (lf 113812943986883) (lf 9150620994035402981440) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742821) (lf 8191029990041315360788) (lf 7315742821) (lf 7315742821)) (lf 3424615))) (node (node (node (lf 73735) (lf 837764098019508268) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 1693419988130267224) (lf 8191291199919214952470) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 126452897726550) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 13422395464) (lf 16644571321) (lf 16644571321)) (node (lf 16644776136) (lf 6051198663690790535176) (lf 16644776136) (lf 16644776136)) (node (lf 3227927) (lf 972868785957175334) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 85767007567900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 116554675683382) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260004) (lf 999873891047030792) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 1071978764487688286) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 116553870131240) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1035937872303800392) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718439) (lf 7969786154746709934100) (lf 17114718439) (lf 17114718439)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 109958276907048) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 136347495612492) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 6272631657866327261206) (lf 974899) (lf 974899))) (node (node (lf 900799099506311300) (lf 1138784) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 954857686116761644) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 101165137092630) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 13422362648) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 126458065109076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241755165) (lf 6272631650169745866760) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 972874283515314224) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 85767007682588) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 102261695545402) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 7305586270103599759372) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473749))) (node (node (node (lf 1335435) (lf 9060401176) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 125351037157416) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 1035944469373567060) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 7453250300183650320406) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 109960223064118) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 14227767350) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1103486374122078256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 936838889426518052) (lf 3252619) (lf 3252619))) (node (node (lf 46730922074117) (lf 900825483422728216) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216705591) (lf 15301689444) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943691934) (lf 7969759126551875895304) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326257) (lf 108864000032838) (lf 3326257) (lf 3326257))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 9150485886046581620800) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757368004680) (lf 7969786150348663422988) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 1138728) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 11543167020) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1035953265466703958) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 7969876227838769135638) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1103500669249847366) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 1117009263874179096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287591070) (lf 1035933474257109046) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 891820485338775620) (lf 3408193) (lf 3408193))) (node (node (lf 105563720745104) (lf 14227767336) (lf 105563720745104) (lf 105563720745104)) (node (lf 1035937878814244998) (lf 109956934762568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 7969732111551181389844) (lf 7315693613) (lf 7315693613)) (lf 3342697))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 837764095804915756) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 1144050653250650218) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1121531563521802424) (lf 972859989864153110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 126452897726560) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 125357748158536) (lf 16644571321) (lf 16644571321)) (node (lf 14832787659) (lf 7010429355525432049672) (lf 14832787659) (lf 14832787659)) (node (lf 3424537) (lf 828759099868315690) (lf 3424537) (lf 3424537))) (node (node (lf 10671595675) (lf 1144000075715117084) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118384) (lf 126450683002934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 6124985642184786214924) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 15235080355) (lf 139646432886824) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1035937872303882312) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 891813891221798932) (lf 17114718383) (lf 17114718383)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 6443073576) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 136347495694412) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 7674584207470803320854) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 15435874315) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1026915279752134700) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1103500666968145956) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902398014) (lf 7305703376888051138596) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 786456) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 786518) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 936853188446388286) (lf 3408169) (lf 3408169))) (node (node (lf 14832345237) (lf 7822320292945868685340) (lf 14832345237) (lf 14832345237)) (node (lf 97926090784102505085681668) (lf 9150539925943575281722) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 7453178237092054122508) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408215))) (node (node (node (lf 1597603) (lf 9060565016) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 125351037239336) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 1026937269984690260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958565) (lf 7453277321781414592534) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 125351036895243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416605737) (lf 15435874358) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 134701986414640) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 109956934729752) (lf 117108525670533) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 136354877866086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348696) (lf 7969786148149640167432) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 999913478834339920) (lf 3506487) (lf 3506487))) (node (node (lf 1826975) (lf 9371981903129110954012) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 954868679890862144) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 891789699013197836) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 9060401192) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 11543347244) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1035953265466703968) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 891795196571336726) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 7114162187) (lf 1302667) (lf 1302667)) (node (lf 102266595197074) (lf 116561118134336) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769369) (lf 134705073422430) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 855775195645329446) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 136347495612440) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475369022) (lf 109957605818422) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 7969885227341442498568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 7969930297422576746566) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 15435874344) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1117002666804346952) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 828753600833699860) (lf 15906676909) (lf 15906676909)) (lf 3457387))) (node (node (node (lf 1122313) (lf 12885426187) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 900814489917128748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 828753601236353050) (lf 1007723) (lf 1007723))) (node (node (lf 5436219409) (lf 136348502524010) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 139651399532616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966939803) (lf 8191020976244990836744) (lf 14966939803) (lf 14966939803)) (node (lf 3244315) (lf 891806191687614506) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 10469425180) (lf 102815008776339) (lf 102815008776339)) (node (lf 6644342851) (lf 1035953265466703926) (lf 6644342851) (lf 6644342851)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 55528357437477) (lf 1144016568389681192) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333810761) (lf 1026930673317609544) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040730801) (lf 101165002719252) (lf 16040730801) (lf 16040730801)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 136347495530536) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175202411205714526218) (lf 1117018059967332428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 828753600967917590) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 868363) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1035922479409578028) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 101166210834470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 882806693040783396) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 16643981336) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787617948) (lf 16643981398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701903) (lf 6494001586253917896712) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 1071961177267748926) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 954848888547278876) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 1026922976736215098) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498665) (lf 738667311682322444) (lf 57731273498665) (lf 57731273498665)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 1035953265466703912) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 882806692101259286) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 102263910137914) (lf 253969) (lf 253969)) (node (lf 11215908654132547092496) (lf 105565599039546) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 66526963769431) (lf 1103489673596534846) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 8191147093527231856678) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 116553870311448) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117051) (lf 139654620758136) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 122058139566174) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 105559559422016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 6051207677487115059220) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506533))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 125355869110316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1144040757645852768) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 8191264178321450680342) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 126456722931776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 6272523563778688778248) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 8191246172719034187814) (lf 3195157) (lf 3195157))) (node (node (lf 1261056275853262868) (lf 136347495776280) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575613) (lf 6443073590) (lf 12953575613) (lf 12953575613)) (node (lf 107598678076773038304034852) (lf 936823496263729160) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227973) (lf 999907975907491910) (lf 3227973) (lf 3227973))) (node (node (lf 6644097059) (lf 102258474139688) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 8412670170690432434248) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 747678908983590932) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 1138764) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 94564443062316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 101164466003980) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 6494001601647080685604) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14026940557) (lf 327704) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 15301640268) (lf 103916399583387) (lf 103916399583387)) (node (lf 120960373571738) (lf 6493929528659879837704) (lf 120960373571738) (lf 120960373571738)) (node (lf 3391773) (lf 101166881767472) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 116558702215196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 7822284280641524072506) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118569510) (lf 7674512144379207122956) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490125)) (node (node (lf 125905692565637) (lf 1116998268757737512) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 9371981927318366765128) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723101360) (lf 8191246162823429537812) (lf 130857723101360) (lf 130857723101360)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 109957605818408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 116555346772044) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007735) (lf 999880488116797460) (lf 1007735) (lf 1007735))) (node (node (lf 79791760605869320014209030) (lf 1138774) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 1144008871808434220) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1103478675661520916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941693) (lf 7969741127546529169444) (lf 1941693) (lf 1941693))) (node (node (lf 1712273) (lf 442392) (lf 1712273) (lf 1712273)) (node (lf 855787295844221098) (lf 14227783764) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321693) (lf 8191029983444245594120) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 7969885249331675054128) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 10469851164) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 6051207673089068548108) (lf 135805726941351) (lf 135805726941351)) (lf 3375445))) (node (node (node (lf 1335431) (lf 109960223064088) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1144050653250650188) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 747680008495218710) (lf 2023635) (lf 2023635))) (node (node (lf 42333143932933) (lf 17046757502) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 12885426230) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1103478677137915946) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 864793387331960856) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 16643981408) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382309134366) (lf 8191102041038283653128) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211569) (lf 936857586492899398) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1144000075715411996) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 9372062984415078187066) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738601) (lf 7453250294686092181516) (lf 66527500738601) (lf 66527500738601)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 85769020735499) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 136347495776296) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 125351037239382) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 1116994971498381370) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 1103500669115629636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 116554675683352) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144299262110) (lf 954868679756480566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 101164197412872) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 972881980096708670) (lf 3309887) (lf 3309887))) (node (node (lf 105563720745104) (lf 12885426216) (lf 105563720745104) (lf 105563720745104)) (node (lf 127007486189767) (lf 9371981922920320254016) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 6125057704176870785044) (lf 7315742797) (lf 7315742797)) (lf 3457383))) (node (node (node (lf 188423) (lf 1105974) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 900814488306368556) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1144039658134257764) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 936831192845123606) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842271574581133446) (lf 7114244107) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 116561655005256) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 6124985639985762959368) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 8781623047872106397734) (lf 3277079) (lf 3277079))) (node (node (lf 10404098780955983101962) (lf 85768349745180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559225) (lf 1026937269984591926) (lf 12953559225) (lf 12953559225)) (node (lf 1099004218327990436) (lf 5534689831825006821388) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260743)) (node (node (lf 15235063971) (lf 6442893352) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 109958277021768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 792714905257377812) (lf 16040911055) (lf 16040911055)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1117002666804314152) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013001) (lf 125351037239372) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007715) (lf 6493992586751244533782) (lf 1007715) (lf 1007715))) (node (node (lf 109960827576454) (lf 15301640203) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 94564443144236) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1103496267982045206) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 7969759141945038684196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 622616) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 14227947604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 882809992917844030) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 954848888547098652) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 1116994970222952506) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490133))) (node (node (node (lf 1597579) (lf 9060483096) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 126450683002920) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 116555346788436) (lf 59928820162573) (lf 59928820162573)) (node (lf 1728691) (lf 7674611229068567592982) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 116557561364534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 704566) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 1103489672657010736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260675) (lf 8191327236412815376420) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 1144019866924613656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 828759097586614280) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 1071965575314260038) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 1026906483659112476) (lf 1302683) (lf 1302683)) (node (lf 1026930679425286276) (lf 1026926274868248640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282128667113555558440) (lf 792710507210866700) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 9060139048) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 102266124582956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 1117018059967332438) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 7453376400973216923670) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 116553870311435) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 1103503968992739416) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 101166210678822) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 6443155480) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 109956263641142) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1035953273856082082) (lf 7969876220142187741192) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 7969930296323065118788) (lf 3440961) (lf 3440961))) (node (node (lf 12886196368) (lf 704552) (lf 12886196368) (lf 12886196368)) (node (lf 1035941177416278150) (lf 109957605851208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315497005) (lf 8191093040436098662420) (lf 7315497005) (lf 7315497005)) (lf 3359083))) (node (node (node (lf 1237127) (lf 12482723851) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 864785691555921964) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 1103478674856214536) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521802424) (lf 8781623039076013375510) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 7114326027) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 126457259802696) (lf 1531963) (lf 1531963)) (node (lf 14832722075) (lf 7305577260705321746440) (lf 14832722075) (lf 14832722075)) (node (lf 3522841) (lf 7969786166841337839658) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 136347495612470) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 6272559594774731063308) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 12013887651) (lf 864793387331960872) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 109958277103688) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712428351662) (lf 936849887495585812) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 125351037075496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819656) (lf 139646433230924) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811059) (lf 7969732112650693017622) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 15436177510) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 94565114314796) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1103478676869480486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388959) (lf 7969786163542802956324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013707411) (lf 15301640216) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 15301640278) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 7674584199774221926408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 972881985465417790) (lf 3162411) (lf 3162411))) (node (node (lf 12684861581) (lf 900805693824106524) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 102261024538682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 693631315408535564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 9329000472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940888539839889416) (lf 126450683084840) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100344827939107644646129676) (lf 1035944469373648980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958549) (lf 7969786155846221561878) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 126452897726518) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 868406) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 111063023444042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 109957605818392) (lf 85771907383428) (lf 85771907383428)) (node (lf 96114251522628260181950494) (lf 139653412798566) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348688) (lf 8191147077034557440008) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522871) (lf 114361558171728) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 9372062967922403770396) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 954868680561950784) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084331) (lf 7969903243938975268876) (lf 61030211084331) (lf 61030211084331)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 9060483112) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 125351439925344) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 8781541974282720559126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 116557561380948) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 12885606464) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 7969876236634862157862) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 125351037239320) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 1026930672914726966) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 8191246156226359771144) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 936857581124190278) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 868392) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1144024264971223112) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999)) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 13422878792) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915460010125) (lf 900814490588217388) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 666609718919331852) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7453250302382673575962) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 136348770959466) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 14227767372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060556353738) (lf 666607518621007880) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277083) (lf 909820590197129258) (lf 3277083) (lf 3277083))) (node (node (lf 10671579283) (lf 105563585773596) (lf 10671579283) (lf 10671579283)) (node (lf 5033746499) (lf 1144039658134208566) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)) (node (node (lf 10773096719422698307588) (lf 900825483422728232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852041) (lf 9150611991234194735176) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906513073) (lf 7969849205141493235732) (lf 15906513073) (lf 15906513073)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 9060024344) (lf 1204357) (lf 1204357)) (node (lf 126455515504774) (lf 139646433067048) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291179273090748661770) (lf 1144039658134208588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 1138794) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1116987273641803820) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1103489671985922086) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204243271902) (lf 891813892295540772) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161207443) (lf 17046683672) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 17046683734) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 828753600028393480) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391789) (lf 891820490707484740) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 85768350040092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571876035) (lf 9371972912422530613306) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 6494001588452941152268) (lf 66527500755017) (lf 66527500755017)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 85767007469579) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1117018059967332392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1035944469642133588) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 972878684648833046) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 954865384912748602) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 109963645616186) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348761) (lf 1103500668712976446) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 792724800862027814) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 5771984920) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 954865381221548086) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 130854232637544) (lf 3473723) (lf 3473723))) (node (node (lf 14966579351) (lf 94565113888808) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1116998268757917760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261412394) (lf 6124994653782087483412) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 126455380754476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 1144050653250650208) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 909809595080851478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695879) (lf 116555346771979) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 12885770304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354006204616) (lf 6493884492663606050824) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 891803992664358950) (lf 3227925) (lf 3227925))) (node (node (lf 1261056275853262856) (lf 1144050653250650136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691389105) (lf 125351037075510) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 8191327221019652587528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 8781650087062056714310) (lf 3342661) (lf 3342661))) (node (node (lf 6644129827) (lf 105557411676200) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538449985582) (lf 6494019607249497178132) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 14228185172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707655931444491223180) (lf 1026915279751970860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 891789699885613068) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 828753601907441700) (lf 2007277) (lf 2007277))) (node (node (lf 1187977) (lf 102258474024984) (lf 1187977) (lf 1187977)) (node (lf 105015911276715) (lf 15435874380) (lf 105015911276715) (lf 105015911276715)) (node (lf 122059885199514) (lf 828744803935240200) (lf 122059885199514) (lf 122059885199514)) (node (lf 3440925) (lf 7969849220534656024624) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 10469687324) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 864793389479493690) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599)) (lf 3178833)) (node (node (lf 94569074278532) (lf 1144019866924613672) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 1117002666804592712) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973613744) (lf 891794097059708948) (lf 15973613744) (lf 15973613744)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 1026930672914726952) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 1117009263874179148) (lf 119311039013061) (lf 119311039013061)) (node (lf 974947) (lf 7969687076654419230742) (lf 974947) (lf 974947))) (node (node (lf 79174032212100) (lf 1106016) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 954857684774584364) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 972858891627593748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1810621) (lf 747687705076613156) (lf 1810621) (lf 1810621))) (node (node (lf 14027202705) (lf 12482723864) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 14227865684) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 675614717875765256) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 8191246178216592326704) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 1026922976333365306) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 6272568601973985820684) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 1597575) (lf 9060319256) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1144030862041055272) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 116554675699796) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 6494019608349008805910) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 17046683659) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 13422362678) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1103489672254357546) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7969849213937586257956) (lf 3195139) (lf 3195139))) (node (node (lf 46730922074131) (lf 1116994970222805016) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823350956063) (lf 17046683744) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587343) (lf 747672311913824264) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 972886383511928902) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 954848889352650780) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 900825484362317888) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 7969759128750899150860) (lf 57731139051561) (lf 57731139051561)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 1105960) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 139646433312808) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 126450683084886) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 7453367393773962166294) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 109960223178824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 126456320278586) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1103503967650562116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287689390) (lf 105559559241782) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15369789603) (lf 7969849198544423469064) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935))) (node (node (lf 10604478608) (lf 13422362664) (lf 10604478608) (lf 10604478608)) (node (lf 927851487757353094) (lf 9372062987713613070400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 6272631656766815633428) (lf 7315742765) (lf 7315742765)) (lf 3228009))) (node (node (node (lf 319495) (lf 442379) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 94563100704812) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 1144040757645885542) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437720) (lf 8781587010278994346006) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187857) (lf 136348502523990) (lf 1187857) (lf 1187857)) (node (lf 2031801) (lf 13422477384) (lf 2031801) (lf 2031801)) (node (lf 14967087307) (lf 6493920521460625080328) (lf 14967087307) (lf 14967087307)) (node (lf 3293463) (lf 999890383721447462) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845061103626) (lf 85769020833820) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559217) (lf 1035944469373550646) (lf 12953559217) (lf 12953559217)) (node (lf 9003074083391570215076) (lf 5682263784414951669772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293511)) (node (node (lf 11476983971) (lf 125351036895272) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1117002666804428872) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 855785094202769428) (lf 16040911023) (lf 16040911023)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1144024264971190312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882211819716) (lf 126450683084876) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007699) (lf 7305649325995941199894) (lf 1007699) (lf 1007699))) (node (node (lf 109960827576452) (lf 15301959780) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 1026915279752052780) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 134700241584150) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902529118) (lf 828759099465662500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 14227767320) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 136353669906516) (lf 12953559227) (lf 12953559227)) (node (lf 1810589) (lf 828752500516749320) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 891817192172601406) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 1026906483658768412) (lf 10537312397) (lf 10537312397)) (node (lf 55531042054213) (lf 954865381355978810) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 7969669056758351577100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539285))) (node (node (node (lf 1335443) (lf 125353386082328) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 136347495612456) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 1117009263874195540) (lf 59928551661581) (lf 59928551661581)) (node (lf 1108019663920054450) (lf 7969759134248457289750) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 95118293082253) (lf 9060401206) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 786486) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1103500667773452336) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 972867686445547556) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 109956263641112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216672815) (lf 139653278580836) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 7305703361494888349704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 972888582535184458) (lf 3408183) (lf 3408183))) (node (node (lf 1302679) (lf 1116978477548699676) (lf 1302679) (lf 1302679)) (node (lf 1026937276495052932) (lf 1035933474257207360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 936849886958714892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3624206347) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 105564659515436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 1144039658134208598) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 7674737329858134196246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 5771984907) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 109964048269376) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 134704670769240) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 125351037157400) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 954873077803057206) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 882780300735184904) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 936856481612562500) (lf 3473729) (lf 3473729))) (node (node (lf 12886179984) (lf 786472) (lf 12886179984) (lf 12886179984)) (node (lf 1035941177349128326) (lf 1026930672914759752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 738671709728833556) (lf 1941733) (lf 1941733)) (lf 3391851))) (node (node (node (lf 1368199) (lf 12483387450) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 900814488574951468) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399313) (lf 1103500665089097736) (lf 14027399313) (lf 14027399313)) (node (lf 136905573990584) (lf 6272631660065350516762) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473609) (lf 136348502524000) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 13422641224) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005387) (lf 7674512142180183867400) (lf 14967005387) (lf 14967005387)) (node (lf 3162395) (lf 972878685991010346) (lf 3162395) (lf 3162395))) (node (node (lf 10537361555) (lf 7379472334386467536924) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 125351037239350) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 6493920523659648335884) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 15235113123) (lf 102261695397928) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1117002666804510792) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960209) (lf 972878684514615316) (lf 16040960209) (lf 16040960209)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 126450682921000) (lf 95668720124038) (lf 95668720124038)) (node (lf 972891882211803272) (lf 1035953265466703948) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 679987) (lf 738672809240461334) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 868359) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 101166210785318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310388927) (lf 792723701350400036) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 15435874328) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 15435874390) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 7969732104954111623176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 999903583229689918) (lf 3195179) (lf 3195179))) (node (node (lf 14832345229) (lf 9150485866255372320796) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 1026922976333529146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 828752500785184780) (lf 66527500755045) (lf 66527500755045)) (lf 3490135))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 136347495694376) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 116555346870356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040053) (lf 792716004769005590) (lf 2040053) (lf 2040053))) (node (node (lf 774704907479523466) (lf 136348770959414) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215841098488869093392) (lf 16643981366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603545) (lf 134704671424600) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 7674638259462424887334) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 1026930672914726936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 16643981418) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 792708308187611144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 118759604682840) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 11543085096) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 954868681233039424) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 909804097522712588) (lf 61030076604459) (lf 61030076604459)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 6442778635) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 11543429164) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1117018059967332448) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7674755344256643710998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 116557561462868) (lf 1695883) (lf 1695883)) (node (lf 11437260579116744491030) (lf 12885688384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103971162662587912732344344) (lf 6051162634893771505672) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 136347495694360) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 1144024264971190326) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280612) (lf 891787499989942280) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 8191327255104513048646) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 16643981352) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 954873077937373256) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 7969741118750436147220) (lf 69826438324327) (lf 69826438324327)) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 622599) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 738667312957390860) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 7969786158045244817434) (lf 1007725) (lf 1007725))) (node (node (lf 1187981) (lf 10469212184) (lf 1187981) (lf 1187981)) (node (lf 11585104749883086422042) (lf 704588) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060556353690) (lf 6051207670890045292552) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293467) (lf 855785096081817648) (lf 3293467) (lf 3293467))) (node (node (lf 12550660251) (lf 109961632350236) (lf 12550660251) (lf 12550660251)) (node (lf 13356277955) (lf 1117019159478976566) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 7305577262904345001996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973)) (node (node (lf 88255274378863047984037892) (lf 954868679756480552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 9371972920119112007752) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843152) (lf 882786897804951572) (lf 15973843152) (lf 15973843152)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 116554004594728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 126450951569484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 7674593214670058078230) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1144008871808679980) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1103500667102363686) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204243271870) (lf 909828290805055524) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 102258474139672) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 15301640288) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 7305658325498614562824) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 1026906483658948636) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1035930175990972474) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 828753600296828940) (lf 66527500754985) (lf 66527500754985)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1144039658134208552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 9371981933915436531796) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 999900282413105174) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 102263910219834) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 12482871354) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 1103503967247908926) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681))) (node (node (lf 116558702747780) (lf 6443073560) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 102261024309302) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 936849886690279432) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 7969876249829001691198) (lf 3506491) (lf 3506491))) (node (node (lf 14966841503) (lf 1116987273641295912) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 1116998268757999680) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 7674521155976508391444) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 11543085067) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 11543593004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 8781559988681230073878) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 116557561544788) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 136352327729216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564360392) (lf 7969624018563054534664) (lf 14564360392) (lf 14564360392)) (node (lf 3162391) (lf 936839988938145830) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853246472) (lf 10469310492) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575609) (lf 126450682921014) (lf 12953575609) (lf 12953575609)) (node (lf 130307497435301) (lf 972852293282758664) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 972891875701358672) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 109955995058216) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 109957605933128) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 7969759133148945661972) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 14227767307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 1035922479140929580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 936825696159399948) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7010510435711887654948) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 125351036780568) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 868428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 7305586267904576503816) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 7305793455477668479024) (lf 3473693) (lf 3473693))) (node (node (lf 15944730714125) (lf 10469769244) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8412580091001303466042) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 125355869642914) (lf 109956263641128) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 9372062992111659581512) (lf 110514274869385) (lf 110514274869385)) (node (lf 15839396016) (lf 936830093333495828) (lf 15839396016) (lf 15839396016)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p31560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b543d187dd0bbd1aae07784430d553ed61138fb4a19310ec031837507be0eea7dacfb52035431e07784490ae21aaa368c0c70da21af404046d78dae031a862c68d0669430e24984e4883f16dc20f50c18d7a1e02355c23307ca018c35550bf8d9a031a85ed01d04213ed67da82b88fcb200c3f2861893b70c844ed50bb85de0cca85cc6bd0e4d40ae031803f07e201fa387c68d0bbd001603180050f461c3c1078011000e40aa002c0630d821b9c0025047a08e084a3a1c7db0e851c6e3d1871aa067027c81950b5822242d285bc2a10bd942d603681bd029d42ce036811121591d6e3f5875aa163078413f50af80da42b60d7814e8ed31d1c3b447078e0e031a855c1e103f91b3e36780c6a0630bbc063903102c542a61b482eaa14f0a842fb50a5a1160d5a851c0f9059142860ef903ca13f196c173509d80c603a4054807f21371af43645099821e051a11ec2ef047940460379010a12f025c11e50818c62420284ac2b306ad1ce64018738a12701ac0278f6ea1230b0c0fe508f8f061d1c36543c780e211441bb83c68163026c07c8271016142360288f92a1171fc43a6508992322c340948984842f0a7410b50878cbe421633d87ef10062002808c29d2021420e7e38532a10318fc32f46e38dc61c6283fc5d50bf11fc63f987f0a0fb1b54063507b8f2e1ebc40b478790061e1a83cc59717351a4e32485170d2541de0db834ca0eb165c7ba5073859a0cac179501381ee404a406c80f101a400236dc6db0ffa1aea838c45501c91ac607a86b08e2b1fec38a506f83ae15cc10a506d8fd61c2a835c1bb02a11af63f586bc82a301b40a8506980ca031c824814a8e6f203c39b5067820a0732832c0e1069902d604d80b4a0c71c5c39282b6a0c3013c04446c78ffa1b1a82fd017056d3de630c867b1ef21f8a82ec6b70d25415e31886b72001408e2ab861920461eca058c0570161411e823870aa087019c82b47078d9a1fec36246b18136013405846af8ed2031c35886d68d4b1c1c38786a50d5e1ae43b390428ec71b4406346ab818e1b3436886a50d561ae43b19043a086020282dc7eb0ec5416638787a30ecd415e0eb8210a0ab0dd425383c0800b01f40028146a0a704142fd505181520ad436387258ffa1c92827c04f010d4136050904b889e0392822d045018d1b8e3f586e2a0931b8c823c7eb0da141163698fa5028d1ca63578728a08700241dd50418bae2972809c09b031e404a36fc7fb0dbd40fe03e9015818e405435c503d855240ee03782168deb1f6c37a5039813602ca813d0270e0d40de0d08146a06b1fec38346f18ffa1bc2819c1e1049d1d7e3fd875ea0631bc43fe86cea05f0334164502d81ea021a372c6e50fb61c32815c14700fa40a636f90278ff61ae2812c7fd0db5408e40787e2840f027c10350218d5e1c3a80fc8110f9f200c3e7501d8e1e031c35786d4840f0a9412541ff83fe007c103501b83ae083a80cc2b5202f031c39190158ff61b32809c055016140460ef8216a01f3db432e500d80e20ddc1e5500b8042402601981fc9f07014c7c150078c8e1a4435bc80d0d6e1ffe3ff867a9edf03f404343498c7e3dba1a3c34901be0d1a39ac5e30d3d1ad635a8734a00b07a40f5862e8ccf18dc26d8666a007141429950018c7e3fc27f1cfe30e6d1ace3f886b30e9a0d427ffc6a50efa11a27fec10503953fee32683b709513fe623185fa9fe7038c29545358cf614d47f988009fef079401a4ff58c961a4a3a4c7490e5b203c3964ff390061ea27f8c6710d253fbe23185f68cc318c43304fed88ea3f3a7f5c14505b51f9e3f386188f131fcc3c44fe98ca61a7a7f3c07b0982340a7f2c6370caa19a41ae85fc9fc7203c3f64fe182060b227efc6370ccd3f76359873105b53f6e2548fd98f0a1e4640787909faf0c1c18482cf04913f4e7e9862e9fab0b1c15f80e49fa700bc018854c9fa307bc15382489f9f194425e814509553f3615282469f970a8c1244fc98a5e3f1e3f887f30f553f1631c85610d0612527e1c05d07613f06183830b013e0784152824884d3078413482469f7f0cec1834fbd80d603fc0434fbb822a04d27dccfb91ab20f746a94fb99f5a356c1f08d509f6f04d401782028003001c000828904220adc7dac7070ff61c8a7d9c31106153ec618a86889f5f034407081c69f5b0fcc1ed8d569f5701c41e3408980d603f40444fa980120014000843d07b6128c1dc81491f4f1d947d2c7db0dc93e8e06b80dd00693e86319855b1f3f19ec3db87f3100907960f181e50c5d3e760388457078d3e6e0358105081a02227ccc5f70bfe0a84700c46101c9370e7008dc3094637ea336c6550cd93e5e07e8f95835e071a7c9c0fd1f2301ac0434f8f81fa3e36035840b0111073e08881368393073c06681c88cdf18dc337466b8c6e194c3354f8b81be072a7c4c06b01fe022a7c3c4670ebe1fec3be4f8588a201c41fd837707913e0e0358101081202227c0c45108060f1a7bfc67b06a22004401874a9efb191426986609ef70c643444f79901e1ffa7bbc2a704953dd6318865f0aae3dce3f787b590061ed27b8c587043d3dbe32f86911edb1fb47b5c80f10193da63188643098619827b3c6290c4a16442c582ab042d11ee31886450cc111e623c847b00693d9633a82cd063e0bc210fc1e70546087a32ec6310cb9) (ReplayFast.packedGroup 6 0x459615082c8a1ff01b487f51638bea1a228b0c2c922bf038c238515d837e0d12008c2ef05221bbc38a9159002209028adc0552071454e07c805722a5456617781a302c5455e19c80e4a2ab0a7c0df90f0a2a709c405a4e01837e38028a8c36f077144360dd806d2219453e0a780311f55453622e83cea2970a242b785da9c030ab4700514988ba0f328a3c377228b11747d55143885602aa8a0c033040544fe2288faaa27b1b9410a513b82923e9400b427788a211c20ccc1990d1109d613b82750d11066e07d819b207144e61bb8faaa26f00cc1d651358f5e1b5c35c8769010200241dc45af8c6e1a221dec2110e121c443ac87690f960e5c1de84b50b5d44ce253814aa263120c096512f86ee0f3a896c24122570bb41a251298ad60f3a893c057207144960f28204a247020481390e0a2431af4040511f80a23e4288ec36f0775446e22883cea2330d7c1705117809a40e213ec2ad08be039213cc27d0d0a09e288ac69b055a0d2a879cf9f0ab1438e07b80b4a19b015c07d9038a19703ec05a50c780aa02e285fc67b0ea60d4a85ec195032e1a221bec37d06f618ba84ec1a50f5d418e02b8277016908fe143825303aa418c11f41f583ea1c1438c5073809e3e42837c8050f5a14ba82ec0eb008609648275059820a11c282bc111029d41561e884e2816701540c780b2a0a341641dd470f889a1c3a827c09320a1411e03390bc9feb019c8234fb78ce24172355c0990d553ed614490c68d5f110c3574fad85123ed2352c0690d4908f604b823c883f026420f480f8132438a405c29521992026034906e900f111482a48038ce2415a400c09321390d2633883488ffb016c7db47fb80e243ca3f9c09321951fae33a90728fcf016c0fe47e18ce23fd23efc3f51f590206031808080fb018c03e408380c6020a03fc06300fd021603180848b7b19cc2de45bf8ce616fa2ddc6730b7516e633985b88ab318cc2ac4163812a058a107c067041d02b604980ac847f025c11f4165812a05920b3c09502cd0ef603483bc877701a41dd40a9812602a220ec09908390ee603483b8878301a41e043bf80d20efa10ac0670429084603382108427019c109414b80ca052a0a4c0650291051e03281468837026420d40ab812602aa244c6350911121e31a84868483025c120465f8c62197a347c6710d1d0bc633a82f085ef19d417b42f58cea0bd2179c67505e5198e3188662890b18d424246918ce21a422adc6330ab5155631985548aaf18cc2ab47dd80da413a3edc7f30fcd1f0e3f987c28f2b1fcc3ca47318fe61cc2375c7f30dd51ede3f987b68fab200c400477590061dd238ec8030e391bee40186fa8d531fac35447c78fd61f1a382c7eb0e091b763f586dc8f5f1fec85f476b8ff61f523aac7fb0ed51d4e3aa87528e431d5439047038eaa1c0a376c7550dd91eb63d787ac8f2f1ebc3cb478d8f5e1e323bdc7af0ef51c063d787008fa71f843e947c58fc21f123bcc7e10ef11ee63f087b88d5b203c35647cd901e1f323dfc80f0f7d1d1e3a387de8f971d1c3e547a58e8e1e923c1c7470f051d763a3875c8f471e8c3ee47c98f461f223d0c7db0f411e763ed879c8d4f1ff435347598ffa1d6233dc80b0cf52016404867a9003200433d47e9900e19ea3f1c8050cf518663f486188d5b1f8c30c40178d5a005a354c6a9002d1a9e3538016a2270bbc0d182910665438603390e0a06f043c0329036842f01bc10b46938ce21a4a888c6550ccd3f4604f8fd09f97027c7e54fcd813e3f32336c6370cd93eee02d8fba84d3027c1344f8180e23e0205cc09b0171158e31c85629ee301bc7b844218142108210dc06f043508660378218843b01bc10e424f813e093a123c09f048d092604f82488497027c125424d813e093224bc63b092d0f2603883c8811b01ac04640b7813602da0a7c06d029d158631c85608ad318e42b445658c7215922b3c6390acd127631d849c893318ec24c44958c76125224dc63b0935022e035808a8cd318dc334417b813a05ea1e5c07107950f3603883cca21f19547ef4f9d86fe3e727c4c0511f113e3e0298f8e843f01bc10f510d855a41c238fc7e10e3d442e18a827a8e4b06bc0a8414d80da06bc0a647178e4a1c5a884c221056d42660d1806705aa4262059c09b01ee02ca883c1b3038d0f3e03883cea17706cc295501b9f5e14aa3a2c7a30e891c2e14a8067034642ec80d870b0fd61d023b8c7470ee11bbe3fd86eea20b024c0758259008602a2881c031075d440604e81b921e142b603790aca1ff06bc0724f6f80de01447b750fd83be08027bbc09f1eed43ee15385eca1f301ac028808aa1ef11742ca46d388a617ea063c6d3018d40b6026806b205943d60288fbca1e7041c22880e4a1e3041c877c45301c9021e012801f010d05360a6801d1edd023e029808ea1db1a3452150eb820a17fa874c34f0399439e08190ce9fff1d7c35c46cd818e3ffc36646af80c6026435790c8a1cb1bc43b04fb580c63ed2871c375083d411e82380c6a1c30a3c80d50df820e436a86ec77d08d51db63fe876ca1b7027c14d80e4a1b3040c07250d780c6031c36687fb0d72020400390bca1ab0b1407250d38206071a868c05f0759412606390490291433e037829d01c943360d180952199001616a8004a19b043c16a9068a19700e405646d5818e)) (q (ReplayFast.packedGroup 6 0x26040948b08907320e4094887ca53f1fbc3da8554a53b194c7ef529b861e1a2294cc5e3252f195c34e52958c821972949c5cd0861446e209911b082d4a4629f8554a51f06c4915528d8b72407c347528b8c7e1972944c5430ac147fe2cc853d0b921554218917d8ef61eea881c5630ac2017c8ff4f7d873a0e9401a48d7803a440a130c5cb03e60acc13048c5864a0d4a461c0590171230668e8ec107b23b0a45fceb11d8a16dc76748bd84163b32454cd111051218e8be8080905320a47be88c50c6222a443188d7118222fc45e87ef0faa19cc46148bd8a024a0c45e52878c62133c28291baa50b142409484868e6b195c39a48299efa20a44514da384b2368a93fc5010c6a237a93cc6530cd149be32a86689efb21bc33480d701a6028404e86250ca614ac27e48dfa45e14ca46ac46507163c7a414c8291115223e3c6848490d3026c014801b013a218609d819c9053218494188690c62028404e888f09fe14044148f7d09f213ec3f688d50a2611cc3c88fce911f19d444784c724dd223e44785c711bd49be318867508f61fbc93787d49d230e442424e8b8baa1a4273fc5d5063a1a7a6c8c09b0036027c01582030501344618a809b013e0b0c93c48bf88f612ec45f48d78b8e230a1a4c63106560d22456c53f0aad21be43782e6911f18c441488ad11ae42147be486fa4f60354064801b005618dc7c8903b1ce20c5c1b4835f10d221bc4258d9103fa218468881f3111e173c73cc50f0d11344604f8d109b230da418b809f242a006c015927f0ba6080a688cd911cf20bbc73f8d11044e3a4273cce8b1c160b5473c52838142027428692809beb37d40ab82d51bad37d667581571be93fae3288fea9ce3034c06481c6890f11d425b84869cdf14243288145096e04a42558fd9090d364604d809f013a364473782551ce14a0623b84faa4ff026c04f836904f149f600d802b03f949ee0698029029d49e62e8827ea4ef1f4c39e52758fd21ee42aa52738fa616ea938c01b0056080a8e6d1cd0b7549be2e3889ca4db19149364fdd9fba204a35ac6b505b549b616d86610d6b1ad43fc526b807201fc84d87f2a3f747ec2425029a05640a40a35261853a4982934ca2314220e3450052678c0e184c25450078ce2171c2eb900683db07b40f7862ea4cb18bc0f7830aa4c7025c143907ca4c3077c10c525fa1960c6481c525d82060da4164525b813211143d7525984663b3292bc29503561d8a291c52d0a4549563238690a4a7040c928c1b101c9493e081924d83660392925c45f0799492614d8263248f0784123480d901a1fb2922c53f1ee9156629f8558a48748ac072809d0615490621284231ae948fe318923da10a11ea305cd7d02ae359216fc10501ee35ea16bc2d70c160b7a91dc5b7047d48e601c8425015548de02d813aa46b161c10c52338342043c0b15231853e0b22860d0c108d148be3d68804a2630124898522d8b6e1772915c09f054a039236dc3ef09061b6c03f52298216043c6b346db8db604b2913c5d10169489635386baa0930194824471783aa095c84b42b5850e0ad438b9096a447112c2b683baa44306d408c814ea40b115c902521f836e0c041528344a43b0c047e6521b8b760c7411b830484e709cc90cc0f90169485e0c98688a42b09ec13f8275832e09d2909c53d0aad484623a84b1090d483e3df87b2a04714f4811520d8a66482e3d68816827f044c0bd4139827e007409c520987121212903c477092948161bf83c8a407173c2ff52018b9e1a221d8c6370632174434443a9875200841d851ff86f20eaa8fecfdf0c46158a8fdc78d100947e62e08804a3ef143423b8496a3eb170c8df51f38f0e1ed42aa8613090947c62838391086947be23b849aa3db0c8417a51eb899e19828f4c7750f5116f63ff87cd0b79479e3f487d30b7d0dee31485630ac2017c1bd83aaa3cb143c8f047738f9a1dca8f1c7a90a5d47860b884f69f8b0e847e251df8fee19828eec63f0cc1476e3ac877ea3b3151c2a28034a36f14148db51d788ee13d28eac62509e9435615e90d4a3a70c4434451d18bd60392845d08b06a5473e25a91baa39b1f4c3f451cb863a0d4a8e4d0850cb9471e16185faa38b18cc33987fea3870a9c8e0c1e1049146fe04c8097236946f631987e8a377421433051b98d320c1a8dbc0950126060a3f8c7f10cc146d629f85bea3670a941809076a363019c3b3905b20421d8c0068210a35f026422387aea35b026c07b80e4a35700740fe51a986ee0ff47d551a780b240e28d2c05b0405468e119837507ca46861dd8fff010143be0d9810521dd467e03284a7100e3e9c0a5519d8c72080a782c03f01de08cc1f880809e0300fc1ec83bb1ffe01fa77fcf011e0a0fbc77f4f0187b20f8c780519b8ada176a8ccc1a705aa051a8cbc113035a06140bd519581da011421580aca327016405a5191836207328c7c40d011946362f88688a31712840a5518988a614aa8c3c57d0b0618ba8c2c54d0c5d460e34285f6a3031444344517f87060e043175031812e0a44818517da04e084284cc2d521321b94107517b832e40e28bcc3670d1145de22883c8a2eb09cc05a51738bd21a728b8c405011545be0178134a2db0d8c344516b80720fac215807f22d3426c055516787ea01fc361878308d544b614781d7012e019c83e871b2259) (ReplayFast.packedGroup 6 0x32c2c9847111c614c40358ee71a6e3562773c06b11c60f4429890c31a960f5c6ad4eb58eda1c226ffc53d0aa9373e14a800490b30f8c42c8f608b27164c47183d101ba032c0388dff1b9e0fe41f88eab0a6201c486192d91e8d3aae2388f529b9f0f442988d371b9d37fe1e8853107b20f941f18dff09c63d426ffc3e307ca164c47183d10a62037406590c308e23d7a2c9c8e307a2037406585931bab0f942388dfe90b3037406c885a8b2714c406e80d900e201bc6ea8dfb1bfa08ac2c9885910b7236c29545938b3a216a2c7c5930c46163a741c3e31e5538de1ec8f1e99d7009c00c8d630759238e67583f707ea238c1e88dcf8a6201c42718f589ac718e49004ceb8a6233ac69bc4cf0972239a675c07111c601ac4638d5291c714c403583dd07be0f6c82a8d5e91b7195c97048d186ea106a463c3d10a62138a45ac55f1a7922be038806b19ea0f7467648ab8a0214ca41cc015000e4682298c0d90a623f62418c07100da01ac68383dd19fd14c6298881e905f173c2b0482d807e01fc1ca88278eb21aea40ec82d08ca209a2afc3df07d63c72298c81d0a62118c31b807100de01b40358023003220c426d8411071220bc332813b108e22bc2af8839046622ac712483980de01b441c83691c3120e6037815306d237422afc06f00d6008c00c813b004a349c6728839062e143c1b486891a3608bc684855f040522be40e883109b601c4035853108c610441c4882f108e199431b88af118e08a442382250046006409d807100d6009446888db19ce33b4671835d0ae2080c67592df05aa22d246dc06b0032009441c83691a1a07f4101850f0ba63ec2468c06d00d60da467d48c780da01ac4558d06915f01b4115822711560da471b48ab8046006409d88ab00de01ac6ed81531a4d22ae9728023003204ec035802511564b7c10188af02a6088c6e748ab9eb64b92417c81d095e19a431e8655105e34c477388ab0ae23cea455c8b511b623ac471850108ea05147554831903a14c4036806b10ea22ac42683df07ba341c972884d07be01ac1ee806f1a4e199400c802510624b7c10188af9a3208841b48d36906301ac42683dd00de0f7c693883108ca234410583b7115d2136038806f00d6231c68f8d57109a08941148d131d0634ba426c06b00e201b44268cfe918f01c403683f700f64b9472948ab8a6201ac334882f1a620f7c1ee8d62904b174c344481d8a62118c038806d00d63ad440e84151fbe2094455882f118e0514734481d9d6a14c440e807100d635741ef8f569ec711d42424f5d89463822780c36f1e013ad6298846300e201ac20a88529d033a041168eb49eb7219410588909e6708841118d329e5342e415b4e63844e05646e448c999f60554673481d905e3f7a298c81d105e14c47ef48b182b236f242ac1571c11214e429885511c213444634855897a13044644853905a209425c882a906322c410588ea905f037406c882e903b14c4037806d10a6341440e8e691dc24b941158f6090471d641c9481d80de01b47318e230a62214c887881d097a22c4475820b10a9207640e88311045398e42984a30a6234140ab881d00de01c476d822b1eb53416038806d00d6357468284a31aa9214e298885300da01bc0358ee11a4a388c0ab882a90a73f7c32a88e3115e082c429482f8ca614aa298c0dd01b220bc295853082970854372814a9197008c00c813a8a6314c440f80d9019601b47948665039a4b6473188cb25c93ca629880dd019611c47994ee981b2032c6f8c1cd062e071a6a1cd431c7e054c6f84e0584563812773c06f00da01ac01180191a4a388c0a9813b1bb13b7e75b8ee71db615b47744eb79d6e3d6c2b78f5c9d6f15c42b98f629a6301c47944d2186a220663a988189a2b088469b4851a5b63f3a417c07100da14c441788511a2a34849728e4f07ca3992690c06d00d64b946804d158a624b62417d2790a62424432980dd019620bc23888cb80de01ac00c80251a2a080c0fe92df1196356c6908229058634c2465c06f00f622ac465820b1dbe08cc1b48eb6905f194c0378019004a209441192d91a2a20bc10192e725be3b7c418c20b10614ba6344851107554b9e038806f07ca08ac76b482f80e201bc0358d511ab634842b885a710624b7c4174fed863a3fa2298c4af09b621f444385010a621eac3ca8865103e3fb4440509181b23f6606581cc9bcb3794673822b1ba13aae2558fd909093a0e00c802521220b8268ac06f00d63aac9738e8304563452973c06f00d608941188d209d5701bc0358d5b1dbe088c75552e5903a2136429814510994b8e11382231d1d4b86038806f0bc6164a96fc07100de4b762a185909ff711d47fd852f25b71e443d352d981ba032c23852d79fd2194c1ae8668a5ab3e44969c01f20754b4635f876507be0ee4004807ea59f0a2482346a58d4a08423a4c74906a54b361888306a5970dbc1ea83b8a593074c963c29704214b162339121a2421e02956c04d25594b0e21d842308360e4c3ad876ea583117c1e452bf81c203440e652bd81a2033c34d85eca577401481d50c583560a6486252b98342043c0a552b786be0d9418252b5870e18ba959c28f04294ac608e814ea55f069c0a552ad81ea022a955c7110e8e176a954d08b0cc54a9e31792a588b60e1c21052a38fd21f4c2dc52a1922a))) (q (q (ReplayFast.packedGroup 6 0x4cee26284c717e94ce63f7865ca66f1e1c3e784850c2616fa99ac51716314cce15385fca6632c24586932f8c664c7a996c4c509622b9a995c2a70bf14ca60f382a3049d4c9e200858ea64b194c35053238976250a990c1ad03954c7e33985c30a7e479a98ec6710c7e46ea842d0850cc54c6e31f93198c8a2ae298bcb2d0b862cda98ac6750ce62b22989c5a5138916f633985bca62313142638af0a61f19c43398b38a61b12ec8dd530b898e132448d52c581e24b128d1c443234540c60d19030a09f03ac82748318b2e20c2968c0f125a14c2607e808ca5870dc496148bd8b3e22f28ffc38d23fd4c1e07982b8a4af019c92b4523887e148a8cfc1a9233d466e225919aa1330a5484c46af81e21aba7d6c0ef1f59468608191a09f83170c7e04fb988c63ee2678c04319e14b5614e92d499df0f946775305834a059a8c5c1a92315489e07d9226a28703b48a15253853e494a737c4751cdd45ae076916a847b0a4411e441f888e107a407c443101d20261498808900f01a4403480180722002977c50f25dd471628691c49e8f10ec7a345598b861562981c2ab24694c0619287e0a22b06fc88a52118a02484292fc0fb24bd4bfe0d98ffca2eb03ec8ba517b81ee45ea3f9c0e90fe53efe1878fbe84d30a94134419b80aa066a97ec5d125f64bf406892ed016d4bf62e892fb08424bb401080b8a5f74b9497b80b4a5f3108423b8379093547862108033070a478412652f7803e008497ac24901c61082979c6830d3a1a8c312830109ed4bc62b986a4a5df05c427c52ed8d0a1a0c975c17125cf13dc316830aa5cb033c068824925c300cc21052df88c20a9c07252db88ba46a296cc6710fd14b1e3138304a38b05c47e551bf83be40ea444c879237e140c44451bf8b9e22342e0889b237e1f348e252b383e6212294fc6251fbd499e2cd81f30b96484a917c29d04391c4e2cd81f30b9608d611a92130f6a1c4a900c02f003a080a8d0c3690395445e0ef821aa18718ac2c850b981de1a9282ac3691dd1410e07d80b68d4b20e4352500f83ae4aca7e0c3910ab13ee61ef8cec9bab37547dc4dfb8616098c7e047df9baa356c3ef8d5e9bab37ec6ea49ff87220e3c4ff4fd981ea445a7e5c47709ed3d6e317837d1ea7152c01a4f4b8c7e403c3474f4786e2108c20d4e8183ce3f2a6fcce81044e37e27a1c04b07d2154c1ca4ee982060732680c4b7097a130c61c4ceb811a0224068885380423eaa2aac5c90aa920c6320853d253e197a40ec0d9019606140e347058ae64b1a0edc06d00d6076c40e83d101ba032c382883108e23402418c1db10611c1603683df07ca3d4c73241f78d921c140fb41db903a33ac1ec83df07ca076c4294ceb83b620741e8806b25b23d1a463c68f1eda19822c9c1d3118d076e0ed8593091e0f447748cea9e8348bc29c426985f209a2784c1fd0acd3c0e31d88e38c6e137242cc5df06ba21620edc1db11c6054c40f4e538a6220da471c1db1ca620740aa88e29daf0d5c29c8eab8f5a1d42729c06b103a0f447298d4d07a64b646ac48eb8352129c0a4481d903a01c447583d101ba032c79583f708e23c92729c1db024a0f440138019109923ae1e881db103a4b647558e5302a623ac1af909091d7394c038806f1dae3b747aa8f091e860a24078822711d53b5e038806f07ee4b9c76b8f031e820a2407788ea9ca701c40368e5299db33b41f583f11ea9394e72783f71ca537e61118e9290b31a2c1a5484da3ee0eaa40ec06b00e234f4035807107a24b646a8884d1039076e1e880dd019611c40ed885900e201ac7a38df91a913d1e6778d4f07a6356a6fccd5107d2355a677c3dd1eb5216667783f107d621641e8807125b23d52678c259015933be42c81db00e23d4c676cf4707ee3d2a457c5cf251121661f283df07b2076c429c3d101ba032c2388f4e83b7076c1e880dd0196009c00c88590756124c429806b07a2009c00c83ab0926037406588af19dd2166038806b1ea621646fc8cf119d93d260c3903890b321640ed4cff84723d92470c6430cc1076e0ed8f531fb23d24038806b00da35446a98cff0a5a12844704fd99bf601c46ea4f5387a24b627a4c07100d637ec7dc8f4907b6356a661cf5319960fbc6614f5387b20f941f18f509e9301c40358fb91abd3aae06c80cb06d207326fec1d7208d37ee1f183e507be3d7a477c28f208523ae0d38004919741b410848c784424b3a2c9c3d10b25216e933857490b3124c4654593804e00641d541db918e076c2c9885b07ca37ec42c88ea90b7164c29888ef00d6216c475859d1bfa357a42dc0dd01b2238442d8d049bf70edc47041db918e01c403581db1bfa354a0edc1db07a2037406580711bfa3d241f58eaa83b7164c29888ef1bf6076a6fec5930a6237f44774dfb9bf637f625f88e09bf70f4406e80cb08e2009c00c83ab092601c40358d531bab37541fa83f71eb137567a983f91ea933c61fb8dfc83b7076c2c980711bf6037406c8dfd0a6223bc2ce885b11d5076e1e880dd0196076c429c3df1ba9076e03583d10a62214c2718cf083b3076c0ec86ac9a6f1ab43f648e3894620aa2c9c3d101ba032c03588e30b2634dc677c47119dd34de2c988e307a201c40358d3725b235427adc3d71a953cee345852a9e3b14fc2e185569dcf150c2b14d159a2a349a69bc3d101ba) (ReplayFast.packedGroup 6 0x23546ea920891ab4d4c9a8834a8fe30334070842100420de481c82810ac2080a1aac355062213ac46a92c7269a0c743f88b0f0c6219cc5698af50b8a42fa46ac355161a2edc1aa831109d64d443398ad326822bd458885c50cf61d4c4628aaa86ab0c442758355258e4d3418e88d5214a2cda46ac31109d62edc9a98355258e0d0c5d6934d25320284943863923a60b8c276830b0c4e0b3c16891730842009c1bc93b721aa039413f80fb12fe25e446a8976a50f267c4c3898112f220c44c152098842009c86a91ad04fd2eb61aa84eb06224d3494c8bb726a648245d6863923a60874276830b0c4e0b3c16891730842009c1bc93b705c62b4456d8aa5138a2b3c105838b1d812eb65d68adf15ae2b645688adb098e0e442cb93552529482618892c7063a4a6420c92090c72474c276830b0c4e0b3c16891730842009c9db86730c6a4a1c5928b0115e24c442e293a6a50f19cc31a928716422be457486410b8a132c8dd52878ce6131c9a18aa915662a9c2e28641250d482618886730c6a4a9c9049389098e1f549a187ef15622acc4bac59725290d561aa897516452eb62e285c317594e262e285c315f525d61aa86730c6a2c945938af90c7e17148dd842d896a2c4a1aac4eb06aa2edc188935115ba2cdc2638b3926ea2ad21aac31109d62edc9a88355085a25d29a9c0cf01c60af4210827f004240e29a8c2c310e309ec13f8057207203ec2ff442d930e131c4c4863f0cc21fb47b58973064a1a4c4be435589d610b41aa8adf15c22b442e2863f098e19cc31a91ba86ab18d44388354a3bf12c460543558ce62cec58085c50cf61ffc1aa8f6b059e0b449c48ab71666175c9b44871898e19cc31a91df0b8a19ec3ea8f410fde119423d8355059e0b4443893b7154d0d56381875306223ecc1828161063a060c1aa80a3055e09fa8efc4c7160618fc8ef87ad0a664c4e28b8af6885b13ac20c842d16460c44904c6730c6a2c7c57c85c3241110b62168b37098e18d49878b2b16724e9457f442d89d610642168311254f19cc31a8b2d262e2c04904c8050fd20e443bd87b9086a48242ac442d89d62edc263842d130226244bc853f07224e8c953442d898e10b45708ad915a214fc1c89313254d10b626386730c6a0c4420c935302c213b48e98621060a0c749c993510c7e19cc2168afaa72719cc31a8b03165e17141c8867b27521d4c1578354a6a719cc184831d26862ac49a8c5c325463d049a2c5d51fdd4a9e2aa8f732515267e2e285c3133d490e3c68488a41307c4829c0a30501315e57d8afd0bae4a8a275c237062210649c9863927564a64953934d23a613ac2769351063a414c62b87f0a0a7414c59b905326a20c74852cb2315ba4d1455a5053848a090c11b93990832414c9048b00a0a74a641228243046e4e6420c9053055e482457c8ad115fa190485250538c72090c18893490842009c1c393530c4e4b341a1869720a6490a9d5d393048a4eaa62bd34115ea315c58553aba76a4eac1318563070e4a94210844f0bed4ede0508f7d0ac215a41c381fb006910b68dd86610fde1fdc37d87ad030610b429c53b5a7123b9c018826327674d2421053898a86158c2b081fb06f23e8c2105361a6ca1082852c4c721494d262279348a413171431a8c570b7a48242ea9360a41319cc31a88050f1a21d43098b331642131c9049388a3ff11948ff534d86764d3435084ed2763189c7df53af889e10829d6c5970cbd4eae2ff85f9089e43ea9d4c5c9100a1dec218939588c617fa9c9c237062210649ca92a7272520c61c88830a7274a649989393265f18d49ae932f15fe2cc41c885c910614a9e31b8653264a16bc34e82fd09d64a9a9aecafb16562ca462bc5c526b931366268c56a72b08dc20c939526614e9e2328f40a72b18d4987939516462cac59c8b1915fe12c428b85c911bd4e5631a931f163e2c542589394a74b18fc2e491baa74716944af53a1965616944ea5395a72a4c7c58f8b15165e4e7e28b88dea73b4e542de539b870a10829ccc37f08ae10829cbc875272b17149978afaa7272cb49978b36976f143c0b88bb6a58f4b1c35053918baa4a8a9c7c6730a7e170c9c6cf9f0aad4a8e339853f0b864a8a51dc5a90b3a28ea9c5c0a108f2125424b8379026200d29c4c63110ea14ec2b053878f6e15629c2d20b0a5d49b60a2926ca707482c801538181c20d2a7e3c5331f8e19729bec02106f24df29bfc3150b5d4df624d937b822604d29bcc6310c662cb29bbc31f268521c64528871113e21949bac32526854dce321930c9d573aac1ab537180624dbe010813aa14b42943304c29897630a28dac5c3236931362588c4ca6db1694523536b85d632429b4c64b064a1a429b3c78d0f754d961c383790ac107be0f781e10ac54cf6338933ca6c7150c9af5361a076163a9afc6550b153f9e0a28fe6a6bb150443a535b890a12a41e9852ea6b312cc5894dd58ca645ca3efcdd50fbd4d5e9a59172a6ab47cc3f753538c5e0bf435053518d42189c966534f8042080a9a6c6a12697186c344534988b617ea9a3c2c10505310606f81cc986f20343304c2d876e15d25dbc4f70c3e474a3f8cc37176e310461683530c8612ec3f8874ca68b131c9a1d08b08f54d063188635161d4cfe0d680e4a67b1f543f79080a3cf15c47a548758ce6479a0edc1db10e9)) (q (ReplayFast.packedGroup 6 0x174420c8861014a26142e785d10a124c3c4d3478b8f921d9a2dcd2430f75029633981f50ba221849cc85cf25fa1a1434185c1083202943c585b9102a4d5c2e785d1160625e40ff89c903e604e448681291b9a4c4c57c481595f62604053881503fe274409c92a11ad23604118822f044a33546b78d6b058e4b5240acafb0a0e2cbc31a8ad90ffe20147b5870126d217540c181610b1e3a0497345b9902a16e431a85cf160625e42848c56902b19cc31a85cf0b822bec5978b290a0e48223c5c0a50ce607d42e7841915524d5c55845b98a0e19cc97540a583ea174443093990b9e170420c8a5b14a6298c9aa896d0a7e141c1c8864b102a0294530910f095e240c09484890f161de43e984310b72118c2ea8e8b0bfa163c2a58216814b07d42e8841905da17042e7896d14b6029452948158ba2173c52d853f14c617041aa85b90fa6205452c8a5726bb145c34748618d06218497640a58a0e02929adc5070fd14d5e28392eaa6ab1744525535381a2113c16485fca6a305dc1a184f70c4a1a822bac3b70cc21fd43e28574a69b12bc94e50758a7a190483a534983e6166c1058e86a6874a8c57e5331898e2c8297ac7cf236930a66148c32a14f429c2ff50b7a16e17fa8fdc7ad0f2e1e3432484750a2e4d6a820c4df1fbd401e25a84cb17bd3e2e0818f8b05913fe631a91fa82bf1e3c376815e975b18dc94d47f1828a1e3c376815a86ab410453141f586aa07d47fc92f5200e2eb43f8897aa657194c34e47f186aa07d47fc9007175a4a6420c8a5515ea2c345848b0b1556171c28586730c664c7c3f88b0ea63f193c3198597210d401e4ce8bb6975b0d540fa8bad0c6a4bd420c8979130a26042839006a5eb143c18992c726ae47825d6c1f506aa4a6420c8bad0eed3fe6187934c8eef142457f8a5f18322cac5988391014e14f421a87770f6e1e242aa8597166e4a742578f6316312eb694c939905da10643bd8a7d0a1218d494c8831175a2bf63398b29165a15043f486530fa61a742ea85b890632c0457d87f18ca64e4434e477b94fa19cc284863509d620143ea877b0fde14ec05280a7156210d4219847b07120e2c23184af081e2baa29dcafd15f619049d644eb94b6294c4188a5c83eb14ec96387f103ea13ac4bd47f183ea14ec3f884eba58e13aa0fac53b258e07d44bd81f5161a0d547fc81f506aa106497a52fb88c64bda97aca7d0ce6295457a8b09014e18cc97a52f7855e17f297ad2a3100a17543bd8fef086507d629d92c706aa07d431a939908324c3c4bc898912da26142e292f5133a1084227845b230648244c152f5930a4c3c20c897913024bae1c885c50c6a20143f1931f0ef61edc21a82571f814b1e287831325d507d61aa81f5258d4ad61c292b4a58f10649878ff9134d48263f487d30e2d460e773858f202217f25dbcbb708412eb631a8baca14b12d42638c4494fb170c53e50078b862eb20fac35503ea3fe6784899d806600844ce4bb781c6034485247178a82175c2dc45bd8b8e171452941f58a764e641aa841903ea16f434384ed06120c2c18e86270c564e2431a8bb70e2e2eb61c88bac9d1717542eb935f14b92ede3398b2f165a296c55890070c961f5459488111d164d7a5d6c673100a4a8c3bd85d5176d16f60fa8355271219cc31a8419100a1dec2de830f0b5e2cb45808a610722029c21a45bda71219cc9cc84190b7a4e243398635100a4a8c3bd85d5175a0e445dbcfef08612eb65818b0118ae16bc2c791830bf20a744cdc107059116f631a8419165a2bec52d85af014e19ec40287030ef610cc231818302c2460c27b845b273507d629d939906aa0bb420c81f50d0e13b4184830b063a189c31593890b7a1c5c052c635014a4c7a2dec6730c6a2cbc52d863f0faa401c4088b290b7a1a420fac35503e91c5e31a8b0318ae4a8c2dec5d50b1507d620c85bd271219cc176899b175a02961c8853f0ce618d440287e325461dec3db8293086a3f042aa80a7014a075438b85a503e92eb63399389133610649cc863501422c0c62b92a30baa17dc2c785f9089e041c21090cf070a05dc27b499b8c6a106457d8a5b014e19ec40287030ef610cc231818302c213dc1c28bb7084116f69c486730c6a4c7c2de867b100a2bec52d85d50e421dec053825d08660abc7fc453b8a7648243f8899a90c32eb497b92fb10c14a9e189817109ee187c344520986aa14ec97d92f7175a13fc283850910c225e24cdc355175a4bdc97d897b0a1e218229dc41906aa08dc5d6899b26620d545d6899b1d0208dc9cc841924124a9c963853b13094b961579394a58f143c0b8929b0c3e13da953c355175a266c7408237273210649534c1998322a062e585c91501306654b85cd183129f62e385c514f94a9e98789a70c6a4e7498f85d50b1e4d72904c35524112186189817110c114ee31a939d272e4c7c2ea853b13024d7428781710b2a4a5631284f6a4134b94904842100664a1e124829b2655482607190a585924d224d3c635134d3c26210844f176f116c2fb4bad805e00c497a49a794be2cac57f85cd0722029c402877b0869266e97b899b006626761c383791e11266e21081ef1f450d565db835511ab13ac3f8899b0a06269a3f8c5050a163002275c5070a0214244ce4355862202845db84eb26a60d542d784ed06120c2c31582cf0fe2) (ReplayFast.packedGroup 6 0x49ce23b93e88e27082c3894c21859e0bf4a014c198fd214fc9394afd841615da43dcfe908c24c92275c313277e4bca0adc31327d64e5c43d8b2b10f64dbc60c939715d6056c18986370ce62bac5848afb15621444232868909d62c5428984b90a5e4e9c3d586030f2a3f3c48a487b95fa30840adc637062613fc344850315a22aa443d93e702e213ac23b8af70a4e14a427d84b925f204949d4890d063a05141a9815b0dd61d32610cafd0a0630645714afda6de30646109397161a05c42878477238a13ec29384192732108457e83870bc64d7a610d36f272e29f4a078c21281a11943398633253a12bc7a051e98a2205c49404431a3d210c2610cad315a2293c2888477238a05c4232838d09f6144c56a841909723084949540fa72e30649b78a7d0ce618cc57291c5278a144c46f540d8ce618cc48687d50e96134446f940b8a26472c99253a794fa4e9c57d4c1986264fac94e84db18314dbe2408c19862605c428793e927e2479427d92f30a4e14a4168842126de4e8a53eca7d183150262ff90f50821501e8bf83cea71f18cc9c754058ce618d47cf8fc09d230e4474854039fd20a9c12453f1803e00bc9f8540185564aea9ffc56100be07f29fad3f517ae12f44985359a6b22f7c25b893489d7143c0b884eb09f14ff63308f6d0d214fee070847090a321442974fed8baa3fb29fcc631263920c63d4881110614fde8128760a7eb12e42688942a7e7137c33753f18276438a418c6490a2e20c29f4c1710a1e0c4c9f453efa1c601640ce500980be40241d553eda78e13ea9dfc01f005e4efa9f5c17127394fa6316847f25e6007c9df530d961a2aac582867326194f9e281850115e94f96068852aa73b0cec9ce4c6b8ce219cc63553978a1e4e5a9f1c45908412ace91e8ab2a7c317a423685f6a7bf150c2b251cf8c86473a9eec5cf1dcd4ef691e8aa89f93173c2b440178dea005a602cfc90cc129e653c85cd0b8a2a2a53ccc050b8e29e22dec5bd277a297a871d0e303394f6e00f8033075530463048ff8952b2f242818bd894f72a542e285c714f52a5660885cd15294f66322864116cd4f5e2a381fca77f04ec9df53d585660d429bec0d326f94c469d68304a00f401c98893b7129634046175007a7ae401c9ea53d7984e30e425f8bd8a7ab2fbc2598c48a7a718fc322864116f14ed6445888727694f4625d8ae6a79f116422d932aa4db2bdc486926d15514f365898b25155e49b448953cba7862c9458d84bd12354f26322864315594f1e22c852aa78b4f1448584bd15cd4f1626884b912214f0e9e0891309862c4a9e0c4d3097624429dfc313274606c418350858c6242129dec5cd15fd4eee1838309013e4eb29dcc09d013e0c229dbc4d30976133c49953b586264eb401a816d25e54ec69d884c309aa2f7a9d8c935097e25329d6c2cf05a200d29d5c09d013606729d4c3131fae033c0e6539d86120c1c04f862727394e969d88c22a747067407b81cca73b0cec7eb8309054e1a7a9cdc3051fa218ba611c33b0d412a7e1bc8420950b2a7c2e285c715092a7e54f85cd18451a3e9c2868ea43715042eb921b24a930868f4852e950730842e285c71505308654e85cd18414e5e1898d62a72b173c2d753938c4a122c7ef4d219a421a429c8c5910b1a4e2622f8faaa6fb037c0df8fd6a61b1914986535783ca07f29aac035059e3d6a9a9c5172005474e2e891d2a68b173c2279360a68712ec2678be48a974d7c2c7854b2075029605284770a1a13dc0bb91c526fa108406881c6a65f0c94349531f853a17e2989c59723914bf62d289d2a5eb17442b04595a5e6189c2ca8c571d020aa418452f386160c1c1528248a5db18c48dd52eb88ca14ba4fac5a313e9472631891c8a5cf420c3304c158b4a27824d8c1f3139d26be0719352934726c44d18503135d26c62858505182525962858964934b269460a850b13612696281850513494b5662c850318394a8e9518af90a1625fa951c5030a0a25e2948cafb0a162602921c50d08ee482602f805b093526762e7899ca3ff173c2fb51c78ba2471a80fc717203e14ea8f0c5cb0fa93a46948888f911e1eea745c5d10bed37367cf929098af40ec2ca4afd96562c8c57f8b3123fe2bba4d3c7ef0f0e3a4457f48619662167c4ea48318d1e4d1429748158b921dee1c88ff88eef1edc3a6453b8bae191c3474433872247ca17fc1f31ee907d6094891c814b07d42e0867d0d0617442e780a508660bfc2758b0d12f64a643398af516122c2c5558b0f0a164c7a21ac4a71afd10ce0fa85d110c2029452a930f15ea25ec588850b014e173c5848633161a2bd49cc85c108321fa495187790baa175c21a843316160e241c6846315ca17f42c78411070b03fc96a40a583ea173c2e88419014a4a6427583850eee26121c2c1f5014a1dec1c244eb8d064bb48f0845b25e50e16341867d05fe4a642e785d10b8210641c2867309d62c049ab8b2c89d719cc275935712f214ec97687ef046e4bd2275c98115f64bb42838237265d0e162758a6085ff194c9928dd50d3a1084952838509ee0bfc317477b83ea02949cc84190a1219cc94c86350b9e17442e088150faa1fbc3bd92eb0a7620c23bdc5090c6a0bb43bd8afc902b142494c86350b9e17442e0881514c2194c34e85d5268520562e885cf2532170427540a583ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4584a1089aea65b19d456649af935e11dc9e084fb03724cb4164852a971717342e38b8a935f2a7c22d89ae9dd7027404f830a9b473bac6d18e88a853173423285031e81500e94085fc9d1b0284a014dab837e0c1a6d3c5cf283536666cc8eed1b56095c74a4d999b32094c12c8da69b33366412a8e8ca84f01440444c4582de3112a12c99d08410b2607182c8a63b18c498e542384720bc2a0fc5cf283d50862889161a2c2173ca0d941f915e40247735161a81a173c8b090a71fc150760298088a7f703349fd541ba6e6506694085f8a05f037c8175161820e4582a0bd28122c950562e78562859303441645143808a450aa09c1e104994ffe31581e327fd504606780e30bf546ae01791aaa81f017c2b0540d862e173c31c8e78a8070de401a53fd821605229fac2c305054fc6152824ea63b16f498e53b79a823be41138ec8a4330aa410c49dd93ba48642e793b700ae07f42a38560a7d70ab42f64c0998122c9a9e6c32106a523f617788fc93bb02bc90c85cf13ba15a29e5c2eb1e6d4ede90c8fc89f47143c23f816f1f464b8e9f184fa9f47143c62a84f7084205bc7d149ed82d613da4eec27126e51ad631f86b523b9276e4f689db13b934b66968d0f25c639f29d8d3b727614f0623b8c54823b047431753b59df23a841298eeea4db2b2c11c8b36a4330164936921927694efe1ee83f71a794ed693693a9240546ee31893d323754ea602c90caa503033c06885ec9a5b4a04696532d88ee4cb29d3c45308e149b69368271015e173c9b953978bda17f29b9d3730bfd3ade75b8eda9d7734bc2538cfa9a6b34d475d82331a4934d6114822b1a6927b6192832b13d94df61558218a6e711c422a85f8a68718fc9fe532d8a1e13ec0b5852b08c2114c2fe48c78c7e231a989c50325d1291e2cf8a46a5d3119429c526d80b249b22fdc4710bf530262808c08a50308b41108d1ca4db0c642e786390ac61514974523d880e4716170866ea2af351477d82271d993a962888479006a04c424b459d8b3a271a59ec4c7167924a618f89289d3f4cb49fa4d2d9d664b8c696437d85a60df25bdc05d02752d165bd832b1689322e08a81170c5d2ff65fe8eb3045634b262ac50f09e9311623f84f697fb08a41198d1c82d30c640b4818d01ca0a8413f4ab3866e455a160c319015e0b0413f494388ba105226ac4cb09aa250a545c5a5138d269e0b884fa92b7033c066834a91eb3a2475285b71d3d23ce0a28e3c906b0c941a846b38d6611ea419c2e10cd1165600d813b27550d061a085eb0d3d0e6e288849685cb0b949cb8b1f272e0b941cd8b2a89d718c49b9439b87360b949cb8a5b27824efc2818afa87374e5c9d382e585ca2c8c4d38c550c5a14442ca84af092e04cc24a84eb05ca0b3c48993b509aa0e6c57445958b2a13ac1728a5915162c9a2cacc55062605c49ce815b134e18b48f2937d25060b9416593cd063a4ea2275c15b164a0b9662a82d1059e18b40ad84eb134e144417284af092e125409985952686134c1cd8833106a4eb22cac8f511e6256c01a84d107362ff2172cc55188a13ac62a8a5f0b96056c168862d0c662cdc55a831302e247949ce852916322bfc0a78503247a24641728145191513ae62a85950c5a13aa2cacc55134e18b40b8928123ca14a494191c505964f249e185950a064ea418e926c8b2b31544d383130c5a05c48f2850f09f614a494191c50b8619cc167862b0c664ea49cc869b0b2a4c4c55944eb862605c427551c5934e170c339863302b647142898b010a064f2c46f4f538a923d4a545c63f15154fa632282fea77b169451c52658c920514980907ba0f612aa456c5c303e622b217fc53f0b860bfa61bc63f186d2a1e25d84c7150d31564d3817106260c1c31d8477238a4a0434c926485ff169417f4c098a063022622c62d25012a7638e874a952f0e442dc8fc0951f172c2e18a9c934f4ef44d38a8f272e30cc5498c550b8e19cc3188c45239e141c6064a8fa77a269c9cb8b090a024fa454b86730c622a3c53e91cea7d34ef49cb89a71612131c2808b2b277f18c433985c7247a2ac29dec9a7272e4e9e0ad8b2ca71703cc234530d8bc64a642fc91550bed4c2e2cb85a514692a2e2e189cf136222b62d288ac934f269c5838b13151612d459185c30ce618cc557923d1ee7141c57c4a8b82b62c924d3d39714fa2a2c7b984c70a024c2c55a8b1908f611d44d3530b8ce618cc91e8aad08ea3fe41c893bc9ee72a2c0ad850116364c2c59b84750ce63fe41c88b009517056c5878a8b27ce3dca545c5cb0b862a2a7b9c633261922b632e8f73115949ce2f58fd783860392722d3671f8130861c8838f179913ae9ce928082b713ac0ad9397163d13ae0ad84eb16451e4e26f929c89d705c418984eb273a4e9a2a5c2e124f113ae287817102b618dc18984eb08ee471494184fb2502144c29486531fae14c40a8926502660b3c6108b1312262abc9d6938b061205141bc837f09b60d0488a8af90a962ba4590838d076e3912275c50f02e214fc339863302b62c1c9398b1309d62abc48991e50ca2051423a84b70596144c3f287930955056e0ad93a7862605c428792810c5a11dc9f892f2a6df0b44979535f82a638d27ebc3132746037c0d88fd6a52714fc2dd5265a4ca4bca940c50f02e20c4c8f284fb26fa4f1a6e6c6731b99) (ReplayFast.packedGroup 6 0x3d0e0d793a29cd303f40e64e5388ae0dfc1e74e3d8ade4b2438887cb0b59370e8d883bb1a0b003c00a904699fb171c2ed4c1986f24f8a473c5d122152296155821c913f03bc7948080910f178c2c5478f887611a2102c05f040912263c787870ea61ea41ab92e50a71057e0af84888f3f14840b286f10f3d220629f87b90fa651042ab487d80be3a32435d29d095e1f5446f874b281521963198c18908f174494d481f896a50f48ee481b8ae615bc79547e5851242e236dc24305c91b460d6809d020a412a298c0630da10dce05282a708b64b84127435ba00a086a16dc4231e850b5e1e78033043507760d484a127f9076e22492ca825f1b84812812e8257027c15180e4824f110c1ba83b881bb00ec36d40db8342052206cc35b0d1101b60d4913280c314347e54017802e220200cc50f0b5d005e00b88650032221c036881f097a051471e929d05cd005e432865100320b5c44380db01b2018425780dd0a62144c28c86a1063a207c0a2881b03b6136c43e86350a0211d4423834510d60b6c33a82cd0e5e1f9439c878724223d8c0958129024e0dcc17982f102ca077400b484785ae03640658c230399037606e881e903b17447d840dd90ca051406e42db8d42308c18e886b059a0b6a30ac0ef01010376037806d00d60b9c4238cfd1c3608ac720401990ca221c06e80d90a56006430a8881114a12bc47087ed1ed6207484f8614906f1d6c1ca481d80de145c8dc86928c2b2204443889f114a145c29841d98c923f7434940198032037406c852b110e01c4037806d114a19c441b86310c7e18548ee87ed1ed6220428b86931a0a3d5c7708e691b86207414a84a523ce042c0d38153028e076489e46158c2a20de44388a5106e239c28b84bd1ca5239e16b88e6906f229400c80dd01b214ac16b883711cf3f7c4734837910e01c403685170a6234147348dc302a620da09dc1710c5a0c1a00cc0230032424409d51b9a89e3b2a848c0dd01b214ac011801908ee143427b818502693c1e40c93cc9db7189c312817123ca0c4c8dc4e1d9e6e3c9c2b88ec89aab10ac7b14d318c4e189427b8687060d349628187d485af0b5c848489186260c1a415c44b03a6414230ac615110d2076037806d1dc20b54734463da3a60b9230ac4bb09a620aa2bdc5c909d50b5e44088871aaa2074a268513097618f433087f50fda1f14396857b1a62219432b88910c7a0b7416b8615063a1a8c2ea8e1d0aed15ee31e86571122219428984a71a4a12ec33087ed0e5a1fd43e2857b063a0cec4358e23859a0b622bdc6a30baa15ec70ec59f108d355640e8865110201c4037806d1a62355470e8145103d12a623a84a89aab221ca26881d1a62219444084bb0c7a19843f6872d1aaa185c25282dc9aab220431e944d110e12ec43286610fda1e447e7881e9a63219432b88911a4b082c423481d910e220406e80d900e201bc035852b114a145c40e8d551db634c44238369044e3c1a40ec8871102229428b944d0976196c3129451110e2204452851700de01b406e80d90a56388c0358d251dc2207c27081531bb2124440e84f6a8a301c403791e71122163c2ea88c6a3cf15cc8f3544f80da0b5471f544d910e227c44085310ca6145c452544b87b23d3aa24c3a1105d4b9e28084c725cd511e76184a71d955116078815ca44b48940405443859a0c7c16c544199e207c411b827aa87f174416185f8a87b1fbc3c38f62a60f173c1d09288a5a310f49685293851a4c1a4d3c50f134d33c62e1929281d703ac6784c458a1e31120b4c5d302d14cb6338932ca40f1434903470f85321c3a822c065208937d60a98df4a42f0c5c90b4e638446398a828c57320a21c12a1dc3eb007e01fa8f0c63323c1482e297920b1fe150d62a48faaa863013c045542fa532178c39a91550bf1506e9868734a68f01741d551d1820a41c2845d08b0cbd440e2f491d0a1d70dac85bc2a1249d3dee19f833d01c936c685b85f6901b203494540af815e4d1a620c09d014213ea5c1cf611eae0f946ae4a958bce17f24eec6250c4e048a4d7c0f50169247e2a2839f0ac11abe1908fb68bf70c8455e45858b0a18ba272c321123d08ee54a85010a0e2f320c4c50309d500b601685110c72173c7bd89ae82d3151c0fc8562805b26bc2e781891dce07e40fd8543115e0c64a0689dd0c72440c344831901120bac27283ab06ee009c016856b02d250dc2fd92bf200e0b1486a84711dde3cbc6d88f311e4e35040cf87df084a1abc5e8823b170505a6013802d02d243ac9b9416986320b1413190110b22163c31385e502d237ea0c4c9af0632173c31c81890d110a060678c40831350344d789dd03120a040fc83190b9e4afc2fd82c5057a50c2140c319286906262e7941b135e50bc14083190b9e158431581891bf550be7e48281935e1394a0682eb13ba173c14081fb01120eaca0d837724c2401c7648d411e6e3c9c11583e50ae22822140c31905020a0c1218ee9257e4feca175437a492093c06780e3054e50daa1cc0cf01c650de23885fca86b173ca1594338a8e5052a18c471285f17b42fb45fb84fe093c06780e3054e17eaa16ceaf1abe088c771542b85020a0c15e824ea843145c8374c0189a630029ebc23904b54f06190908aa2c31334265890a935f4584a1085cf135e11dc24d85610ad204cc9eb49afa81a)) (q (ReplayFast.packedGroup 6 0x461a002cd650c160012004c72b00121474949400980121476119822f19aa003e8468d6880131cac2b683dd051a03cc21e806918e231d415b800907761d9c82d87c90f461e042d685b12336177c67e938b08d6140c8f087ff10221f348fa8763064e14748004009851a03cc39582b70ada0f7421e8069001e00241df876720b61f243d187810ec616c42ef8cfd271611ac193851d0a06200a004c00f051a03cc39582b70ada0f7421e806918e200243c087d70ec64e2c23585df19fa140c28c8649064e3eda004c36f1aea0054004828d01e61cac15b82510ada0f7435e906d0f8e020410885ad19aa35ac2a7805321fa35a41298e811ad91cae2b683dd051a03cc21e87270e461cac82d876b0f06488c1df85df08d60db41ba85171af24f8c6bf4b4788964a946c14b45a442359a369c0e522061b4c8b944d3899a134c6194b43972613245cc4b4196962e8418f8b78967f2dd45e0831f173924b64968b4906562dfa496c32506422d02494cb4b064a0c845a1492389ca24a449644e589ca248a59ecb4506422cfc1928b3c968b2d142638b4706562df2371c23d0dc64ae266ec31119b936166c2825704a636226c2cd8504aa3832a6bc90312da04a452a49ed8a1e27b2890c0f12242523aa6ac36f2445534e31b82c305d632de31b863b1f66138465b526b81d249aa545ca8b15d5534602f83aea6d718dc9b5548f88461e3aa41c2970456435a502ca01098e2812970c1af20cd459e07891669f67520c31b863b1f6612c425d8b0e9f6718dc7d9948ea45b117c1e7515798a216945164fb3896a2c9276bd08f08d10a4e149922c9b5b141476b4d9d80260ee2687cce11d463b341118d4499c3338411582251a1d338673e82311a3933767d981b7060933666708d9d19ba08a466c4d9d845608cc6ce4ce19b5a4b84670492197fa455a272c4e5124107d60fa8988a9874ffc0ff4e7b9fba342259fc321064a2cfa6f2c10506ca346e0d981cc9a1b37946868cf5044e376a68ac11f02f53436a61822919c9342668a8d1b1cf6342468a8d1b1cf63432a18c1012861346e68a822f0462089468d4d0984523422a67cae90a062b8aa66c5c914dd3aae7558532a9970c5c09c54c987be0f4c6a754c781fe0232738c01b005639c266dc01b0056336ca5f54c587f615827bfc6311efd221e3148625110d3f8e050809f013a0c2418686870c5a13ea7b2c47b1fc63d92738c1fd27b916562ca8e709033206498045958a1e034c01492830192073418b8594a98708ac1198dd0a983095c12a8dc8a97f0c3c77554bd8c4e18ac2c547cb807216cca2687cb0d8552ee0538436a973141485f54b7862a0c3c4144de782a6379aa5ac039209d33b61f28cec9cf708ac11982311cf5336e0fe862b0ac5335e66d94b519ae094c66e54b584aa095c68654b38a0a3d02a58c5cf0bf152be06a80d310520d12861c627218552b66b485531ae952ae1958fb6a953035c069852aa94f22a4872c09f013a342a694c09f013a0c441844d0b861e0c22403c80721ca4c1266dccdb1a16096469454a5806600c416954a38ba216baa50c511293f0c5c6b1549d8ce6171428587d4a9370c44a4c82452621526601a81792775525e28287d4a92b117c87f5493867622a2a48c9cf163e07cc52c479b8ebe1e6aa47c63b160d3ffe7ff8126a90718ec4889483291b1334582548b8d7201f2a44c75f0ead3e1e7c38126a90f0fec6645485834e4ff2a1dc0f12875520e31b8b1a9b9b170c6e6508b8c8a422a99dcbe926762f6a4a4cc3509a62522a40cebd0bed51fe23785fea8fb179c2fc547b8cfe187c620501781e6405aa3cc23905ed2bf63278afca8ef173c8ff94630bf151d6452922f0bf14d869e79360a8e706b48695471836606b49d250eb867621ec9928fe9061e43aaa37c30309e24e6a8c0c63b06324602a36c33b06d54ce61d98fdaa3e747cc99c5137803e44daa35c2a9257550be07e81c6a16f178c2e7942f0bed3af623090b69b5706e46d54e238416388a74bc639217a174c8c94d159d2e345468c4e979d7a089c1118e969d7b3a1c1168ebc958f29745638239166151a607782330eb90096019802b004a007c1899310a8cf077c8d254658c7614343445463a65645547f4507b8c9241ec7f8546188ea19243498517096241eaa2fc6830d0e09fa4d7c04d135d517602b90caa8b7017424a4fdb9ec611d47ed545986560b3417854578c6a243aa2ac0552195045e089811709ed514e288849aa8a3027c15391d0978b3c3c2b88ebe97030a541094b4b978a2e041958b4aa89f074412452f188964bc2a26c0e90101510e153824ea883193c1059442879b11441e64efba87a3a8c77d82211d9950f6a1e822f044a3acaa1ece8f045239f2a05cf7b0d4123161c6855490332064462505183ae112c82853a383e62cb2972cab103e6292a0fbc05126ad010e021825903ee03aa970c2271b414b261198084a3cf00e405451b9821e05228c7c1ed048d44f611585710d490f1e1fd83c6a2670dd422183baa21700e403f50b9889e2a7a848c01d21210bce16682f2837b06f40a8420580be00d41cf8204a02f0a3480b9292856b075412982b4a12300c41d6437d806600c41be504b812e0a1c12990188ebb0a1c15c46cb8eba1b2a7eec101231d3f2e48989110a2e24727d8c1af03993d5e0f382a32075) (ReplayFast.packedGroup 6 0x12c66a470f851a0ae2186c07d010603c41f883e51af635d47c28d76852306bc0d68d65206e359a0f4c04b03d2360c66a807711f907a606f903b019a007c7c88cd516fa077c6b4803d03ce35b404b81e90e1e067c0d681b11ace0c346b982ef052226e42f98d811af60fdc078843f0a6126e66b68d691ade09e412989b891fb037c81d81b11ae606b46b3870f03d2079c47e8d6c90a7214c045470f819a037c81d801f03be3e443878cd49c7b1bc40b348fd861a23f2387cd69046236021b9c1af0c1501de6c080df0e1e35ac03b83731ac936262258441088e35dc6bd8d7918e310047ce470f8ade08ac3878a0f835e3592387c297036606c46bf8d7305aa084c38887470e1d01de0d88d73036635fc346844d0282182c2ea806518e203c403c8d7b0d46362471e87d720b63e4c03b8a0f080235da7c9c4a7077d31c60d88d73053206cc6bf868d089a06b46b38095033e037c36b874718e2177a71ec1b11ae60a640d98d7f0d1a11342ef8d8981be31c62b5821c8fb33d5c04b8d6c8f4317cc6b746e380c60a5c2b790470f5e001ca45427d80e21654072922b050a0aa414f8d6d1ad635bc0eb827d04221c443a3914b0b6e16ae9cc8d788a4703c429843bd9f2233521c2c1031add0dce81d802f215d01ae08190fe80970dcc0358d7705b636040258d7d200235ec7c18d7506de42347c994ad003e00748568d6509460e149be8c711b050e169ef8a2a86e70b6c1b98d8080d70b6c6c0806b06e742346b4822f070a35ba035c14d00d5021e155949480d70b6c03580fd010e35fc0d9859508ba039415590cf011a100c2fe4087877a0dcc2b582db010e086a1dec2db010e4c0a1b9cd8305b64b4c6b98d65034e012c6be84a1089a0b6c9698d730d1a0a6407e85df0fb21e842918d7b080609da16dcd6b1b0203f416d8d8306e635bc87a808d1f2235a41e88053044a0ef21b9c3731aee360411480fd011a42341e883ff1ad20ef6a568e3c85b735ac6c080fd05b635bc1b98d772316023484683ff295a3f242d543739b0208a40258d7d200235ec7c18d7506de0f842b8828901fa3e4484680371ad252b40e983bc8097360407e8fdd011a42346bd84051ad2012c6bb42db9b0203f416d8fdd011a35ec20283731aed0b6e6b58d7d00d636042ca8ebd1afe0a840a68d6509420b6c7f085f304a235ec1b98d7708be462c92992931ada35cc0d681d705aa1b8c6b3404b809640046c452d385524b4c7c9518b88be03f4035809f251e0a9c6b980e521fe0a540d981ad1aca35fc16a922923161b9c810800f03a6083c1128d80a317462c6be8405011200849c4427d8b2a15c42b78d7704fa360a2edc56b054635b414e8d6f0556360c032828524c61e8c2ef80e301be1a2c346852b1afd052e1518d6d012e0a746b782ab1b06019414280f308821b5c36787470de2176c2ef85b70d1a35e46bf84f31ace48a417781668017002c006814a823b0a1c12982b68237046c08e5027a04e0202979c35d22294bc63af8f71043e35dc2b583bf07ca360295cc4411af542868508d68a5633e046bd529380d603fc07251f5812e0a443b151db817a030c21e843b087e11046bb8d791afe360c0508e531d7a14746b750df85120a3c6b790df1ad9466e05e80c305be040c21e843b087e11046b78d771af235fc6c1851d1ca544261e98d7500a60f4404450fd87761e2e2b88d808d4f06a40d28b451ac916b607e82df19aa37f4116803d19f907ae0a78d64810f077c6b481eb010d16ae6b68d691ade09e412985ac83d707ac0f38d6d03e2034407f8d6f04f2094c2d583ff1b021594a5685ad845e26ea2d5c0331f5510d60d88ee885b70da46b8404b86de37f421e85950b560dcc2a98d6f01e61a9c2b88d6b0556012c1dc843508b635e4a4791db05b510d607e806b21fe03946b281b30869012e2a9804b06de1d843ac82db1af21da436187670f9237f467e8cd50b560dcc22d8d6f0f1616b267ec0f101011e2e2b68d830ae235ac155806f0ed21b0c82d8595087a01a40798f0519fa335407e80e5033e06c43b1828b1ae51a9e3c583ba86e735c48008d7d1f1e35d487a8d69009616ac03585951d7a35fc1b78dfd087a01a41b48ee9035a06bc6b38d65012a043c25383b90ec21d6435382db03aa35e41b98d6c8b5740046be8f8f1aea0dbc6fe8d83001215b49118d6f0ece43d43e494ad0b56196c8548d70a00303f41d98463095e4004207808ca003014c7c94fcd81e611aa6fec3df07b60f4c66a8d899afa3e3c6ba4cfd812a359c04c8d79012e35b463985711ad64ca474084ed23a531d6129910898e315b46ba94ad07ae488c3c5c78b0b5930ce7ce8d7685fb0ffc047426985fa09a46fd4ba1812e37f25ccd21f1acd2e4e1148d8096ff03cc14b822707be4bc25bec1b31afd2de62798d7883a30a2403390470b26417c0e881d71ad209446b68269243a3f3417e92f2969715bc3ff9482969306ac0d18d7f10c713cc6b348039af615ac14487ff21ae10f4220843f1aee360c28e8d7e8fff000c00688628a3b15ac0d9845d00e2161c6b58d81051208a42ca85e721de03946bd80fd19aa0fdc395851d1af11cae04c843b21ad14766c080fd19aa161c6b582290ad606cc63987ff1ae614746b2872b05aa35d45c090271e091ffe22e87c78d3642ea395c37727c514760a792b10236))) (q (q (ReplayFast.packedGroup 6 0x12c5078cd4823f0a5c6b28065017e0424018811f0872117422b84511afe35e46bd81a90132019c36b90690f0612846be812107960f441fe948f1ae9048608f845d1afe0a5c6b28439035211446bd8067021202fc22b8d79013241a403286d70f0641f43d1845f1b06034400e856b078a022c66a8d8107ee11ac28b85de823f00c47d5829707a2047c7d286bf009633540908d6b03d235bc28f860b07fa2e046ba451f93724b246c0433588020fec3058d81205635d20f4c02f0006147c14e85aa8243012c66a811f1f4a1afc373902107a202fc0a381211ade02f428f412187a202fc06d81210101051e11381e90243001c107411f852e35943728d73028e030c0d481a10a3e35fc6b38d6f0096047c0908cd5066a35ac11380bf0062000c63983cf0ad6461c1098d830e221d1c79d85de866b0aa419a41478dca35cc1e882971aca02fc0848031004600a40a3804b079e33542b5860b080235ec6c0925300ce476c2ec46e587a20a5c6b280bf021200c401181a7028e0f3c2b5804b19aa182c2008d7b1b02476c033851f0bb317646b585e18b0e17f22ecc22b0ffe3fd228fc2971aca019405f81090062147c150829d053e0a6c6c18d6b1ae635b40d380970dea1d8c0338d7b1f5610046c0856f201e408420186e719aa182c8cc457f8dca403a28fc0230052000c86c4335852e35940178c73035206846bf8d6709e2047c2bf8218818f00a4001851f1ade031c6b5833521cd16ae2d592351b05164e14e828e866b147c6b780c71ad60a7414b8d65034e025c03280bf005e10e422e845708be41f46bf8d791b061e8c2db868d0bc215ac10c40c7852e35940d3809700ca02fc16a83350872117422f80c71afe360c3a190c4866b0a5c6b282d503ae147c6b781a7012e019405f8031004600a400186f50e321d043b18241066a17646c182a121b1147e14b8d65034e025c03280bf00621bcc6b3851f1af2164c6b582d50dee1bd43a08763066610ec222834f1af635fc0b792fe8def10e422e845f24c635fc37b8d828b271bcc6b38121023e00bc639857f0b26038c10c46f78e8a43122c9cc730de6359c08f81210afe2d1228fc6f31ace048408f803118e6115c28f85931ad5147e22b86f31ace0a5c6b281a7012e019405f81090062075c16a86f50e321d043b1909706660cd415984f321c235fc386851f1f4a4aba37ad06d2252403a379c2971aca069c0848167052e35940d3809700ca02fc37986f50d7a031c11e8d6b16961bda5c0cf051b012d2e1558d83088235ec6c48439052e00c46c08f811f5633541e8860b25911bde21c8031004600a400180e5079e161c6c1844105bd08f637b87450e361bcc83681d705aa08f410782b322250ef611383bc8e1338f43844b4580620f3a2c9c57f079d003e4dc85730b26003a507cb4b1b01214e04283d11f55202e001827d1b011e866bc856b1ca51b8e6c08003045208ac6b7929319a9162616f80e48b0b008c014800301ce019c07284551af516062b78d808aff16042c4862e85f30bb412742978006054205fc0bf050a0a3e017903a818315fc2c240bf850a008c014802f000635ac144828f1ade35b405f90d5049102fe6b5828f1ada0a14017824f052e360c22d8d7908be35dc1ba84611afe008c3718d7b051e35b41448d6f052a35cc06280c1017e0424018801d00520bb49d6830105f2359c98286f320b637ec6b481d30d5200f466a910921f91b8e14b8d830006115486f461586961a2c2ef45ab8882112c2238d7b1aee35e405087fa86e70fdc6c0430d88820a643b142db9ae6069c6b281a3168907a6113861483770a8483841b5812e094c82f407782020232001c07719aa000c1e881bb1aee0384066885280ef000c03b8d7b037635dc07083f507d6462c6be400380ee35ec00181bb1aee10ec2d5400380ee35ec033800303d235ac0cf82db035a06c466a8d671ae6025414a90d701b708ac6c0406781e223f2001c8fd0ad606ec6bb80771af607a46b58067033e038406d8003079248141bb8d790132490436640db83d21b8c6b540038ad607a46b5830d1afa0dcc6c0822b01b6000c0da430d837635dc0f48d6b033e0ff46c08d75045600fc29880991fc106ee0dd8a0e85230f4c8a841bb80ee35ec21e81e91ad60b6c0d681b3036233546b38d7f1ae603c4253880a80ef23f46c081e91ad608ac0d781ad036235946b38d7305aa01dc14890990dce3e9400390210d7e0c342b58b8080ef06ec0778d6f00ee17cc6c141bba29607a46b5822b033e06ec6bb857107ca370c371c295036235ca0ddc1e91ad608ac8a5819f200235e404c81bb0dc601dc6c181b11ae61e846b29389006242ba3d0c29505aa3fd42b5924a8dc740046bc809903d235ac11581b31afe452c0cf80e10dc6360c06d8d7d0f4240ac8c5d1a91ae91e860f48d6b00ce067c35c87a124b5036e0f48d6b045606cc6bf83f901b506ee8008d79013207a46b5822b036635fc8a583d1080235f41b980db810a1ae435e86df24ae35cc0dd81b71aca359c250922901b540060f48d6b0456452c0cf8f9d07a210041fd8d75007e2d2c6c181b50f430a243d041b586e607a46b58067033e40fc04a8d67036a06dc8004b4b84560a5c5a5514b81c206cc6bf8449088a35dc6bc837f084140060028d729fc3394c6bc4b7d88020f324dcc0ef11fb) (ReplayFast.packedGroup 6 0x84e090823d1ad6002c6bf800f1ace031c6bb82971aca019405f80230ae6052c3b18ff520b641b45c982151ade00540e99101077635a46bd83df21ea3352090c00b1afe003c6b3812104d235bc067823d1ad60a5c6b28065017e00743b1906d0426360c1538d6d077a4382109c0c71aee02fc2b98b93042509a611e8d6b018e35dc14b8d6500ca02fc150829b1b0635b42b98097203a403a11ec28f054635b404b80bf053a35bc4dc82971aca01941548d73034e1b5c3b882ab1b06002c6bf81c5801e359c0638d7709e6203c6bc416388c21f1a0a5c00b1afe003c6b3812181322de2036c0230052000c073806701ca114c6bd400b805e002c6b5903d1ae6002c6b585931ade26e414b8d65035200bc10d85db2075002e14b8d6500160b540e28d72801704846b780c71aee052c6c1857300da0a5c6b281a9094e02fc0848163001641a20e2c1211ade031c6bb814b1b0615cc0368513000635c41ae834b26560ba2036c0c71aee0a5c6b2810905360a7c6b68d7305aa15fc036414b824235bc14b8d650352031c6bb84a7001e359c05f810900060a842c2811f20d20b546b9836102060d140b681c4823f003c6b3802f012e047c6b64121824223f206dc5731726036a090c9b9052e35940d480c71aee129c05f82270f16036a08fc179049d036e8d88d050781003e0638d77052e359403280bf012a068406d8d6b029635bc08f89b90ad6003c6bf84a708921b5c3b48f9307820f4400a836f208e35d4113941d19a9003e0a5811f01b60a5c0b089dd018e35dc00784431af22d1c2c8400f801e360c0908d730d36052c6b7823d000626e414b8d650342025403280bf02121b3c378834d05da059a090c14b1ade036c6b582971aca0b54090414b801e360c011802900060a842c290d9001e360c14b8d65034202540638d7700ca02fc21c845b08c2115436b8d791afe35ec3b48268823f003c6c182971aca068404a80c71aee019405f8d6f1372052c36b8769023e116c23084551af235fc6bd826986ea129c6fe83b8823f031c6bb82971aca000c0078d831ade08f408f80db1ad60b546b982691afe129c014802301ca26e40d080bf012a01940a586d70f4a4a04345852484d300a401192bd01c9052e14b8d6501b635ac08f82d51ae635bc11e800f1b06031c6bb80230052000c21c844901ca4af46bf411f9ade08f40638d77004600a4001811f1ade04846b989b9001e360c14b8d65034202540638d77017e0424011802920d2129c6bf92bd1c01048611e89b9005e09a40a5812105f235b2134c0c71aee008c0148003023d08f60078d8301b635ac14b8d65034202fc08482ad054e35cc6b682ef047a059a007c0db1ad60a5c6b281a1012a031c6bb80bf0ae6112c19985891ade26e4007826919aa0b542ec8d728b130ccc0638d7701b635ac14b8d650342042414d829f1ada35cc17782d50e122022199c0c71aee036c6b58573052e359408480230052000c19980e700ce26e40b180e51af635bc16a8453089e35cc6b88d7f1af20d7489588068667031c6bb844b01b635ac2b982971aca068404a8065017e41f436b90210ed209a41998d6f1726003c3828cd5002a001c1e08145207d0cce14b8d6501b635ac1348d7105aa35cc0638d770896068405f809500ca41f43d1857300062162134c0c71aee112c14b8d65034202fc04a80650dae1da483e902101b635ac2b98109208a3fd410a8b93002a074c6b783bb1ad20f4403d8f8919a9058e0638d77052e359408480230052000c073806701ca35ec229844f1afe467c6bc40db81b600bc10d4121852e359404a81a1021202fc032907d0e8a1b3c37883330242058a0a5c2971aca02540d08109017e019483e87450d9e1bc48ac9113024305f41a781c8823f10e421e858881b70a5c063816101b60aac14740db93ba52f42c586290245031e0258cd5024215ac08f82971aca02fc01880230052031c6b582d51ae635c406d80bb035206840a18d7f1ace11741af921f24a635b46b781d7044e084481a86b910a5036e0638d6b0096335406d8029052e359408f82d51ae602fc090856b0296012c66a85d9000635c435f8d6f06ba0d143fd8d7b00ce2e846b6921f1ace025482381d304d235a235fc0bf1372052c090856b009633541138ba11ada0a5c6b2811f05aa35cc0e886bf012a0d3c5cc46bf9372074415c800d11961c9a2ecc29f054a35bc6b689b9044e2e82063c04b19aa052c08f82971aca019401782171eae40ec6c08d6f1ada0aa44dc82331ae6069c0639263063e1ca43ae45ab81a23eaa0a5c14b0bb235ca0a5c5ab19aa030c090856b023e0a5c6b28031005e0b546b5903b02964ac22ecc5ab19aa10e401880230052000c07e80e5055a360c7c092b88b5710e408f82971aca008c014802f000617642d5860b1b12360c9818d6b05aa35cc156919b01c9176621c8029005e000c2ec80cf1b0208cc1158d6f219e35aa2ecd03b01b635aa2d5c5ab017a10e401888528b57008c2d591db1af516ae01884390212030c14b8d650d721b7c0a48fab000610046be84a11afe14ac8fb929d122612c425d894a8a3f35cc9158d6c83d30a5c6b280230052000c0f44121806204841e741e9a2aa041c6b990cf05aa35aa090c2971aca00c401780e308721174228845f043235fc6bd8d831ad606a403383cb07a2)) (q (ReplayFast.packedGroup 6 0xfc1f58cfc804700140038d7700e205bc0048d6b0512012c66a82271372018c0018451004636042ca80e5054e35b404b80670ec62e8435e856b1e0a3e146ba40678046001c6bb807108a2000c2ca80e5055a0b6a011c067000e35dc03780231af2360c0038d7708a2000c038806700fa01b49158d6d0b6e00246b5800502de0a240258cd5044e4aac477407d804635e404c80071aee1144002807102de00246b582890096335411389b9000601f45d080110a3d01f60038d7700ce01be2b583cc802300140b780091ad60a240258cd5044e26e4005800300223fd2036cd7308a2000c0d58d7f22921cd429540679b06001c6bb8451000a05bc0048d6b0512012c66a82271372000c1e88401018e283c6c087270fae15bc13e870f0bbe0c9c6b94023801205bc6c180231ae600146b5804b19aa26e403383d11692283a033c0071865008e0038d7708a200140258cd502de00246b58227101500160038d7700e205bc0048d6b0512012c66a82271372000c21c8297004600143058d73245635b40338d7b00da01bc6c18f851aea00fc03e86b91b0240d42b788ee80cf019c6bf816f001235ac14489b9009633541138297004600146b980071aee01c4220843b1b0635e40508e0080df000c0038d7700e201b46c184471af210e40b780091ad60a244dc804b19aa089c14b8023000a35cc9158d6d0ad623bc7ce90350d720cd2036c0671afe05bc0048d6b051226e40258cd5044e0a5c01180051ae6001c6bb80710b2a3802033c16f001235ac14489b9009633541138297004600146b980071aee01c4001843f089a11146bd8d831af20ab48264023800e35dc03880031b12360c0118d7f087e11146bd8d79080241342f39204804736246c180c3000e35dc0b789b925b635d40118d7b0802147492540238096335406180071aee05bc0048d6b08760fac6bc80bf1ca5001e00580030046030c00340278016000c0a181ea804700246b5878b009633540b78227051226e40da8d80800f053c0b780091ad60a240258cd5044e26e46b880070ad636040da86ab089235e46bf80231af613cc2738de5033a441a003cd6502de00246b582890096335411389b900c6009c6c185730896036c44990471fea1ebc00381452915009e0118d7b02de00246b582890096335411389b90006360422a857107ca224c3558fb51af235fc0138d6d11de40d435c80851e0a182c0368d74804f514401393e2804705bc0048d6b0512012c66a822713720f7c21e878b0d49004616a81ea80130024155816f25ee00240b7804b19aa008c0f482850556360c1518d6d055235cc03389b900060044037872305720d3c833406f812e26e40258cd500c61c543aa876b0f5e17740d581a3065a35fc6b3824109e6005420f8d7880230a141558d83054635b41548d7300ce012c66a89b90896111c2268d771af235fc1fd8d811aea3c1435c86c10e520ae41a792ff02fa00444314067809633544dc83d1012e018c00585b71af242e46ba803f01021ae48568d65034e1ebc22593991aed008e00482a31ada0aac6c1816f1372012c66a8d810466008c6b4823f023a16dc3938d790d7a42e47828d74804705bc0048d8100963354119828501c601bc4dc800b03be008c43e8d751e0a1b0439482b704a2402c210402383be05bc0258cd5046600241518d6d0556360c14280e301aa01bc0058d790b6e008c7828d7500be00d41bb8d7707ca282a004c06f000600246bd904d1af2047c0338d7683d308cc6c0411f801235ec037800308a2047a033c0091af601bc00180671afe114c08fc59501c9019e0048d7b00de36040b7804b19aa000c2ca80e508aa360c2b6828d0d4e1aaa004c06f02de0abc0258cd5000636042ca823301ca07a408f8d770012019c10c41e99b0205bc23182af03d217846bb41e98ad6012c66a816f046626e400180091b06116c6bc90c90ece1ca40e6834f28d20aec6b682511d0105be0b78d6e838b00fc0e241e787be33f20e2c3eb224106ee8028218836b0f94352416f800641546b8414b80a63e42095c45b05424a4a090c43d07a64472033cd8308c235fc03480670872077c0f38d691ada0a1c35381b4823f35bc4dc845f08ae360c6bc821903be079c6b48d6d045e48ea063c2271372002c00186bd010a053c30540bf88c6089c4dc8802800b35940d3800480db101c2384023800601bc0958d6d0d821ca435c876b00c6165407290cf05560aa46b78d831ae626e41198447235e1c3c1938292801f041c0dd400b818e35dc0078d67001611242218b791afd002e11e8d6b001635fc0638d770046019c4dc806d1af635bc07181e905420a6c6c18d6d0ae6403c75a81c48047031c6bb82971aca08f46b5800b1afe003c6b38023005202fc0d38d730096058c66a8d83023e43bc6bd8b7f1ade493c1b092be823f033c07190bb067a05bc99040bf847a35ac0638d77023e35cc05f829f054a0ab46b78d6d1b06025c0eb857317264b3a05fc14b052e359411e8d6b1ae2047c6b980c71aee002c6bf8065017e000c36b87470f1604845c98d6f25e60d7430a8d82824308f46b5800f1ace0a5c6b28065017e00bc5d090471ada074c180921d243e35a49248251069e40646b7411f818e35dc14b8d65047a35ac0058d7f05aa04841098d83023e11843c580bf047a35ac01486e31fe9) (q (ReplayFast.packedGroup 6 0x1c9e0378b0c8e47149c8b9471b8ba20b0c21693f48e3319549b192dd1dce0aac8df4611a64a0c74591886b06a618443a687311fd62ad238ac64325cd1c462898b390c7e0a5a37ac417225e10522efc7ef0bbd1b9659184bd12310a5e58c8b3912321b945778297166e1bd43738b23097a2ce49878aff25d61ea43d587950d1e2ad42de8fcf0c061f5237ac6370dea2c34286844723a61c3e17281c88e1b0acc4ea444795ba2c8c5648f07088d0a5e59184bd1ed20a5c3fb46f7862e5192372cb190dee2c8c48c8b390dca2cdc7ef86250c4e2ad40a28705159201c4384c1b320351c1619582cd03b11b9659184bd0dc91bde5918919097a1bdc26d8b370dcb2c8c59c930f0dce1b9237bcb23123212f459c930f161a140437a868f0b7a49fa37ac4751646246425e8add24ca2ad214bc7ad052e2bfa379c50123f51a3ea1f82410baa118c34746e5a3ba231c3fb85d50f5a1b92373cb230a062bfa372d2ed0a5e17047f746e3a4ce1ddc84a46dd899222aa367c6331f6d1b2e1668fea8867141c21946bf8c624cf235ac53d15f91aae31c88248d4f115400846a5898623ca30ac6330b3214f42e48f9f118918362e085bd0c170c6400c45e188be2c322efcb39164647742eec4bb1631176e2de92ec8bb316841058edc8b6f11dc9219124828f0c540a345ad8c6618d45ed4593850609e418894428b131734a4b45858b0a135625f84d48b0b161426184cd17ad161649884b512651606a4085fe8aff3a7c9ac8bd9128a1304613457589263f0a1ddc3bb1b0a361a2b9c3471e290ef61de86a08a6f1914292c631210d147e19d83bd18451476187946c89cb01141c986cb015512669e091dc88bf12c403a444796322b74564843186421a4a216c1ff04061744858441f8d3611849f543c18c9a1e443df885a877b0dac75e869e866705ec0dc84f4865b0cb41998a148777028c6c28e0b04b2389a1cbc0a304aa368a1c2d17f1f550dce154915c869b2bac19acae307222b92199d269065a0e2c503432d93fe49a2193c983161604a448b41ef8b9e07ba15ac2ef05690be611885530106209c1cb40dd821a0372178c05b00ae067216fc4bf0ae90b6e2dd927705e10ade87d93eb06090a8e2e485c518c901be18a806e854345fc1e5429788ca14da149c50308ca10c4974428f898e4722143c1bf0e6909f62e1886484d30cec43d42418ba20b0c2ff423f8722155211ec60d1ee908562e885fe842700c40108134841f04a44bf41d19a0252340e841eba66225220f4c0a108b249320ebc68506d507466808c491a02132461741b5835a50ba0b7c16f12ae252c258895282df05bc216894482df131c9914163927624fc2638940828f0b0c1b541439aba35843468d46823f0e8424c8629105d047631186251f89036e36e812c80e30c4c03840d586560b340a284c30d69032e11c9458818f169451440bf8a22125c2039452810b2dbc2d289e480eb11d41c88507090901c68f2806d134d01be2e8946480db36ac9e340679f0643d42ff404ba77a3162013c1bf0a55008e21f81ab0f5d00461569250801b1394491832506562492005c04f22e100268658021275d001e02c8e8c8007001c00181031ade0a2c6b982871ada0a346c182891ad6031414b8d65009633540048d7700161ae497884a702c635fa005c003020635bc0048d77000e0a2c6b982891ad616b48504009800e0a1c6b6828d1b060a247b88d6a800f000c065800723b60b7a003c007223235c2003c003070a012c66a81e90006039c0258cd500c60a5c6b28d73034e002c3b1906d0f5e1ae406880231aea00246b582d51b9e3fd40a380070ad601d40f3912f1aed00260258cd5001200f46b481df0006033c81d4009852e35946b981a700963354031800301ce002c3d786b9019e0b7c8df80091ad1002e6b982971aca000c06780cb0016025c04c800d1ada35e40088d6903c221f46ba802700461ae481a8067237e35aa033c2d5041d009e00180cf00963354113903b1ad5008e001804b19aa019c16f4011852e35946b9804b19aa08b43ec8d6b05aa213a004c04b19aa08b400180e706e60202003c2df0005001625d84c71765000e0038d77000a000c22e86a71afd000e00280071aee01c40048d6b02de012c66a8003052e35940d38d73245635b4008802721d23eb2008c0071aee012c66a816f001235ac1138005052e35940d38d73000601c49158d6d051226e400886b90d8240d439488ef056e31d42b582511ad2402c1e74011804635ec0038d77009633540b780091ad6089c4dc8067010a35d41e89138800b008c6bd8005000e35dc0b780091ad60a240258cd5044e26e40088d75007e0fac29887ff01321e82008c06f1ada027c00280071aee01c40b780091ad60a240258cd5044e26e4031800306ee00443b180991af2115c07282a71b0601b42b587ff00fb0f447ce406d801235ac2c088928023001c6bb806d1f5601b400280071aee012c66a816f001235ac11389b908ae35e404c83cb0ad600440e88d7280df008c6bd8005000e35dc0b780091ad60a240258cd5044e26e40318003012e075c5d092630ec615ac38d87a30d7a019c6ba837700da481496083c91af2360c07185b7202e09042ee834f064244b46b9406d809633540b780091ad6089c0118d7b0d7a019c6ba80071aee0f441fe80c680cf) (ReplayFast.packedGroup 6 0x4eea36ac0f7234d1b361fd82768d1f03dc7a4463d80b63fda308c13502720174903460d834246e2301c25523cd177602c8379075914e61ac8688895b0f5ca6a448983561a3436a444788da173c2f283c5230510a645a8f248543188c31582a0876b04cc0988f5286e70aa410e4353a5320dcc39a43238a060e4426391f282b701c459b815b0646173c9d043238646056c0388b3711322274a0d886086472c8c59c933500e22cdc59185dd16321b9c0388b370e862c8a0adc071166e2c8c58c84bb02b62ce428b832282b71b9c0388b3716322c8c25d815b15ba0d4c56492a902b62b7418f8ab486a72c8c0ad8add00e22cdc58c84bb0c863f1c289865d0fee1eb429c87ef0f0e1bec0528ab525de422c4c2831d0d42189469884f502c214340c18b0d1aaa2bfa191c071166e1a2c3888b2302b62b74945880d0fee0c843d68ac91156400c0528b0d23d2261216fc42d050505762808c11051d01c616f863716462bfc2818071161a2c6423a83530d9a0c8c595839102ba3fe2191c35315fe2c8c19189191632118c0388b0d0c6a140c16f815b15ba480c1578eab0a26145c3088b3886a72c8c0ad8add15fe0c8c58c8071161a140c16f85c108520ed2191c071161a2c8c57f850305be0c8c4c285390f521e1c48c8b1902524842191c3230c1a0d4a1dac4891ec50d4e0388b0d0c6a2c8c57f850305be3d02191c63702bb4c5403cc50f0c7901c658c8ab515fe0b7c0ad8add164601c4281868f0cce2bbc97487a71ed64cbc59c80790a263754992850d00c2475c0db80a5027e4be203cc65115fe0b7c0ad8add164601c44c285030d1e199c57792e90f621d4c3d587950dd6119444b889b12323f3c0a28dad06a6180c307815d095a0a2c191942900f201ec1da905e852717448c0407182b611dc1498aef09b6199c94e8627167201c422342939646056c56e8aff0a060b7c97487b10ea60a4c59585cf23020d5c3868a5e852711942818633071a17247a08293262a10648f446e5863e1b2a366c15b03911a3e0ad8add1646194c59c8ab50a2e20622f0c5a70ca20edc29e820b0af114663168625184613c47df420d8c9e388a0adc51916722ad4325820d0baa2c8c0ad898516321b9428b938326b90a5e10c92610a8e158a106c20d1656173c14b88af27ba177e2fc85f7202216261e3858e852f146459c8ab50c96083459589d50b9e2cc41059475041a2caca1f8b230a322ce498785cf0dce2c642de86e50a2e20c414b8ca10fa9146644e8899041a2cac85b8b310a3251dc59b89d50b3e2ad410585cf02b62614a1f85f728ea2bfc52f9043014e368228cc89d11320834595815b0bd214642ec8f7b0b122cdc88393248bb30b1c28a458996321b9444e8899041a2cac85b8b310c9a2c8c0ad89d50b3e19743f78631130a17641618a5f016e2bfc0538c810b11176644e889916321b941068b2b216e2cc43268b230dce27542cf865d0fee1eb42e785ff08c614e228cc89d1132083459590b716622c64577924b076e227444c820d165642dc59885cf13aa51d42ec8ab48a2b173ca3f420d841a0b7e3728b18841b1b9c59185e1166e2c64106930f1672145c3998a5f23c2177a106c5e1166e2c64591815b130a1b9c44b889b113222743479299156a2cc429e859712ea1fbc3fa87f70f8a1eb439385150a3214e4231820d14be471c2ea8afd13a9083637d85970a7a190c8f0931506764e94351816102ee1754881818305be15dc07380a7041a1b32393cb230bc22cdc3479299166225d43fb87ad0dce14ca347cb190bc22cdc3738b230a261d0a2f0c9d51632178444c889d0e4e43ac34747278e4e2cc448c85e1156a082c0a287470d1e194c6118341037a0874710474792322ad40a287271662082c2cd85e10cca1a3c6118341037a0874712468f8c661b9c591930f0d1e2ce2393c6330dce2c8c356930f16722c64347c5170d1e2a0446f45e196462b242f08ab512321ab459c874116311ab6937835f0e69178659885e10c9a2c622f0cab516322b241668b310a7a4c543198b230e8e0c54a5187270d5a1e1428685e115fd1c9e23a87268e8f2b241668b310a7a4c5431b86330a9e1b9c5918a5f0b961d1459c865313aa07fc10581f30b36499c3d987bf0d5a11cc23a835b161a3a1426d8579076e2bba3a2c5172955056e3738b23062e056c2898b190dca145c59c92990a1e2cc455a8d630c9e2cac3a285d114be0b9498a8747166e4cac4ea88a503fe4d223a2c53d0c66193c287801928ca4a9c59b8b0d262a2b2423a82cd1a6e25d20adc15b16311a3e3738b230d1e192c55a473396721b9c591863f0d1d056e59186e502b60c743998b370e8a0cec98a874d0b8216f48c0871516191d3659186e709d51d1e2cb85cb23911d1661b8b388e67056c37286e71646226444e87330e8a2ce4324868e8e8b17441618317067a0cec19f86530da602bc81982c08e671ccc4ea4741828a1c12399c6e505ca2b2498a8a5f02b60c743738b230e662ce4324869324162044409846323c21cc45958ab52406388c1ae926f16611cce55a82cd12322bfc0ad8ab50ca60c745918feb0e5e1ccc3da87971f9e184c23a8b0d2942199c5958aef0b4e23120adc91903821b943738b23113222743a18b370e822ad40ad814515921c1459c8fe910f649ca3a1d08311c11d062e883170031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d325e6caf1179a2bac11d806f154e29440ad93e9138d34165a285809a030a4c1724ce796562ba42758ae6979b2f344854bf18b3e2fc25e6d4cf1799335611c8cf0979b072411d8293179a2ce45754bcda6f22cac3ea87ef15e23da457349958f661f346784117822e18424c8c9910a1614145e64991932a140c4c84ca1a88609fa640c7251c8105c60e181c111fa05c46854c7583e62baa415c375105531ce1b0889898bf0df416991848e9352bc5ed43ad86fa0eb2365c31f0e921b2a62ed3870e7531669e88ae89887149c3514c37867643940e181c11db62f5c34f41d181f202da00bc01703a123f600b88fc92cb005c4b24a3b802e28ea49dc0171275147e00b851e8c7b005c31e4899802e2262413c017104d1b9e00b86e6876b005c1da46a7802e1a9a1dec0170779160600b858083d3005c0f44c33802e3d4a003c017000d003e00b800e8023005c00846d3802e1b4a613c0171fad308600b949a9823005ca4c4c01802e47625fcc01728152fd600b90b697db005ca314be7802e51da102c01704092f8e00b945097bf005c9884bdb802e3dea5ecc01723a11b4600b86d097af005c8814bcf802e3af2559c01715652f2e00b8ea49767005c9d64ba5802e4eea5d0c01726a92e6600b8f5a9727005c7be4b81802e4a3a5bfc01721b52de600b924e96df005c9154b4b802e494a5a4c01721a92d1e00b91ac968b005c8774b37802e380253bc01722a929ce00b90f08fc7005c7ea477b802e3e62072c01701c900d600b80348c13005c7b345ad8ba21d3223ec129121508ee57285ad047618245758b3f08fa1f8c3bd8bcb17ca280c5f18391166d1f8e26f910e8ef729cc3bd447d97be11d45f685c308f918263048ae48ef712c423a8b2b0ef62b8a304c23b0b5a2bac574850f07622ce42808b2b0fc61e24573845f15c511f66108b2b269a3fe21a6c4f908fa4eba11dc34d17b62f242e4823b17b22f7459584eb17ad15ee2e681888aab2cac976434d8b5a15ec5758b3f200e0d345398b2b0fc63fe43c4860925da1552539c5c90b862f422bdc23b14e629dc11d9007069a15ea53bc50f0ba20c6434483a9200e13741a68cc494e72cac5fa8bcf17d22fcc2e284eb17c115ee2bd85cb16563fe423a8ae68af72cac53b8a6f14e615ec5384b3f8a1214044ca488f9ff21824976455597a62fbc22f8be68647141c1c883230c0e18244478554849f093ca2182a50d3d2ce62e594cc966f166c6e649a78b4a165c50440b98172230c02a849a82770c4c09d89a696630c4c73c4b2b8ce6056a591c2d10269225e11f8075a6ce01d243ec89710f92c6619d8734961b03f4684443586c210d208dc11b029d2bfe18a86aa95df3ab46ae82231dc12b767d292d09593374467382231b912ad628691ee95334d7c6f14a9799f2088467b4a8f84463862546c5d323011f9622187e4951317142924a87817601fa191c5c906452a062e4852494bf124c5bd4a41845a348a181c62f0606463a28fc30f06764ee428f4a3b9ef60ef2507ca0f1476317c2d38bf8947716842cd8bf4941f283451e859914811ffe3ff8d5b28963d52505c6410c8a27a24ffc62b0c4e18b42c8940129791ffe7dc87ff1aad27e61668aae93eb51d41058d2693bb144424e49d58c46189426d8fc49373151c0ef856293272a1c54684b51511261621287f292eb06fc94b834692cb027499f494984a6365a2d5c37707fe16aa090c42b008a0f4c1b7812129120e524a2c0930132364a1dfc44b077d11e61888304815b10ec2128467211e02b20e8c479093505be0e8816e927f24fc72684451ca124fe22484431cb524ee23f847d006924e625a84c7145124ce220846a9263015c101492d8a062592492c6710cea2e92491cde71a71246622d8420824711fc09148fd813e4b7a479c0952139239e1e8846880030a240778001113d238607782331e523c12395c22b07ee1caa46dc33b11a30c3c182447b88f63db49b448cb814a1e5a462c50b0a0e264a45acf3d10363b32455cb1d096a2c4244ed4c10005226e62184c918b9226634f8ebd0d41225e9d88bef097a24e2413c5d3104e05a47be45b98a0e0e442dc823e90fb4ec44a98be709a2312243dc6270c561632432ca8f1532171c63148638b961724529452f84264be21e0c3c10f4e14ba430c5990a7a23122cec59d15da16a44e9485b8c82167c32f48598a822bf22cec59f0b39164e3c28592904f209c2b041f583ea2c4209ec031004204f2429c8530b4a16a45d4485393ea27e2413d1d903f615a215ac0ef056920960d181a11c8520667b59254901f34547e9817a901b1334600480b85c62482404c92d167d201e19984fa8d270cac34944338b9210ca353c1050d4d1bce25986f2900719249ae47ff87ba53223fdc5c727ad1f66220938a8ecf00bc3b340af862e02ba3a6c74d0e691f5e28281828f8f089c92c46eb8886234230ec4010dd50a8630e82a0852310f4148412b814204aa3d5c0e922151e8e16188e68f4300e4a2641dd82aa07720edc49f03b51d0e2e887428f2f14348eb478b881a50c23c2c0fb234d1dde0f094368ee3170c748476b8b925012039c0731be91d9e00e8fa28ebb141c54b474d91b64c323a3c0ef23451d0e18a93f48e670c3c9ce47278a524d42388c5cf23051c362d18a3a87030ddc1c0849a8dd7114482c46e7861e) (ReplayFast.packedGroup 6 0x9ea06ac0d508f6280428889df0c76474a06ac7cf0cb611ec500851113be165406a85d302d22c3448f8bcb095e533c5958aa70c8a4bb40ad85c515c528063e789910f9e056c57185c519cd25be4b7937293bf196c2ca89df17ea00b43e789e71322339a4f3c9e714de171453a49e78b8e17345e849999332142c5ea49df8f9e2a2a495c9db13b11f3e3e78c050cb624ac2a8802d039125be07d827e92572b5c3e7488f99da33bc6a483e91aa1214e9df8d3f07ca3c9241acf2707ca35023e7c595180a2fd423d85cf123e22bc23b850d0f9e179441a84f508a611743884835a7324ebc38847cf953e1f3a407c9b903f91f3e23b850d09ea13ec0dc8d6e8c1f2e5c2818b868997183c447447b88f6272c2d48ae488f74584265847b0b2a2fd43e785a915e62b3c9ba8aa68f9f27644e293751381183e30784848d23276c34845b78f0e3d8c58e44cb95ae132a2d1c2e70d4d16262c485f68997507c23dc47b0b2a1d3433e80710996168c2d489e71446191439a92990cae178c5a682a90a2628ac1968a152576141c99c888688f7281498d88350ba216dc3e78bf717c22d544078ba90cc21fe43a9847a901f50fc2ea880f17d11f3e2db85a913a116de2d285a3140225bc59c85a30b4a277c32d80d5263619843e785b710a51f3e2d18b2b15ce1f3c4954b39906a2b5e84f86a6906b20d46028aea915b08e47b248358cb6168c2d28b3901aa0b9498d8b2b0c62280445689610a12473a2a8c5950b5911ee23d85d50aa220d24f3c9e70b522d52568cad70a062b42615c6390aba35c2607d22d229a1a725e0c54325ba0ddc9c846b78a061adc40149b38ce219cc633493992722f024b5c96b0b3e26ca601c63922f12c3600e83a71ace247c31c85950ac218a43118b0c977719cc3ea949d0b8e294a2c9c1690b2615a2510c13128a50926124829b2665284e413876780621d9a508ca1318061404281859f1421284e5108a130a0e167c6074a3998b6167c51c4bb584324df498f4a1f976a287c25d8a20976b131c25a8c470b3e28a25c8c0cf2071288661a859f1441287e615859f143d289e61f859f144d2e3e22385d90382319253dcb8f09762e42002c005177612d45da4a7994f6131c53c4d738b8a056a4d0d22d0bed25c64b885cd134135c6245862e9adf14aca1287969adb4f8c0524d6ba7f63ff26b4d12704fd359e2ca85690ac635961d38c009aaf18ac6ab4d61a84e50742b44d57a7fe158a69bcf8924051a9e2ca943f04821a9c0a34c61918626bc20b4c038a02140c6014c5388a617da4a3c955098e251a538c5c91a4924ee49d84fc840300cc0108200947f1154237896494671b6c4b24a0394e228fa440c675110113ae50b8c1714064a442754a178b2e16949858a070312285a501ca031465312e6258b290b3e2742625c59725f9305e515859f18952fc603084591a2928fe51f859f18c12f9660b859f142924b694885970b4a24b450b4a718b2e16945214a078cb6165c8ab4a038b3e314a47fd30b163d07ae0f5859f0b2e134c47f49a7892e101c24d470d8e1a269c3868bf1140d22b65388be5140622b45f04d1588ee1434089c807022613ea632c5950fc651f40724bcd8cb605bc5e64c5994fa2f32509c5010a0e284a627c0cd27c930a607d93728e370c5438d4c1d88a64162602c5a90b4627425f9c65b09c52f369968a31a7f2012c2758a30979318ec23b862e96a7008421040bf8c520ed405f48c796a6118c06388c700963024602472b88da11bc0724551855e17e2151c2a30aa2307214ac2950e55031e0638bc10b4a30a25e0ca1f09762882063d0a5096a131c06344f989f2143c0e44ba78cfa17fa5a9c63f16a527f64fe85a517812e164e285a515b12d4e3218a31989e16945184b5194ee17da5a7c52b037213ea5a6c58f0b1a1174a1a493184f624c413f4b3fa8b6125a502c65b09964cec2d28a04899716a42d184cb14452c3631e849a899b133448784c31609133625a84cd122129962f283c50b1d25be57985a3165d24de0df80e49257190c9768551103d1c5628b8714918b19c43398c64910319cc5cd480f8a2e12ec46347e192de142c53747cf967e23145e4469385ce3cda2dbc7ed1ed61fbc3e793010a264b1c9778237083246d40ad44998d0617e206ac0d5093231641ad91dd0fda16dc1798abc8b6f47743f78b2b16aa2d4c0378a65169a140c8f04499a00e12641ad8abd23ba1fb47b58ae90d262b9a297c5c3110112660388b570c7e2d4c5a792e70a2e2d4206acaa7157a0d6c24c892b01aa2e9a24cc87d09310d6e0388af285e70cac7b5873705e61f820ecc14503b10bce28982f302c2018211dc52f27c501c611d8bcd1a6e194c31d8071061e0cec872826906823fa439a821d0a1a1c9c03785b7231a039458689c680e308ec5e68d3700e2271c49b81ff1152194c3918d150fc611dc31d929d06b6178c39a8fe528d639ea1adc50d08ee18ec1ad880f1a1213ec83092f8926f08ec0378d3680e308ec14982e5047618ec5e68653052607fc23b8d1502a229446ab8937138e07cc5538071157a2b9c6b0890a926f08ec31d8bcd0ca60a4c23b8d5703fe294468a8151170a281c5aa893717e62f8463a8d61828a08e47054d5783da09326aac63324e9005e84880169a6f152c5e64d318b86237a68ac529264a06dc0304d0ba506)) (q (ReplayFast.packedGroup 6 0x30474580008183000432d85a301aa165c000859502d6209c018846d0842196c17180c10312287c06a8001063217cc0b4821b0b2a209c31c846d08de174413d84d30e9a510c90a427b8be6175406a865b05c611b423780010b2a4f4c9f5817304f6167c4908353081a3c5213dc6610fda3dac34889d8831300040b5816901aa1654413803108da108432d82e30182086c00e846f07a20b3c50f818904c63e441e784e11e4e3cbc6a08f391d923bbc1ba822b20a1080e168860e83130f447e48f831f0a101c6878f271e5e3ce4764882b1d4103060b486390ba20f442b58543115e4f74a628f83080e27fc30481890be6030449089391e4e3cbc6a08ef90fca3b220c4c5d10bbd05ae000865b0b4600042cb831904f603541018a1103d611b4237859700021654167818909a617ac287852902d506262ea80d508da000418c85d121f64fac0c4802512610b3e00082a38ba217e2101c0010b2e0c64101827ba9a6143c8b142038002154406a85970b2a080c2ea85e70a1e05ac28988c683130d1c18f8a2b0cb60b8c06a81892686101c5378f0d0c8a0a8a101c0c70ba20c6432d82e304f61fec2a8825104060c7c1a381891dee34e478d8407051a238478642038ff61264236846f06321744128859505e210b4101826b00660b3c0ef83af19ba4c9c0728ef91a823c8414288e085e30c6400f82f1146624c213dc25104f63d5c993858f287a0f1c20189390ae52026322864116e51fee2018f6f0b1d0a8e15192ec8fcf05dc49d474d868605ca2cbc5970391183e5a4826319b9165e56b800082e70c44018801d17be2e94121817301c915ce79c8ef91e42350414688e089a717442ca8b4917ae17e21a9c92916810bce31089fe83130c7c2b9411f82b62b545608a5719fe2ab2025c597129d000608f800101aa012c172860f05e629f447f874d142e06245f2404b83920354000804b023e134c47f835309761d365038c1689a716542e794490bb24f84311910717f10d4e000804b0cb60d4c265c2e70a3a51c4869435385e624b453e923f14e9047e000811f14221d3450f808505ca1f9c1a9411f81aa047c46a874d0002134c28a80f90995134e3a6800111aa02dc265ca1f0002021433087ef01aa012c08f85cf27c2196ca1282e30ff6167c26992ed099619cc65a8c7b084e307a3fdc5db0ce631ec4b389bd014e28621a9ca0506a64bb23a6c11f281a012c2ca80d5023e173c9f085d917b618e43a68733253605dc2748bd70d451d3646a8001010a287c3a687e78b3e176c3e7c6750ce627ba3a6c8d5010a281426992ec85e719d43399079140902163208a0080970354025811f0c1e0bcc5428c0905ca4cb400080852375183e2e7859509d71444a2483a1161a18a45108c0089a722b452985c7183d0bce0008a1f0002284498e411f8002312a025c2f301aa13ac08f84af009600044d284d289d7012c0008a0280970bcc00080d5009612bc275811fa8920e8408f85470fce3f22275c67114fa13aa025c60f01aa0bcc1d08fc92892151c00093d30e9a13fc025474d8b9e2c340fe460f8002263c9e9804a8987175c0ad42f385e6130a2cecb71098e2d9a261c00109862354269458d82f24dba269c96b150a4f4c8dd87cf148e26ca261c00127a62354025d3f90096167c26187cf143217344de44c392c617144b34353915a1672179c001143d02fe2698946810b28e42638a26809725c445687cf183d000606a84c30002012c172874d25321cd40df85e30cae16541a983450b1a0a7c05f85fc80974f0c26182e501aa00049838a7d265a28c4307808525aa012c2d285031439021604286450cc20bcc3f6460f8c1e16944e140859316140c0424001800216de9f38f73160d0d362db8b5b0a0e2d8a0b5c72b02d60d344f645b78a0614045ac454985ce0daa002c2290ff5000640484c305ca15ac06a83d10b2a00145fa86570bc61cd41a98975068a081c2c6858f053e15242fe80c7264e3e0432d82e303fe4edc7648d411df24ed400040059012130c172932d0b6e29e4002893913260acc7bf8b3d115516de26182e518b222bc1c4931b0cc21fbc98e85b71621202606a874d1012173c5c784c28e9b165432b874d0bc61cd419f867d067a1cac2fe87e3078a2994443946a901329f426182e5179912262268488863f20244ed85a513fa263418f89ea93b7276c2d28808931b27cc2d28b9c931730545ae497b867a207e39585fc898703542ca84c3260e2fd4457838911aa207a284c50916b2142c4c645098a12141c4c5481fa636056c53f897d1312207c4bd4a7f899a1f3a261c4c3131f15542d292908aab257c28589c8898729f426185550b4a296a2aac9b70987196c26182e301aa15542578a7f131e2a2c2d2815b170a19cc1598f7f063a0c9439a8b2e95172a6c2aa498f83fe27042d292e516ba263c0538d968aab29d4322855489872a2c54d85a5122a130c58a4a9b91f6130c4e64a8b94ea2a2c91f86750ce628ac58c89ee951719142d292ed0cea19cc4628b19173529fe8218c6094eb27042d28ab094df27ac2d28b74945719c4339936d1189288e9fd8bd8940b19d43398b9e9403190c3228b6a915b17342e28a9a8b3b307c4568b5e89971e1c31887d5099619cc61e40d581aa16724efc71f04bd22b653f8baf115a2e223e7c6310cc22eec3f7447b9ad2) (ReplayFast.packedGroup 6 0x1d0c6d080a714b1133e0b584ce91c323840ad4a4781fe0a0a520c2e71a59133e267806f0181198e247916c899f198c2de93dd0002133c32092a31471198e31885bd0002198c3f792a316561f5251ccb2b0a49133e57684cf164126ee0538b02851f218c4dd417382e62e2c1474a15897a4d4a4ddc9bb0b9a2852519c22b1d7128c63ff841100e11056849841494574334a2f4a27a05a43d413f4a2588aa114c3514a2192d2286c05389be943f1f8c8c68c42943b37e468f82211a5d096e12d8a9d27a926564ca8f1c942f0b34a3c472f8faa1cbca20459d8b3a4212509d213241e1ad20f6c1ed049d16762ce85249423304c8ef8c06941f174406782bd054a11ea503cc4d1875281619e833f0e56471a501ca0316da19345bb4a038c9e19446284a019522029c6054939927228dc51784b1144927fe083847093fb03840bd49f38a0a12ea0bacc390722304a091c1750245250e4a186f4827f044c21093e301c204fc27b45b58c6643ca10cc219243216d24f7c6950f2d27b633a86731745081e7bb82070d3d276e0de86a0937b149c27a41e78a5227b201ec03d03cd26ce44e8dc68c0f181c4b345778a7a15da25aca7b096a131c5ca459d8c8219142ce49a58b9219ea40ac5071029264e2ea928c86170c141a58305036e0c2a1ddc3bb02a6335a4c7d24b079a17da4c6c0e3270125d695f90ba92e325c44ba8c3a93173a9c79f85531e8925d61c5838f183525c61c6838f180d25ae27b84fd0d063c224b3c6332719253e9f684f69137226c4ae4923924638e20c4ce030312357a494c94f12520fe41f683f31a9504be085812f27f9258e671822119c9253e494894f07de0f9c6ad494f9a9e0fd47a749299252253c1f483eb1abd253e6ac83f11ebd251e2e785470acd1fb63f68f36926724cc68e487d9f5e4162260c87d276213024a2cec902ae386a49dc5230a6203a46d7456f927615bc2b88f2c92773b0c2b68ece92673b0c1ef8ec6925b4e242c449299ea23d341fb8d4c9207240c7998d17044e3a52481ceb914823a1247fc8ff044e2a6247fcdd702a6388245ec33d0da522b678b8e3f05aa3b2a447ceff044e3b541ec8ed890a7033c06f81c6905700ec01c80028fff223c3ff47ed9d0635122afc7ed0abe0fdc1f48d3a8abf35141f58f2289a3214c41544298852157c71b8d3e8983130426884b912a513064ab84c1189120ae6a28f3507be3caa2afc55f07a634ea3fdc0e320c91fe67968ecf0ae23cf23f6cf351a7e0fc478f47918a1e1aaa3b5c47704460de427d44bb8c8612ec8e4474d884610ac6da45b585561a7a29bc6750a6d0d261a485b528b11a962e39084897f15042eb8afc869b17446c842e98a061492147c5c514d109ee339876a844711dc9718060826719cc292411f897e2442060d3c302b6047c0608001154a198c3fc875313824254525411f8182047c00086630fde18c44b9949d1551047e060811f0b8a2aa208fc0c1023e0004546834d11c1047e060800105262ac433187ef155610cc55440c183920004322865d0fde1ce4147865b05d21d3417287ed02661e4413d80c105ca0004322865d0fde1ce432d82e90446047c27186a48447504c00093071de2445c45e8ac68267196c1748223018104c609981311801088e147816b0cb64f743f685cf0e9a0b9417487fb1d421e441118ec9245e087445294108ff70a3c0b58bf28183000406047ed8e9a0004339882b15a24212060c65b01811e469bb89c28e9b0a3c54680010cb60ba406046e58a22358a111c22304423504a638ef88957082c56d428f8c8a0004318865d0fde0a3c3fd828f115a1b9458480010c8a19743f687910e5a2c5448a874d08ea051425585130ee30294977428f851e07223a4c8fb03e6240a147c6e50c8a000432e87ef0e92170c339865b09c21a94489828f121d1d263b88b048d4b196c17486a48dcb000445686450cba1fbc3fc87530fda1cb439c829305ca1d2413d86e5149a42544e148e18ce64212463c9c503e6293a456cad90002191433985c315a2149243dc2390bae33c2415c5c70b8a29b23fdc981293a2bea3f2c3d91a891e7e2e385c514cd1dc6000843315ed1a9639286a48ed7171ca4b474d922a1b94562474985ca047a0b9cb8b14d500a601481728e1b0cec3a44323898e0c8a359c70d141d181607989328c0703a4301423d8c0a08f2348c1051a3519de04a89448cc3064c24881388bbf01a489a4597860251ba2b9c67323990576263815c8aa3018c81f44d380c6489217cc03d05f10a3e280828e893306943cf429d87ca44f214bc29d052d09f6339827c847b19dc11e4397855e0e5a06ec15901b9111e7f18c1086a703dc74b431f8a0e1dc2178c5070ed50b3e6948c20852b4ee45ef427b920633fc4834217a48a056a10acd150842038409f8bf08407178c94c833d168a17f20c4c1531cd503062708f368003030400085d12302165a0b5c3a11f9103563168627257621ea063cd01039103062cb800101aa16545098c4b0cb60004060824105c603542ca856b0aa2031c413844702d24f7400e8031084205ac1628b49042e080c0cf83471f2205bc2708d411e5e3b247988f1501e20a520b5c2150001031e063800103120abc0b585d50aa20304120827b063e4d0c53786b313f909ee00085970ba20624a698b3083130004060821482d7))) (q (q (ReplayFast.packedGroup 6 0x275c9d18a6095b3402c56bc5430caa4e448df80e305563eac9b144319e0e10c216dc32b05b52b4600086be937718cc575495d83f60b3a2fdc5fb159d07e60fd81f9006920ae415807e924f34e475f822b1e3122ae37d8830896b0cac25a8b43124d226e455889a83eb07d400189bb14c5116e2e793450bee4a9422d8a9f105d0a76224829c924f25741958926958f173c9b28ac690e30c544384ac788424f8c22d86a2957f4e644178545275e1042551c6831fba17fa463c8c715b12a767ef8653272d2a6e77e8ed1044e351a54cc05f00b250aa125c2e504952a4611e80c0901b20344e349a193421042292c0010c7e1492547d2c122ee17da545c2e528251dce2e483911f8207c4120943f0f461d0c23185d5046e028c6788773086d140625885170a0248344014a898c6a4d6a2bcc59b0a7a15e2540c05724be43349138e7894ff033c0668344853b03bc144829c94fb1d547a34a5b8dbe1d7c25384491b3a23aa50eca5b14fa29fc1108a1d094633e253fcd13094633da53ecdf9045a089c7ae4a7b836206cc9924a7982b2398c0ab8dbc94eb45fc6074a5b94b6128c7068a8f19f529c66ef8d2b02a638ba12dc2b304b529be2f98bec94db4afc82c4a478ba2291a50fca1f033929ae6868a6914d605540ac8cfb045233e2535c8ff1a4608a46994a69831205540ac8d0694533d5c917827893cb27940a28a28948f40b4523808c94cf033c8af4a5b943a3a4a52ac373114a3fa2529d14924961a72524c46121ed290676184491d9528e65d58bb9177e2f0c5de84c5178d289610f92190609287e0d68ee89433173c6014a0b9ca61e5a502c3a10b6d27ce2eb8b2693ab119436949c388ee18ec921935685430a84806856082633594098496d8a26311244ec6351611218e524859b18d120a63198a709033434c1b5480d83e62942309cff90c263552404c003113a09646ee47fb8ce24e7a1c0c21307011dde1c78af48da719c4a1044c5898a191c1db85171fb51a5e3199022848b091401245bd81be03842f6423d800208f2160c70d0d3d093e019934e82c7196c4068162847b08f432d854f0b7a02bc3da92710586152461b833d067e093c34b8a050eed093e2e882c30da60b040f0824e8eef174416193730eee0b022dec23d0cb6153c2de863b0a2202bc3da92710586211c2a481c30ff60044a1f45bd815e07c453485bd21011ed60ff80ae8c0f484c40c87b2847b08f4303823d1552191435a81f10b7a197a303c5a5139116f63f787b50b7908f6000823d0a16172435a81f10c0d08f600089730c8a172435a81f1047a1f9e95185248ed7170c0ad4745895e481a35ac0af0181165e6b98afa8b2719d44b345858b361ad22bdc50d0ed5088e28682228a6f2754333423b88b208ea244c6490e890bee17d85968407080c39a43238ba6164a17fc29909110be606987e685d30fc417c41178a1a045c8fb40af85d2000417f865b064617441618d11015e152419f8bd7287d0c8e174832300020bfc17288a9038214be0e18bd686470ba4267800105fe143c19182e5105214bc29381c317b514be000852f02c24c540ad8a7d0b0a15ea297d2950d390c8e17288290cb6152434f861b062e07042878a1e85ff0ba417f87a30e8614bc2aa8537064608dca1f85d50bc609f43e78a0b1502286229bc4cf13a214be17f82c30e863f643d18f5714810c8e19d824328e22d1c2f48a25238d0bfe17484cf10120bfc9518863051e270c29b89c085ff29f40ad867305fe273c4af89f313990bfe19d865b02b61ccc39a80850a5e0bfc52c8a5306462952431d3c91012056c318865f05fe1fbc529949d12d9202626782e91012133c9488a5b15f62ac456285cd0a6d202619d92910e6a29f44048a388a5f18ec19d90e5061e05dc2869465143e0b9c0eb42e98a5e0ba42678b2f13b22c0c2d28863164e0c8c1498b1090c714bc58189890a16133c59785c913b2169498793190a491c566d5852a8a5f0004174871521021fd418a85d10586056c83f852e8e2b0ba403784cf16122c7c38a8b148c0f08f430385248b7b3c740ad42e98002133c31882e9051e16f2174c4cf14d60ba4531931b14cd0ba62678a6b0c7e299c52984cf14d6218c31f867105d22962535cb2f15f618fc3388a6b0b9a0ba458f4a6b9526140c53e86be94d32c445818323164d16f64ec867121021fbc2de89ce94cf0bfc0ad49bb937626222a4c3170a91293e21094a52569285e18b8e788f230c643c849e798022f22056c0ed0159251e28681790ed5238609c86732112321a46ac9e70a4904c6314813128a51b969ed89468b7b34944e4457b95522a8c5258aaf155a19d42bd45858c8a197c29287ef0e7216142818a53142e2afa2c2ca59142e2b0a267c4cf01820c5c37285cf099e030431c8585217a1d0a2cec45521f5161600093dd0b6e16f40ad86730b3914263398a88899f238426780c10a121d0c52785848a13133c2848af511aa4f749ec800114aa173451c4a418cb62902470c4cf0a12235457a815b0b8a2382527c5d9234e3f22284ca4f0a12131c5574509949e2aa40ad85c5099e14244704a4f949e4f74a19821b0182196c2de815b05861d0c2e28fd914822722470c00111c1293e00080c1099e4f74a19821b149e23544704a4fa7ba000432d84c7200e25fc57c89cf164217647e4820b234e) (ReplayFast.packedGroup 6 0x484765843f20623ac414d826704950486076809300464b6c761843d20623ac414d88fd03d23b3c76282990e0e48e207ad32509c1011601180151d82052c68e804501d70fdc7664045808a05f46cf8023002a3b040a58d1d00723acc0758e7d1a5a441484d8cfc81d701140be8d9f00460054760814b1a3a00e475980ed00be1f1c35d86c70c0602a475882512155027e0888a5e808b3b3401180151d82052c68e8eb31b3e03b45fe804507ee1f1c4b086c10d861ca43c191071d9610fc23480a703920d3c15d404587a23acc00a8ec11b3e024c23180231a3a2ff401c8045220e0ff452081c7033e06c449d828b1d7d011668e80439d9225140ac90b31ba5006e0768ed701550056011801507a20fac0468d1c802b367c215801500360114069843500863ba2022c115085603b402282511dae4652022c115085603b4022817d1dae450a022c115085603b4234877f0f061b1c8a18f8b06ce326421a8ebf1a3a018c04990d328e6067c0d78e730dae25140bf82991ba63b3c330918c80873afc04e809f21ca39cc75882ef1175006e00a8d1d1d66367c00d842b0d921e043f980eb0fb2094412a8e7d16aa3b3a00dceb30c0a347200acd9f0856011407a801b003a01440278e7d1ba63b342a9803d02423acc77d80eb00861b2400a8836824310ac0228121027a3b0c3ad84050732120c764413d8d92450c0be817f036a39ca090c42b008a0ecc1b78121072a15bc3ab8bcf0ebe3b2c14884a7023742bc70d4115888210fc7678bcf1d9503d60118f9081cf10ac272406ba05a367a01ec08d0047008c01e862b0c4e03440668c9901fa347407a8ec100d6046c70d894502a642ec6e9849324f21382035c0f51d82032406880cf16f23acc0668b471b3e03f468e81051d8e01ac2128c191d8901ae5af87ab0d761b1c01c803d0c4e18b407380cf0192326493580eb0156094412a806b1cfa05f47588e7303c6017c892824702fe2ecc1cf813d1ba503d606480d1019e2de475980cd168e367c07e8d1d007a189c3168b5f020a3b1c0738c99085603d473982b122d649ac0bf825104b2374c73e811500b618f4892836d0a9e20b2158c0cd019e03445a38d9f01fa34740648b791d6600f431586271932046c70d81531ba60ac4128825904aa39f47588a8b1f750ac60828ec708562d7c3f986050d9103d606680cf01a22d1c6cf81051d8e10ac0648b791d6603f468e806b0fe61b143aa84f301e901ae01e862b0c4e18b40678c9904a2095403540f59e8e3b12035c3031d6100f6290806b0192034401180cf16f23acc07e8d1d16be00f45b3926a80d703d4011403d81fa347401e8ec9128a05646e980cd20ad00f607e80f71b3e0414763806b1d86008c06880cf019234745bc82b1007a0414763843d16be039c76b80c901a2033c5bc8eb30072039c3f980ab04a209540be8eb10392491c28e90ba807b3acc73e803d213603aa158c02301ee367c07ac1051d8e1094762842b18323b02035c02316be041476392db1d823b340358d9f01ea03e468e89211d663c1436081c50f923b1472980ad8ad600042d8406b96d6008c96d8ec1020a3b1c2158c9901a20abc05684051a3a248403581c508823b147678e5309de461a056d149070a160c2fe4023820a3b1c06880cd019e3b2c21f80fd168e040c68e8d9f1d66008c035cb5f020a3b1c07390c10f8d008e011806b1d86033406780d1020a3b1c7658b471b3e14b4764842b16c501ae06680cf01a23b2c5a38d9f00d63b143d280cd019e03445a38d9f02063acc5b380cd019e03440828ec7168e367c07e8d1d087e2d7c0738ed70fe501ae0828ec702063acc06680cf01a22d1c6cf80fd1a3a10fc1ba842500d626143628755083501ae0678b66804704147638ecb087e2d7c0358ec301ee367c07e81031a3a3acc01c84671d8a109401180ad05624b12233c0fd1a3a00e40818eb30b560414763843f16be039c3d28467258a1dfc69686c70fe6094412a8b548f4b041476380d108562a7c76046058d7a1f1a2d5cecf16d6024c03481051d8e10fc5af80e7051a18143be87af11e606a45a1403d9a3a34b401e8e7c80d73b2c03585ab1d8a2dac1bf828d123116ae0828ec7087e1e943c0877f0d7a1db42d58b6b82063aca2d5cb5f020a3b1c07b8d9f1e8e3b043e385ab1a391f1e3e387a08f4b2d7c0828ec701ce119c2128d9f01f23f34759406b80d6148607b8d9e80d704147638ecb087e2d7c07380d1012601ac70d806503521ebc36b877d0f4a119c2158ec10a4212848d48ec880d704147638ecb087e039c06880cf019203f40358d1d1d66018c5b588f3244239ca5b5c03916be039c35c87c70101008e68e803900c63acc04981051d8e10fc5af80e7019e10940568467258a094412a877d1a5a3ac44798023248e39cc1808ebe96cf094412c82551cfa47047584b5f820a3b1c06883d116be3b241f383db1d8244e47614b5f820a3b1c0688b5f1d9a0fa45b1d1a91d812d7e0828ec71d860f747664b5d9a3a3b0c5adc3e51d99246648c8ece96ab470c7584b439ce6488470d481985ce20625a0c31508f52cf6121827e86431cac120425b8642096a23ec97708fa2b9250eca1d12052ce63ef8af09367145c9c2880292f70d744bd493788a624da44ec4b70962244a404c63311390eee1dd880913652c6600f916e961b)) (q (ReplayFast.packedGroup 6 0x37c40e3801d0a1e438a0cdc02304ee4e9ca23419996a640e20a4c37900a61024426412b83b64fdc8984111880a0232087c0011295026e17e8d1c81173ac43018eb280bb068400786df0dde1ebc81b9233050a0ca417683451d7d01563778164802b1eac074916880173b3402e80551b3e026c0be812b1d8200541e8800b001e0444761836f01163b243c58d1d0f56200435c82510ebe488c76785f3021e3aca088c4010221015604d805d00aa489c0cd8c990331022e257800b011504de68e800f01061eac4908d0f0162367a095c05d002a002c20381119d92022e337816e80bb017404584150029042623080e481170174764808b1d96002c22e90bb0cd605ba04fc75f0dbe0ee400981488117002c04f8e1b0222022c5bd8ec0813f017476484a102123b1a045c09f1d9601747648ec70116386c25081098a5a003c4a6408b804606bc3ee808a813f424c01181b31d8e022e68e808b038d0176763801507a2002c007802302563b0402e840b07fa3474761809f220e04dc0e78ecb0212386c2538add11d5027e68e800f02fa063c0c28d9f1ce61eac35c86ef14be027c0848e1b03420592095c12b21263472095c00b0272022e007817d031e022a04dc00b0271022e8b58d9e802b0054005857f1d91005626f800b801e026c763800b1d920054045893502563b0c0f1837701363b1c0058ec9002a14b48a28eca83c7002c903408b80460f9c1fa8ec11a3a0174045412b80163b2404d8ec707b600540958ae6833b10fc2969166802b16540058ec901363b1c0078023240e0e840ce83ff03c600541e282010a5a3b2c0d981cd1be242ec32b8a3a840325545488956802b3b34764800f0dea250c00a80e11d96415c2508e1a83c719b44a18a0a833b3b340058ec9001e3b0c095866f0002254a095c49f09463b2c85a8e1a8017124c760809b1d8e1204007800b07a204ac761836f03c6080468e803f033a50ea100c02320e5078e2498ec1085602cc6cf412b89b6124c7608ecd0256108c9cc8ec48257003c00089408017124c760809b1d8e1204007802302563b0c0058f9d1a3a3b141f5803f036b50ec2118371033904ae2498ec10922026c76383d30255067641186ba8257003c011892f09c610ac6cf805522b60ec405a409b804604ac04d8191a74e1e5a04dc09b240e026c760812b1d8a0dc4240800f0f16136c68e8ecd05d239f4762800f193200044a084271502367a095d3af02563b243c58d1d001e120404d8ec10046113c2388ecd08023b0c1b782e91cfa016c55f914082571d1404dc0230d9a04ac2048493013504f63cd84d881373b34000800f0cde026c2f98921120104ae01186cd092611c422a809b9d9a19bc2c7856f00970004599404387c6128c01ccfff0f5500564a8804b12a5003e04d8d1d0086003c6cf809b1a3a03a40318093002a3b1c0118039038e441c0cf81b1035e3b2c75f8e1b02560f4420084071d86290476084a706de0ee482d876305320a2c76785f31d6504ae01180151d8e00e4090d3fb038d00e600a8ec701363474766803907e20f9476083c71d8500e601c80151d8e048430e8ecf1d9a16540078d9f01363474074806301260054763858f0ade282449084351d7e0bfc7658691057e2d12090c0151d8e02a622a90588073003c6cf809b1a3a00e400a8ec700460f4420084070b2a11b405485f300223acc4908ebf0516227c128810f84aa09647588a8b1cf902a600a8ec71d823b0c76683d102fa003c6cf809b1a3a00e40748ecf095a1d843b486c70d8602ac05487a1084e09446708ec5157e08049d7409b802a3b1c7ee809b2126374a04dcec902aa386c7cb850f024a3b240aa8e1b1f2e008c0d78df1001e48840ce400f821e063c6e98195032e005476380231932048468e815900763b2430e8ec3001e11c4227845522c63b147678ecd1d6615b43a3400f821e063c6e981211a3a054c70d81591d92005476392e1037a3b2c30e81af01363b34095800f06c2454c76786a30ade4c9c75f8d0f21d904ae00a8ec7021e063c6e981211a3a0564764861d1d86101c760836f1d9a0f440a98e1b037a29040c38e73025606bc01d8095021a026c759892101de134c2988839050a2f642b74121821e061c0c78dd3032a065c00a8ec7255a26bc2068ec902aa386c3538f42821f008c0e3902d1a3a06bc70d8153021d005600a902d004604840e381af1c3606c40e480151a3a054c6e981472025048600a818f1ba6048468e81531c3606f476581af12da053a095c1a5037a3b2a06cc34f1a3a03c404a8c99025603648bc8ebf1d660a2c49085228257016401190631cfa464c139826d1d6634b48258eb0824340b400a410f8166374a022cb4b0bf9005600a8ec10e4a043c070812b1a3a25148d48d9f021e06cc765812b0e4a386c00a8ec11a3a25140a98dd3092606c475f804500ca03b40498c991d9a048409c819103264632095c0151d82008c0a5410f8e4a386c02280151d82367c0878ec9128a055468e8dd320c23b341e883ff02563afc1b08ee882573b0c2518595022a01940768093034e04ac7658bcf1d9e15bc186905b077d04ae76180ed012614b4090812b1d8a10947c341219d9e15bc17f410f808a3ba402287251c36326401180151d823e3c68e81531ba610d475f81a700ca367c07681c702fa061490b8e73021e) (ReplayFast.packedGroup 6 0x39cc0d0806b1d663e0c68e803b01de022c764840720b211541d8858f1d9a358c359408b87c6128c03f809f0d7101ae3c2805900cb45d485e405d8016374c08580071d8a3b0c1ba80690132003c01184250846367c76080590daa464c347817d032e39cc0d0805d01e203cc68e8eb31f1e09941388ec91d6239f42518fa903aa44ea02ec1a10016374c085805d0dc21bc40b2405d8342118c0058dd30216001c7628ec3088601a404c800f27fa23ac2518ecb1d9206cc7c78d1d126600ec03f80d900ba1ae2022c3e11d99006e0868e72802b1b0c3c1948e800f002c6e980071d82012400a800f004632640328d9f008a113c30e90591d860f4420680691a3a3b3400d828501163b3c993856f095a112c4498f01017601aa045c44f0bde42f40cc406b9a3a003c82d87690ec61b0c07780831d66454c670401b802a0114227905907a2187476180071d8202840058dd3001e008c0f486d121fe3b2c5208e731c36129c086801b11d501160038ec10142003c0118ec700d6347403180f128761ae4377808b01363b0c22b8ecd0e4a386c02280e503d225940cf81b11d9639cc8148ebf087e23cc1948166808b003c0508ec700d6026c76184571ca61c9470d80071d823474a1d86bd01be3b1c68e80f100c6008c0228ebf034e2a5408a8b7f23ea3ac2022c2ad0089026e04d87251c35026e21e808b001e001c760806b1a3a50ec35c86df0d7a03c4031802311d63b2c27981e91ce60a1404a81a10ec5022e005808b1ba501ae0358065801600540038dd300ca39cc0bf80131fba028406e4065800e3b040058dd3001e488470d810b09e63b2c032809b1d86290447584a70dd21da48a883d71d99026e638801480cb00549108e1b09e63b2c0d4800b1ba6042c0328093000e3b04024800f00463b1c00980ed02fa026c21f8ec308ae3e744b283d1080a0a1480a813681370f4c21e803d91d6129c00dc6e90ed24542003c0150016374c00780071b3e078c761801b1d8e004c076817f1ce63e3c68e893310561ae49108e1b14b6036a00dc015089e101c82c400786f200540058dd3001e008c02c903902fa006c68e803b007a0f442038ec701e201fc35d9025000e0ebc240812d0117042c0868b42800f008c8c98169000e2a7c02c802320721164622403d80b2008c81c919306f20eac54685dc803701640118f8d002b002c01e8d9f0036013404d808b1d820ffc00a408b818605f40458e7301563b2c0d2800b1ba60434764800f2262015436c40c3807a367c00d804d004640e204dc03d1b3e006c0268023207202ac7658ec91d86127c520801b0016374c0458e73021a003c0be812b1d820524763852d0931006e0558ecb007a367c76484191932347400d809b01de3b1c759939922a63b0c1f180c3032e06548b140c3893e002c6e9800f0f0a1ad47608483027a076a055c0ab00424f8a055cc191d82002c6e9808b1ce6043401e8d9f1d92003c011903902fa44c436c86ef0ece05940d0811a8117036c01e8d9f030e00f46cf841901163b1c7ec809b9a3a03c400d408b807a367c011844f011605f40cc408b835a13b400591f7004600f46cf8ec91ba6022c81c90430f0a449c00e8ec10d6a05ec24189a90622528a045c03d030e367a01ecec90142003c01e8d1d01563b0c1f187ab011600f420c809b01b502ae20c803d01363b2c68e807d01d500f601e837f1f0200f422b8ec90016374c763801302fa05fc7398f971c36036c076843f0942068a020c02305f900f601e8ec90016374c00783d10156118c0a48ec11d9a120c0208e1b1f2e19bc4ee810e80833b0c1b7800b1ba6120c020800f192e326c25180e702324b2c061812e8233120c02087610eca1d643ce839309ae140c217853481cf07747d381da81573b0c764800b1ba6003c763801301da05f40bf8e731f2e386c2798ecb0a5a02aa06dc4f31d9502ae21e8a5b21b9026e68e80e900373b24762800b1ba6347401d800f00360674763401b8016374c68e803b001e008c227847107a201fc35c875f21723b2476081db27323b0a00ac3791099004e76380ed0016374c020800f002a3b2400d8ec107ce120c8a180e70d92004c06d401b802a3b24763800b1ba6010404d8ec5084a10ec00d83f31d99026e0558377002a3b24763800b1ba60104007809b1d9614b421f91671a3a014c1ff884c813702ac03e8023013603ae050800f039e1eaa055c0151d923b1c0058dd300823b0c1ed843d00361094762837927c63b1c761843d1d92003c0118ecb0a5a459c0a58d1c802b005476380ed0016374c02080eb1d8610147ce8ec5084a02ac36287551f1e10147ce8ec51d8e3d1c76040eb9d8e002c6e98041087a03ac760842b07a6006a075c0150046102c04740159d8e002c6e98041001e34748b58ec101d61eac00a86b90d8610943c18ec50142078c76181191d96073e279808b811639ca08cc0ed087a11ac0078a5b1c3642bc08c81ce83c70ff47ce40eb9d8e03ac68e41a38126002c6e9800f0046042c0d49049050a2592045c00b1ba605fc086808a81bb002c6e98e7302fe3474074810d001e3b048b580dd1d8e3b2463888c10f56022e35c86bb0dde1b1c0b2800b1ba605fc01181a503463b2c75f845917022d2c04541cf88563b040058dd31ce605fc007802308ca052c68e880104a206bc0058023029e)))) (q (q (q (ReplayFast.packedGroup 6 0x24542e48633011616942d3891b121619548878667095e243c2db8068811719c4045890b014604542328912822b030448d910f095e2454485838d0b9218cc4898503296623dc6808613121d028e045811b014607c406c85d1058630a43a1408b922a045408d84630115046e12080d90145045606080451235022e34585c9011619548878667095e243c2db89131f9610cc8f140a38106247448a815b1e3a1ee42e486331226140c96c408b923602bc31f81f1042d020e48a8083047a246a041c083067623ec48a85c91fd224142ea808b01b2028c093838d12164444509891681470cec7f485d5120a172448783910235022e0958115121d020e48a85c90106022c0f880d9062a0454487812d12160e34a5185d10e8613fc68589130146245c232843722fa2182096c115121e194c33341158ca6208408a85ad122d022e0978083122a04b4045890e825b24542e4890b071a156c3d987bf11f604b44828133122e174468541338bc22442045c653090204540458916825f24542e4812f121e0e442ad87bb0f1a244c22f8910825f020c483867511f624542e49111120a245c166864f0416484c34b87b30e5a1efc16e8579094a2442096c0830ca604b406c8913122a0e3448386750b92140c7d04083922a172448d80af03e2056c29f80831ee904ae482823d1236194c47d812b024e0e34096c667121504ae2d3929d09b6242a093c33b1fd217542e4811b8232178c48b41198b0a483c6ff41158a7a1724283823f0f661ee43df8115120e0cec34f85d5120a161447d41158cea46f2088cab30181043ea078562821708e412d40f38a8a159a078cdb917061f2a076c02f0b19003e171800e81d715bc45a40e7966628bc1db8a0c802b00544fd40e583c24a1a06ed2e51381036e5868c9081b31d2448a40c3961a3a8a007c007001e2cca05dc16f1bdd02ae83589da814318d4555409f8416001a04dc5430ac246a438c408b921e022c48a891111f6242c2d384750966243418f815a811720845fa40838c862442035d20321ea173c417940907062682034c91108ea244c48e86710da61adc40a84630baa01968ff891480bb2cac435405794f63ba48339202809b057c2dc82310eb901264d583b7132d011e314855d0935011632a88328087188c4194041800204ca009c5410bae004a01cc65527ba00e456c403d8e562d2490140399fbe173c9ee88af0a860e941fe880f0b21008e4e681f314ad006e10e8657257500565228673146e0b94a5c89688027171c11c82cd05b5003e40d87f880172f1478c400780360054760801300820fec76380071d8a10946cf86d506ee0164007803d1a3a0f440058dd3007603c403f86bb204a05f43478e73021a04b424080388037003c01e8d1d00820f440058dd30076004c00a8ec107f63b1c078807f0d861e0c003878f1d89005600a8ec900820f440058dd3007a347401d80071d8a003c64c8371090606d47638ecd05d239f400d86bb0f56020c09b8d9f1242015c032401b8016374c00a8ec90906003c01e8d1d000e3b141b8804100760f4476682e91cfa008c3ac90250726109c6cf912702fa061c00d9130802b01041e8803d1a3a004c0038ec5001e10041fe8ec7002a3b02020c0411d8e004c01182768083001c76280411d8200f468e800f287629f435c404180260ddc7d59389201a1c94009845d1d9600f468e83c71d8e03c476784390016374c01d80071d8a02640078e1b03520104759828d12421542020cecf00261174765803d1a3a03c42b58063000e3b1404c804105fe3afa020c3612532263201ec0130082010c764803d1d8e001c762800b1ba63b0402483e709064b0a021c0130046044201ecfdd1f06004c2018451007a386c0d7914e807b002c6e98ec91d82120c0038ec506e20124009840300463b341f692ad1b3e109c1c987570dbe07749d38eca80271c94009403986a60eba009cec30046386c01e8039094e128c7658ec9220e05f48168d9f1fba004a01cc039000e3b1476180430dc21db43754043800e3b147618e1b0072011409383d106ea110c01e800b1ba6042c0348099001e008c475860d290a3b2c7398ebf21f239f40238043083a1dbc35481d51d622e0429391b28087008c04e8b37000e326402140458016374c08580071d8a0dd4221800f004632643b087650eda3e9420e88eb0c1a52147658e731d7e027459b8043917e13c48d983010d3207b201ece1b1d86001c762800b1ba6003c68e803b007a2d740228126807b347401c8e1b1d86129c7658b5b0016374c01d80071d8a3b0c221800f007a3b1c07890c100fd0056a1d80f1002900f60d98ec3000e3b1401191891d9a1bac2ca876f17ae416c2b791328073002c6e98e1b0216001c7628ec30886003c64c805d1d8e00e476084271b3e010c460803d1d9606cc8c49279150239f47e48ecd1a1e154c0008a3c808b1d943b48fa50d862a1c9fe40438016374c08580071d8a110c007804d1fb21a3c7cd817d1ce63b240d083d5094644c404f86d88073386c02e8ec71d86008c0358d9f0072347420493a71d9606a401c8d1d1f1e3b24251800b1ba6001c762800f27fa1ba43b48045024d00e60038ec5001e00e40218ec88073001c762800f080e066c5ad803880d7386c02e8ec7000e3b1476184430016374c0078c990f0a4ea40c38197032a) (ReplayFast.packedGroup 6 0x66e69089f6815702ac29b85b70bb212bc0cd89d91096194c0958be6833714dc032c5170b9e270403289cb0a0211d42ea8fef10a102ae0b389d309be173c6b0819b0156059c1509475138e12bc31b83b70dee15540ce85ff0ffe123c8b684d0833b145c23193fb136646242ea8eb683372764055c5cf02ce0a844e386530156274c1db884b138201744e48be7028a11942f490591c9d066688b8a28832b1164052417b8a1605ea042c085140505fe33886b682f71734a5d416382c628420b3c5cf029322bc9ee871906ee2b5a09ec2630bf216742ff4029803a11541618315005245ec650409b813650fa054c039024e01d42d1409b8152090203ac91300ea00e409383150136509c5234137a22e087c3d1409b80ea2ba44e7807b00ea2ba401c89cf01362c842d085d113ea2aba04dc07515d200e409389cf00ba01ec88782411fba50fc2f28aaf0ba22c4c392809b028a2c7c2d38d0680eb00e409385d1155e01743928af9162609040a2846d08de04dc590910f2222026c0ad84af0b6e2c1c58f80750ee504de55789cf0072049c16185d10ad6082ca3a8e251c32166c1178233163e382467c81fb1f2104b62e8860a824f049c0608b24824f00e42e8860b0391010632a8bc10ac900e60208b25024e2c84096863300722c7a096c1271642273c0208b25155e04b45839111162600e4574805d163e52440ff807b0b4e051468c814d1c2d04b609b8ac313f22abc0ad81271642296411c8041164a19543398b1308ea194401c8b1f0a7e1f6c39d87d128b204b45934137824e2c8409b8b1f115e0e240208b250b9e150c087888b27ba443c257865514b2056c2e386730c6e46aca61900b174230ac23985b71ff22c1a09bc2e5024e2c840ad8a5912fe2be4053854f00822c9488784af139e26c40ff813715d24444583805d041e1d7209bc38d0b4e366c4618ea8824f15ac0ad8a59139e052457485a1024e173c09e8ac3047204dc48f8a8f16260edc77981ef049904de0ad854114b2171c2db8b070c6a04dc4f98572827b173c4e78ae90b420b940b34127939e052457485a102b62c7ca488127027905264e7815b02922c7ca4881270b3604f69c7813d158505260208b25162619340ad854114b2171c33985370b6e2c1c57c8635151211d43ea81370fa63de44088b270e2e0b2c2eb853b083215cc289823915860b9490d81490d0e475209bc9cf0b9e01045928653026e0b940a48ae90b42059e5748a5915f225fc053856b16260a841db8db30d6202dc07d88c30ffd052652c8af912fe029c0208b250cce01745838139041e000c05b81d10a2904de0208b2511162f9c2ea8653139e056c2a08a590b8e19cc56182390b761f443e987c31626193409b8ae90cce2c1c23a89f90c3104de32685a11859049e52c82390a9e15040208b25139e52442cd9267132a1ecc2eb872d0f7e2c9c0938aae8267166c933920f097d010652c815b0b8e19cc0008041026e2c8432087e6808329640a48137164204cc02084ff293e0302020c13716421904020815a826704cc58f41658b9e13ac01641498b9a2be209bc13715222c7a09bc88b17ea04dc457413d85ca4a8a09bca590cb604dc09e8a05005904f60ad85c715a22c9a09bca5902b6171c593867125461492099d49120e904be18882bd167904b666a8e7f2845049e57e8fed0419047e887811b8b9e22bc38c83fd06ee2b5c7734115862a0b0c4b7824081473a1c452922f28720872045ca011355020e29f85b480d717544d940698b9e13aa02ec06900d62454548891b0106244c486850312121724319805c80d701ac045882100d22fd448b891b0c82244c48685030a12056a045c06b123620840348bf5122e167c47d406b904201a45fa891700d614dc485808b0b4223ea045c06900d6173c4108be70baa2fd448b890d122624449b087970a2614dc48583b708ca4a742578503078101a6051891d121a01a4045891b152224549838fcb2786245c00081268117243429b891501160452034c913123a4f144858069122a1194281811f1236244408d89b30986245a08fc90b023e244c000928b0fee1eb4989890c80d701ac051c065123901ae0ad8673121a171403589150ca63f7c4108be70146242409585d909bd04ae2f48bd70a522fe2051c5b728ae028a035c15b121a17142db94570ce6244c041886b121101962db890f28ae244c3388911113a11d4032806b122a04ac242878d0f0e47e4418412b87222432035c9110b9e20c43c38f6307124a247e4891700d6056c23185d71365049e2618f4a80cb243c488889d0d163f2c2db89131216137c37987f700ca477448d40658de6205c40185d5221e245c2628ffb071e118c0324115922219243458fcb1226140c2e486ce811724142a7832b0116241a034c90d0a06153c3388115122a24342e48a91123618cc32a910f095e01a448786671222244c485850313a901a648689150a0e2a4448d910f095e1a2c2e4863300d1046e48685431216195448888211226140c9e28465282a22bc2e78bf5221e017c5e0891d09be26e44d9848f03fa1754355826f0bf1020e2a788fb0236245c2cd80828237046c485882124de1cd42f1833f12f5046e2a788fb0b4e020e041890c822b185448b40a390d6244a045c08b122e24540ad85d7122219c42e486330d6e244a045c68b11f6)) (q (ReplayFast.packedGroup 6 0x28e0e08c2680272c5c58e8a5700262b0203dd1b7107501de42e809f116d019e2e882c310e100f68378b24806f0914172402383660422001d10f00ce4a74001808d298e01dca014003816a028c94e866f00ce40b403d87430046045c02e8037029a000c0f790731f22052c01e801f0236166c19382e506be0da4126898b1b32055208dc11b0d061704033866f016a4a740f78f91003e008c08b805d006e40b403d8743029a41cc01e814b101216dc00192a1118a0b941b48137049a103c6cc84631e822a4a08dc067016a028c94e81ef0046045c02e8037205a01ec3a1814d20e600f400186370236166c50b92a08237019c011811700ba00dc81680b500f61d0c0a69073007a18dc50b8326816b019c2e7929d0169028e011805d006e019c0a680a3028a39aa05ad1fd1ac207bc88f40a380ce01ec011805d006e019c81680030e864b9475740739eb23b641158d5280cf017408b80670b9e1c94a3a811b299604e40c98d6280cf045c001866f00ce0ea410f80730066048a039c11700ce235c5bd90af075e007c10d811c80cf045c001802300ce028c039857f14ce4fec10e80b5027e48040ff9271246e0b0c02e813311fe30745ec8a9b1fd2050c6818d2303aa0b545ab413f8cde008c03380a300e60f34533821d00060da450e40b58cde045c0019371049e02d2039c0670146045c88d841326e201cc08e40a3a15e0544018911b27f5019e392841700ba000c011892904822bac5538aed03fe019c2cd820b0145045e903811727260e6c288929d030a07044a741238436096a08ec05d0237000c08d866e822f047408b4073a21e01ca08ec50d253e04742bd8494823b13c459f937b092d046e1b48a6a821b25e457a8e6f155102d60d1805c816304e476f832719e638146ec4073843a038c16b4067a5ca3f9c63a8a5080cb06cca174055828a1c145624003800647dc02a40038006084c02a850d0c2211dc9038947027d015602e8003023604e40118055138205143928dc080ab017401184b71395000e011805d000600de25e80748007000ca5089c91396141c011800300ea4a7403289d8800719bc18b805d004618dc1a7835f06d21c940e081c3045e0154033814500061d0c0cb83b0800709440be8637211a09d4039803719be054c0018193076101ce84681a71bc63bf40c29467234a39dc75c81e10e163bb201bc037050a0a2414591bf1da100de82780370859019e128817d1c8638d414580671c2a42346818275296a363a033c28b02fa017482e8d8f205a063c0c390bd04da340c70382b514e10156392817d00ba07fc0338e151c8638d4145905d1b1e40b40cb818f030e464c05a8d03007a381c24e8e4b006e03bc0868825065a0f4404080550d71019e14781a9028a27944f085030ff627ac5eb8fe8807b07fc6e08dcb028a0372011c9cd221e0474337803d004607c43fe9117240242bc58b8aad0416017457b8b150b920d7c1b4806700e622c447f407b83b607fa011cb17023a01ec58c821b016200f402e8725155a082c3a18b150046091c42a8e8480f70474058803d00ba1c9458b8aad15ee2c54105859b00f6048c0118247047e054c70a41238332083a03dc97d0006029c52b81991bb5019e2cd8234807b3f7c31194150cde00f48d590af222e01ec7ef8623023a14dc05885cf105e019c1b481391a1a336453594d711f2029c49e403d80f63f7c313811d0a6e04e405883150ba60b0c90187251a22209ca1f827f08da0a9c091803c848f2ab458b8a570e262c52058c11d0162086c123821c8163047413280b1224e433413341a386d2068a133c0cf01a22a72132c66f205a096e1b48d08848f007c5c84155949629341958a6280f701745738b170b4201ec1238aad04164c240928155043600bc8578a6882ab348c0aa872519f1091e573807b162e168408e9309048e2c6410d8d2704162ab2123c07b0b4233d208ec11d221e2c5a11fc15702b236ea0d1c1a3120508c60118b14845f4ee4437421f849e534488d4217a05a447c14141ef819e034423782c7272d04de3378fdf293e0ec40ff83172696070c09b803300420f0c10d8f910dea17d46844137879e48b423683690bf904ce1af866e823b15ac556929d163a0474a3a81370b9e295c58a813302b50476337835f253a2c747ef8aad041601740f78ac106563b4c76885a10b362b9c58a811d00ea132458241ef9fbe188c3138aad0416221402e88d1112248840b6820f0b42166c5738b15105e07bc5c9420f9dc638940aa81571bb6424c693420da40248da100c315294507b6210880683c712f402e41dd86e648bc1b541dba05a014438d41d5a22e0f2c161888f1a0635742538d52839f0e047d541b5969622620d4c63313a1069633885c9105242fc3a5868d06ae4bec29a41a3834a29e40d18155152d069e71a81531a6506965648963045a089c6e241a394f223220d0c2bd0bd617e20cfc4b90da5067625e885083371d9c18d410b8b8e042a020c5430081046e4e5812912bd02ae1c6877680af046c4ec80ab00ad046e08d80ab0b9e066c26d82e11ac2271c1508a6d09a1066e2e780ab095e16dc4188787033606747b183890087010c2b0419d93c60c944fb419b895e173c41887870c92145c7f8920b1026205c23187950bee17fc2ea82af03363d8c37984a90712271c1d994090ad1) (ReplayFast.packedGroup 6 0x401c01e8001279500f62e7815500d2401c26e837b17ea294c9a085b70c722a0c0c4869f0d4217ac289803d240603e49498b2b0fbe2f745738bd317de11d4837874d1ff100f623186a10a262a0c80393410b6e072459889ed007906260aa84dd0312033c0c585f9083e063662a81c88317266c9498b38831348c49b94155819a40bc9b940f3873e03ca034c15502d649f40aa811300d207220aac5cf031217fc0aa818120b1041e2f981070d3e1a7414f9283126d03e68a980f9232615a20c4c5cf02aa060494181b4830317a4629917282ab188ca2486570b9e247c5478563021e1584329811301822ccc941946502aa00d40ef82e3176e27bc0754155928e066a089c5cf0dee044c1cf81810c4a189c311856301ca236c2869465044605548d583328297173c0a5418780ba060e1dd89b68303044c1d085cf250605f663985f90bfe17ac51141558b9e4ecc1ac8ac68227173c37b86390a1a11dc55a929b0226267410a414d926e1dea0a5d427283a159a0a3c24117b250fa0a1caf306562af203ac0750bbd04fe03a8530826f01d43d741339e461f94795412d88c242ea091c30f29860c12055c0ab0669047614392988237194c94c85e316990456722845e8053173c9f085d915fe3444a1f824102d22f6c0148826818b368c1cb82571d1d00263928008817b06bc5f1407d80fa089c1198ee280fb28cc7854009822a1114224844d0012397c7368c711ca9002608a8445001239641288513127e11142f98e331cba08cc08d4009822a112403e80090be638c2004c251001101f67298115017a0314128856b0b0e047401d812d1cd63884091807d01021ae481a88ef02660a9c717413391de0844a278e2e825b31c408a4123845608cc2f98e18823b09446388dc128aa363c2f98e3504aa096471791c31c2904562228449087e113405e80c504a21c947308e571cce393c1bf811d1b7e394c08a803f1c920ff42499346822b3994646856b0b0615f42c38c8b1c3e08ac08a90350d7202041f88a5f1c91047621f844d1cce112472784451cae399405e80c504a200ec729856b0b0e387c7ce822b022a0f44813411b823636349d48e47080239741f889c68237094412c82551c22470c7154009823638a48e180091c1e09646c5411b84a209541298d8b28ba383a08ac21111de074c71691c31c2502ee27080ba816f27a45218a2d146a05140ec85170c2e41ea05ac65305ce025a057c5270a521f8a04bd4a70c4a0dac0818097057e2b1c05a86a309fa17a44b24099a01646ac0f640978cae0774003836b0206194c04b8099028e02dc0ff80af16662c341058a211b2d02d62938b788133040ca53862503ce2f5c62187e2812f194c55b823d156102561058ab681272c044c380a714c102461af81c880f700b44c4407580ea01ec1a780c080f7024c03d8075012a025c322863f0121025e03d80750002197a04ac075138e213c42b864523d5024e424887300ea0254322823d015e025c0008092812f01d443980af00f607fc037800111b2197426388e8812b025404840938132024c31c85d90b9e285c893845b1b6d024603d887300ea024411e88b911662fd442d8892812b01d403d8001210101ee43987ef00f60254037888d0e3a024c04b885f0b964acc12f4095911a21fc3ba88790132024c2e491f080f701ec05a811b012a01d426785cf023a09ac08a411d8c72173c94d8123023a19da091c4e7014904762e78075000218e494d8099012613b46db409580ea00042678091012a024c2ec8827224e05e46ca411b80ea0b0c32d8091186e1524016833706720c8205ac0750b9e02d408d80e5099d046e03a80010132025c77a40b5933a35b203dc7ef0e72025404b811c80eb046c439807510be212409180950126025c159807b04ba19e40c187010ea2425203dc71f0e9e425203ac07b114e04b445080b5023620ec436887300ea0c448db81330e0221fc3a891cb026d04b605a883b0152025404b91b70df21cdc17a831d025904de8db87030f624c9428988830962400a096c07b1142229c8db87030f624c94289888303c6400a08bc633134901ee08b811b00f6025404b886d23da21ca03dc73f0e0202d403d80a8824702d441d41178622228405a8117108a234c28594a30ba2143447688dd236e1bec47284b11061045e08b80b5026e0c4433888a10132025c091812d108220f428b94a30ba2407c09f8893096220c43c3933708be0e244578842825b026404b91b70dfe1c0c3e98142824702d409b85c10b8a519441e88cd119e46dc25888aa816b228408d812d05ca21cc0918095012e21b445391ed0e7202d20a1c5bf0c0219ea091c6370ca6048c9e78a4e824704b432980950132025c09182071ce9048e09681230c6e062c0c688890d11048e32980990126025c1038da48237046c450812300b904fe287850d107d048e31b8123090216dc4448a1700ea20ec04a80930252060437e87892422220a091c123061e21fc099c88928c9048e091886d0266229a09bc5050a0620f2099c095012620ec43392a30fd61cfc380818282470c5c31b88891cf1046e08b88a10c6e222450b883b0a0a0254049809700ba060c37c87370236047643682f7059a219a08dc6371112285c41d8653061e308ca3288670a2621fc7378882822f01d44784109a11a062205ac74b2799))) (q (q (ReplayFast.packedGroup 6 0x17ac0a3859b041607fc74340eb8b82034e2f58d04818b000c06184db0b6e202428984af0f9e056c0548d3113a1030e992835f24f102ee13c8186816b368c06289491b5102c60ff80c2813700040ad807d10b2292a04bc369012d0266a13824f258243445184073a6121342021c23d008601cc44080a915f6140c2cb800109762c52039c33b1fc60c3c32d82e7016a0ef2021c0430cb6133c03981c102de00043b3923709c2053c084805c80e7010c32d84e1008601cc09c865b213e02ea039c043099a00a447080010b6e535c35290888087143457f81128033143423b900b235602644fe82228027034c01185cf002618e40218a170e11004e02180191432034c2e78d57008603d408f800300320b1c0118687022203ac93e87e300e6004c04d4073956605dc18340138242044402180f5023e000c069802301d6402c0398537235648dc00c90f50b9e51d407c82bf0bda02c4054815b03ea145c0098aac82430444021801901a603d4001811f004603ac93e81c10fc5044602185cf0c72285c7d740f58086006407a83630b9e000ca3284de81eb173c00c80430222034c01180f5154e271c15f926f043a027c3928b1717f62fac28b88ac8223000c1ac835d0cd24fcc311934b091e158207ac1110b9e010c07a80191ac21bdc08f898f058e048426841118086034c00c82bf24b903d602180f189be000a021c5cf008603c400c80d305920b84337840713fd03c6022801901a647fc011941681d7173c2b484071b61006600c80e78006471200cc5cf0bfe039c20385610c4619a4170836501a6173c2ff85f90046039c20388af0a2a16f400c81c681cf047c06980231b4d034e0698623005220ca069c0e70ba6158c069826f005217fc2fc845502ce152c53385ec81cf174c2b180d304de17fc97a80292479034e01481c90ba60062039d22d080247fa024c0290f220722007c067001e0124069862b00e5034e18881691b561c548c4845d08c21c445124049801e019c18881690ba6313c02494a9104e007401882d10ece40e42238dab025e0532024c31100ce003c02480eb0ba6034c06b80e681d7430c2c784610e29039e0078067189e4e9c2e980d301c21dea069cc4f274e36c2024c3110ba61174295871501a6189c31582d1104e4bd45e082a0801f019c18880290ba6003c2b192f5009201cc0738bc10c4e195407583771f564e2489f80e30bfa098c18540eb85c603041888eeb0b1e179430789d7284e2482073c00f009201cc2e9856300ce0c4401482a10182039c075891f01e204f41828627106503c617184dd200e387459940eb8622174c0878563027a0a52073c0290092019c4c693eb12b6263423891fe80e705a410d85d3021e4bd41888169207a3d5c182829506ee0bca024c00f25ea0e742e9810f0ac60294033831102d200a43b8895d05f2283c1a5400f801e18ac02492cd06223bac0bc88268093019c3158543001e039c05480290c46151431c862908f2090c0dd807310660122039c95d099d012601483cb0622174c2a78b33059e07ec2b489a30712014c1d38059147213748038283055e03ac07887df08c636b44b4804900e503c6573851717fd03ae7b08d5d15de03c2073c62b001e4b341888eeb0c46019c0b6882702624104016400f80524afc31585430c4618e4a03854300ce0c4431582b71dd6188c01485d30bf20b1414b81111066003a033c0670c72474c315862301ce4b3427486a081cf174c31183110c563bac07387230a86151431487910686107c5a4896b240605e40fc832281cf17e434f8b510d39019e2e981a102d240ec97a80670bc61622033c5d3034205a481d80290a96019a04dc18b0151019e17180c100cd01de03b89c4812b071469c4067800e2ccc04a89d680531e4403380291a22026c413845b048250fc23f82a7147e04b427e4029862a34442e980e7016a00a40be40e78676344419e833f064218e440e806f0f22090407382c314561e8a073d3f120661b9203ec15b14ba171c32d807d02b619cc042c0012786421203ec039112a16dc282898300d2059202bc29300d100f62a582e2804703ac0c48023018200f44eb929d139a015c093403d8a9600f203bc4ab154900f606082e3166602540034023807a173c03480770ca63f7c3c98181080e176438680f5214e17dca53802280ef055403b85cf27c200f4075912f010a063c0c480690b6e1bd403e893913ae000466885da80fb039c0008b3302de01cc2b685711dca348c2f9807c81cf05bc349407780d201dc80384dd01ce000457840e780ee271c01e818f031201a4095407781d601a42e783d105421e4c80384dd07a20b9c79b8f27000201dc073412ba01250b203bc0010b422cca01ec5cf0ad21584311927d0302063401e905908de04ac160403d8b9e15843118181284a03ac2b4927d00ee152c01e418d8b9e1584311856924fa06320c7c5cf03261584311818e8327014c7c18fbd2405063e31c85690ac218a40fb418d830206d4901418b80ae27320c4c5cf137203ac5da415580d21382075ce7117e901de2a582e30182173ca3a8b3300ee1894311882f225e03ac34a818c80ef152c06085cf28ea0b8c599807702aa1a842e7869f0bd614a4395858082ab173ca3a80c105c62ccc03b81550e1e29fa0aac5cf246217e488a8bd7036e13e201ec06909ba) (ReplayFast.packedGroup 6 0x19f4008805103fe46740f08a268023009c00480710cfa004420685fe80233ecc008800900e218e434086370cfa324c586902d0505009e9848008802332dc00480fd00e218e434086370cfa085c3da82ea8013186c004867d28f6004401d80d30d3d0046004801101d651ec2378453007e01c433f86390c361a0431b867d0c3e06fc01388bd16de02ec27d93af00660b8c4988044807f01c45d380090372004401f809d08de2f5c8c4404b8ae2012a01dc0eb0012114c85d40119f6600447818c6e80230024008803b1e06451c662403b8c7618e431b800512e202ec004801108ba19fc30f8f9d169d004600286390c760ea44718cc2801303dc00480f50c7218ec1d48005018602fa004c6370c7613847d9801100120f4407a806300e218e431d8ccd195e32f466580ef051606ac22481370d72104c66788d704660a740408075193e00ec2538b7b215a320a01fc0710cfa17e2008c01101d500260758009002301c433e85f908da11bc2ca8010801303d403886370c7600246558cbd010e3302004c07101d60fec07a86370c760024a438cad010e3312004c0f5001202cc0d5861b0d420f4403180710c7218dc31d803f015a333c6478cb30942055c055816301de0a2c1c8807f18622c1c35c851b026d02b607a8009016601c431c86370c7602b46448caf094202ac0b18391152230ba056c0f50c3e0f4433f82331e0a1b043e480ad1ca613d2059c63b00e218dc6588ccd19a6021e1198938801301c433e80eb0bf20fec23780f5010e00246588cc719a632fc077823305163c14360872905720d3c7d84087a4f64432004c0eb01ea11bc03883fb08da186c3508009197632ac66080ef04663c140d78f950b2a1b040e68c270e520d3c14282b8801303ac07a8cb708de01c433e85f902820f440d580f9007e021c6578ccf01de08cc145889f001204fa043c0710cfa03ac2fc846f196e03d433f86210d0218dc31d80b3196606bc7ca80bd1136073443492b7195212d41a780871f5a328a059c0f5007e01c433e80eb0bf211bc1e88cb70c4218dc31d8595020606bc05e8087113603140e692b7194a325425a80b301b603a48914103807e06ac077823305163c1409f86c10f9202b431c86370c76226c0f5851b02ea16ca07cc3fb00e2188431b863b195a33142ca81af017a021c0e6889b256e329c64e834f096a3eb207bc6370c76138207ac6370c763ecc2708c6e81d701c45d340e980e203bc0748c7881b701c4115822918d903160388c8502b20172061c3f907de332205fccc507e2333a055c0bf140d01c631b90a900e2000465c40718c6e18e403894d3161901c6a69863903fe01141b4936a808b18e431b81ff01b500e608181ca800b031401c8005008a0524575404580ba01140628071000a2bcc0548aa701562b9c3a08abd0a1a2eb2055c045007203142db926f018a271c0028637142e03140018ae50a9e0174257847d02720ea4055815f1bee08cc1b48de0808b0314022803995da056c062801315d600e44e3859b0f8203ac25f8aa6807303140098aeb0c6600e459580c2807300e407a807109fe001406285af06322662038c0c5002601c207ac03915e6008c0384039807213fc00280c514a24dfc01c89c7018a2b3c00980f515d617ec261859b0c8e19e492a86071a42204c11087c30aed03d627f8005018a18dc8e985af06261f8201cc4ff000a03140098aeb138e00e45d686e3159d00e6062801315d6271c93387b30f9a03140098aeb157a21ec0ad4005818a004c57585d100720b944c8800516562b3c5718a5112ee045c053872104c2271a01cc685018a1a0ca518005159e29440ad89c700722bac0f98071157a042c57940398d061a149ca80c4800b056c34185c1018a00e41768013040201c4575880d138e14fc5798a51154e050c32580cb059a1cec39e87b70e621c7c2ab800505b100e606286830026080455e82e506b6031434182010b822b9c4c880c5002626ec00184af0ff600e2075c0c500260d6a062d4cf018a2bc40008b2b154e191446a40c5818a012457540c595222bc2061c76b0fa9025e04b80bb8086030204cc53d0a82318a04bc0970ca62c3c04c80bb00922cb205dc65313ae195c5998b1b0a7a166c44b8b008133194c58d89d70cae2ccc5808023165a14f42cd8896812f194c0b7406580360cec187809718460194a38833b061e006c40c409780360cec18784cb02e21a7c032c0970a91006e001865301860cec6118fe90132136c0b881390c6e194c6118a7b0a32147c19d8fe902e2214c00d910701ee01940de8369061e08bc009814703fe1ccc17d8d090175026632980c31846000c28f81bd06d20cec7f4830f045e09a453d8637183a4c243c981710a3214348838853039e08ec07b84fb0026178c0a38a3101d6026417d85750175030e00980c30d5a03148a48c1d00e24c243ff8653000618dc89b83a92122122c62f40eba4f202641b48a5526123422062c05d0ca61ab493c835f1fd2000c53d88a918e6295426d80c501d603d4846820d1a1a14bc95040f58ca631cc53d80f481d7031493c835f1fd2194c35688a918e6295453d80eb03e203d668480fd17ad03ae00180c309b649e405480c50d5a22a41af8fe901d6175452a851314f6056c07a80f9162e2bdc556859b0722046207cc1150a5e043207acb0b1556)) (q (ReplayFast.packedGroup 6 0x35b4052838706fe144c279901f259a0c2409c86270db603f462b864b1325009e000853d0266259c28180a88047004c4e8401b8b36021200ac01b00f200542e8802700ce17dc2ff85e916920d0c28680c0802b01e400a8653012e01a408d862505ca1434465802301721c9c34a85fd0fc600aa011c1951379005601e80150c5a01ec172802303fe019401c854b005607440a140398d6207fc1708669016204e400081330b3604c46cb402b83fe04cc0644015807a030c03c80150492236c01181ff007a08642a5813305c63a74751804b000d0056015834100f200f410e802300721a7461191730d420c741a180990bfe4a4c17081ff0cd2343c9bc812b0029026601181ff007a0d0410e85c10be20b843348efb013900e603c82e501320d0c19d869b007217f204ed3790029026634f809d0d0a026204ec033003e0c1404e8ba4813301e4015858080f301e405a8311015e0d0c06393fb013217cc08386a30c4e36aa04cc027062217441a184ff001e033401e85f908f6175411b80d7264a026206bc5d5007a1a5433380998272056c9bc8099003215ca063c0af0686030604b85290d4102d605782e528e20722057c0af00ca0d040638096815f16543958065015e174405a810526e502d653985f314de051c35140af8b2a0b943958d6a80cf019c188834c81370b4c2a68044809307fc02e93a90aea060a00dc0490036152a03dc07b04310126089809b0092008a04dc03d027200049bc85c9013604cc2d180af010a03f408181090cea1cba04dc0010b9200f409c853d0152021408185030b36164a01ec09b0e6a00f4a498202807b178c04d94b1054600f2057c5b70526047a01ec5950136195c39a811d0bc607fc01e926f026602bc40f834105520a9477d8e8902b6030411c80ea815f00f4002926f026600040ff809b2532178c2fe93a714ce03ec6cb8ea30b4e0304098824b0169026e08e85e301364b5c774409b82364a64057809b0b5a2fd409585e30e6a4a6453b829f055e0c7432b811d0a4e4a4c0ff81332146045c103811302b6000406b815b071210449cc82eb11e9045e03c80c985c6024c6cb409b855e047494c800501922fd405785271692026c095800102661cd418e815b02260e3406bc5590f7a1d4c29f86730b6a0d4428181168193178c06480d708e217dc06b80c90e6a1744386854b023504362328004805300049a085b7021a0bc45838ad3297200a2086d0bf0219052e07085e5103d051e0d881470b463ba20a3c5d1028e17fa0a4c5d105bd051e0d885a320cd050e68480848283067c002413f8a06122209ec11901da02a408181130c92140c28b86ae80030004596409980020262058c0010161024e00080928117000404540158002005209cc001166504ce0008b0c82630004510412f8002218a096c001124904ae0008864824f00049364123800231aa090c0011505047e00089a282370004451411980022c6a08bc001177d04560008b608227000458041118002302a086c0011761042e0008c128213000456f410380022b2a07ec001156d03e60008a3681ef000455040f580023092077c001171903b60008b3a81d700044f840e9800226d2072c0011435036e0008a2e81ab000453040c1800226fa05dc001130d021600089d6805300044d440258b32001200cc001262d00467ab821b06e60092000c0c101aa00a406a8001099e196c008927d00ad004606a8001099e006404280d50002004426783a1018202ec32d830f01da4a0c55a92430cb22c8c4f3408581aa0004983801080030354060802902b6036c33985b70002021484086bf0fde1ce40b983490f3d021605d8a850b6e021206dc0c101aa173c00884cf19b60394091833706721cac1b0920281ab02ec06a8a91165d03560ad8a9101aa036c4d6800121021fbc318949d1819036e06d800121021fdc3d68a9100ba285458a40db81aa267c06a800115224a4435f40d5817a1ed406040bd863202f2069c2e7000d02ce1cf85cf125902b600d90ba8137194c08d87352532178c154809b0166221c22e80ac818b04a494284b70fe1005e0178016817b174405e405780ae0592004c0090759030e0048a74817f002440e40bd801239e2059c00901a901e60048078815b00241c240ab80120df204ec00905f5026e004946a810f0024423408180124e6a03fc009173101f6004929a80f70024802407580124aea039c00922c501c600481e4808b00243174043800a157c0998451039d00fe80889b91eae40ec0fe80cf168100460608043007e0044021865b0092000401f80bb005a001426a863127a619743f787f50f8a02a40ad807d008a01c413d8355013501c6016807b097e25ca022c9b704f6257a01fc043008a01a42e7803f0a864f7445780c124fa46ac10281df02962f042c485830bca2a7c0388c4f0f2d01c6004800526e611c403986630fbd00fe0218045099e00fc31189c2807f010c2e7804500d2196c26780c100c6039448f8a8f000200b42b09373007e048c00c403f80120d7429c803f091e3cda031c2c7283101160248042807f010c00284af008a00fa021c0c1000a08f40218b2f13a216a433880a90f6a01bc5848afb0716165c0ae4045899e43e40808d36807f1fb441a83e107f234f201dc4290009009e00491d2802322bc9ee80292011002600486390d02) (q (ReplayFast.packedGroup 6 0x400d8003000a199401184db001e4884857815120d600bc00e80312356037c81d86e700820022007c0010036008c00184db000a5074332848f0926122c010809106d2214c034804b05e6003c03a80450b1e34247e8805d0172060a00dc00506d2006c06f802901c200e2014c0010006136c9fd401b8002000c26d802110fa001401091a10042214c0108faf0071003e8d5807104090016002802300421b52002c0050002000c011848f062a004c2e882c30292021c02b4005805a000401180051f06003c00980010006136c0ff80230926006c6a28ea301b2054c64040058002008c00184db283a49bc80680048047000400184db004641840448fdd011a531c675801f019e0344014849b0c1200e2014c0010006136c01194c71545008e000800309b6008401486550cca14340118042805300043348365000219a400184db004200a4341836910fa17fa014c001006a00a4001866909b6008404883691f5e214c0348037010e17f401c82f30b2218a4040403788ee01d201ac0010042000c26d887c805300847d78001015a2ad48cb806080430054010402380460002010c02100522ad2010c0010a220c5c2d78001004200d428883170006124c9d584db038600dc2fe85e50bce028a01bd0b9032100860008013004100d61b480348043000400184db226e424401a866509163404055809a800b00140108d3c806b000400184db24de403493c8511062e124c98486a7006a00840398d0127de299c83b81d6804300140108f2a806b351469e800f000900b6937800080572c5c51a84bd016d009e80683cd004e3c32005c0070ad6002c0158e5307fa2df42028f111e1a0254789402b9e3208241128229124e3a6487a8ef6804f027478940259a723a641168ef68043026479240198026000601b801501da006400080250a1a11dc05c811f004e00b408c81130152024c086802b1ad631fa000c0250a1a11dc6208001289205ac2a38545008e482401a8214803300942868477188200f4000c0190092008401f8015000218cc09e4049816a00043198671023e1f543d480b5017602a408c8a1500b900fe0138108805704340a04027802a009a014c4770a1a06140e1806109f601ec0f44027804a01bc0138029007e04cc0ff802b061e056c024879700f6143423b8b4f00a6189c31580751491014ea5f830f00f61c542f28a6502963a04182835d11e901269cc80a505e601b2015c0290092047c9bc802b00a603d4088810b022a12240774053823203b40548103027e03f2024c113004a01bc01481330002056c29f802126f200ac02d80ed0152049c281887525b2017c21389de807f00a400080790052009403781ff0266138c2608eae8053009c2e7802500de4f749838029115e150c087803f23562f042c480490c4a179454f805280b7009403780d480a7143440340278b46009c012806300a649f48d5805b007a04d2029c027004a05ac01485cf01e60f2c031801500a604e4863811900ca130408980d5023e17340548093021a31f4a1080ec80c7009c01280150b9e019c1d0806326e600942868a1880cf2ad40124027804a0054091806f0256056c09c800126f2019c013811280cf04e42cd812f01ca036c2eb817f01f100d601a817900cd01ee06f8ff2804b00542db9341005a0092034cfaf039d00160348097000a34fa034c0af1a89019e27d93e309ed013629f83910099017e0ad81230105016678680b11e1d014e09680498a1a01f2012c0ed015204640b787fa804300dc172401b9be6006c6f4900d1bd6025c0028ce91bda0404047401b80d2019c6f683cd1bd5005e62e80ca801f003c00983c7004a00840248511003616540298c33076a269c00b4053801e012400d86550b161644155807480934e4c0074025801e006c32a8667078e003c010801b0caa16540e4800309160bcc848807e8043003c00d865507464fec00e8fdf029e0f1c9378a6700b2014c02f8021003e40ec170858f27221d0c2f98fd11cf60122007c389004a000400a846300f61e140078085025607fc045867118ee03d407480a701ed022e08f86330fd21de408980d502f602ea042c06f0391003e007813280f701ec288846d080e005485c91f7091a2d3c27a407b804a000403cc07901090096042801b260e299c9ee8f83004a46fc059858f0be6202a012c01b260e00a43c293fb0b9e4f741d38f83002a168c0fe91ab03be034c114822b016616248c4814f0be634d466c8ebb0115006e012813900f6009409c83a10036000203dc07b0109009606180238182008c01289d2818301ec06040c3880e039a060c07900262ca2057c0af1e6902d600a80ec800b0f7400240b187b20012057c3df000902761f5800481330fdc002409787ca001203dc5a1000901e62d3800480d30fa4002406787ae0012032c3b70009015e00f8a98809752dc117403d8026015a01cc015272d00de00a800f801e168c054810301da04242188118805b056c2e281128057168c0904029802a00b2007c5a30056005408f800f0002056c014823704fa17549bc810901da044c0d280a8805300542d193790ce600042e1811f100a1c043ea88110176042407685d1028e0c44184816101fa0c949808513014a1e5c01480a903e2414c3eb402b828e04ec0a38311006e056c00780010a7e170c00a80ed0832) (ReplayFast.packedGroup 5 0x2e1c9401680090152000c017803500ba00dc01d8001013e1d0400880128007001400380a9004200fc2db80031382008425785330f4e3dac98080228007001400380a9004200fc2db800b001a000c585400d804200fc25780a1004e19c400788de8017003458b8aad0007002c00c8002801b002c00280070152008401f85b700ba1b743d48787090e04946a180150061001e054800b0036008c001c00d0003000c00e8001000d00360058009003e003400a8b35163a027c36580111599003600a8959013e0dcc9179117002200340124027802a2da200fc0151571006e28b802f162e2734556801984160c9402b8006800b002c0048015003200140d489d90ce2006c00f828f0052009c2db832d0faa3a6c408949101ba011499789cc804f0054680803d0096009c020402980320054004802107523404249805d007a012c491401f80320084149804907520cb43308e3b1a7637a40a9805c8037002400c80bd03fd00160048019000a07fc1498046800b002c00c8d0f043a086c0718a67006644dc002400b8042002c0278fbd0051002e00480211fba40b4005801b01fe007c2fb80bd0099007e341868500a5006e004801b004200a400f821b1df500a67ee8f91019e034401c400b8016002200dc019205a01440ff90f5063210b2005c05d002a0084984804300aa00a400d81ad043a189c448804b001600aa02bc373245e445c0124027804e34e2020c0591a7100a602080288007000c03b405580060a02029c003143d013600191648097000c495400194aa0002024c3b10001011e9f98000801b000c00640458006231a021c0031cd10106001895a807f136c000403d80060d1a01dc00315b500de00189c4806b000c552401380062aea007c0010026003c5b24031800625d2017c00315a900a60019190804700544ec40218cde000200ec00315c1005e00182e0801f17245ac400980060722002c3c90075000e0008009001e0174054800515ea005c00a8b030a02145c23a88770b6e000c2578aa9028a06747e7946108821e6419783310dda511409b877d11cd006e33480008013000400b805d0152006c00a8013165e0024558801d05ca015200dc00102b6171400b80a9000a16dc00184af0c66006c00a87fb162100760008017015200142db8003095e0904a1f846300d5006e0ad8001002e000c257839108ea171433980050b6e3fe200bc00100ba00142db8003095e2c1457b801500262c7458a8aad139a0e440ad801b12fa143c05f8a5705ca08c400b8ac0803704a4026400f80020014078400980ba001458a8b0913020314558400580de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31560 : (runProg 6 (evenMask 217) (s31560,get4 s31560 0) p31560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z5128 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R (R Z5710 u102 102) u112 112),Z1849,Z1849⟩,⟨(R u57 Z2935 57),Z7167,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z164,(R (R (R Z4278 u26 26) u90 90) u107 107),Z164,Z164⟩,⟨Z1127,(R (R Z5264 u102 102) u117 117),Z1127,Z1127⟩,⟨Z2136,(R Z6095 u116 116),Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z7494,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4766 u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6759,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,Z7708,Z3456,Z3456⟩⟩,⟨⟨(R Z674 u16 16),(R (R Z4946 u26 26) u90 90),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6899 u116 116),Z2655,Z2655⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5150 u84 84) u112 112),Z971,Z971⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5748 u102 102) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2953 121),Z7223,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z5312,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6437,Z2196,Z2196⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7527 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4800 u76 76) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,(R (R (R Z5398 u26 26) u90 90) u112 112),Z1557,Z1557⟩,⟨(R Z2423 u45 45),Z6813,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3534,(R Z7744 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z5007 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5580,Z1752,Z1752⟩,⟨Z2676,(R Z6969 u116 116),Z2676,Z2676⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5784 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4396 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1222,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1222,Z1222⟩,⟨Z2251,(R Z6594 u116 116),Z2251,Z2251⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4857 u76 76) u102 102),Z493,Z493⟩,⟨Z1594,(R Z5425 u91 91),Z1594,Z1594⟩,⟨(R u57 Z2518 57),(R Z6844 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7777,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨Z2772,Z7049,Z2772,Z2772⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u26 26) u90 90),Z88,Z88⟩,⟨(R Z1102 u30 30),(R (R Z5206 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z5856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7283,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4594 u107 107) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5351 u26 26) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6729 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3424,Z7627,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4909 u84 84),Z599,Z599⟩,⟨(R u80 Z1640 80),(R (R Z5462 u91 91) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2607 u116 116),Z6880,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,(R Z7849 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5091 u84 84) u91 91) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R Z5674 u107 107),Z1826,Z1826⟩,⟨Z2851,Z7120,Z2851,Z2851⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5133 u84 84),Z917,Z917⟩,⟨Z1857,(R Z5716 u102 102),Z1857,Z1857⟩,⟨(R u57 Z2940 57),Z7202,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4287 u26 26) u90 90) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R Z5270 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,Z6190,Z2162,Z2162⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7502 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z387,(R (R (R Z4786 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨(R Z1497 u125 125),(R (R Z5376 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2367 62),Z6793,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3500,(R Z7716 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4951 u26 26) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1712,(R Z5537 u102 102),Z1712,Z1712⟩,⟨Z2659,Z6906,Z2659,Z2659⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R (R (R Z5158 u84 84) u107 107) u112 112),Z977,Z977⟩,⟨Z1936,(R Z5755 u107 107),Z1936,Z1936⟩,⟨(R u121 Z2961 121),Z7231,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4316 u91 91),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5316 u26 26) u90 90) u91 91) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z6486 u116 116),Z2210,Z2210⟩,⟨Z3321,(R Z7544 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z453,(R Z4825 u76 76),Z453,Z453⟩,⟨Z1564,(R (R Z5403 u26 26) u90 90),Z1564,Z1564⟩,⟨(R u109 Z2443 109),Z6818,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3550,(R Z7751 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),Z5592,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2686,(R Z6982 u28 28),Z2686,Z2686⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R Z5192 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5800 u107 107) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7267,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4486 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2255,(R Z6622 u116 116),Z2255,Z2255⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4863 u76 76),Z515,Z515⟩,⟨(R Z1602 u91 91),(R Z5437 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2547 121),Z6856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7799,Z3614,Z3614⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨Z1814,(R Z5653 u102 102),Z1814,Z1814⟩,⟨(R u62 Z2789 62),Z7084,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4256 u26 26) u90 90) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R Z5224 u102 102),Z1107,Z1107⟩,⟨(R Z2053 u56 56),Z5868,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7287,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4651 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5356 u26 26) u90 90) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2325 109),(R Z6738 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3430,Z7631,Z3430,Z3430⟩⟩,⟨⟨Z628,(R Z4919 u84 84),Z628,Z628⟩,⟨(R u80 Z1649 80),(R Z5472 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2612 u116 116),Z6887,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R (R Z5097 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5687 u112 112),Z1830,Z1830⟩,⟨(R u120 Z2859 120),(R Z7129 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z5138 u84 84) u102 102),Z940,Z940⟩,⟨(R Z1867 u116 116),(R (R (R Z5734 u102 102) u112 112) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2944 57),Z7209,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z194,(R (R Z4294 u26 26) u90 90),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5283 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R Z6362 u28 28),Z2175,Z2175⟩,⟨(R Z3233 u64 64),Z7513,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R (R Z5381 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),Z6797,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z7735 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z690 80),(R Z4991 u102 102),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1729,(R Z5544 u112 112),Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z6918,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5164 u84 84) u107 107),Z986,Z986⟩,⟨Z1945,(R Z5760 u107 107),Z1945,Z1945⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7241,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4342 u91 91) u112 112),Z294,Z294⟩,⟨Z1183,(R (R (R Z5321 u26 26) u90 90) u91 91),Z1183,Z1183⟩,⟨Z2243,Z6522,Z2243,Z2243⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z473,(R Z4839 u76 76),Z473,Z473⟩,⟨Z1572,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1572,Z1572⟩,⟨(R Z2476 u16 16),Z6834,(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3575,(R Z7759 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5041 u112 112),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1764 u102 102),(R Z5606 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2691 u56 56),(R Z6997 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5196 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5809 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z7275,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4534 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,(R Z6695 u116 116),Z2260,Z2260⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4871 u76 76) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5445 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6864,Z2572,Z2572⟩,⟨Z3618,(R Z7813 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z811,(R (R (R Z5082 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1818,(R (R Z5659 u102 102) u117 117),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7096,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4262 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5249 u107 107),Z1114,Z1114⟩,⟨(R (R Z2078 u102 102) u112 112),Z6029,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7309,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4667 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),(R (R Z5361 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2334 109),Z6744,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3443,(R (R Z7650 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u109 Z635 109),Z4932,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1666 1),(R (R Z5489 u91 91) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩,Z3670⟩,⟨⟨Z864,(R Z5113 u84 84),Z864,Z864⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u120 Z2908 120),(R Z7134 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5739 u102 102) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z7216,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z6410 u28 28),Z2186,Z2186⟩,⟨Z3256,(R Z7522 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,(R Z6804 u116 116),Z2408,Z2408⟩,⟨Z3521,(R (R Z7739 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z695,Z5001,Z695,Z695⟩,⟨Z1738,(R Z5570 u112 112),Z1738,Z1738⟩,⟨Z2669,Z6955,Z2669,Z2669⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4058 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5177 u84 84) u112 112),Z1032,Z1032⟩,⟨Z1977,(R Z5772 u112 112),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4367 u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1207 u56 56),(R (R (R Z5326 u26 26) u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2247,(R (R Z6562 u28 28) u116 116),Z2247,Z2247⟩,⟨Z3351,Z7584,Z3351,Z3351⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4847 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1582,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1582,Z1582⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6839 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3591,(R Z7765 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R Z5059 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨Z2740,Z7031,Z2740,Z2740⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R (R Z5201 u26 26) u90 90) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5842 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7279,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5346 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2266,Z6718,Z2266,Z2266⟩,⟨Z3412,Z7614,Z3412,Z3412⟩⟩,⟨⟨Z561,(R Z4897 u76 76),Z561,Z561⟩,⟨Z1634,(R (R Z5454 u91 91) u102 102),Z1634,Z1634⟩,⟨Z2585,Z6874,Z2585,Z2585⟩,⟨Z3633,(R Z7828 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5665 u112 112),Z1822,Z1822⟩,⟨Z2839,Z7104,Z2839,Z2839⟩,Z3822⟩⟩,⟨⟨⟨Z159,(R (R (R Z4271 u26 26) u90 90) u102 102),Z159,Z159⟩,⟨Z1123,(R Z5258 u102 102),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),Z7489,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4742 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1475,(R (R (R (R Z5366 u26 26) u90 90) u102 102) u112 112),Z1475,Z1475⟩,⟨(R (R u109 Z2345 109) u125 125),Z6751,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3451,(R Z7693 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1692 65),(R Z5502 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6895,Z2637,Z2637⟩,Z3675⟩,⟨⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨Z1838,Z5700,Z1838,Z1838⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7153,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5129 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,(R Z5712 u102 102),Z1851,Z1851⟩,⟨(R u57 Z2936 57),(R Z7168 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z165,(R (R (R Z4279 u26 26) u90 90) u107 107),Z165,Z165⟩,⟨Z1128,(R Z5266 u102 102),Z1128,Z1128⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z7496,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1490,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6760,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4947 u26 26) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5521 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6900,Z2656,Z2656⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u76 76) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5151 u84 84),Z973,Z973⟩,⟨Z1925,(R (R Z5749 u102 102) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z7224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4308 u26 26) u90 90),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z6442 u116 116),Z2198,Z2198⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7529 u28 28) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4812 u76 76) u91 91),Z436,Z436⟩,⟨Z1559,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),Z1559,Z1559⟩,⟨Z2426,Z6814,Z2426,Z2426⟩,⟨Z3545,(R (R Z7746 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z5010 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z5582 u117 117),Z1753,Z1753⟩,⟨Z2680,(R Z6972 u28 28),Z2680,Z2680⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5186 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7261,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4408 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5333 u26 26) u90 90) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2252,Z6602,Z2252,Z2252⟩,⟨Z3359,(R Z7590 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4859 u76 76) u107 107),Z499,Z499⟩,⟨Z1595,(R Z5426 u91 91),Z1595,Z1595⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7780 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1792,Z5645,Z1792,Z1792⟩,⟨(R u62 Z2777 62),Z7050,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5207 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R (R Z3097 u28 28) u64 64),Z7284,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4602 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5352 u26 26) u90 90) u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6734,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3425,(R Z7628 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R Z4910 u84 84) u102 102),Z620,Z620⟩,⟨Z1643,(R (R Z5466 u91 91) u112 112),Z1643,Z1643⟩,⟨(R Z2608 u116 116),(R Z6881 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,(R Z7852 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5092 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5675 u107 107),Z1827,Z1827⟩,⟨(R u120 Z2856 120),Z7124,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5134 u84 84) u117 117),Z926,Z926⟩,⟨Z1859,(R (R Z5723 u102 102) u107 107),Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z7203,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4288 u26 26) u90 90) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5273 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z6195 u28 28),Z2164,Z2164⟩,⟨Z3211,Z7503,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),(R (R Z5377 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2368 62),Z6794,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,(R Z7728 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z686,(R (R Z4955 u91 91) u102 102),Z686,Z686⟩,⟨Z1723,(R (R Z5538 u102 102) u117 117),Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z6910,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R (R Z5159 u84 84) u107 107),Z980,Z980⟩,⟨Z1937,(R Z5756 u107 107),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z7232,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R Z4322 u91 91),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6498,Z2212,Z2212⟩,⟨Z3322,(R Z7559 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z455,(R Z4826 u76 76),Z455,Z455⟩,⟨Z1566,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1566,Z1566⟩,⟨(R (R Z2452 u107 107) u112 112),Z6825,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3551,(R (R Z7752 u28 28) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),Z5596,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2687 u56 56),Z6988,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5193 u26 26) u90 90) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5802 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7268,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5338 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2256,Z6638,Z2256,Z2256⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z519,(R Z4866 u76 76),Z519,Z519⟩,⟨(R Z1604 u91 91),(R Z5438 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7801 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R Z1815 u107 107),(R (R Z5654 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),Z7091,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5231 u117 117),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R Z5871 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3120 u128 128),(R Z7288 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4654 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5357 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2326 109),Z6739,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R Z7633 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u109 Z629 109),(R Z4920 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1654 u128 128),(R (R Z5476 u91 91) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z6888,Z2613,Z2613⟩,Z3661⟩,⟨⟨(R u65 Z853 65),(R (R Z5101 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5688 u112 112),Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z7130 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R (R (R Z5141 u84 84) u102 102) u112 112),Z942,Z942⟩,⟨(R Z1868 u116 116),(R (R Z5736 u102 102) u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),Z7210,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5292 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨(R Z3234 u64 64),Z7515,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3509,(R Z7736 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z691 80),Z4992,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1734,Z5549,Z1734,Z1734⟩,⟨(R Z2664 u116 116),Z6926,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4034 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5172 u84 84) u112 112),Z989,Z989⟩,⟨Z1948,(R Z5768 u112 112),Z1948,Z1948⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7242,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4347 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1193,Z1193⟩,⟨Z2244,(R Z6526 u116 116),Z2244,Z2244⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z484,(R (R Z4840 u76 76) u107 107),Z484,Z484⟩,⟨Z1574,(R (R Z5410 u26 26) u90 90),Z1574,Z1574⟩,⟨(R (R Z2477 u16 16) u64 64),Z6835,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3578,(R Z7760 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5050,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1765,(R Z5608 u107 107),Z1765,Z1765⟩,⟨(R Z2692 u56 56),(R Z7020 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4154 u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R (R Z5197 u26 26) u90 90) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z5838 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R Z7276 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4539 u102 102) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5342 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2261,(R Z6702 u116 116),Z2261,Z2261⟩,⟨Z3386,(R Z7603 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4874 u76 76) u107 107),Z548,Z548⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5447 u91 91) u112 112),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6865,Z2576,Z2576⟩,⟨Z3619,Z7823,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5661 u102 102),Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z7097 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R (R Z4263 u26 26) u90 90),Z141,Z141⟩,⟨Z1118,(R Z5251 u112 112),Z1118,Z1118⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4714 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R (R Z5362 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2336 109),Z6745,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3445,(R Z7671 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z637,(R (R (R Z4937 u26 26) u90 90) u91 91),Z637,Z637⟩,⟨(R u1 Z1669 1),(R Z5494 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩,Z3671⟩,⟨⟨Z877,(R Z5114 u84 84),Z877,Z877⟩,⟨Z1835,(R Z5694 u117 117),Z1835,Z1835⟩,⟨(R u120 Z2914 120),(R (R Z7135 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3911 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5146 u84 84) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1893 u45 45),(R Z5741 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2949 121),(R Z7217 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5303 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z6411 u28 28),Z2187,Z2187⟩,⟨Z3257,(R Z7523 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2409,Z6807,Z2409,Z2409⟩,⟨Z3524,(R Z7740 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z696,(R Z5002 u102 102),Z696,Z696⟩,⟨Z1740,(R Z5573 u117 117),Z1740,Z1740⟩,⟨Z2670,(R Z6957 u116 116),Z2670,Z2670⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4059 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R Z5178 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4380 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1208 u56 56),(R (R Z5327 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2248,Z6570,Z2248,Z2248⟩,⟨Z3352,Z7585,Z3352,Z3352⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4849 u76 76) u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1583,(R (R Z5417 u26 26) u90 90),Z1583,Z1583⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨Z3593,(R (R Z7766 u28 28) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R Z5618 u107 107) u112 112),Z1788,Z1788⟩,⟨Z2741,Z7039,Z2741,Z2741⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),(R (R Z5202 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5846 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7280,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5347 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,Z6719,Z2282,Z2282⟩,⟨Z3413,Z7615,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4899 u76 76) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u80 Z1635 80),(R (R (R Z5457 u91 91) u102 102) u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2586,(R Z6876 u116 116),Z2586,Z2586⟩,⟨Z3635,(R Z7830 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5088 u84 84) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R Z7105 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z161,(R (R (R Z4272 u26 26) u90 90) u102 102),Z161,Z161⟩,⟨Z1124,(R (R Z5261 u102 102) u112 112),Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z6063 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7490,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1481,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1481,Z1481⟩,⟨(R (R u109 Z2346 109) u125 125),Z6753,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3452,(R (R Z7695 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z646,(R (R Z4942 u26 26) u90 90),Z646,Z646⟩,⟨(R u65 Z1694 65),Z5511,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2638,Z6896,Z2638,Z2638⟩,Z3677⟩,⟨⟨Z909,(R Z5125 u84 84),Z909,Z909⟩,⟨Z1845,Z5701,Z1845,Z1845⟩,⟨(R (R u120 Z2928 120) u128 128),Z7155,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z5131 u84 84) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1853,(R (R Z5713 u102 102) u117 117),Z1853,Z1853⟩,⟨(R u57 Z2938 57),(R Z7170 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z166,(R (R (R Z4280 u26 26) u90 90) u107 107),Z166,Z166⟩,⟨Z1129,(R Z5267 u102 102),Z1129,Z1129⟩,⟨Z2157,Z6126,Z2157,Z2157⟩,⟨(R u126 Z3208 126),Z7497,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1495 u125 125),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2364 62),Z6761,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3491,Z7714,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6903,Z2657,Z2657⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4002 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5155 u84 84),Z974,Z974⟩,⟨Z1928,(R Z5752 u102 102),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7225 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z265,(R (R Z4310 u26 26) u90 90),Z265,Z265⟩,⟨(R u71 Z1169 71),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6450,Z2204,Z2204⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4813 u76 76),Z440,Z440⟩,⟨Z1560,(R (R (R Z5401 u26 26) u90 90) u112 112),Z1560,Z1560⟩,⟨(R Z2427 u45 45),Z6815,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3546,(R Z7749 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z5011 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5586,Z1754,Z1754⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4107 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5188 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R (R Z5796 u107 107) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R (R Z5334 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z6614,Z2253,Z2253⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z503,(R (R Z4861 u76 76) u112 112),Z503,Z503⟩,⟨(R Z1600 u91 91),(R Z5433 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2541 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7792 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1797,Z5646,Z1797,Z1797⟩,⟨(R u62 Z2780 62),Z7082,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4254 u26 26) u90 90) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5210 u91 91),Z1105,Z1105⟩,⟨Z2041,(R Z5859 u117 117),Z2041,Z2041⟩,⟨Z3107,(R Z7285 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4607 u107 107) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5353 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6735,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3427,Z7629,Z3427,Z3427⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4914 u84 84) u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u80 Z1644 80),(R Z5467 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2610 u116 116),Z6884,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3647⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R (R Z5676 u107 107) u117 117),Z1828,Z1828⟩,⟨(R u120 Z2857 120),(R Z7126 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5136 u84 84),Z935,Z935⟩,⟨Z1862,(R (R Z5732 u102 102) u112 112),Z1862,Z1862⟩,⟨(R u57 Z2942 57),Z7204,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4291 u26 26) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5278 u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6214,Z2171,Z2171⟩,⟨Z3231,Z7508,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6795,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3503,(R Z7733 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z687,(R Z4956 u91 91),Z687,Z687⟩,⟨Z1724,(R Z5540 u102 102),Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5160 u84 84) u107 107),Z982,Z982⟩,⟨Z1940,(R (R Z5757 u107 107) u117 117),Z1940,Z1940⟩,⟨(R u121 Z2963 121),Z7233,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4332 u91 91),Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,Z6502,Z2214,Z2214⟩,⟨Z3323,Z7561,Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4837 u76 76),Z462,Z462⟩,⟨Z1569,(R (R Z5406 u26 26) u90 90),Z1569,Z1569⟩,⟨Z2459,(R Z6829 u28 28),Z2459,Z2459⟩,⟨Z3572,(R Z7753 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5036 u112 112),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1761 u102 102),(R Z5602 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2689 u56 56),(R Z6990 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4130 u84 84) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R Z5194 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5805 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7272,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4515 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5339 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6690,Z2258,Z2258⟩,⟨Z3382,(R (R Z7595 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4869 u76 76) u107 107) u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1605 u91 91),(R (R Z5443 u91 91) u102 102),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2556 u117 117),Z6859,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z7808,Z3616,Z3616⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨(R Z1816 u107 107),(R (R Z5656 u102 102) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2792 62),Z7092,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4259 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5236 u102 102),Z1112,Z1112⟩,⟨(R u120 Z2062 120),Z5986,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3121 u116 116),Z7289,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4659 u112 112) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R (R Z5358 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u109 Z2330 109),Z6741,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3439,Z7639,Z3439,Z3439⟩⟩,⟨⟨Z631,(R (R Z4921 u26 26) u90 90),Z631,Z631⟩,⟨Z1659,(R (R Z5479 u91 91) u107 107),Z1659,Z1659⟩,⟨Z2619,Z6889,Z2619,Z2619⟩,Z3663⟩,⟨⟨(R u65 Z854 65),(R Z5102 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5689 u112 112) u117 117),Z1832,Z1832⟩,⟨(R Z2877 u117 117),(R Z7132 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5142 u84 84) u102 102),Z943,Z943⟩,⟨(R Z1869 u116 116),(R (R Z5737 u102 102) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2946 57),Z7211,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5294 u112 112) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨Z3254,Z7518,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6801,Z2406,Z2406⟩,⟨Z3517,(R Z7737 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z692 80),(R Z4995 u112 112),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1735,(R (R Z5552 u107 107) u112 112),Z1735,Z1735⟩,⟨Z2665,(R Z6930 u116 116),Z2665,Z2665⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u76 76) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z994 u28 28),(R (R Z5173 u84 84) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1949,(R Z5769 u112 112),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7244,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4350 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1203,(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117),Z1203,Z1203⟩,⟨Z2245,(R Z6547 u28 28),Z2245,Z2245⟩,⟨Z3339,Z7581,Z3339,Z3339⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4842 u76 76) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1579,(R (R Z5411 u26 26) u90 90),Z1579,Z1579⟩,⟨(R (R Z2478 u16 16) u64 64),Z6836,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3579,(R (R Z7761 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),Z5056,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5610 u112 112),Z1770,Z1770⟩,⟨Z2723,Z7023,Z2723,Z2723⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5198 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z5839 u112 112) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7277,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4556 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨Z2262,Z6713,Z2262,Z2262⟩,⟨Z3388,Z7608,Z3388,Z3388⟩⟩,⟨⟨Z550,(R (R Z4883 u76 76) u112 112),Z550,Z550⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5448 u91 91),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2581,Z6866,Z2581,Z2581⟩,⟨Z3620,(R Z7825 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5662 u102 102),Z1820,Z1820⟩,⟨Z2825,Z7100,Z2825,Z2825⟩,Z3818⟩⟩,⟨⟨⟨Z156,(R (R Z4266 u26 26) u90 90),Z156,Z156⟩,⟨Z1119,(R Z5254 u117 117),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7337,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6746 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3446,(R Z7676 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4939 u26 26) u90 90),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1672 1),(R Z5498 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6893,Z2634,Z2634⟩,Z3672⟩,⟨⟨(R Z885 u26 26),(R Z5115 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1836,Z5696,Z1836,Z1836⟩,⟨(R u120 Z2920 120),Z7141,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5147 u84 84) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1894,(R Z5742 u102 102),Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z7220,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5308 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6418,Z2188,Z2188⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7524 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1553,Z1553⟩,⟨Z2411,(R Z6808 u28 28),Z2411,Z2411⟩,⟨Z3528,(R Z7741 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z703,(R (R Z5005 u102 102) u112 112),Z703,Z703⟩,⟨Z1741,Z5576,Z1741,Z1741⟩,⟨Z2674,Z6960,Z2674,Z2674⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4079 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5181 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5779 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7253 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4384,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R (R Z5328 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2249,Z6586,Z2249,Z2249⟩,⟨Z3353,(R Z7586 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1588,(R Z5421 u91 91),Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R (R Z7768 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5069 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5623 u107 107),Z1789,Z1789⟩,⟨Z2743,Z7040,Z2743,Z2743⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),(R (R Z5203 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5852 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),(R Z7281 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4575 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6720,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3415,(R Z7616 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4903 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1637,(R (R Z5458 u91 91) u102 102),Z1637,Z1637⟩,⟨Z2596,Z6878,Z2596,Z2596⟩,⟨Z3641,Z7831,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5089 u84 84) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R Z2849 u56 56),Z7107,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨Z162,(R (R Z4274 u26 26) u90 90),Z162,Z162⟩,⟨Z1125,(R Z5262 u102 102),Z1125,Z1125⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6073,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3204 126),(R Z7491 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4754 u76 76) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1484,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1484,Z1484⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6754 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3454,Z7701,Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R (R Z4943 u26 26) u90 90) u107 107),Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5514 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5126 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,(R Z5703 u117 117),Z1846,Z1846⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7156 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5132 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,(R Z5715 u102 102),Z1855,Z1855⟩,⟨(R u57 Z2939 57),Z7184,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4286 u26 26) u90 90) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5268 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z6155,Z2159,Z2159⟩,⟨(R u126 Z3209 126),(R Z7499 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1496 u125 125),(R (R (R Z5375 u26 26) u90 90) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6762 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,Z7715,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4950 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),(R Z5536 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6905,Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5156 u84 84),Z976,Z976⟩,⟨Z1931,(R (R Z5754 u107 107) u112 112),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z7227,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R (R Z4311 u26 26) u90 90),Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6462,Z2207,Z2207⟩,⟨Z3319,Z7535,Z3319,Z3319⟩⟩,⟨⟨Z444,(R Z4824 u76 76),Z444,Z444⟩,⟨Z1563,(R (R (R Z5402 u26 26) u90 90) u112 112),Z1563,Z1563⟩,⟨(R u109 Z2441 109),(R Z6816 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3547,(R Z7750 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R Z5014 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5589 u107 107),Z1758,Z1758⟩,⟨Z2682,Z6978,Z2682,Z2682⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R Z5189 u84 84) u117 117),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7266,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4478 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R (R Z5335 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,Z6618,Z2254,Z2254⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z514,(R Z4862 u76 76),Z514,Z514⟩,⟨(R Z1601 u91 91),(R (R Z5436 u91 91) u112 112),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2542 121),Z6852,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7798,Z3613,Z3613⟩⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨(R Z1813 u107 107),Z5652,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),Z7083,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4255 u26 26) u90 90) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R Z5211 u91 91) u102 102),Z1106,Z1106⟩,⟨Z2052,(R Z5865 u117 117),Z2052,Z2052⟩,⟨(R (R Z3118 u116 116) u128 128),Z7286,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4614 u107 107),Z334,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2323 109),Z6737,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3428,(R Z7630 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4917 u84 84) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1646 80),(R Z5468 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2611,Z6885,Z2611,Z2611⟩,Z3649⟩,⟨⟨(R u65 Z849 65),(R (R Z5096 u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5678 u107 107),Z1829,Z1829⟩,⟨(R u120 Z2858 120),(R Z7128 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5137 u84 84),Z938,Z938⟩,⟨(R Z1865 u116 116),(R (R Z5733 u102 102) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2943 57),Z7208,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4292 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5279 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z6226 u116 116),Z2173,Z2173⟩,⟨(R Z3232 u64 64),(R Z7512 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R (R Z5380 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6796 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3505,(R Z7734 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z689 80),(R Z4960 u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1726,(R Z5542 u107 107),Z1726,Z1726⟩,⟨(R Z2662 u116 116),Z6913,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5163 u84 84) u107 107),Z983,Z983⟩,⟨Z1943,(R Z5759 u107 107),Z1943,Z1943⟩,⟨(R (R u121 Z2964 121) u125 125),Z7234,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4334 u91 91) u107 107),Z287,Z287⟩,⟨Z1182,(R (R (R (R Z5320 u26 26) u90 90) u91 91) u112 112),Z1182,Z1182⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨Z3326,(R Z7562 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4838 u76 76) u102 102),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1571,(R (R Z5407 u26 26) u90 90),Z1571,Z1571⟩,⟨(R Z2475 u64 64),Z6832,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,(R Z7755 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5040 u112 112),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1763 u102 102),(R Z5603 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2690,(R Z6996 u28 28),Z2690,Z2690⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4131 u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R Z5195 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5806 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7273,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4519 u102 102) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5340 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z6694 u116 116),Z2259,Z2259⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5444 u91 91),Z1606,Z1606⟩,⟨Z2560,(R Z6861 u116 116),Z2560,Z2560⟩,⟨Z3617,(R Z7810 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨(R Z1817 u107 107),(R Z5657 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7093 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z5247 u102 102),Z1113,Z1113⟩,⟨(R u120 Z2075 120),Z6014,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7308,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4666 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1461,Z1461⟩,⟨(R u109 Z2332 109),Z6743,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3441,(R Z7648 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u109 Z632 109),Z4925,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1663 1),(R (R Z5488 u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6890,Z2620,Z2620⟩,Z3665⟩,⟨⟨(R u65 Z856 65),(R (R Z5111 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5691 u112 112),Z1833,Z1833⟩,⟨(R u120 Z2907 120),(R Z7133 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5143 u84 84) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1870 u116 116),(R Z5738 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2947 57),(R Z7213 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R Z6409 u28 28),Z2185,Z2185⟩,⟨Z3255,(R Z7520 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,Z6802,Z2407,Z2407⟩,⟨Z3519,(R Z7738 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z693 80),Z5000,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1736,(R Z5566 u112 112),Z1736,Z1736⟩,⟨Z2668,(R Z6949 u28 28),Z2668,Z2668⟩,Z3722⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z35,Z35⟩,⟨Z1023,(R (R Z5176 u84 84) u112 112),Z1023,Z1023⟩,⟨Z1950,(R (R Z5770 u112 112) u117 117),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7246 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4364 u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1205 u56 56),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2246,(R Z6554 u28 28),Z2246,Z2246⟩,⟨Z3341,Z7583,Z3341,Z3341⟩⟩,⟨⟨(R Z488 u76 76),(R Z4843 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1581,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1581,Z1581⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6837 u116 116),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3589,(R (R Z7764 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5613 u117 117),Z1773,Z1773⟩,⟨Z2735,(R Z7025 u116 116),Z2735,Z2735⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4163 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5841 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z7278,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4564 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5345 u26 26) u90 90) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2264,Z6717,Z2264,Z2264⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨Z555,(R (R Z4887 u76 76) u112 112),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5453 u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2582,(R Z6867 u116 116),Z2582,Z2582⟩,⟨Z3632,Z7827,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5663 u107 107),Z1821,Z1821⟩,⟨Z2836,Z7103,Z2836,Z2836⟩,Z3821⟩⟩,⟨⟨⟨Z158,(R (R (R Z4269 u26 26) u90 90) u102 102),Z158,Z158⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6047,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z3181 62),Z7349,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6750,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3447,(R Z7688 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4940 u26 26) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1689 65),(R Z5501 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6894,Z2635,Z2635⟩,Z3674⟩,⟨⟨Z887,(R Z5117 u84 84),Z887,Z887⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7150 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z5148 u84 84) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1897 u45 45),(R (R Z5743 u102 102) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2952 121),Z7222,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5309 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6434,Z2194,Z2194⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7525 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4799 u76 76) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R (R Z5397 u26 26) u90 90) u112 112),Z1554,Z1554⟩,⟨Z2418,Z6811,Z2418,Z2418⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z5006 u102 102),Z705,Z705⟩,⟨Z1746,(R Z5577 u117 117),Z1746,Z1746⟩,⟨Z2675,(R Z6961 u28 28),Z2675,Z2675⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5182 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5782,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z7254 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4388 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2250,Z6590,Z2250,Z2250⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4852 u76 76) u102 102) u112 112),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,(R (R Z5424 u91 91) u112 112),Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R Z6843 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z7772,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z751 71),(R Z5071 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5636 u112 112),Z1790,Z1790⟩,⟨Z2744,Z7048,Z2744,Z2744⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4191 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7282,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4576 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R (R Z5350 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6727,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3422,(R Z7625 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R (R Z5459 u91 91) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2605,(R Z6879 u116 116),Z2605,Z2605⟩,⟨Z3642,(R Z7844 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5090 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R (R Z5673 u107 107) u112 112),Z1825,Z1825⟩,⟨(R Z2850 u56 56),Z7114,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨Z163,(R (R Z4275 u26 26) u90 90),Z163,Z163⟩,⟨Z1126,(R Z5263 u102 102),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6081,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3205 126),Z7492,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4762 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1485,Z1485⟩,⟨Z2348,Z6757,Z2348,Z2348⟩,⟨Z3455,Z7705,Z3455,Z3455⟩⟩,⟨⟨Z657,(R (R (R Z4945 u26 26) u90 90) u112 112),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5515,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩,Z3690⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5127 u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z5707,Z1848,Z1848⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7165 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31560 ok31560)
