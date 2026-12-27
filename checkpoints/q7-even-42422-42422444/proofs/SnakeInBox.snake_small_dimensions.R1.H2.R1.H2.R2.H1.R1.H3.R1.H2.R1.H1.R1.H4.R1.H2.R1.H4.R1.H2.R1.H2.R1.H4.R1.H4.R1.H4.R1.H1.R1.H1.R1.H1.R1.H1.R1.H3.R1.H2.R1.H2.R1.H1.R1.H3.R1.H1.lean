import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17906 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 666609712812425228) (lf 548869) (lf 548869)) (lf 7010591510958326464662) (lf 13134604257418382426180) (lf 126454307012636)) (node (node (lf 10403111059) (lf 7305658333195195957270) (lf 10403111059) (lf 10403111059)) (lf 15235375299) (lf 2007251) (lf 9371810780636921724982)) (node (node (lf 6375858207) (lf 8191327236412815376420) (lf 6375858207) (lf 6375858207)) (lf 15101206735) (lf 3285391) (lf 134700509380616)) (node (node (lf 103915460059301) (lf 7674737355146901635140) (lf 103915460059301) (lf 103915460059301)) (lf 999920078253867162) (lf 3424599) (lf 81366008102920))) (node (node (node (lf 11074117765) (lf 828747003226963980) (lf 11074117765) (lf 11074117765)) (lf 12953559197) (lf 16577847527) (lf 116559775957036)) (node (node (lf 12282159251) (lf 828753601236353050) (lf 12282159251) (lf 12282159251)) (lf 126457663250626) (lf 8523817079) (lf 125357211287616)) (node (node (lf 2617548835) (lf 7969876236634862157862) (lf 2617548835) (lf 2617548835)) (lf 119311307530437) (lf 3227927) (lf 1103490769752735756)) (node (lf 4228243499) (lf 14832803997) (lf 3424615) (lf 12348293128))) (node (node (node (lf 647185) (lf 882806691430170636) (lf 647185) (lf 647185)) (lf 140200551833759) (lf 15973761194) (lf 116561118134336)) (node (node (lf 981871590655615122) (lf 107764488110112) (lf 981871590655615122) (lf 981871590655615122)) (lf 1477229061658427400) (lf 1144050661371723958) (lf 119860995244116)) (node (node (lf 94569074278532) (lf 7305793455477668479024) (lf 94569074278532) (lf 94569074278532)) (lf 12618104422856315781190) (lf 3522857) (lf 1103503965637296166)) (node (lf 3288719405) (lf 140202699612319) (lf 3219847) (lf 936839987327189000))) (node (node (node (lf 3288473609) (lf 936830091722489876) (lf 3288473609) (lf 3288473609)) (lf 869299194305118384) (lf 17114718383) (lf 139652204838996)) (node (node (lf 121506572181645) (lf 828759099465662500) (lf 121506572181645) (lf 121506572181645)) (lf 6375989319) (lf 2089087) (lf 8412724220483030745172)) (node (node (lf 3288637449) (lf 972885284000301124) (lf 3288637449) (lf 3288637449)) (lf 16711950553) (lf 3375425) (lf 1103503967650562116)) (node (lf 34638307581975) (lf 123709890961617) (lf 136349911810076) (lf 882809985133166600)))) (node (node (node (node (lf 1597573) (lf 6493920523659648335884) (lf 1597573) (lf 1597573)) (lf 9076653869361651826838) (lf 15369789637) (lf 8265123215508996046876)) (node (node (lf 14161240211) (lf 8781532967083465801750) (lf 14161240211) (lf 14161240211)) (lf 125908377182403) (lf 2023603) (lf 9371900852629469298742)) (node (node (lf 12819095703) (lf 7969786164642314584102) (lf 12819095703) (lf 12819095703)) (lf 696403) (lf 3547567) (lf 134701583253512)) (node (node (lf 103915460010125) (lf 7969930296323065118788) (lf 103915460010125) (lf 103915460010125)) (lf 1810525) (lf 3318163) (lf 693636807732150280))) (node (node (node (lf 13221798021) (lf 7969687071156861091852) (lf 13221798021) (lf 13221798021)) (lf 4362592311) (lf 16577781927) (lf 9150593961442522431532)) (node (node (lf 14564139159) (lf 8781442897289941483546) (lf 14564139159) (lf 14564139159)) (lf 5436399685) (lf 8523800679) (lf 8265096213702441074752)) (node (node (lf 11476967587) (lf 7969930279830390702118) (lf 11476967587) (lf 11476967587)) (lf 121510599237829) (lf 3195163) (lf 1103489670912180246)) (node (lf 7449600047) (lf 53332690034767) (lf 3309935) (lf 118753161641992))) (node (node (node (lf 1433745) (lf 6051225691885624573972) (lf 1433745) (lf 1433745)) (lf 1144019871287591070) (lf 7315693613) (lf 136352327729216)) (node (node (lf 1286173) (lf 936856480001851424) (lf 1286173) (lf 1286173)) (lf 13893198019) (lf 1693419988264583256) (lf 139652204838996)) (node (node (lf 1026915284114751620) (lf 7969885249331675054128) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 729173) (lf 3326251) (lf 134702523875376)) (node (lf 11879702701) (lf 9371954918371161129118) (lf 3473789) (lf 882802288551657480))) (node (node (node (lf 11879456909) (lf 7674728321559367811092) (lf 11879456909) (lf 11879456909)) (lf 106115490054320) (lf 17114718383) (lf 125359358771296)) (node (node (lf 990895282651873420) (lf 855785095276511268) (lf 990895282651873420) (lf 990895282651873420)) (lf 14027448519) (lf 1720444884563509310) (lf 9150593986731289870426)) (node (node (lf 11745468587) (lf 972886383511928902) (lf 11745468587) (lf 11745468587)) (lf 12765570287955625001034) (lf 3457353) (lf 1103512763877933126)) (node (lf 101717107957927) (lf 123709958062288) (lf 9371765730346996776988) (lf 891820483057057800)))) (node (node (node (node (lf 106663500726404) (lf 7305577262904345001996) (lf 106663500726404) (lf 106663500726404)) (lf 16711622839) (lf 1892455) (lf 100067101294636)) (node (node (lf 117108525670547) (lf 747682203089240090) (lf 117108525670547) (lf 117108525670547)) (lf 125357547602052) (lf 1108019663920054450) (lf 9371954895824997842998)) (node (node (lf 53328528777233) (lf 909828290939273254) (lf 53328528777233) (lf 53328528777233)) (lf 14295916739) (lf 3326221) (lf 134703328296968)) (node (node (lf 846771849111306380) (lf 7969930297422576746566) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510321749) (lf 3490145) (lf 792716001010696200))) (node (node (node (lf 1206988891270283277) (lf 882782497342226444) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 69823350956063) (lf 2040039) (lf 1490998)) (node (node (lf 118759605059732) (lf 936849887898239002) (lf 118759605059732) (lf 118759605059732)) (lf 5436399625) (lf 7986798647) (lf 9371927879724791709760)) (node (node (lf 12013854883) (lf 855785096081817648) (lf 12013854883) (lf 12013854883)) (lf 9003002018649834406084) (lf 3178785) (lf 1103489671851704356)) (node (lf 16040468655) (lf 8523604059) (lf 3375481) (lf 882795691481792520))) (node (node (node (lf 1695919) (lf 7305604288900155785236) (lf 1695919) (lf 1695919)) (lf 35738356162593) (lf 13503584176538181550126) (lf 1835104)) (node (node (lf 18143888187405) (lf 1071965570347876384) (lf 18143888187405) (lf 18143888187405)) (lf 1695823) (lf 16711884985) (lf 125359358771296)) (node (node (lf 100067236438178) (lf 909831590682116158) (lf 100067236438178) (lf 100067236438178)) (lf 991321) (lf 3359031) (lf 1103503966308384816)) (node (lf 11879686289) (lf 53332689952801) (lf 3441023) (lf 104465953177608))) (node (node (node (lf 1204243) (lf 7010456384819777716246) (lf 1204243) (lf 1204243)) (lf 13356277955) (lf 1958065) (lf 139653412798566)) (node (node (lf 2214846487) (lf 972878685588357156) (lf 2214846487) (lf 2214846487)) (lf 14966972619) (lf 140204310257855) (lf 8486529217773582450784)) (node (node (lf 1417261) (lf 999913478834339920) (lf 1417261) (lf 1417261)) (lf 122610379350219) (lf 3293515) (lf 693631310173929480)) (node (lf 135802505339063) (lf 15504023779) (lf 8412580074508629049372) (lf 936857579513495560)))) (node (node (node (node (lf 1409392645) (lf 8191020978444014092300) (lf 1409392645) (lf 1409392645)) (lf 172627486720042) (lf 13208400238163494748198) (lf 136350985551916)) (node (node (lf 954848892909928580) (lf 891797393312579610) (lf 954848892909928580) (lf 954848892909928580)) (lf 1630279) (lf 2040053) (lf 9371981917422762115126)) (node (node (lf 10625756950164884652048) (lf 1071957877524906022) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 981901281160872082) (lf 3260687) (lf 134705073340424)) (node (node (lf 3288719399) (lf 8191327260602071187536) (lf 3288719399) (lf 3288719399)) (lf 14832853205) (lf 3424613) (lf 1071939182068416520))) (node (node (node (lf 94567664820356) (lf 828753600296828940) (lf 94567664820356) (lf 94567664820356)) (lf 140200686117047) (lf 16040878251) (lf 126456051843126)) (node (node (lf 6107144219) (lf 101166210138144) (lf 6107144219) (lf 6107144219)) (lf 5973254153) (lf 16712130743) (lf 9371972915721065496640)) (node (node (lf 1351717) (lf 972878686393663536) (lf 1351717) (lf 1351717)) (lf 9003002018649834291348) (lf 3293473) (lf 134702523793446)) (node (lf 12819226791) (lf 123710025195679) (lf 3473785) (lf 101166210138120))) (node (node (node (lf 2214731789) (lf 747678904554356756) (lf 2214731789) (lf 2214731789)) (lf 106115691421881) (lf 1958095) (lf 2080894)) (node (node (lf 121506572230805) (lf 7305658340891777351716) (lf 121506572230805) (lf 121506572230805)) (lf 7449747535) (lf 2007261) (lf 139653278580836)) (node (node (lf 1035927981531652258) (lf 1071961177267748926) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8120967257) (lf 3391803) (lf 134704134553680)) (node (lf 12282388643) (lf 12986944727638820388896) (lf 1277980) (lf 114361557975048))) (node (node (node (lf 10134659219) (lf 6125057705276382412822) (lf 10134659219) (lf 10134659219)) (lf 13624729795) (lf 811091) (lf 8265006136212335362102)) (node (node (lf 4228112411) (lf 7674737337554715590692) (lf 4228112411) (lf 4228112411)) (lf 16040845519) (lf 140204243140798) (lf 9372063008604333998182)) (node (node (lf 59926672416781) (lf 7969876249829001691198) (lf 59926672416781) (lf 59926672416781)) (lf 122610245066955) (lf 3391829) (lf 891789696731021320)) (node (lf 105015642841255) (lf 1892579) (lf 116558702215196) (lf 999913472794427400))))) (node (node (node (node (node (lf 286739) (lf 6051198665889813790732) (lf 286739) (lf 286739)) (lf 9076653869361651925158) (lf 13134604257418382426148) (lf 136349911810076)) (node (node (lf 12013723795) (lf 8191210135125922136086) (lf 12013723795) (lf 12013723795)) (lf 8338874188302428700867) (lf 2007219) (lf 116560447045686)) (node (node (lf 10671579287) (lf 828755801064947750) (lf 10671579287) (lf 10671579287)) (lf 15101206673) (lf 3318163) (lf 16441933832)) (node (node (lf 95119232770189) (lf 7969885260326791331908) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253801626) (lf 3391835) (lf 882786895388639240))) (node (node (node (lf 13221601413) (lf 7231817308207136849932) (lf 13221601413) (lf 13221601413)) (lf 12684992669) (lf 16040911047) (lf 123156845821996)) (node (node (lf 12282224791) (lf 7305658335394219212826) (lf 12282224791) (lf 12282224791)) (lf 15436669122) (lf 8121147495) (lf 126456722931776)) (node (node (lf 2885984291) (lf 7674737338654227218470) (lf 2885984291) (lf 2885984291)) (lf 121510330785989) (lf 3277079) (lf 1103473178103300116)) (node (lf 7449468971) (lf 1008927827197329564) (lf 3457383) (lf 107756703186952))) (node (node (node (lf 647199) (lf 891813890684928012) (lf 647199) (lf 647199)) (lf 864796144030826654) (lf 15973564586) (lf 119859653066816)) (node (node (lf 119857371906203) (lf 108863999754272) (lf 119857371906203) (lf 119857371906203)) (lf 1663051) (lf 2039929) (lf 123159530176596)) (node (node (lf 125355869642914) (lf 7674728336952530599984) (lf 125355869642914) (lf 125355869642914)) (lf 12618104422856315781142) (lf 3195179) (lf 1103512761730449446)) (node (lf 4362477615) (lf 1144037465621479630) (lf 3391869) (lf 972868784883023880))) (node (node (node (lf 3288604689) (lf 972858889278324756) (lf 3288604689) (lf 3288604689)) (lf 106115624304824) (lf 17114718439) (lf 126458467762266)) (node (node (lf 846763051944411276) (lf 7231916400593078714404) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449731143) (lf 69826438225983) (lf 9150593983432754987092)) (node (node (lf 162730942447652) (lf 999906881764573252) (lf 162730942447652) (lf 162730942447652)) (lf 136354476007636) (lf 3440961) (lf 1103496271203270726)) (node (lf 11437512784544503578662) (lf 1013431976714764496) (lf 139648446742556) (lf 891817184522125320)))) (node (node (node (node (lf 1335443) (lf 828743704692031500) (lf 1335443) (lf 1335443)) (lf 9076653868811560468630) (lf 15369789605) (lf 9150566931048665137180)) (node (node (lf 7748434236364146507923) (lf 7674737329858134196246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377182341) (lf 1859795) (lf 9150566945342316298294)) (node (node (lf 14966579351) (lf 855785095410728998) (lf 14966579351) (lf 14966579351)) (lf 6107603027) (lf 3178765) (lf 134701985955848)) (node (node (lf 846773498580123812) (lf 8191291225207982391364) (lf 846773498580123812) (lf 846773498580123812)) (lf 6510321755) (lf 3375457) (lf 82465519747080))) (node (node (node (lf 9887652997286160605188) (lf 738667307118886924) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4362592303) (lf 15503777959) (lf 9371954890327439704108)) (node (node (lf 14564139157) (lf 855785094605422618) (lf 14564139157) (lf 14564139157)) (lf 5973270597) (lf 1040503) (lf 9371900858127027437632)) (node (node (lf 12013838499) (lf 8191327237512327004198) (lf 12013838499) (lf 12013838499)) (lf 121510599237781) (lf 3277083) (lf 134701314785312)) (node (lf 11879702699) (lf 69825498701915) (lf 3342703) (lf 130849265942536))) (node (node (node (lf 1695889) (lf 6125012668180596998164) (lf 1695889) (lf 1695889)) (lf 9371810785588483047582) (lf 1957999) (lf 139650862661696)) (node (node (lf 18143888236565) (lf 1071964470836232224) (lf 18143888236565) (lf 18143888236565)) (lf 14698537163) (lf 206716307144792) (lf 125358956118106)) (node (node (lf 125355869642884) (lf 8191246178216592326704) (lf 125355869642884) (lf 125355869642884)) (lf 8120901717) (lf 3211569) (lf 1103489672657010736)) (node (lf 12953460911) (lf 1144037465621381278) (lf 3359103) (lf 891809487940616200))) (node (node (node (lf 14026940557) (lf 7674737328758622568468) (lf 14026940557) (lf 14026940557)) (lf 1597507) (lf 140203773452495) (lf 136354475212896)) (node (node (lf 990895282651824268) (lf 882806693040783396) (lf 990895282651824268) (lf 990895282651824268)) (lf 14966989007) (lf 1720444884026638398) (lf 9371972930014716657754)) (node (node (lf 11611234467) (lf 999907981276201030) (lf 11611234467) (lf 11611234467)) (lf 12765570287955625000986) (lf 3490121) (lf 1103512764146368586)) (node (lf 101717107957911) (lf 123709823844560) (lf 105563585773596) (lf 936856480001851400)))) (node (node (node (node (lf 1089541) (lf 7453151215494289850380) (lf 1089541) (lf 1089541)) (lf 16711688377) (lf 61029808136231) (lf 105564659515436)) (node (node (lf 10537312389) (lf 101165404782618) (lf 10537312389) (lf 10537312389)) (lf 1026937276495052932) (lf 991349) (lf 8486529194683838267446)) (node (node (lf 53330676293661) (lf 936849888703545382) (lf 53330676293661) (lf 53330676293661)) (lf 14295916691) (lf 3162383) (lf 134703462531080)) (node (node (lf 846773498580074636) (lf 8191291226307494019142) (lf 846773498580074636) (lf 846773498580074636)) (lf 6510321693) (lf 3514795) (lf 882787994900283400))) (node (node (node (lf 95118293082253) (lf 891789696731185164) (lf 95118293082253) (lf 95118293082253)) (lf 8523341879) (lf 2040037) (lf 116560447045686)) (node (node (lf 14497022102) (lf 999900282681540634) (lf 14497022102) (lf 14497022102)) (lf 5973270537) (lf 974903) (lf 8486511185782886891584)) (node (node (lf 15235080355) (lf 882806693846089776) (lf 15235080355) (lf 15235080355)) (lf 9003002018649834406036) (lf 3211553) (lf 1103490771363348516)) (node (lf 11745452199) (lf 105785658228184424664121374) (lf 3408249) (lf 891802890870751240))) (node (node (node (lf 113261375897744) (lf 7674539170375017906196) (lf 113261375897744) (lf 113261375897744)) (lf 175926223028272) (lf 13503584176538181550126) (lf 1867876)) (node (node (lf 10478164982626875817996) (lf 999917870841004064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 5436465227) (lf 1121531563521802424) (lf 136354475212896)) (node (node (lf 126455515504802) (lf 936853188446388286) (lf 126455515504802) (lf 126455515504802)) (lf 6510288981) (lf 3473719) (lf 1103512762401538096)) (node (lf 12953460881) (lf 53332287299617) (lf 3539327) (lf 107764488110088))) (node (node (node (lf 1543675923) (lf 8191048005539336503318) (lf 1543675923) (lf 1543675923)) (lf 13624713411) (lf 1712305) (lf 139654620758136)) (node (node (lf 4228128799) (lf 999900283352629284) (lf 4228128799) (lf 4228128799)) (lf 16040714443) (lf 140203773386943) (lf 9371972933313251541088)) (node (node (lf 26941055131685) (lf 999917876880851032) (lf 26941055131685) (lf 26941055131685)) (lf 122610379350171) (lf 3342667) (lf 76967961526280)) (node (lf 101717107859607) (lf 1876195) (lf 8486367050803601473564) (lf 972886377069330440)))) (node (node (node (node (lf 4630618117) (lf 8781316788803793485836) (lf 4630618117) (lf 4630618117)) (lf 172627486720026) (lf 16040911075) (lf 139649520484396)) (node (node (lf 1237015) (lf 936833390257373210) (lf 1237015) (lf 1237015)) (lf 581699) (lf 2007269) (lf 9372062982216054931510)) (node (node (lf 10625756967207516225564) (lf 7969849215037097885734) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 102762974726248130400632900) (lf 3293455) (lf 134706147213320)) (node (lf 4228259887) (lf 14832853149) (lf 3457381) (lf 84664543035400))) (node (node (node (lf 94568470126724) (lf 7969741114352389636108) (lf 94568470126724) (lf 94568470126724)) (lf 140200686117039) (lf 16040681643) (lf 136351656640566)) (node (node (lf 10404368998033204142098) (lf 891803990382395424) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 5973352457) (lf 17114783975) (lf 9150620994035402981440)) (node (node (lf 6778363941) (lf 999900284157935664) (lf 6778363941) (lf 6778363941)) (lf 6376071239) (lf 3211559) (lf 1103489671985922086)) (node (lf 16040452263) (lf 140202833862863) (lf 3506553) (lf 855775192826560520))) (node (node (node (lf 3288473613) (lf 101165002129428) (lf 3288473613) (lf 3288473613)) (lf 106115691421873) (lf 1958063) (lf 123159530176596)) (node (node (lf 103914386186381) (lf 7969741127546529169444) (lf 103914386186381) (lf 103914386186381)) (lf 5302214727) (lf 2007229) (lf 136354877866086)) (node (node (lf 3288653861) (lf 891820490707484740) (lf 3288653861) (lf 3288653861)) (lf 136904298930389) (lf 3440955) (lf 1103490773510832196)) (node (lf 12282388627) (lf 123710025212121) (lf 116558702215196) (lf 118759604551688))) (node (node (node (lf 10403094675) (lf 6493992586751244533782) (lf 10403094675) (lf 10403094675)) (lf 14161600707) (lf 811059) (lf 8412580088802280210486)) (node (node (lf 6375596059) (lf 7969885242734605287460) (lf 6375596059) (lf 6375596059)) (lf 1712209) (lf 140203706269886) (lf 134699569741832)) (node (node (lf 97318390292645) (lf 7674737351848366751806) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066907) (lf 3473749) (lf 936825693675814920)) (node (lf 105015642841239) (lf 1859779) (lf 119857237147676) (lf 999917870841004040))))) (node (node (node (node (node (lf 1204357) (lf 6124985642184786214924) (lf 1204357) (lf 1204357)) (lf 9076653869361651925142) (lf 13134604253569890156580) (lf 139648446742556)) (node (node (lf 14161207443) (lf 7305793441184017317910) (lf 14161207443) (lf 14161207443)) (lf 1613893) (lf 2023651) (lf 125356540198966)) (node (node (lf 12819095707) (lf 828759099599880230) (lf 12819095707) (lf 12819095707)) (lf 123159329751184) (lf 3449251) (lf 134701180551176)) (node (node (lf 103915460059277) (lf 8191246189211708604484) (lf 103915460059277) (lf 103915460059277)) (lf 990912328639266970) (lf 3440987) (lf 891794094777597960))) (node (node (node (lf 11074183301) (lf 7305604284502109274124) (lf 11074183301) (lf 11074183301)) (lf 105565801250972) (lf 16040911015) (lf 139649520484396)) (node (node (lf 100066162565266) (lf 8781397861293667696666) (lf 100066162565266) (lf 100066162565266)) (lf 15436726471) (lf 991351) (lf 136352327729216)) (node (node (lf 2886000675) (lf 7969885243834116915238) (lf 2886000675) (lf 2886000675)) (lf 121510330785941) (lf 3293463) (lf 1103490770289606676)) (node (lf 4228243495) (lf 1826911) (lf 3260783) (lf 108856349032456))) (node (node (node (lf 1216014783430770704) (lf 7969876222341210996748) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1144019871287656622) (lf 15168258218) (lf 125357211287616)) (node (node (lf 119857237680274) (lf 114361557975072) (lf 119857237680274) (lf 119857237680274)) (lf 181424653688898) (lf 1693419988264583256) (lf 125358553464916)) (node (node (lf 1026915284114751620) (lf 7969876242132420296752) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1777753) (lf 3260715) (lf 1103478677137915946)) (node (lf 4362477613) (lf 1008928926708908190) (lf 3416479) (lf 101166478606344))) (node (node (node (lf 5436088337) (lf 828753600833699860) (lf 5436088337) (lf 5436088337)) (lf 106115624304816) (lf 16040911055) (lf 136354072559706)) (node (node (lf 990878240020267148) (lf 7305703376888051138596) (lf 990878240020267148) (lf 990878240020267148)) (lf 7449862223) (lf 1720444884563640414) (lf 9150611997831264501844)) (node (node (lf 1400875) (lf 909835988728627270) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3522881) (lf 1103500669249847366)) (node (lf 11437512784544503578646) (lf 123709958095064) (lf 7084369465202851627036) (lf 936853181466918920)))) (node (node (node (node (lf 1597587) (lf 7010429357724455305228) (lf 1597587) (lf 1597587)) (lf 12953526455) (lf 15369543845) (lf 9371954881531346681884)) (node (node (lf 1220629) (lf 8781541974282720559126) (lf 1220629) (lf 1220629)) (lf 125358554259650) (lf 1859763) (lf 9371927874227233570870)) (node (node (lf 14966841503) (lf 882806693175001126) (lf 14966841503) (lf 14966841503)) (lf 745555) (lf 3195149) (lf 16443179016)) (node (node (lf 792728653582860428) (lf 7674755370644922777670) (lf 792728653582860428) (lf 792728653582860428)) (lf 6241869909) (lf 3408225) (lf 738672804676943880))) (node (node (node (lf 1206980094371930116) (lf 747674506507845644) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 8523358271) (lf 9076870067985174806694) (lf 9372062976718496792620)) (node (node (lf 12349259924) (lf 882806692369694746) (lf 12349259924) (lf 12349259924)) (lf 4765294601) (lf 8523800631) (lf 8265123235300205346880)) (node (node (lf 15235063971) (lf 828759099868315690) (lf 15235063971) (lf 15235063971)) (lf 119311307415701) (lf 3326235) (lf 134701985955872)) (node (lf 11879702695) (lf 53332690034719) (lf 3482023) (lf 747687700647411720))) (node (node (node (lf 1433759) (lf 828747003763834900) (lf 1433759) (lf 1433759)) (lf 1144019320927797406) (lf 1648378493358686254) (lf 1736788)) (node (node (lf 18143888236557) (lf 936857579513495584) (lf 18143888236557) (lf 18143888236557)) (lf 14698504387) (lf 16712130777) (lf 136354072559706)) (node (node (lf 6912663591) (lf 882809992917844030) (lf 6912663591) (lf 6912663591)) (lf 794713) (lf 3260721) (lf 1103490772168654896)) (node (lf 106114751766673) (lf 1144036915530023070) (lf 3383707) (lf 936845484885409800))) (node (node (node (lf 14027202705) (lf 7969930269934786052116) (lf 14027202705) (lf 14027202705)) (lf 5033730115) (lf 140203773452463) (lf 126459138850916)) (node (node (lf 1302559) (lf 891813892295540772) (lf 1302559) (lf 1302559)) (lf 16040730831) (lf 140204310388959) (lf 9150621008329054142554)) (node (node (lf 11745452195) (lf 936859785516154954) (lf 11745452195) (lf 11745452195)) (lf 12765570287955624935450) (lf 3162443) (lf 1103500669920936016)) (node (lf 105015777091751) (lf 1859683) (lf 7822284264148849655836) (lf 972885277557686280)))) (node (node (node (node (lf 872488965) (lf 7674512144379207122956) (lf 872488965) (lf 872488965)) (lf 136352328261814) (lf 13208400242012121219142) (lf 1409068)) (node (node (lf 14295474325) (lf 855768595756744730) (lf 14295474325) (lf 14295474325)) (lf 1026937276495052932) (lf 958565) (lf 9371972910223507357750)) (node (node (lf 53330676293649) (lf 972878685722574886) (lf 53330676293649) (lf 53330676293649)) (lf 14698569923) (lf 3211535) (lf 134704133701640)) (node (node (lf 1433647) (lf 8191327255104513048646) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3375461) (lf 891795194289242120))) (node (node (node (lf 95118293049477) (lf 936825693675978764) (lf 95118293049477) (lf 95118293049477)) (lf 106115691372719) (lf 16644882660) (lf 119858981978166)) (node (node (lf 14497022100) (lf 8191210137324945391642) (lf 14497022100) (lf 14497022100)) (lf 5973352517) (lf 17114800375) (lf 9150593972437638709312)) (node (node (lf 12013887651) (lf 891813893100847152) (lf 12013887651) (lf 12013887651)) (lf 9002984002601856041108) (lf 3244321) (lf 1103496268921569316)) (node (lf 12819226795) (lf 123710025195727) (lf 3424633) (lf 972867685371379720))) (node (node (node (lf 1187857) (lf 7969687075554907602964) (lf 1187857) (lf 1187857)) (lf 175926223028256) (lf 1958119) (lf 1884262)) (node (node (lf 86322065875085) (lf 828753601907441700) (lf 86322065875085) (lf 86322065875085)) (lf 5436465223) (lf 893021) (lf 139653010145376)) (node (node (lf 126456052375714) (lf 972881985465417790) (lf 126456052375714) (lf 126456052375714)) (lf 66526963769429) (lf 3522871) (lf 134703329247300)) (node (lf 864788446912544912) (lf 12986944728738600517712) (lf 94568469331996) (lf 108863999754248))) (node (node (node (lf 1812111379) (lf 855766396733489174) (lf 1812111379) (lf 1812111379)) (lf 14161584323) (lf 15973613744) (lf 105565330604086)) (node (node (lf 6375612447) (lf 1071957877390688292) (lf 6375612447) (lf 6375612447)) (lf 14966972615) (lf 140204243271902) (lf 9150621011627589025888)) (node (node (lf 26941055131661) (lf 7305793463174249873470) (lf 26941055131661) (lf 26941055131661)) (lf 121510733439179) (lf 3178833) (lf 101164465094664)) (node (lf 135802102669479) (lf 15369789635) (lf 9150449837458353291292) (lf 999907975236206600)))) (node (node (node (node (lf 4630683653) (lf 6051225687487578062860) (lf 4630683653) (lf 4630683653)) (lf 172627486654490) (lf 15504007367) (lf 100067101294636)) (node (node (lf 1252030385236402194) (lf 972862187813208090) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 843847) (lf 2007253) (lf 116561118134336)) (node (node (lf 10625756967207516225552) (lf 7305793449980110340134) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 102762974726248130400632852) (lf 3326223) (lf 1103463281961631756)) (node (lf 7449485359) (lf 15101305045) (lf 3539301) (lf 101165404733448))) (node (node (node (lf 253969) (lf 7969786150348663422988) (lf 253969) (lf 253969)) (lf 140200686117023) (lf 15235375275) (lf 139650191573046)) (node (node (lf 120407194837147) (lf 101166881308704) (lf 120407194837147) (lf 120407194837147)) (lf 1477229061658427460) (lf 17114783927) (lf 9371981922920320254016)) (node (node (lf 125905692565667) (lf 1071957878195994672) (lf 125905692565667) (lf 125905692565667)) (lf 5973270551) (lf 3227943) (lf 1103496269055787046)) (node (lf 16040583343) (lf 140202833862815) (lf 3539321) (lf 882796790993436680))) (node (node (node (lf 5435957261) (lf 882786895388737556) (lf 5435957261) (lf 5435957261)) (lf 106115691389105) (lf 17114718439) (lf 125358553464916)) (node (node (lf 121506572230797) (lf 8191102056431446442020) (lf 121506572230797) (lf 121506572230797)) (lf 6375989323) (lf 1810621) (lf 139653412798566)) (node (node (lf 2617548809) (lf 909834889216999492) (lf 2617548809) (lf 2617548809)) (lf 15101272277) (lf 3522875) (lf 1103496271069052996)) (node (lf 100067571941522) (lf 123710025212113) (lf 125354795368476) (lf 122058139484168))) (node (node (node (lf 12013707411) (lf 6494001593950499291158) (lf 12013707411) (lf 12013707411)) (lf 15235342531) (lf 2023669) (lf 8486367065097252634678)) (node (node (lf 4228112407) (lf 8191246171619522560036) (lf 4228112407) (lf 4228112407)) (lf 6510223439) (lf 3187075) (lf 134700106678280)) (node (node (lf 103915728511147) (lf 7969885257028256448574) (lf 103915728511147) (lf 103915728511147)) (lf 122610245001371) (lf 3490133) (lf 972854491231649800)) (node (lf 100617327796375) (lf 1859747) (lf 123155772080156) (lf 5534689831825006821388))))) (node (node (node (node (node (lf 1335429) (lf 6272559594774731063308) (lf 1335429) (lf 1335429)) (lf 9076626847213796245654) (lf 13134604257418382180388) (lf 8486457122796149047324)) (node (node (lf 12013756563) (lf 7674728322658879438870) (lf 12013756563) (lf 12013756563)) (lf 6778691653) (lf 2023635) (lf 136351656640566)) (node (node (lf 14966579355) (lf 7305703377987562766374) (lf 14966579355) (lf 14966579355)) (lf 1728595) (lf 3514795) (lf 134701314785288)) (node (node (lf 103915728511141) (lf 7969903274725300846660) (lf 103915728511141) (lf 103915728511141)) (lf 999919527894007962) (lf 3277151) (lf 936830091722391560))) (node (node (node (lf 13221666949) (lf 7674539165976971395084) (lf 13221666949) (lf 13221666949)) (lf 1564735) (lf 16577781959) (lf 9371927868729675431980)) (node (node (lf 14563860629) (lf 828759098794573850) (lf 14563860629) (lf 14563860629)) (lf 126457663250626) (lf 8121147447) (lf 139650862661696)) (node (node (lf 11208532131) (lf 8191246172719034187814) (lf 11208532131) (lf 11208532131)) (lf 117112149942421) (lf 3162395) (lf 1103473178237517846)) (node (lf 7449468967) (lf 6510338139) (lf 3285391) (lf 114354578259976))) (node (node (node (lf 1302673) (lf 8191327223218675843084) (lf 1302673) (lf 1302673)) (lf 1144019871287656606) (lf 130857051963562) (lf 126456722931776)) (node (node (lf 119857371898002) (lf 891820483057057824) (lf 119857371898002) (lf 119857371898002)) (lf 1486237360290619458) (lf 206716307161204) (lf 136353669906516)) (node (node (lf 125355399856260) (lf 7674737344151785357360) (lf 125355399856260) (lf 125355399856260)) (lf 6510288981) (lf 3309867) (lf 1103512761998884906)) (node (lf 11215908654132681342992) (lf 1144037465621479582) (lf 3441021) (lf 101166881308680))) (node (node (node (lf 5436219409) (lf 936849887495585812) (lf 5436219409) (lf 5436219409)) (lf 106115624272048) (lf 17114718415) (lf 139652607492186)) (node (node (lf 990895282651873428) (lf 7969786163542802956324) (lf 990895282651873428) (lf 990895282651873428)) (lf 14027448523) (lf 1720444884563640382) (lf 8412724223781565628506)) (node (node (lf 1342097980676988962) (lf 936857586492899398) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 52232909840411) (lf 3547567) (lf 1103503967784779846)) (node (lf 105015777091763) (lf 123709958095056) (lf 100066027552796) (lf 972881979022753800)))) (node (node (node (node (lf 1597603) (lf 7231790286609372577804) (lf 1597603) (lf 1597603)) (lf 136902151184567) (lf 1099004218327990436) (lf 9372062967922403770396)) (node (node (lf 14295408787) (lf 738675003700281370) (lf 14295408787) (lf 14295408787)) (lf 116561454579844) (lf 1728691) (lf 8412724203990356328502)) (node (node (lf 999903581552459926) (lf 891813892429758502) (lf 999903581552459926) (lf 999903581552459926)) (lf 14698586323) (lf 3260685) (lf 134702925594632)) (node (node (lf 846773498580123788) (lf 8191264204709729747014) (lf 846773498580123788) (lf 846773498580123788)) (lf 6241869853) (lf 3440993) (lf 747680004065902600))) (node (node (node (lf 1206988890464952324) (lf 101164465258508) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 69823350956087) (lf 1892581) (lf 105565330604086)) (node (node (lf 14496743572) (lf 891813891624452122) (lf 14496743572) (lf 14496743572)) (lf 5973352519) (lf 974951) (lf 9150566950839874437184)) (node (node (lf 11476983971) (lf 999900283755282474) (lf 11476983971) (lf 11476983971)) (lf 121510330671253) (lf 3391773) (lf 134703462531104)) (node (lf 12819243183) (lf 8523620447) (lf 3252619) (lf 101166075904008))) (node (node (node (lf 1695903) (lf 7231817312605183361044) (lf 1695903) (lf 1695903)) (lf 1581121) (lf 1648386740299874350) (lf 1785946)) (node (node (lf 15944730714125) (lf 972886377069330464) (lf 15944730714125) (lf 15944730714125)) (lf 119860593516738) (lf 16712130745) (lf 139652607492186)) (node (node (lf 10847144912193109418018) (lf 891817192172601406) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8120967257) (lf 3309873) (lf 1103500667773452336)) (node (lf 12953460909) (lf 1843297) (lf 3408255) (lf 972874282441244680))) (node (node (node (lf 114361021636748) (lf 693636808134836246) (lf 114361021636748) (lf 114361021636748)) (lf 5033746499) (lf 1958097) (lf 139653278580836)) (node (node (lf 2214846491) (lf 936849888569327652) (lf 2214846491) (lf 2214846491)) (lf 13893198023) (lf 140204310388927) (lf 9372063002007264231514)) (node (node (lf 95669055742114) (lf 972891881070067792) (lf 95669055742114) (lf 95669055742114)) (lf 122610379350227) (lf 3195211) (lf 666609712007053320)) (node (lf 105015777091735) (lf 6913040483) (lf 8265006121918684200988) (lf 999906875724562440)))) (node (node (node (node (lf 1409359877) (lf 7969660049559096819724) (lf 1409359877) (lf 1409359877)) (lf 4228210715) (lf 13208400242012121219110) (lf 123156845821996)) (node (node (lf 14295408773) (lf 882790193923620890) (lf 14295408773) (lf 14295408773)) (lf 125358554259588) (lf 958549) (lf 9150620988537844842550)) (node (node (lf 10625612834976808796176) (lf 999900283486847014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14698569875) (lf 3244303) (lf 134704670638088)) (node (node (lf 3288719403) (lf 8191291228506517274698) (lf 3288719403) (lf 3288719403)) (lf 15101305051) (lf 3391845) (lf 936831191234035720))) (node (node (node (lf 85771571798148) (lf 972854491231813644) (lf 85771571798148) (lf 85771571798148)) (lf 106115691372703) (lf 16040878283) (lf 125356540198966)) (node (node (lf 1269787) (lf 8191327230915257237530) (lf 1269787) (lf 1269787)) (lf 5436383241) (lf 16712130791) (lf 9371954901322555981888)) (node (node (lf 15235113123) (lf 936849889374634032) (lf 15235113123) (lf 15235113123)) (lf 9003002017000365523092) (lf 3277089) (lf 1103478676869480486)) (node (lf 16040452267) (lf 140202833862875) (lf 3449251) (lf 999889283538255880))) (node (node (node (lf 1140957193) (lf 738671705165398036) (lf 1140957193) (lf 1140957193)) (lf 175926222913568) (lf 2089199) (lf 2031736)) (node (node (lf 103914386186389) (lf 7231871364596804927524) (lf 103914386186389) (lf 103914386186389)) (lf 6376005711) (lf 208914994790492) (lf 136354743648356)) (node (node (lf 126456052433063) (lf 999903583229689918) (lf 126456052433063) (lf 126456052433063)) (lf 8120901717) (lf 3359035) (lf 134703463465030)) (node (lf 450611) (lf 12986944728738600517664) (lf 100066027552796) (lf 111063023042568))) (node (node (node (lf 1812127763) (lf 999881586956828694) (lf 1812127763) (lf 1812127763)) (lf 15235326147) (lf 974947) (lf 7822284278442500816950)) (node (node (lf 2080595991) (lf 7305793448880598712356) (lf 2080595991) (lf 2080595991)) (lf 16040714439) (lf 140204243271870) (lf 9372063005305799114848)) (node (node (lf 26941055082509) (lf 7674728344649111994430) (lf 26941055082509) (lf 26941055082509)) (lf 121510733373595) (lf 3375445) (lf 882782497342062600)) (node (lf 135802102669463) (lf 15369789603) (lf 9371810766343270563868) (lf 972891874627551240)))) (node (node (node (node (lf 10000375941) (lf 6125012663782550487052) (lf 10000375941) (lf 10000375941)) (lf 12953559213) (lf 15504007335) (lf 105564659515436)) (node (node (lf 10671546515) (lf 999883785980084250) (lf 10671546515) (lf 10671546515)) (lf 13826056386) (lf 2023543) (lf 119859653066816)) (node (node (lf 10625756967207516209168) (lf 7674728331454972461094) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 102762974726248130400518164) (lf 3162391) (lf 1103473177566429196)) (node (lf 3154468903) (lf 15101304989) (lf 3359079) (lf 1071941381091704840))) (node (node (node (lf 385041) (lf 855785093665898508) (lf 385041) (lf 385041)) (lf 140200551833775) (lf 15973761226) (lf 1572928)) (node (node (lf 86871888846994) (lf 891809487940616224) (lf 86871888846994) (lf 86871888846994)) (lf 1477229060987322376) (lf 16577781943) (lf 9372062987713613070400)) (node (node (lf 125905692565637) (lf 7969849220534656024624) (lf 125905692565637) (lf 125905692565637)) (lf 6375923735) (lf 3309863) (lf 1103500667102363686)) (node (lf 1450033) (lf 140202699612367) (lf 3187075) (lf 891803990382395400))) (node (node (node (lf 2214731785) (lf 891794094777696276) (lf 2214731785) (lf 2214731785)) (lf 106115557171377) (lf 17114718415) (lf 136353669906516)) (node (node (lf 103914386137229) (lf 828755800930730020) (lf 103914386137229) (lf 103914386137229)) (lf 7449731147) (lf 16376365244) (lf 139654620758136)) (node (node (lf 3288653833) (lf 936856486981271620) (lf 3288653833) (lf 3288653833)) (lf 16711885013) (lf 3350935) (lf 1103500669115629636)) (node (lf 1499191) (lf 123710025179345) (lf 126454307012636) (lf 130854232637448))) (node (node (node (lf 14161191059) (lf 828753600967917590) (lf 14161191059) (lf 14161191059)) (lf 14161633475) (lf 2007267) (lf 9150449851752004452406)) (node (node (lf 6375596055) (lf 7969930278730879074340) (lf 6375596055) (lf 6375596055)) (lf 1513262256791076880) (lf 3219847) (lf 134700240912392)) (node (node (lf 97318390292621) (lf 7969930293024530235454) (lf 97318390292621) (lf 97318390292621)) (lf 999920078253867210) (lf 3359063) (lf 693635708220506120)) (node (lf 135802505322647) (lf 1876069) (lf 125354795368476) (lf 5682263784414951669772))))))
set_option maxRecDepth 524288 in
private def p17906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce24989f309912aa61b382c6954f06bc1214aa5836a014a551c07300ee1ffa550c029081a051a54fc4bf0921048e0cb812302e6059a547c10301020292177c2ef151d2a7608281b504852a6e1f78402863b0c241a3831c8b2b167c2ca4a99873a137a54bc39d06612a5603d80be95270c3c1984a91836e26f2547c279054d0a5e11184de851b0a340048296951b00a414b4a8b804609cc1474a8987320c3c1994a878af2165c200847906352a161878336950708b410e4a8187e610fa1b6c3ab06d929fe2be85bb098929f625084c494f706d41244a1b8392286a53cc46108be014c18183e694ef118402945638ac6095253ac35d07c529ce04a833294d70d2c5354a718156039a537c1cf08e929b622b84f694d727cc26240d38226034a534c5850b6a1312521c2eb0606014a2e5c1b50b9522d600281408057045c521802a9107008c01b4873804a051a2d0c87301ee1682439c87310e203fc45a487381fa03e408088728b4303ec07c88828a3f006402c8a670b42147c2854a6781a200aa532c3f9087d298e02d801b0a9d2526531894905722502531c2ad05662512530c103010202fa4d0c37b1341297e0158a430231265e2068290931f008c01c457587fa15d24c6c98f05ae0b844c6498f932e0b544c74a5d8742137a52dc4bd09e909f613e827b09212966084805284bf097c26f4a5788ce13d252ac109035e09740f7824294a7115c2214a5180a20c12527c10d0485293600f8036949706bc0868a20936b04344da4a4988b2014a523c07901492916006829e9487143429941fb83fe07ec2484a4185ea0a9a4dac1bd136928fe17a82a4947b0fcc2224a3b84e228e617a829e941b009c5064a3788460a9a51ac2e9060928ce0c484de946310cc0a14a2d84e20a3a2e6c00f0521171624c84de89ff144c27f45c389e609122dfc021006d05264dc81488b6f0bdc15045ad85d20a9a2d5c0210b5301ac01b45a780d600e2104c27704ea1242100c2010912082227ec0fb09f916860788a2c8b2700940a04405892a101218fc497063d0c7624b831c898f124c26344cb8926132a18dc4970635101e24a8406880312542004403892a100a2c0c5b70b4115b62db858089af171426b452f8b8a14ba289c5bf0a25159e2df856c8acb159c2b2455d8ace15722a0c5670a8116462c985908afb164c2be456b8b2615aa2d1c5ad0b4515a62d685688b3716b42cd459f8b9a167a2afc55f0b5516262c485a88b0f169c2c345378b4e14da26bc5c309ad17262e484d68b8f171c26b49eb80ee27aa508c2e914210cce24e8332881f126c2074339893a0ce219ac49d06690cc624e8330866f127419b44d38932134a4dbc279136d15d61fd801081cb087c0c540e381ca137407142ff8aea0bfa517c45709f515ce2af85728a4f16fc2934a2d80e6027214ac00d052928ae00782949453049c0a34a27808e012c1e6451985d611d2022c519008928960368a2385d2014a510c06d05d6014a2a7c54f005d287e212815293fb27f408e4a1d84de0b1a2e0c06d143915be2e0856e943b06ac0294a1b83a2014a50cc0290521285e0d680528a37011428d8a158b1216a42284a1380d6064a508c42b0549147628e8044941f10bc0a345138a260112506c271065a0a3a505c1cf04c9151e2c48546941304a40c7454f8a9e0112503c0210306281609481408a2b14540224a0380d20752500c3a70de527c624989f093ff08b412945598b8a15624fec5210a6927ee17489f984e20a7a2b1c5b50ac527de0d6815093eb131c4f9c4d70b6617142e145078a0e15f24f8c4a1098d160e2e285828b6b16dc2da49ef8a3601122bcc5c50af1279e25583af09d1172e082824c8b5f17342e589ca8a87059c02289e70a8514f62d7853c8a1b170428649ed8b82150a2a7c5130b7e142a28bc517008914ae17380528a03140402245218b5e1482280c5010a31140e022851b038e140c2a7451f8b7e147a291c5a70a5514062808523013927ae07b809c93d3083413445298b8214a24f3c5c10a2913fe298811889fb01dc02285130a2a13f427f85310a5214fe08c83a70175052e281853e8287050c003814a93cb020406349e3808e012412649e1824e05424efc4a109ce26964d284c493bb09c415149a78012003c0a042478942269a122c247009a09124edc04f0491155622e84f68a1314242aa49d9826204cc24849d78932084c26945078a0e16ea4e5c4a109d1155e4e585568a0b16d4282856304a52756257829d0681083e25c8499041e134a4e9c9b90021274625684e88aa317342a849cf822609524e6c4b509ed272e2e685b093930d042bb857f8b9a15fa0e5c1d30396014a4e3c22109bd27160da816e938713142c7c3d50b6a16dc2c749c1892e0d24184831a937f0014006828e937b04a40c0816e936309e44d849bb808e012c1e24427843e137a20ec41d084e12422ccc4d70b3216dc2e349b9825604b424849b785de0a7a4dac2f900a526ce24c84b509a526c617782ce935f09cc4d643c785d20a8613882a087870f1c02783c2935b0b9c16749ab85d20a7a4d4c12f02dd165e2e28596934f131c27389a58b62268e2e685ca9343022406044c98926129c264499f86220c4c008499d83ae08a410c4159825e06cc0ac499b87160e9c186836882c705340b144c58926131215ec29d0579) (ReplayFast.packedGroup 6 0x1996335866507562f0237ac4eb15621bb41d586f49787123c1014bbf845a08625dec90511c21f1a33bc3af17790b160ee820880ff08cc33b407d80fa01fc2484031858a15040184bb7818e038a06ec22301ba11c40c540dd885e04f45db83f3088a0bcc111849b08b610cc23884df031e0e6c1d080dd01c200cc167800d04fe014c5df8a5911092efe1e18bbe978319645b38656977f043c05183f309360774497c4c109211b361d586cc9167255c4598217125d2ef635686b307620a744b5464386a2190c4d24bbb806603a2321c3b10c851b7626389f10db92ee61168246914f24b44988217114d2ede24d8b40976b0e7c26f4b6796ce1dfa443c109110b0d8c0574793910e1e4c1588884976708bc1294a7986020faa4ebc36113ad16be1cf8a7909e9167625085ae8acf0ebc56045418ace142a0b1c59d0a82058a5d8c3d112a52ebe0db89cc882f053420b4bad85e20f125d5c27d054d2ea6027830495a701440db8ad2974f0e443264ba580960f2a53fc4a514fe2702535c4a514d52e8e05b80e2953f001c007828e87e3126c1f88a9e97430714129465b86b20d5c32d46e393aa1af21a4c34d06920d443714b9f922a1f6c0af8938973b0e2c3274b9b80a20f122c2c3a10b092e6604a80ea8b1b0ebc1a789a48b0b0d7c5cc4347868e16322b6c3410ada16124c5c98b13260ab43fc4b99812a0ce2576c44915d91b2e1c586ca972f08bc4f34b5b87422d6a4fac49313e92e5601382909727128436ec4a30db92e4630183930da517fe36883930bfd2e3e32883930bb12e361cc830f171700a40128336971306fc23a4a69869e29a226bc44909ad2e1e0a8842c871b0e3432746e1869e1b825c2c35709912ce625a84f495f709fc57d4281801e0024140827316712e0e147840e9703128c2634b7185ce2dc25bfc4bd09f116661aa86d08b1b0ebc2c6831c880716642014b7d933e0cc4199827301220042273c22916d512b6256822f09cd2dee50d847496f312ec2164b6796ce174249dc4d10f4122f649b88bd07a224ea5bbc4b514ad2dd6004814696e711f426f4b7185e611d25a5cb4b016516be2d784c496df0a1c4e04b6d868a134a5b5c56309912da609f840e96cf16d44f84afd85be2bf24cbc029132d297e02c8a5e96cb042c0524a678032299a1b6c38b06d92d8e16d8a1c848f124c1234b5382622d4a5a3c029168d030608380c09657006459549d1845e274218ec39106392aee0358aba86f7041c1bd4b3f883e2cfa5b0c1b51379268608389a0935306cc4d44b5f85f22d760db805296b7025419b4a6994d2266a5acc23915fd2a6e09d844915352d5e0d6815696ab002c002814696a707a40aa4b51824e05525a7c2cf14792d3624782069697291c05a43c985f2043427983c895f3049457c489d804a026241bc38d072a17ea414c829106e22725a4c39d06650dee044837a968f05ec206812902892d161cb8b43861e0e022a7c05d05b2153a4d2c4a113492cb62118b0491b323640af8b2c94b7092452d82428bab175409d85dc96830e7c14b4b3f890a11fc24589d9167b06b40a94aed89460fbc57684c696770aa43fc430b871a0c2c18d49a5934a1392282c505099503061be80c0967305042074b37893a12641b14b3581a200ae02c802a9653114412e8b2896670c64248482981a2032c4144b31850e0d244c14b2f89161102596c15d11c92cae068805900592ca6270824a8f471e8c3d382a90f491e5e15487968a0f141c2654b27853a2492592c3a507c92c8e158896e96430aec4b34b1f8ec62c7615b875a958316bc4f848c985561f2a17fc51305fd10565608414918b231415888c2918f231c15888c896370574477489986ba0a3a2b5c56b0b7514ee2b7853a88030fbc2004833855a257a412c8251132033c419482581a2032c41247818936137a3bfc4a109c91dce11689ca8ee31dc43c0876f019a1dfa3b8c7710ee6033c3cd477181a2032c3b84b1996261f522c6c5790b1a0e441eb4b17811a02b256bc44915ad2c5618489d48f0b087c0e782688f071e14154878296270ac415b895a920f0c2418d4879867a21e246cc8d902c2241a588c15b02ba1f3a587c5650ba52c360bd81d496170e6c26f48e182be05744704b09873603aa583c3a106612c1617b82a6960710ac55e4b0184e60b3a57fc4bd09ed0dee1bd80c695fb0b1422685890ae12bee140849095f3067c0a74af7810a029257ac1670a92157c2264ad195a21132579c28b004a103a578c56309952bbe03d80c695db16cc2cb840095d7117425d84f495d30e7c1f34a87850e2a1a548c3f3147a2a4421f4ae787e605a42204ae587160eac1b44295800a0a52571c22f04a92b861ae8a8895bf008c01d4add8f72243456dc2ad121d2b661af84d28aab12ec2aa4ad78276101a56ac36109a52b4e1e284fa90b7112c273484d90b62134066880a95a316244f74acf90ae03344014acd892608cc123441b883612422e4c5c90b3610020f2c4a703ca1314565c5090b79209e06880cb104d2b2626e8268958f115c23a4837819e20da562c1b3025e054a561c1ad15792b0623b847906812afe09a813709212af609381529577169c11180369573036c0c2803a956f0b742894ab580d205fc01c4ab3820a02fa558c4a909cd2abe17b82a4955b06ac0bd8aab825205ba2d7c5af0b61)) (q (ReplayFast.packedGroup 6 0x2a04225822d13bd28ce3668618940f199c23a449f87e609fc2078027093e2e0a4c7c02501d52636114863c8ccf01443334947940a11024a1c1ab0362110235ac3f30d6a09fc14084711706110445ac007116706ac0b7488787420e6c0188887028319940a048a7808e2ea20a0c21d028209fa44cc06f00a5221e35a86cc8df300140498bb68deb11c454046cd87e6103c2388a81088209cc0d582cf0ccf012c0ea4031893608845da822109362974110849b0062137a332c8e10282087622c8b71150100c610e805b0cce08840e7818f04ca06d4113878502e20e6c064820d0b9609340718047009e04340558305085e1034537843b0692112c01886e90da61b7c36686650ff51ba61238658817b012402880bc8d6b2ab4357c3f30cff11c42204677820a031a333c39b043a199c0498a050405199e1cd821d00b6038c33380c702062212333c00b1169199615b8998843b088424d821d09bd18b613980108c3309cc2e7cb71059d127e139840e84ff127c540421d80b60884070839b043a09fc24fc3f30c4a0c46003800f170509fe02d822101c20e6c540821d85020fcc1018b83059e001c028816e84070fcc220844508b2050614082ce81c3073c0c9409185ba263202dc05b0442126c52e805b0442126c048812b07360e7c105828500462a2c14789bf001e0fd413a866b0066073c0c582651502089c2258459154a08dc1a481dd0922127c07082030af2199a070c2470cc9024602d822109362ed402d82210936024407084de8123016c110812b0736024401981cf04ca05043c2820d110e0932101c5b316cd050602881bd060a29ba048c02102820fdc048412b84421e0206dc27f059d024650380210282003c4a1844480b7016c1d08091012a0cdc06d848b081d036e010849b01b6016c1d08091066e0c3c51985a707ce289c01c40db80b6036c06fc3a10f01036e02d83a1012210bc06d80df04460cdc19c8307090e122c247830f06220d1420783c3054600840a08a07024e2a4422082c3089611bc238812b044e080c10e86f70c5a1be435f86ef038a0a741d3894a843b1bd42e785d30b06159430c86af15ca1ad2101c4cb13be16c44c7857f043904ae1e18345025622cc10186290dee1afc44c867e8c530ec41d786e884070f0c26585b10afe080c453821c84072ee433b412b8406085202dc0910c52016c1cf812b068a0fac2d384e58042082a095c0910256082e1f9840e825718a40108141001e04aa101c0a9041504ae02d839f0c5210bc24d802102820fdc09580210b4e0f9c1d281410016281c18c8b14825700842d381410016281c1cf8bb501be0f9c1f583a50772251c05680a509ca049c095802114e2080a4a3c3a500420504093812b140e08540548947162b26e4272c49f0882112c2728b1516cf131436f44e5934a1a945b384e4962b16c42bf8661162a19c25b3c5d30aca08b430c4947890e29c4105405b8c52024421783f3081e0d24010803900922af435d806906c6196402d88c48d3708a434d48a7928e229a55cc22d04a918665d08618931f16f42b28253128f071430d4943807224fe02582ce91c30fcc540844502521892462c91b127e057c3f348bd859a2a023e6c7cd12860ab44a34899917a09445d8467f918a1e82314c3f30122103c0c180dc821f028c0874091885e0242275c4bf0c5612421b6c22d06d9024604881710c5213ac1cf867f0d662a2a33fc4eb073e02440b8862900460fac204866b001e2262333c6610616199a275c09102e2126c2758a8b131e012c580830f02e2263c02580470cfd1b8e49c88f102c21f6a34fcb65015919ae3128a808c871a7c3d788e111a913ae04886431502112c352866b0dbe0ebc27585d30d5b15941168ba08c871ab40488171131e011c02583a10796196424d8a810896137c12380db070608b4321421d843a1b8a558c207010a1242538c0390d77012402382488d5b02440b88023131e0a3c024800f02de28f2312c44508b605ba048c09109361894545898f00962c044c7804700960e8431486ad0d670d741f546ad861e19fe1d083cb0702036c26f462b83b219fa314c0230b4d189e08580b28c4b1024048849b15021114225846f08b2116c0b7800f0046263c14780470742137c55c83a10c4a0f9c1f583cd06420e12312c3cb0706189c31286ad16ce0d3431446278c4e0ebc30b46278c560e9c31346ad8c4a269430c469f97822ef2048c40d0121037606e84408cff076c008455d85d60c122adc1bb02a513ae27284eb095208b435d436d846619fa10ec6b7074e1ac205ec30508e902460118ab10446126c1f98a8108822b9c5da82c305de2a2c139816502fe2b140b583a1017a013c16582f100222df453d865901220e84111821d01ce0204056421d94e202a410a80b7010e082c24f821d06da1acc2ad86ac86db0db44f886a486db16cc2c1836d0d3d08765e2821c8ab70a741d888d90fe90876116821d0ab615742da85d313e213a41d886e8978b08b410e855d0ba6279a5e0c16102b61ee205eca8b0066088c0118b010742014c5be80bd065a039a558c22309362c2c422c4331089261e18683b113a9211624d822314ba21124a2c3a1133e00440488332908b088c24d84df073e19641a4844b0cca277c02dc22d0c7d00c64228989128a261c02d82d3006209ac1378b051305) (ReplayFast.packedGroup 6 0x28438b471f8dfe1c5437e80f100ca0b6403985008cff11c404e871a852b067c0d3874682432fc43b6409d8242027424d8499093a11cc21a829502ba1cf421587630a7f0ab45fb42958932126c21a809d039e05c415b82bb05620a5424c849b086a12740ae853f08560a343ad453f89321ce439f8215015602a40ef87230e4e147c39542958e4210ac0ae871e8527007c04c409d813a11c424d849d05260a34398429388fe05ec220414b804e0262090c17f08fe19fa04ec4730936126415b84350e6a05ec356408b8936127414a809d011611cc5f5408b8242022c055814a82430a4c09087548527126c24e82948243027415b84730eb1027e07b85230a6e14fa045c4730526120c240809f01161264083812109b21c1624e852587ce0d8a149c49b16aa02740908a1b0a4a003400287050e6a126c24e8293056e1cc2382c49b013a0034002849d0e0a0a4c24c849b086a057458e842b056e1cea58ec2b116391c160908a1b0a4a027400680050936126424e815d0e7a0a4c21a842b0eba0ab43b14525893212741808362824304840a5c09d001a001424d849d052611cc3af82b70ed904861a281d1039204840a58053013e02ba0a5c499093a0c041a44121868a1364050c3eb17d9027604e84730e2902760e7800517f2028437f81df09362d543828071001a126424e8703052610d423880f1013a1c44208871b0a4a0aa40a5871308561c1c0d38121029d2fe624c82150e1906465628ac303212fde146875c959f126c24e828c889f068c2274a2b820e0dcc06146ab810e02fa344c68904521aaa447c37117a9215e0038a2a90a313242ab899c909720a44284831906227420d0c1a10a0121265678848905720ac44780cf10ad20b6067882c904b20944254bf5801e00340ee412b874204aa354c6a9072617b25b4c28b16d12fce0348036967f2b1459f844097e30ac43b246178cd204ec30b4bef82be1caa5f6c499093a0d225f5c2b905761d725f4c1a703321d4a2b1c4a70ac52f9e18183ea97cb0a34388456f8ade0b1a5f1c3f90881105e258841697c300cc0c94a5d893a088c52e4bdf892210b44ec8bde8b9b001c2e64bdf837207e40a84acb8466129c0f18acb13e121de17c82f114c9078e0a681e280cf03dc07780fb10ed0186030806300ce1e9a3c5c0f701de1e2a5eec49d0732137a5e1c4dd031d272601383309127241c18489c890b308cc0eb82188d5b0fe4356482190b2224c41045a7803e169a44bc45514c9218e26d84d901cd21660688820903f0344065881e8d7b121c5e1467d8d7a08cc33e485585d20a92418cb0f15c5208e41180cf019620c2411c82301a2225a425c84b102120be417880490a3205c42a80cd10c5212e42f80cd10a120be42580cd10b1208641780cb1041224e067889297b718dc09d86108a9b14dc2a64bd980ee02ea5ebc22101d12afe55f816e97ab0bc4580427784ee0a425e9cabf13892f4620f849090e303cc43846b3873a1aca5e7c005179d086e0eb821a979f003414842c5801e003416249fd81e227f404e412f825e06cc0a84bcd85ca0b641ea4bcb85ca114a5e4c397076e0e025e3c1bb02ad2f1617882ce97832dc422c843e977b08dc1334a0b843e282a5d5c0290c59151e2a3857096a72d4c1538bab001e07d40aa4bb98366014a03ac07501de02ea09bc16f026e10fa5dbc3df0ab92ea603582e7006e00241674b9987e611025bec45708812d0e1cc8b428b8b0e6c2e24b49819202fa5a2cb0f157129ce1d08a7295270f5417d8a6e94ef0e6c4e341e383ae078a533c309068128ce1d089c69353088405f49478f72104c3ea45958b2a10624a2c1d70452078a462c457150102461d28090910f0164533484587322a4a37cc4b904222b5226bc49509ad11b625d846d09ed0dae18680b906d51afe0e584748d6b009c147469b86ba2d222b1c563098d117e22f8a768ccb0eec52b45cf847a08ec029449f82260e4c1eb43f7888226a421643f583e21242189c0a1040d0c460718a8f015909fe086824881270b9c182405b861e0c4c063403180b6024c111803107422e62018c42f00610876111878084071a6c35f4141921605743e840318126088c018878081bb0fdc1884031873e0d24018839f0282082c32c820307ea18fc1b1839f073600c404980dd108a2b145568475114e29ec11688c48407024c0a0820b0062102c105839b01ba080c55685ce828300c41cd8093028209cc101414180620e6c049805b0281080e4228a8082830a3c4228a81059e013c37c40d7812a0d741f280e306f60cca049c031040619941a2888700b6126c0498bb507e608745448a93004e035c1448b4507d60ee424f409384061994443805b068a0fcc0a083eb04fe238435a846f0126251a366c45b128611d224fc945148605b422d844084ff127c13f86b587ca0df4071438d871a19320a0c6b50281080e10186cd0cca0d1404a8a888d9b0d2433242038d9a0fcc101840e8d9b00c4332805b16fa0fcc10186cd14660504335800b17522ec604a80e297530d1406b80c7020602ba5bec8870f012d9e1ae83e4962b025457046658cca196215ec2fb057908761f98203081e1b34519821d150211bc1f383eb065a0f3408380e28ccb00c432b86150cca18fa572c17304a51ab622a84408ccb29f435685bc8407080c556866494e3))) (q (q (ReplayFast.packedGroup 6 0x1c8c59e8808810b042410b800b010a0eca2c3c2eb07be0f1210bc231102203b417182e105aa206c40c88150376288438f876e8213002c08481b90cfa0542084c109101a109410b82311022206c277c2e3076701043fe80f703fd085e0ef812f042d08c602087fd04620ecc402880b03c220343b781df01da114c33d880904ba090a229c1af0e790ece21583b2883701043fe80ed149601b44068a1703c220121d9c00d054508c652282f5103201043fe82d101fe0ba440a87f703ff01c401f850083e703c4400408583be0552040c67b1009010604087ff0082021440481a5835e20340d58216810b19ec402800b0106021438e880b03e605542148bd08083010440681a5100a19ec4058a55101104263fb881502122002020c0810ffe00fc07c8041022207fc16882f705f20bcc28e88111032204c2b98367143907fe020808501061c7420d804101021ffc0ff83b3102507fe006804104622c14408811101021ffc01f80f901060214076805303fe14742b9826f01da1c74163836508a6124421c821688a713b41e642318082044404087ff007e03e400680ed00a607fc28e85731032114c4098367058e09bc11844538ffe0ece21d8217842e201a0ffc1ff10320b84118cb05102107fe0768b0510220b5440a830308ae0f2a088c0ed00aa1fdc02982ed1029010604087ff01f20694402803f00e203b440d81ff00aa1fdc029881505d20bac40888190826138c02085a5179501063fb881505d62064173881306ce0104291858701760ecc088880083ff206c0ff80810ffe00fc07c81a5100a08c44f78589001a114c40c84ef08260a8c40844ef89c600fc5e54453801a29044088679101508c617182df0e0107fe40d8081001a07fc25d823105b20b8c40a89ab102108c6208881b0ffe03e401f89ef008a162429b845309c6206443b80f901da0f2c1e78801045a04720ffc08501061c741fc8490834b08c40058150807f00fc0ca800b02a200fc0d2881b03521a520d2c03f032a002c50f403f900a066440480ed032a00fc0d2880d00a6067c40381a710360034005871d138a07341218a7b03b613cc277846310320214582872b0ff900fe40285c1102a067c40381991012069440681a7103600fc0ca807101da1c7417c881913da093412481df03b62004127825d08720f4455881ff13fa1ff24f6c1a708ce206a2e0c1a7103603b417685c089df13bc21c84908a6b040429a81ef1019278600782a288a3092c2708450909b0b641718815144a204238fc8090376109455e871e8edb0ac440847358e3a0adc40782090562204421582a281e72034079880081db1dbc07688150eda204402782b70e6920862a488088fef0194400476d81da1c3a3acc1e10a0103b6076876e8e7b057c404473b867e1ff2076c0ed100a057c37e473593f2203a391c06310011a5633e880c83db10ac0a9410980c61bf2076c04d0ede03b455e815710061a543fe880b03da1c8a076c76f01da1044212842b1036204417187350ffa0424085880d103220040d484e300be146a39ac42b0e56206408687238e462002395c33f10211c8e3b7804d0e46077c4f08157100610ac0b0881110120ac4393c47310291c8e3b7805f101a013c38e872310060584404880b08e2206c393881108562d4a393c0ed03520b8c19f8819020e2a8c28047238ede01340938b0310220ab4550880e8e3f0584401471b824e200c3fe81b9067e2064086871b05622054036816110111c6e3fe833f1032014c175870f902a1c26158876e8e0f04240524705833606a4404881b00da0bb450b4703879e0472380c81305de20422e1c25d0b85113e19f844e8dfb11cc40446fb88de01ba35cc0a9101517060cc819f10121704403469983e6057c402469582ba202c0f988048a97202c0f987fc8a9311c440d444f814a1ff2118c1f3101505ce0cb812302e615244f6855f0a9614542278231038d19fe0d18af48cfb07b4405467b82be1dba33cc0a90ede0acc40b4535900203bc54787fe8837108420d4519844600cc0754483866629cc54a43d380a6117c28c8a5686db0db43f682b113110db615482ad0fed0a56410884c852719f4114869884071a5411486b8834308b4119867a832308b433e417f86da080a08cc2330cf103561f78418813b017c08b408b813a1c0c04e81cf0116077c5fc40a184f228da045c09d039e05c414a847307a62fe438a86ff00ca03c404580ad0dfa07b428f80730e1e1bec0bf87090342085c16882d70e02286c08387188117073c04e83d30dfe11cc38a8bf901420a54045847d0906136c0e881c90156081408c842b0322054c06a800f05a20a9a08cc47d09060f4c0e7809d17f2028405582050dfe11cc38a808b03a21c4c16a80d5052a136c0c884730cfe028206ac0f100ca12740bf829301aa1c24064870100ee27ac2808521034614d438d8119136a0f4438c467f8cfe043443b8a1a8cff136424c870487a7028404e83d28143027426c871708e6028217fc49b14510a5604e8707013a0a5417f83d381521c3217fc09d0932127438b834909b20fac1f283010216286a14ac295013a05c433f86ff0df603c402c851f0dfa02ac38b84730e2a0f4c238871b034e0b6417f454f834e153a14ac2950cff027423e8483039e081c5fc42958cfe05fc238829508e6027426c871f0156) (ReplayFast.packedGroup 6 0x52a28dc2330bc900be02c802e8a2f08a410d4513845a08a42f4450f82262ae2102c48d04090e463548395072217ba101c6690bba044c32241a18342080a280c1e10709021e04380c486830c341d8834089df26dc44b82a2812f18a4377408f811e025c008446b809a11aa069c39301a5105623f841481cb073c0724075819601d2275c20d177913a608189e489c701ac4414497892e29aa06bc39f01ad11ae11d8ad281c3087c070445b887e111417b8b5c88a7050c0a38129178504261be810888a300944e9444f81fa27ba212c2231165107e01182730521106e12d84de86db121c5a641018202138c28d40a181420db415982af05561faa050c0a108360ae415a87f08837260415d87e8814302844c144179632259a20ac485091a066a1f6c1b902ad0ece138829085c30ebc17041e38962078a1adc1cf04620382170c11310610b6e018843485b312ac11689ff161e13a216bc39d06b61be457b8a4706650b561ae8a7285a70fbc20b42d1873a2d9a150c49d15310286050899082932e340a440ed843e03b2096c12d081621ca13ec3bf14ad081e5fa827c840b081410381b903e509de1f6847710b61102130c22d13cd08c60a18a09028d085e2128bc683eb12ec1dd846b09e907b6257857f0b3e10520f0c0bf018a041c1bf41bb84fa0a7a0d9c1b9149d06c622b8b58835f0b7455441a7843e2f720d2c01f0b51066e13e82a282e70bcc58041518c521bda0a7c3c3021a1552098c45b1491044621582ee8213041c5d640f38ab61102076c1cf04c102861b682b70fe502765408277087d0206332805d97ce014a021c22104c9000616b805d06ce02ec29685230ae6143c163800100590106011862c807f085426880ae8007000c01f88050332069c410403f80061dbc076809d101a066c3828809102a0424088400380060284021806f007e204c0208080807f0b7c16e803e8143000c02088110086012c02480ed00da213440a82d310360284409404185aa0b8c1708815007f206c02088188007000c01f8805013b19f4079804300921dbc0a8815708561c6c408403f80861dbc0af880900da2054021804b0ede0adc40782b113f22042001c0f30ffa010c02a804b0ede203407e809d101201b440a803f100a0784001403f813a202401f81118ede010c088806d102a27dc09884290e69027601f876f02c2057c04e8803024e201204ec04300921dbc0af8151100900fe406814f100a077c07987fd01fa010c02a85130a2e14c4290817301e61ff407e80430ede00fc076881500da200440489eb04a202720b9c1090edd053e0ef80f30ffa203407e804300aa012c3b7815f101201b440a80038a2e140429e8003056e053c40782b108220a8440840f38d7200fc07680a500861dbc079881500da02d434c880881e71dbc15d8816810326dc40840438086020402180f303762e240b98a11102105ce07981b3100e06ec40d81a505c606e440680430e4606bc0b98802835f049c55041a58ede0ab440740f381da03cc40a852b102606bc0d28810835f03cc40a80ed14450696079881501da0b0c0d2881905d62ee42378442834b00fc076833f03d903ce3b780f30ed9010e4048217008620140d680f388560692021c6fd102a202407682d100860b6440d81b100a5010e4048549101207d41188807033e1bf440a87f715a208c44038125101620240fa804301e606bc12e847103aa206c0b8867e85a308c4403819f10161bf440a87f71012085c0fa82d105ea0bdc40c881b15a214d407f87fc84631dbc0ae88030dfa20544048b47056e203a10bc4730e1e20420ffc1ab161907d63938471103607d44028413102210443b782b713ba203a0fac727082207d4384881083eb06b40d241f393b2054a0f6c54b089d06964f081ec813b02745a487fe82232d5c03688150213202c0fa81e90e6902261388b2c810b03d455b404181da01040d88a2080831dbc404815f0e3e201201fc00d0462204404287ff007e0b4417082db10320444409403f811220141d988190462204402087fd01da0cf440b803f0fee1c8c0848815101201441ef841b036206ac1e2881b100e104c57c853b034900fe02087fd03e602244028217101a00fc0d785a4807f022440281ff1016077c10b880d0766206401f80ed0a3a157c0a6867b1012170c12e84511035085e02087fd0112201401f80710eb107fe02081ff0ff902261d98819011200fc0d688090e4601043fe81b9101a03f428e8573034a144c298805101da200412880fd0e060f120d2c0850ffe08c4408836506fa2d8c4094089810a1ffc044800d000a002c38e815102a6107c275411186fa0b3a084c0ed00aa1fdc02982eb1029021610b81a51036021440280410ffa03dc1188811007e01c407681b102220424029806d102a0b54405833f0a0220640ef81e10b862032084c1a5103601043fe823110220be408443b384622044020873a842f20240428080834b021440280410ffa085c0d288090e4613bc3b781e108a620320d2c1a5042f085c04288050766169633d8808876701043fe8085100a13bc40581e1101a08c440882e301ee00fc4f785890766104c0768b2889df08c42778810876708c440882e300821ff407b803f00e2077c28082178462204402087fd01da01543fb8053102a0bac084c33f103102160058109010a)) (q (ReplayFast.packedGroup 6 0x200e0068399059a1402375ca010dd505461668802812f05441d3809690570a1c3614823881a10d2067c0cf0ee1205e4118817055a0adc4bd482392ee1f841588974800720943b882ad1046000c41580cd109d20b615b82b112811e0e3c1878690572174156885e8a97152c13246c987420a321fbc45507ed033e067815d0d91205e3f182a90fc9203e406881a8f2f26dc5578a80842f04bc10b8b988f2b205c3dc47938f26203c3cb879490430e7421347bd8f7e0aac3de481f841618b451e481d8d5a2e6421a481b92d22c8c3ed481991e61f740ae8916902f243c15889128fdf26dc2118a808f871fbc59d87f48f6b15d422045f38be62c443da815f11cd17ce48485f311b51f063e087c28ef71f0c49282b11251098e49a8933055a1f1a08fc11f0ef501e603c8262902b25240af87c192420ab4492477b8f821ef415487be823f047c15b82b11239047e08f89228ef31ddc3bd82a90ef1204e3e482a90f95204602f811c901f0adc156888a90130d1415c82b31292058447b4417882e202441987d8901b20343ec82af0fa920361598b20901728fc5578b388b3f167c2bb480996260aa43e945b592761ea2241c4c70b6a120a27ec2e509f9201e24d8bb4900b286c5f080528833135420c4607853a181a3f4c39b0f010c9e19384908f17001405240bd96ae055c5e380bc8e3b053432346e782be24c2370c13b0c251b2e151827b06611b0610f8bba868312ac1a0432789120c9a082c1050185171e1cf871c890712542e3409f80ee027a02dc05b09050e3e2ec838f0c9d13e636586d0864f123c27c8bc88167124410483270d6901e605980790e0d106641b8419071e1b021cac5d9072a193203cc0b500f202ca349c3af0dcd00064a9895112ae22ac000883e8947129c25186928527087c3f480e48323064414946c9905e207c41688908b3316643704683974e1942302c605072a1b222f5c69d072a17aa080c2e50201179e34183950bcd062e3f4818a8b4b1e2c54444f9876e169427c45578aae2162401c3970a0120060268b9a8fff2e6451e8467059d1186010898e847f08fc2308afe8ffb0e7c4e341fd83d207f405847f7872e1fda34dc99f011e1a6a17cc39d05f229d23fbc3b907cd1fce181830114b11fc642388b7019a234a079cac501e51fae0a9855b15cd1fa62df818e8f370ebc24f42d5897a090416a4145801e00240a246e78abe1b9a09bc13708851e2e1878399070b140403d83848f13011c5d2435b843e0d6a3b7c49d061e12420f7c0af03de02d23b6c23f00a51d661e5810707091cf64e4833282930c3c0a4473b821a014a189c1db0625052624e814887570eac4184735885a29921bdc45706f629b2395c22509bd1c9e25a845714da2ce4086845714da1ae40da87088e1f0a145ad45ef88ae12ec1fc870f112d14ee24e8a3289cb0ef41f2414f95d6053c29d437b89ca1ae216ac3bd09f106ee162829081cf2fd40dd40d78742035c16a809506ba17bc1f583e500460dec07347238aaa10d20e2c4a513e9058e09d8a9b038a058a38fc1b514d9169e1fc842d936e10b20e9c2210736115c26f847d08fe09f453684f5087e173c1be81d310c62eec5eb85a708e90e0622b8a2f09ea121c24284bd07022a745be46f388ae0edc379837f145e121c25e8b7d153a2f2238ec36107d50fde1fc83f68e370594220470f936e0fda384c66514862dea272c1b5026e13945e94705842226ca35cca530d722df2381c43505ff2bac2aa810d08ba12ec1fc88970d5a21dc4d884e5059e2a945bc83f717be00240e882ff09b6284c23a470187f2225c43b89b1059e003c5c344e5890e036c2f48a5684d3087c134443785162bcc19b403b80762b7c272437f872e0edc245848506fe10dc37946fd939e127c11383a5145d1bde1f98b7c8de70edc27a46ef821210fa35cc3fb178909663de84130fd1047e156891e8237096426f403d823e00f408d46ab855a233201ccb4100711aa622b8a6e8d330e5c26f469587322a1233fc15d10f919f61148ae51339039e0738abb01c5141e1a585070bef0e542fb467b844e2bc2314c62911d919e625b84d28cd31f2446487ce8c53104c47a460d873a0f8a304c46316f117de1a589068be705843e141b7887e11140db8abe8bdf0e8419c40cf8bde2122065c0cb019e033443040cb8006032c41a45f18c120ec430645ef90560344065881c8bdb0e5c1ce83188bd30de417880da8057006c01543158c1e0ec430540ff933e0cda04dc317062a0042033c09b01e2019c07f889e8bcb13dc1e644198bf2180c41b8496872322740a5840e857f12e41088b6d057e10c42f942bf897208442e185ed09a612bc14e84330be20e4414383ef0af6166c2b485a3080a0afc0ae84188b87084425c8ad8872317b41b0839116dd170618184748b53296c27d43fd853a20920b3c125033e059a07ec78b0f3603c43c440f987fa05ac22040f781f203dc07880fd112903e62d480ef01f221d22d4c87110dd169608286aa8abf0ec437944478276186a0dec1b5037a11021fac3fb059a111a1c1c2cb07050ed631583f487070e5c1da83828a931524071454b81c603ac1cd86768a932c24274453d8446180a29dc877078914d622b84f48a5b02e428b452b947a2e6417982ce8a372c943b94099801a002404c45138a26146c2fb4521937e) (q (ReplayFast.packedGroup 6 0xfcc11b820b0516082424d84c3036206dc5c9820108e22fcc21f82c3098a16cc2c1825b06520cb4043808284b7000410583f301f616dc10688611035085e15887da8403000410581b101f6218423a844b042e099c113829481f7082c11b828900020a2c315830f07e20e641f9849b098606dc3c080fb04b6097c238843f167e0b2c1008799039503ee1f984c3041608dc1448001051618ac5e081a7036e1dbc25e8209041a13ac1e5826701f6089c23a844b052b277c32c4237898606dc10585210412085c2618320846b0d8c35785f28413082c0008209041a08d2104c0010412083411b4235873a0fcc14a8861046a11c441883e6852b0e7411a847108e60f9c21f87f705e21afa11acbc1177a099c11a805306061aca11bc49b0ffa00ec1f980dd105e1abc5b88267046a271411b8b990df6014a104c3f30416126c07080230f0a282c5c181e703e2082210bc20d0001077611187e88257130c01840018002130c0ee83a1006204ac52e82150416085c37b882d0516116437983810212190c55a8bb083bb000426181dd044610bc06e815504160fcc0db8031042a190c3f4894308d1077606e80010986077410581b70062204c22c41dd8002130c403822104160fcc41786af00621bcc30c41b78a760884105849b00622c2c22b886114de119a000c0010c9a18c425384c70b6615e4000839504160a144e041b3844e282a000c3510001021e12f8086800318c40d98001093610bc1f9820b042e16dc32a8473029a1dec3ca832904bd06ce1a884cb0b7215a4318842f0caa2b2c32c820b158e0a1415e40fb914e0fcc1058bc110c211bc1828b431732012405f800b02dd021e14a8a610159020e2fd899b0bf90006000820b0106130c10a83450a4202d2041c001068a06cc0db83f30936130c10a8083151216944db842f09821dbc03e81dd01f211bc406408389860854000820b07e610bc43085b71019000626181b30416091414284a50002085410b84c50b6615e40a08495120e01fa009c9bf153e0a3c04d8150800306cc00084c3036e082c1f98b690512085421785b709821dbc043832d0026020c05640138022004c23780f8810f09144aa896900e30a740c8401390360cb40568a6116ca2d0a000c1b3041606dc261824502e20a141f9849b00022a7c4df81dd018a2124438842908420854540850704e626bc5e28a8b0c5a255c41f890b12a622ac4ac801301f6153a000c20b051214ac105828907e606dc5b484c3036609140b580010d360f0c10a895512e604641d383af0d1a1ac2000c20b05120fcc0db8b6902d60044038899f0366130c24d832d065218242178861042a16dc2608491010e020c3c083c3048a16840c2817d0c320ff414a80008c1306dc0b5820b05120fcc5b4869a891313740c941b38366122426186250d2106ce1f9872b0fde06cc304472b89121a4426186f3042a218a348c1b7041620dc0b4846988ae11a41398a80891306dc1f9849b098612241cc8215042e2df426f817d0c8512260db820b05121ffc0b4846988ae1a4454041b7885e130c24d81b70e5611a424483488c4b1bcc1a444698e56082c23480dd07e621bc30c86248e5721d41cc849b0e5521d6105821709860854234864288b3115c43741b7898608540db845910c70d8c431445988b2126c244c2250d3111a6238886e88b30fcc0db80dd041621bc22c8b01105d0c861b180b4836f11a4105828907e6126c190848f091206dc16780510096013c55f87a28643130c43b820b042a0fcc24d832110e921de105845710de11a61128bdc88cf082c1f98a9f137e2174234846702de207a43ac24512aa08cc32c4321864224ba438c4c10f5521be540886108ea199c58048638fb623c40ae8161122a24e42388b3e90c311bc4d78a8090bf0d5c18546af91661aba0a0c14111d121765cc8a8102de0144580485b87ca042c057484987e621223e5c46f01411db6120876c8dcb115c3728a528f7f23643df815b0f951cd61fc87348d2f13c427987088b2b12c40a68595153511b611d846c831701240e481b5031512ce25984af0d2d213e1678a80909b0554097813316f920b622b8a53087e121438f481388ae0fcc5cc8a8110260b2c02483050d99204e55580dd02dd1f363e6882d102521263d5840e8e3f1c7c4194847809e030a419c457106629b21fdc48b07f60a4419b48378ffe09cc51e4677834a0faa083c677018e041c27d44678012001c234846702de0b3c22248358882110c1fd82ce9067293c27a483197aa10fa3d5c20916651e8e09884408507026c1414799821629845a146e586e213d2348cbc5059e13ec0278a5a88c711dc20141b388c612ec57581b309ed0dee22b837b09e907960eb822903c90466348822d02311aae22486228c0b112430f45758aea1dba2f5c7a3118e0adc35545078a2601fc283817e892b181424a85ea8b6f0bbc2db843e8d1b08a434646d79112223415687988d8f0bbc418800f0d8d078606081e08c4f189c5a5469f8d3e0f9a119c233045a19d21fec51307fa064235bc8cb11a20ab43d546918d6e08a434846c787f620ba310c6c508921882344c04f16950a0e16682828bcf179c36386e480ff1a24116807e8d8f0a1c36b45e7850e1b1a24ac22f0bcd100e24a840290630a9c58282ef00a204da417c625087d027631686250139) (ReplayFast.packedGroup 6 0xfde0248aaa84ef11ec1fb827681cf039c14f451b8092011c121442388462aba24ac6930dd50cf624a851b0a56056c3df833d0f1d14ae3d9833d0f19146e46c816102be21e224ac495067a21ec33f87908a0f202424a82ab0f9113ae57d8699059d13964dd855c892f012452844958f7e2392249c77101960ac441244838972134a23bc8430eea0ab44204469947e2abc27a446790aa0a945578a068197032c44d80cb104e214a1c8c3f3072111964c587c305620adc4c24289873a0d7434d899f05120cc204ec3f301ba2e0c207800d0139118e1408bc486f3126c25e845714da1bdc27a8a8104822f4c1788379078910e655587a2886f10e421d866a87e3049c07942bd861e0e641f9876f057a10dc315438b824e0fc205dc393071602ea222c4a9053a0ebc449430986a60c241d789d485f30c0417c8474885312f41bd43fd853a1b6a1b5c3b106d508d611a889687e3156c561847487a72d5444e439597c6111423280da86430c0c19087f28653028c05641d7890e122c0eb425f846e11420f5c1eb0ec908de0078b7483a705ac26183ff03a608da11dc23d0476173c1e98485178108de1ff816b0432073c09d8043044e08dc22586e8846f2d5411081cf01f2051c01a80250a9508661ff81f5828604ea0ebc71f16f905ae1ff816a83670a1c42f416b836605ac1f841b382d618fc31884a7098e16cc2ac81b30d5a05944ce41b38c62129c26385b30b2e0c9c09c865507de101414285b30ab20a1c3268237065105ae0b58b8f0c62129c26385b30ab2135c30a81d703661ab20ebc16b171e0c9c31884a7098e16cc26b8615043e15640e781f50cb22b1c2d5818f036705940eb81b3043107d632a8acb0c6105ae12f832703ea16cc1fe839502d619320fac4c313e219640fa814284bf18c425383270272130c05b825f0caa1ab40fa81650cb2155c263425f97020fbc05b825f0c9a16cc2cb828708090ff612f8142864f0004193865286ff0d3c273432786fe04ec19383fd0c7e176432c865108ae044c57f822706a22bc21bfc463064f0dfc233842907fa196425e8327071e0712214c42907f9119e1bf89f10b62268c1ce813b0c7e0d7428d437f88ce0dfc1fe813b0bb218fc32c864d0ca212f41aa81130cf629b2233c37f08c704ec4f885bd0aca176431f850f0ca10dfe1ca83fd06fe10a424b864c8853112430a8659084312f416a842086ff17644f885b30af205cc2fb864c864f1274187837f064d108622b823f0e1213d21fec3fd0c62129c26385b30ab204ec19486f307e11066208843487fb196409d84c3042a0ff425089f10b6216f42a885650c6208bc5d98245128a056c47443fd827618fa1fbc165177d0fc631f86310ca217642538113098e158c2dd85bd045e16442b2865907070d3c37e43818926120c23b85c8865318fc31885d90a5a193a190c04d036a1e8a009c28700250b2e1f78594857b0c3c40141e193420782149c4550e0102062728080820306a40804201839e0a4a0f5c2ad0ebd04ee00081eb0276130c0e9c1d30e0504ee09d81eb040208e611c8a0a840307ac09d8457098600040fa80e5025e0384537806b146a08741fc8b7883eb07d422e843483eb073c53785c10602173c391413b83d606c40fa8b8f040202dc15e813b03ed0af630884a713e90a562f7843483eb07ac14a81f50aaa117411e85cf0396170214ac001043907ae0f5865884bf127441041eb83d6073c10f89e901ca05944f885b30ab22164318425b843e073c4f441eb83d619620fbc46313e907ae0f582010c2a096c29d89f103ee16ca12dc1eb093a0e744e3820103d618544f885b30b2e2b5c26b8285071e08de1ae884483d7080430a89f10b66112409d81ea846b26dc1fb421d898610d2100c0010ca507de5c784d683d7165c2038173850e19320b5c357150d04ae0998440816f112430a408f90561b4202ec6ab0da1004e1ab8a7e800310bc000805d0026082c1f984bd093608fc37b8457087e13d444785e9043a2afa02ec12b0027000402e84bd0026126c10583f305160a2431584910ede267c41b816b06f5020e047869480bb0d44041805d002602dc1ce820b05120a2c34d835d02d608d4058867715c102de1a8801301060894150805d97260172058c3f3088a05cc5cc40138002004c04184c307e6082c25e849b047e115c5368469087e13d429086f30bd20d8c24881fb03ce02c2009c0130cb62e4c041801300bb131c2dd85910c7e1964328879b0bb1004e10582010a4226fc00080b7068a07ac26e885b002621841f54013841626fc05f80130706008c11a816900b907ae24d869903d502de041820b0a420a1406e83f301e62e4c26184c50b6615e40fb84dd046e218420c83e717aa289c222888302ca241c05b4237972613142d9857904161484142820101ba0fcc07980830026008c11a8165016e0e5448340b7972613142d985590c82198454185db016e033a11acb9908e206320fbcb93098a16cc2bc808304160804142849b09861a6420c863f120e19845c984c50b7a159410581f7151629c20fbc193037e27fa0f5c49b016a02bc0f581f7109108262f4843e840308041f984c301ba03cc1a48234840b01444ed42018106082c54f822507e6126c357882f0d3218620dbc8d90f7e1eca07dc48b0409021e19780b481070d4421780fb0002))))) (q (q (q (ReplayFast.packedGroup 6 0x40c21783f317820a9422b846f07d20f3408580af0a4202643e5884e8207040c0e78471022e22d45cc41178dea073c14083f3093610bc2398471167e045c5c1839d08360f9c04b82f10772072a081c6f507e6040c2398117081e09cc359828e822f11c45cc84371409040e37a89b7000e1bd41f989430936051423886af17322d040be81170d320f14081414587e6103c21b86ae822f10cc00280070dea06fc24d8bab0082009c000847308e21abc5cc817d0d320314249831505b1040e1f982cf16020a0421b840e81e3199c5e040d38dce1f42066c15d0c5102e6223866e810b175430b811308f501ee1fc871a80eb02e424f811301a60ea41d6825504ae08ac0bc8a6280b304e40fb40558fbe057c49e402f928e1f7a00dc14d0d0d005645c802f019a01ec00d8911002a219402a883900b22cac042850a80ab01d456e80550e7226ac0048a35006e2aec5da40cd88e611bc0784075802a02b403a88a1019a0d9427440cd93f6243c03a88a1019a006c488826f0f72017c03d82dd01ea15bc28a40cd820601540ca805305da24640ce80cc80eb1ee402f801510ca051400d891100f60b7407a836700ea148c29380450a62045c0e180cc828b005443280c901a2138c41c407b80f6245c0a28795122e01545db41758eb20f0a0a2c055005e0bd41ef8304803700bc4db801a81830df4060800d178901ee00a80b480af0c1401cc39d051900be48987b9056e24343ca802d84e213ba00dcadd04e6265c1484015802a244c01687b8802b00e448782e9053e00e4487802f002a006c0bb827b152e0262017c02f121e00e600a82df122900be3dc802d13f6244a016c0150576245200ac039002a2834486401582ee1ee40a28839002a015c135891307be22e448b80f502ea244416e826d005a228403d85730a2200bc28e407b80f6244400d82c706ca0312017c02f038203362398904805b03340164175936e00e20a2c0550036293201cc01b00722434196852080732b6c3dc401b8e7205dc00d883900aa007c01c401b8f72006c486802702ee05140ba89150566243c1e3842f076505d60bb832d07be1ad448b80a704e221fc19f890e828b2ba451d879481e324640ce8904803705dc0a2887f003603241e787b9056e244c45c80f114be11cc0ba8904828b05140d7429188e6190a0d7c0a7122905de3dc8177121a06bc15b8912835f05dc02a82da82ef0a444878373122a05dc1b981af122a0d24241862686e706bc1b1833b88660a3216fc2b30f710a460d78027145906be1488915035e244c15d87b885230cb44868291035f01540d782db946a2b720d7c055146a243c19689150aba05de19d891682eb05c40ba817712060b6c46a4055835e012c02a89f91219015602a8291922609ae15b87b8835f1e5402ac05508de246202ac05515ba06bc48a8291122e0f7c0368905033a012c0238a3f053e161c4db8789082209ac1b2891109c20b7c1638a150ae10a4645c80f500d620e4172806d120a067402a890d15ba190c4d58a6302e2269a0d7c055121a051615c87b880ab1ee44fd890f00aa0acc48a405593f6243c171806d120a0674225806b107222e402a83730a2a14343218029081a0a440a28171110e219419681ae86e722e4023804901ea03bc0788917114221fc1ef858702120dcc0538a610a3204da21ccaa516be17921e2c04f077616a2179c05f09fd06be206828c805b09b40d7854100590bae175873a85df0d941e14265968a0982059c0b301d905fe505840d08e611bc1328b99137a04a40268593017e000a087c10f09be0f9c0c0846f1039043e5b88bc302d2043c02940cf902e1f3412885ea812f02c414089ad178a0b3c04b82f30096014423a820d03a9025e02583f3009e1e8c02881ab08662aac0b7800101ba025c1ae860c812f025c40c40b18162102c06789a7059e0144025804f0871033e21980b3016210340d583c5086600c421782ef01da05fc2df8437019e144c56e826308ee057c3d080cd0f3910de238817b173105fe21981ab085e126c02582cf17ea130457d40cf929a253c15687d08167282c10a40b1835610cc018800104162c0402588830162038410a817f028102c610581ab086600c405883f300020f14217849b086e04d406784c10165033e580804b1106033a1e2c43300620c46188800d01890c4642382ce85b3183c16c85f483571bdc0d58129081a29b425a8a2f05e212f424d8aad158e0c4410a83c5092e282c55543c587ba0edc21389a717890c465638a6d096a1bdc2aa84bd02b2115c517831107be189a188c8a7078a22f4041836306922e7a0d5c3f314da12d437b8555097a056451782f105de103c0008b0106fa0f041db84fb1436072c0d58a03042a189c1b1832d0622033a27dca6d096a155425e8159158e125c182806b0c8608540ac8043141605bc0058a9f014a033c196833d867a17ca067c0cf0bc111ee3708644825f04bc52e8463897e08d2097c09503a60ffc44b84550d5a04bc23183a1066e107c26182150621118e2438734886f10dc42e44258fae1f741b3879c87ef1bb40a6868a85b704a44e28a3107ee115c22a82da87ef11ec518812908c60e6c0a180310f0213ec2128ac707ee1572231ca31028600c4540846309f511ee1cf8a310252050c018878108162d8411089a70cd610dc27d86f31789) (ReplayFast.packedGroup 6 0x5dc26385b10aa20d444e183a703c9097611c80f0826b084418941298e3a18ba078c03b07e61bdc09480f1026a103c5028aab171a11aa09ac0f1036204a429d88c50dee126c14581ab138a002c09a87071566097430c8b4309e215d212ec25d08360cbc05640f1825200ec078837908b21bdc46281ab153a06d45278b4281e304a446282810dee0fcc20780f1140a2e341674129918a1bdc1f98275081e04a44e281aa84eb00ec21986f7085e208c13a8ac701ba1aba13ac497153e05ba139c43300760d8a138c351099509be0a183268297052c442426d92be1034477426b882624d2133c22307362c2c5b9847f0dde13d212bc35f00f108ae2688416806f00dc45383bd041d00de01b84e5041f11bc59c4037896a1264332836115aa275c5a083030df211cc23789cd16722a941ee820f031a19dc01b878b007d083e5aa889d0e0e02ba0f2c63503c6198a0e5c3050aba2dda09dc13b0472050a00ec01d0f9d067e540837109bd059e1df83c1039504ae378814d0d1d0496562812b02a9045601d83a281df0e9c4cd830d095e0a741a6856c81770b9c0358304813f0d8403c407782d601640e980c9041e187431184a7098e16cc2ac85b10aa20d64253861f10a2251428b84e703ca04940b3819f01de045403b85450a86148c04f82fd0176270a107c16b14ba05fe3268683002504be1a78a7d075e16c42bf858d0b3a06a41a0817f130e0a6c57e40598ca201641078683025e2e7432a830f0e1e2bb2107c20f0996135c2d9405988922e3c02c420f86b219420fbc6030d4a044c36941f19716051a0e3c0050016283a0e1c935129e094446140cd819a00ba0e0c453032503b6206802906b6050a03cc21301da10cc0e38679041e070c03c8651075e1e140e081f107de0d340fb814d0c22175c5ed84490726100a0fbc92b147e2c9a0f8c637029a0a741a68925147e24aa076c433038e19e44d9820f0c7a19bc14e814d059603b430d41e18f821ef415c82b31239071e33c86548387083c31383e507d211cc56441c187da2d5c1334079841e088403c41af8076050a0cacb1b0fb1056e0ad87b0830b202c20b4183929219a202cc059064d05fe2528a6881f7121407d417984462eea00cc0b10e4d005e00b801882ef1294259416d877a1a5a0a8c00f050505161f983fa81f711fc07d41318446201208ec3610df2189c1f2411788de139427a410f845a09da085c40d11060382081cb5102b20392076c0ed07da005207bc241143503ce09c8326819f219c268886c803b13443e34019803200743bb40b1872e0edc1f283b715d60d8404bc03b086901ce219803080371b6c00d801480df0ef411f8a42807b1f14496816111bd00ee1f98103178200ec04b8021019e00f436687f7113100f624d80cf0d320d940588103085e01bc5c983f30076025c014843300620fc4012802100e600140038bc1054a0f3c17d846f17322d84079834507be042c05484c50b7215a4112824f02de05fc0268195135203dc2ef810f0dae1adc01e85330a522f64454879f02be2292087c0f7021e0a7445182c1124e22ec440805f09f9043e08784130582057c45f410f807a14e42c4810f089a104c17982c0821f0b94171894b02be0b02085c267044903ce1cb83e5015e02d41dc80a5041a0892067c3f30076025c004810317820b3c03988e080df0fcc01d80970206008403980091782033c237806f02621fdc16788e0819f00ec2198103085e0fcc04b80b1006200840398009000a2f04152849b17322a0423a82cf0d322d84301817f044902c604b803b00120fcc0818bc109361bdc22b8a81059e06ac5b08698812f040c21783f317820a9401d84330002001c079809680e7040c01d813f07e60004219842f0db6001c3f58bc1054a0a740db403b8866040c01d839d00e610bc1f980dd01e600045e082a5012f0ff40db4073820602c401d83e107b60e5c26e842f07e62f04152840d0f9a17ac232806101ea01cc04b409d8156105a04bc9a7140a2d3a039c103085e0fcc5e082a5081a1f341f8811f03320f3c0b88073049e025a039c171020610bc1f983f117820a94206811f0f9a10cc24d83cf082e02ac10a80a903be1e4c0af878300e6147c4fe8779019e060c0f881e709d628f201dc0b10866040c21783f317820a9424d83cf09be042c1ef86cd158e00c404e840d07e21f3408f85eb00c2066401d8171043e2a4413f8417018202a406780f7012f04742a681c68077040c21783f307e210cc563803108ea00ec03789b502620ee404b88e0813b0274058810b07be1acc1f9840f0866040c1ef8ac700622f045c189bf0a421a7c194827502a20f3204ec3f3081e000421981030162042c1ef8ac70062126c26f842f17820a9435980ab01ba26fc40f809d030a14f40f08492813b02c408583df0d660272085c10b08de0f9a085c49b09be040c1f98bc117322a0423a810b0936137c5cc810f03022812087c0b107e622f41ae8b828163040c05883eb08de2e64540830307ca0fcc5e0810f059a0ee40298ae702da045c144828e822f0fcc502840e821f11bc5408b990936137c1f9810b90c20b3c2078181050102c6081842f07e62f041cf8397073a042c5cc8a8108ea17045628ba9059e0f7400680b107e60c841c880ae8163186420784330936269c188810f0161042e1ce8397073e)) (q (ReplayFast.packedGroup 6 0x1c3426c8499093a02a4059c71707ca0d2204dc09b00d211d426c8499093a108c05985250e2d02ce26c8499093a1494090409d8eb61d741588710813713641a283e317d9024607a8810811701a438582b90e9501d611b829e80d311c424d8499086a11f439a84730856126c034849d0e2a1c4c1548be480d301a44db849b0932225c21a4069893612742398069051a2c7a034c47309361274158853e80bb26dc22d83f9082900ae2618083086a10bc034865b00561a0c13885b30b2e15e402e808b050e01d418d408b80d209c42de85650b76164432d802b002e1b0c34e86fd0bf101d623c80f30809017613885bd0aca16ec2c880690cb600ac00b86510bba1bf4322402b802e01a402e817f010600ac22b8a6d106606d435684a3098e16ec2c884f5021a2a9c56382fb074a1a0c2cc83d50ca10176015806900ba01d4536824108ae08fc1cd827d04ce05e4029407585fe01be041821c80bb01a434181c500d2020c0158a6d044e115c27a82710b7616443418621002e020c1d2805d06aa0f5417d8ac7037e1414302864480d30244015806f00d208fc16a802b0cca00ec1cf822302622d04045805308c200cc118406f8cca02c400b845714da13d441a83bd0a3610e2034c23f05aa00ac3328091073e02c42d7805300de2b1c214806909b601d2048c327035e02c40158a6d0cca115c27a83bd02da1ae40248aa4805711f424284bd005602cc048809b168205ac00b803b0c8a18dc1a5809c813700ac01d848516fa05940158091002e02c41c684bd06a2026c05b89f30c6102ce015803b096a197c36284bd005602c423e816b073e0a5c310838d02e60e0204ecb7d02ca2142015c09102fe00ac25e8017090a2df40418165013718dc4288644812312d432b4083803603c2015c4b50691005e015801701e200aa03ac0e915de03aa021c58f099500ae10e813b15d611b425d8293005601d40218083034e02442768149064d02461a880b10ca200ac5ac81d3008602c42ff8075094a13142dd859102ce0e941ea82fb158d020e03a83a5005602c434180830472074c25285990ca213142dd8a0b0b2213cc54940438736088403a83c1077e010c5b9845f0b9e13da041c02b03e9010e03a802b0106010c279839b016229dc23f843f02121b040fa4083839a07d203ac02b09862bac21a402b805603c2030c42308e9006e030801b002e00ec24d80750dee231422b81ab02f605a45b88ac7114e0c1452d819f137501d603984330106005c03a85e10c9219cc08982648107005c0398075085e1b742de85650b62268c31f80830a1e1962041c2610bc501d601d865080c310bc00d813d08661034205813f007606043cb844108de01840a8808306c60282030c01b08160604220846f08961bdc2178797030e2f0454884dd027a10cc00b840d027e00ec16780db00c203fc04e833080c3088c00680c503120d8c1a48099109614f403089a5075e17c2033c3c116fd00c657f80f708e9006e219842f0076006c033822301be00c40ee80dd06920d8c25e823f08d2045c0a985f308e22bfc24d80a1101e10244df81e70f55019e219800100761b4c21980010036019c03a8b7f074a2bfc225803b172210bc36d8017053a0d340f6858b03ee0f5a03ac43300021b7c01d843300021b4c2198001002e00ec0fb82650d49019e01d80170866000435281f7007610cc000822700ce095436985611346279c36f406780ce006c10584bd118a115c15e8bd509e9019e01d843306c6006c105852103dd006e2198017042a00ec21780bd000210cc217801a80c309c42de85650b7616442d985790a5e1a0c0e286cf0cc2194432585e306aa01d41854017839e005c10f849b09be0834564401794160184537801700762a044f1809280c3018400b80730866042c4f180b280c31e1400b809b085e10ec2378ac500e600ec0158aaf039e093c0b8811f0f961f3405480610332282c3c981050792019c23280910a05026e00b81cf043e03940c780730b7e278c505402b83ba126c10f8a0b0316005c01580e50f0a080409f813d0816011c04d8a3d049a0b341da402b8056126c10f84df039e2b22015c20d141600ac0ee81a7007610cc07080c309160c5c207870702950386015813f027a026c061c0171416172c0ee821f0316030c21d838681870434126402b807629bc453878514de077424d821f09be282c0c5801707e622f4540824d01c20dd409f83b4802f097400b84330165005e00b81e5039e2b1c217802b0076126c213853b08661b6c505823d01860974081865110aa03842d588c510c20b0c0768003065603bc1fb81e081db03bc30540e181c2138c105402b81da073c56381cf008610bc01d823d10aa032412e81cf049e05c408188c508ae08ec1398861086624fc0358349001a041c05288150fda1df407e802b0f5103b624d8115084d005e217825d020600ec328849b084e0e240e7824f02e2069c0ee86a905f6231411d827308660ddc0358177069203840768275002e20a430184c7138616ec2c883d901ea2cd441e877d02be20ea13ac6a9039e069c11d806b01c210bc076843304e6215412e810304ea1b6c31d814d03c109d601d825d0ca2069c217843302ee131c2d885510b6615e41138655063a078c31941e58986282c113842f00760974328849b084e0e240e78ac705f6) (ReplayFast.packedGroup 6 0x194a009c01300dd000600b8653003609bc0008013010600ec36e85b10afe194432c802b0caa0c24326402b80761944015812f0c9d00ae01d8651171a28145cc844b0b19004e015842f002500ae25f8235005610bc3568455112e025402c809b064d00ae01581d907f200cc356816f092e1b32019c42f00561ab402f889708aa12fc01a806100ca10ac020809b064e00cc3648473082d026e11b817b135a11d2020c4c307362f74074836303f900d644b8455005612fc1fc81e9085900ce356805f112e00ac0ed81d9064e064c0198035008218ac13c82c9060a105a032c89708aa169a015c46300560fe425f804500ca0e5402f8095112e018419380b7038e17b2032c0590d59017e0c08223064d016604a809d03020c9a015c42f00be019432883af005610bc02c4065885e09c41fc84bf008a0c1c02f802b0d06005c2cc84110ca21b642dd859107ae0f5403285b10afe268c250877f139606a45e6844d0b12113c1a1405f87f212fc022830704e216cc2c180170ede193c27c8897029e0b0c24a836880b3005c36c40538eda019c029401780be016452e805f00b2005c04d863f034e193c13885b30b0619642ec838f06d5005e04d80170c7d026e04d80b100be016432c842114ba05aa058c09b00be016413885bb0b7a16442b286590ca20e0c52e85d88137017c4f885b113461dcc1d282d104c2194202fc05900be00ac32c82710b6602c404d81390b2e18fc2d889a30ab2043c0b98404813709c42d985790136193c0d9864c813701641938223013502c612d8059843202c402c8614816303b407580b101a103b61ff801281d718fc32c822d13e216f42b28ba10c2903a61e9832681cf018c0a340e18a7a026a06dc4d101c1020624b815280fb258c4ae8367115900661b080190e0a020425a807c8103006406d846f0032020419d40db886600e2040c43300322e5459c83bd05ae02ba00cc0db003211bc4e64019803212d421884688033006410780da8033036c25a83dd0102036c23980190372038206dc6f9096a0fa405083bb01b5006600c8a3081cb014c5528bae81c307842f981b70a0e2024155815a807300e41f54043808606ea06fc043040d0376021829681b7010c07340d7808607ca068c04308510316021825e8187010c1bd40b780862bea059c043033502a6021841c813b010c34c409b80862c2a04bc043023502560218b408123010c0fd408f80861142045c043083502260218bde80fb010c162407b80862f4a03bc043157d01d6021807c80d3010c2134063808626e2030c04309bd011602184908027018c009804500c2017e021805e80c318c405b84a7098e16f42b285b30ab2165c3268287080e19f430a405f80d205aa009c04500ee05ac03a8b15008a018434e828706ae01dc03a80b100f613142d986750d4e165c00984d50802017c351407b8942129c3404075808a0184327806300561a741ab81b30afa16ec53e84c90d0101a65a0807680c7011403b80d702d5011603086a10d0a129c030804500d2018c04a8351098a16cc2ac882d03ae2d6c20f82291746086a034c66f0d0a01a411785670ca101a63428061008a035c031c06100c6011431b40638d42032401586370cde19741178357170a2dac2ce89df0b6216f407a82e5134615945d98063033a2e5c27f406183a6194a02fc9f10b6615645668859089601ea022c1df02d61a84022802b04de077c193805f02d61944101837e80bf115c05882a1030e060417c8834808b01140ef816b0cdd0116022822f094e131c1238ac10b7a1594129819d05ca2b8c07a806315a101162618418808701140218a3f136e225a021c04300be0ae4048405f80be010c022847d159e1c44155871308de28fc508873480bf010c03484750e2a0abc15a871301121c42021c0430e2e011424e849900c21c4c56787110552017c38a4043808a010c03a806114761d7a030c04500d22cdc1ef806080eb010c022806909321274045807500be1d3a03ac04300ea022e034806080eb127424d84990bce00ac022804300ea0bd426c8481136e0f7c0ba4043808a0e9424d8499093a0a340458091056e0ab42f3876307be1a0c021808e8123126c24e828d0116011424c809d00bf0f7c1b1404589361274059804500be0a34045c1eb05720acc3ad405f808a13641f2809b00be01140598bed00eb28440af873e80bf0114034849b093a1d3c146808a808b126c24e828d0136031406180b301522cdc02280690e5a0ab4397849b093210d42158bee808b11bc156849b093212742f3804501ea0c0418183cf00be1da40ce82e50156058417987250e66032406885bf0e41017e24d8499093a179c02f82e505ba1dac088815f0e85017e0af805f033a065c3a180db0e8d017e07a83cf09360bcc0648075064d011607a805f079e0d1403484990e9a11bc3a982e501ba011429b8091012e1414208810081bb01a43a98be903461cdc3a280db88562b12054c499093a0d8c054830100d21d2c24d816100ea1cc2054c75b01520cfc39440c3816601a43a8849b0932057c21a87410856030c3b340c580d21d24059809b093612741468755055a1d5c508815f0029030e24d849d055a0a343b040b389b2126424e80b30e32030c04d86ff018a0cfc38940c5893a126424d828d0e22179c1a282fb053209c42b582c08187))) (q (q (ReplayFast.packedGroup 6 0x194015401b803600aa00cc07900310216042802a81fb01e4094401d803a00aa07bc079040903d608e802a81e701e408c40f18b8e00aa00bc079002d03be03c820281db01e428940eb80f20682074c079032101fe03c807e81cb01e435d40e18b0a00aa06dc21100550346267802a819f133401540cb897200aa064c0790c7d031e03c8248818b01e412240c380f2090a060c079049502de03c8646816b01e432240b380f2192a058c0790c5d02a6268802a80eb134c015402580f2184a008c02b024e00945a88011097201d2016c02b019e00b443582b30f0d00b6016802b019e21a415c878680f7025c146405f80f208ca009c023002601ec02f406f815201bc4b340a980f226dc0598015015202d402582f70fb2057c49b81ff088501be01580a90fb204e4058835f05320ab4037826d151902d60158433005602a4058835f151a08dc14f8416816700ac0548431071502a60158433005601e447780b30fb202c41b08617032a058400a8937035a07540008789015202e2059c8ef016624dc0b087d8816700ac21881c9005602c41af8195002a054c007885700ed02c6015843112de02cc05887d8816725bc4b382b30fb102c615c89dd12bd02a61d78970813f0ac447d409d80560d1426880650b6a0ab4460409786be00aa048c3610055021e01189dd0d95002614e8a66800b23ac14287af010e0adc42a88ee8007001400480bf0b5a000a043c8ed11d60ab43d74083854e105a03ec3a707621b5203cc02b086601f4326802b08620004043807d013e19443418079068a020c015809f00fa1a0c1098079068a241c2bd859b15ae1e1430a408780fa05cc32940838cda1114337407d84ae00aa019c03300f901de151841680e3055c0aa804d0016029201fc03f00e21f8c15c897c80e30aac15687e6807f25e43f082b312e900de19d802a806710941568082804700ac019803709a6121c0438022806f00ac2e184330066133c01b801f0086008a01bc02b0862170c1ce848f064a02cc0488af7015d00ce019802b007e00dc1ce800105de0e8403c85c3086210cc2338143074e01dc47e890105661eda01fc02b006e0e7400082ef0b8610c421980bd0256050c30b855f11b900ce01580790b8610c40194029886200aa011c331066a2c1c00f8023012a069426e84730381008e0158023096e12e426780a10d120a92011c0a1004602a405940238142108c4db848d087d007e015873d0012008c19a801f08620a8a011c73d004600a4244847300561cf401183a1065e025c26980790b8601c401f409b9326266415987f880e32a3c03885d8812f00ac26780b4803f009c012801f014211cc2444095886600aa048c323114e0282045c7db12c20ab44b4408982be09aa042c5b50f4e0abc3d2406780ce1094158808392d622bc1b3896480f72e54198407788f6185c05c8bdb010a0eaa039c2bb0fa901c642587710576032a037c95f0fb20ab44b3406987ca29e4029406792da25c41b388b080bf004c01b833280b3236415985f280a70d941e6404586ca0c62020c365018d00ee1cd864e806f0e643274031872e193a00dc4330b99005e15f8016803301c403f8b310341000600d8041000210cc01d86c70032017c2e1828c8033006c22b8041047e04dc000803b0d8e12d429a8433028600c400c84730176030c03482cd06fa035c0718643172a036a00dc001086600c401d822314ba171414680371016017a000c00101e20a52000c0310192000400d8702806b00ac2198652806718fc32a863102c61852018c041006208fc25e8457036214d409b822500c20dc406140318076010402980610062215422b80670a6a01040298061006201a400c8a6d09ca01640198385006a10f40fc804480d3122c10440358082019c29a803300a6018402c81810062006453684e508e60e1421e804503ce190a019c06714da010429a8457006610fc2f480450122079c056403380a6018402c8181008200c400c80670a6a139411f801b0076122c21e8501000a051406b8bcf08e6006409a834900660d8c01a892102ba1fb202cc04100a60184018801900ce14d453684e5047e0bac035847308ae006c01d8b7d031a294c1fa848b157a2864060812d066e000c03784348063019c29a8457158e00c40be82f114a5014e02080670a6a28ac26e823f08ae006c01d806904fa2f7402c805306de00c40358855051a064c55e843516aa0314001806f8c020a341088015005e057c1314069803600ec21a80410032170c1d14067897a0102032c8c309a2233a029c4bd04fa08fc029405983a212f413e876d00ce286a020c065008200ac25a801900b10196015807906be00ac219828d007612d403c80410032134408b818480c7018c0f8405f84560282020c02b096a09f422b853514da0f040208b7d087e03940da83710bd2146c0348076808300ac25a8535078229b413e848b0082039403d851b03a201e42688268808300ac25a8535078229b400c86e500be2b1c02081cb00d2146a02fc08b154d01060158433028612d43728a6d0082006456381cb0a36025c32140599066200429a4041909a00ee22e84bb0aaa2bac44b83f90bd226dc0444035851a00cc47188d702be1ec200cc0190055000600080e0806700042f3402b8002195a00bc0010be9004e187864e8003004c0008073002e) (ReplayFast.packedGroup 5 0x32c04b8a8d0546105c23980e70042003405380a30022000c00b80150057039407b8304802b070c01582870c0d0046010814304461522006c23716aa02b400480fb0196023c008836c801300a4004801b00e2024404b800d012a00bc00a803b01ba050c01c8642805f00a4004801b00e22a3c0538091012e003404a800105de00bc0718014805f00cc0178416806702ec01b8032805f107c033400d85460a94006804f0149009e152804b009e0172004c029004e002404a80410086050c11b80dd1432011c0178417160a11d2017c001004e125c45385ad08de030401740478076025450c81d100ee16b4049855d006603640564043812a006c03d8027012a010432184730036033c20b80df054501060ab815500a2125c00785cd010500e600084710071002600d8097001100e6062803880130254013868300522c5c02080010c9a006c1a28651008612ac0238287063e15dc4d1857f00360d145cb83af001202da023c5dd05c202d2021c6710cde0534258829d063a167c06a40418c9a19442eb80b1022600041a3863c802b0054341801b068a0004020864d0c6e0a1c31c8651088a18f2020c14d0ca219c405b82e10bbd009e048801b8082006c013404188e6010200dc043008200a442a809506020c0c00d805707c9010e02083dd01e901060148040807300540a080cd01d100be00a80d3005e03a200dc01b011500be00a8055011200ba013c039012a00a403a8027090e032c0378855003602f401b85cd00461cf40a38642807300a401c84730083009c037403980ea032c5cf8b510dc500c61d283b100620f92015c94d1266094446040278056009c4ee807312d100ae01582b505761f4a015c961056e1f6a013c2af042d006e00d87d50572256a00dc2ab05661f4a00cc05f131a02ca009c0130196036c03a4013812a012c0078029054e0064000804902ae011c061800b002602fc020803b01ba050c02d8857014200fc03680f300fe0d4c2f940138096003c01482a70026006618180390141004e0238029009600041e5800b014a003c15380af011a004c013804300560f4432840138016011c0528001005201240ab80c30096003c153800700da01ac00d803f067a0064229801301c203b4034805300fa1fc41a680f28057021415d82b10055010e04d80430fea0abc3fd404385760ac44ca402d91fe0acc47c402780de00b4055802701e20fa435980990a4228e40504027805a01e4013806f01a2036c04a804280f301bc01680ab0002021c04a8078810f0284014808680f301bc06d80c500f226244bb807f06a603ca03cc0c500ca25fc15c87e480cb01fc14380ea8057)) (q (ReplayFast.packedGroup 4 0x565a880c5007e019448e82b31241004e01682bb013d004620880268013104401380950012001c00784e117b6104422580f902aa031400c80148013004400384e1012a050c2088b51001a112c07c88731542031401f825900120192008c007001a1044008815902aa055c0998013009a1e8a00ac7e308261eea008c7ad08261eca007c00f0896025405a81df0952104427080fd0022009407c8155018a017c0f1800d0aa6246c2d180d505661eea008c29d0595003e006822f03c614242e989d1172e00c4328400381a2000a006c0a90005002e14680048013008c19c400781b6000a002c00301520282001c0010036024401480950036025c01b8003000e11cc002800d0c862b1442a801100120c140358789031a1f7405c83af0c2d0026004801b000e11cc42a8003012e032c1a2805105ce00dc0028643158a054c06b803d0016003c022800d00221f543eb801d16c6151c0914011855a058449a400d8fa605844994007804e006c20b8097006d000e04a8003003608dc04b8a8d0546105c00680a7013a001c00880ee800f0024065801501cd000e00d809700120ffc54682370546105c0018007002b28a401586bc800f000c245801b07fe002411b8097151a0a8c00680a3000e1af40de80c6800f001c0408416800700241ff82370036) (q (ReplayFast.packedGroup 2 0x16041698654800700a432a80950822003c00380090022000c006844b024a002c0118061000a050c0318181165d0016006802300c20164239800500262f3c5ed817d08821ed4245801e8017001c004801108220034270800b151a0054002815f08e6060a005c44b0822001c0048011024a003402c84730015) (ReplayFast.packedGroup 0 0x35000219640038003019200a431884ad0ba2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17906 : (runProg 6 (evenMask 217) (s17906,get4 s17906 0) p17906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u36 := (R (R (R (R (R Z5352 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17906 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6886 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1388,(R Z2581 u52 52),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u65 Z424 65),Z7220,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1704 65),(R u121 Z2952 121),Z5442⟩,⟨⟨(R u7 Z725 7),Z7561,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u120 Z2064 120),Z3324,(R Z5966 u68 68)⟩,⟨⟨Z1107,Z7798,Z1107,Z1107⟩,(R Z2344 u125 125),Z3719,(R (R Z6733 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6922 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1542 126),(R u116 Z2644 116),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u76 Z522 76),(R Z7322 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z3019 57),(R (R Z5602 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),Z7608,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2164,Z3425,Z6074⟩,⟨(R u7 Z1143 7),(R u126 Z2393 126),Z3787,(R (R (R Z6783 u28 28) u68 68) u80 80)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6993 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1598,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),(R (R Z7445 u28 28) u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u36 Z1843 36) u52 52),(R Z3069 u107 107),(R (R Z5709 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7705,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u43 Z2210 43),Z3515,Z6438⟩,⟨(R u20 Z1183 20),Z2443,Z3868,(R Z6813 u68 68)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7077 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1654 u128 128),(R u120 Z2860 120),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z696,(R Z7512 u28 28),Z696,Z696⟩,(R u7 Z1995 7),Z3211,Z5768⟩,⟨⟨(R u20 Z982 20),(R Z7744 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u76 Z2287 76),Z3614,Z6618⟩,⟨Z1358,Z2491,(R (R Z4950 u26 26) u90 90),(R Z6848 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6890,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1392,(R u116 Z2589 116),Z5029⟩,⟨⟨(R u65 Z431 65),Z7271,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1746,(R u121 Z2957 121),Z5472⟩,⟨⟨(R u71 Z748 71),Z7584,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u57 (R u43 Z2086 43) 57),Z3339,(R Z5982 u68 68)⟩,⟨⟨Z1119,Z7808,Z1119,Z1119⟩,Z2348,Z3756,(R Z6748 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6928,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1554 29),(R u116 Z2648 116),Z5296⟩,⟨⟨(R u76 Z582 76),Z7352,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u36 Z1819 36),(R u57 Z3029 57),Z5610⟩,⟨⟨(R u65 Z843 65),Z7623,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2173,Z3443,Z6202⟩,⟨(R u7 Z1149 7),Z2403,Z3824,(R (R Z6789 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7054,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1603 u93 93),(R u62 Z2790 62),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z652,(R Z7463 u80 80),Z652,Z652⟩,(R u117 Z1909 117),(R (R Z3094 u28 28) u64 64),(R (R Z5716 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),Z7714,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u43 (R u36 Z2244 36) 43),Z3525,(R Z6494 u28 28)⟩,⟨(R u120 Z1212 120),Z2451,Z3877,(R Z6831 u68 68)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7147,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1658 u80 80) u128 128),(R u117 Z2866 117),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z7522 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u71 Z2010 71),(R (R Z3234 u61 61) u64 64),Z5821⟩,⟨⟨(R u117 Z1053 117),(R Z7750 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2316 u61 61),Z3656,Z6650⟩,⟨Z1369,(R (R Z2505 u80 80) u128 128),Z4965,(R Z6856 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6894,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u76 Z1430 76),Z2613,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z473,(R Z7294 u80 80),Z473,Z473⟩,(R (R Z1761 u100 100) u102 102),(R (R u121 Z2964 121) u125 125),Z5493⟩,⟨⟨Z773,(R Z7591 u28 28),Z773,Z773⟩,(R u121 Z2117 121),Z3380,(R Z5998 u68 68)⟩,⟨⟨(R Z1127 u118 118),Z7823,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u62 Z2360 62),Z3762,(R Z6753 u68 68)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R Z6938 u80 80),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z1563,(R u120 (R u116 Z2697 116) 120),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z7357 u28 28),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u36 Z1825 36),(R u57 Z3033 57),Z5631⟩,⟨⟨(R u65 Z851 65),(R Z7688 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2183,Z3469,Z6370⟩,⟨(R u71 Z1165 71),(R u43 Z2413 43),Z3858,(R Z6798 u68 68)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7061,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1614,(R Z2850 u56 56),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z663,(R Z7473 u80 80),Z663,Z663⟩,Z1977,(R u116 Z3117 116),(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7735 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u43 (R u36 Z2250 36) 43),Z3572,Z6522⟩,⟨(R u120 Z1224 120),Z2463,Z3883,(R (R Z6839 u28 28) u68 68)⟩⟩,⟨⟨⟨Z387,Z7179,Z387,Z387⟩,(R u65 Z1689 65),(R u120 (R u116 Z2911 116) 120),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z7527 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2018 71),Z3256,Z5838⟩,⟨⟨Z1076,(R Z7760 u28 28),Z1076,Z1076⟩,Z2323,Z3668,(R Z6715 u68 68)⟩,⟨Z1374,(R u121 Z2535 121),Z4985,(R Z6864 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6898,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z2637 u52 52),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z7300 u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1765,(R u126 (R u121 Z2992 121) 126),Z5502⟩,⟨⟨(R Z780 u12 12),(R Z7596 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2131 u107 107),Z3386,(R Z6018 u68 68)⟩,⟨⟨(R u7 Z1135 7),Z7843,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2380 126),Z3778,(R Z6763 u68 68)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6961 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1586,(R u117 Z2758 117),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u29 Z609 29),(R (R Z7413 u28 28) u80 80),(R u29 Z609 29),(R u29 Z609 29)⟩,(R u36 Z1833 36),(R u121 Z3048 121),Z5642⟩,⟨⟨Z864,(R Z7693 u28 28),Z864,Z864⟩,Z2188,Z3473,(R Z6410 u28 28)⟩,⟨(R u71 Z1172 71),Z2431,Z3862,(R (R Z6808 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7069 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1633,(R u120 (R u117 Z2854 117) 120),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z685,Z7494,Z685,Z685⟩,(R u7 Z1987 7),(R u126 Z3205 126),(R (R Z5742 u38 38) u102 102)⟩,⟨⟨(R Z969 u67 67),(R Z7740 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u36 Z2259 36),Z3591,(R Z6550 u28 28)⟩,⟨(R u121 Z1276 121),(R Z2480 u64 64),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102),(R (R Z6843 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7202,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1698 65),(R u57 Z2945 57),Z5436⟩,⟨⟨(R u7 Z719 7),Z7547,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2023 71),(R (R Z3260 u125 125) u128 128),Z5868⟩,⟨⟨Z1092,Z7772,Z1092,Z1092⟩,Z2332,Z3708,(R Z6724 u68 68)⟩,⟨Z1378,(R u121 (R u117 Z2544 117) 121),(R (R Z5002 u38 38) u102 102),(R Z6875 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6887,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1389,(R Z2582 u52 52),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u65 Z427 65),Z7262,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1706,(R u121 Z2953 121),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z7568 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 Z2076 120),Z3326,(R (R Z5970 u68 68) u80 80)⟩,⟨⟨Z1108,Z7799,Z1108,Z1108⟩,(R Z2345 u125 125),Z3735,(R Z6740 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6924,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1546 126),(R u116 Z2645 116),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u76 Z525 76),Z7325,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u57 Z3020 57),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),Z7613,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2167,Z3427,Z6118⟩,⟨(R u7 Z1145 7),(R Z2396 u102 102),Z3789,(R (R Z6785 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6994 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1600 u93 93),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z7446 u28 28) u80 80),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1871,Z3071,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7707,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u43 Z2212 43),Z3519,Z6446⟩,⟨(R u20 Z1187 20),(R Z2448 u107 107),Z3874,(R Z6814 u68 68)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7078 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1655 u80 80) u128 128),(R u117 Z2862 117),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R Z699 u80 80),Z7514,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1996 7),Z3231,Z5772⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z7745 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R (R Z2289 u100 100) u107 107),Z3616,Z6634⟩,⟨(R Z1363 u28 28),(R Z2501 u128 128),(R (R Z4951 u26 26) u90 90),(R Z6849 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6891 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1393,(R u116 Z2590 116),Z5034⟩,⟨⟨Z436,Z7273,Z436,Z436⟩,Z1758,(R u121 Z2961 121),Z5486⟩,⟨⟨(R u71 Z749 71),(R Z7588 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2089 57),Z3372,(R Z5986 u68 68)⟩,⟨⟨(R Z1124 u118 118),Z7809,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u62 Z2351 62),Z3758,(R (R Z6749 u68 68) u80 80)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6932 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u29 Z1555 29),(R u116 Z2649 116),Z5297⟩,⟨⟨(R u76 Z588 76),(R Z7353 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u36 Z1820 36),(R u57 (R u43 Z3030 43) 57),Z5616⟩,⟨⟨(R u65 Z845 65),Z7627,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2175,Z3446,(R Z6298 u80 80)⟩,⟨(R u71 Z1158 71),Z2404,Z3825,(R (R Z6792 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7055,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1604,Z2825,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z653,(R Z7467 u80 80),Z653,Z653⟩,(R u117 Z1911 117),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5726 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7715,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u43 Z2245 43),Z3546,Z6502⟩,⟨(R u120 Z1217 120),(R Z2452 u107 107),Z3880,(R Z6832 u68 68)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7153,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1659,Z2868,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),(R Z7523 u28 28),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u71 Z2012 71),(R (R Z3235 u61 61) u64 64),Z5827⟩,⟨⟨(R u117 Z1056 117),(R Z7751 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2318 u61 61),Z3658,Z6670⟩,⟨Z1370,(R (R Z2506 u80 80) u128 128),(R (R Z4980 u38 38) u102 102),(R Z6858 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6895,Z35,Z35⟩,(R u76 Z1439 76),Z2632,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u76 Z477 76),(R (R Z7297 u28 28) u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1762 u100 100),(R u62 (R u57 Z2966 57) 62),Z5494⟩,⟨⟨Z774,(R Z7592 u28 28),Z774,Z774⟩,(R u121 Z2119 121),Z3382,(R Z6002 u68 68)⟩,⟨⟨(R Z1128 u118 118),Z7824,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u62 Z2364 62),Z3763,(R Z6756 u68 68)⟩⟩,⟨⟨⟨Z287,(R Z6939 u80 80),Z287,Z287⟩,(R u29 Z1566 29),(R u120 (R u116 Z2703 116) 120),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z7359 u28 28),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,(R u36 Z1827 36),(R u57 (R u43 Z3034 43) 57),Z5633⟩,⟨⟨(R u65 Z853 65),(R Z7689 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2185,Z3470,Z6374⟩,⟨(R u71 Z1167 71),Z2425,Z3859,(R Z6799 u68 68)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7063,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2851 u53 53),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z676 u30 30),(R Z7483 u80 80),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u7 Z1981 7),(R Z3120 u128 128),(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7736 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u36 Z2253 36),Z3577,Z6530⟩,⟨(R u120 Z1228 120),Z2472,Z3886,(R (R Z6840 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z7185,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1692 65),(R u120 (R u116 Z2923 116) 120),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z7528 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2019 71),Z3257,Z5842⟩,⟨⟨Z1077,(R Z7763 u28 28),Z1077,Z1077⟩,Z2325,Z3670,(R (R Z6716 u68 68) u80 80)⟩,⟨Z1375,(R u121 (R u117 Z2538 117) 121),Z4986,(R Z6865 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6900,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R u116 Z2640 116),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z493,(R Z7302 u80 80),Z493,Z493⟩,(R u43 (R u36 Z1767 36) 43),(R u126 (R u121 Z2996 121) 126),Z5508⟩,⟨⟨(R Z781 u12 12),Z7601,(R Z781 u12 12),(R Z781 u12 12)⟩,Z2157,Z3388,(R Z6026 u68 68)⟩,⟨(R u7 Z1137 7),(R u126 Z2384 126),Z3780,(R (R Z6764 u68 68) u80 80)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6967,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1588,(R u117 Z2761 117),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨(R Z621 u5 5),(R Z7416 u80 80),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u36 Z1836 36),(R u121 Z3055 121),Z5645⟩,⟨⟨(R u20 Z877 20),(R Z7694 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u43 Z2194 43),Z3500,Z6418⟩,⟨(R u71 Z1174 71),Z2435,Z3863,(R Z6809 u68 68)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7072 u28 28) u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1634,(R u120 (R u117 Z2855 117) 120),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z686,Z7497,Z686,Z686⟩,(R u7 Z1990 7),(R u126 Z3206 126),(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),(R Z7741 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2280,Z3593,Z6602⟩,⟨(R u121 Z1277 121),Z2481,(R (R Z4942 u26 26) u90 90),(R (R Z6844 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z7204,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1700 65),(R u57 Z2946 57),Z5437⟩,⟨⟨(R u7 Z720 7),Z7548,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2030,(R (R Z3261 u125 125) u128 128),(R Z5954 u68 68)⟩,⟨⟨Z1103,Z7777,Z1103,Z1103⟩,Z2334,Z3712,(R Z6726 u68 68)⟩,⟨Z1379,(R u121 (R u117 Z2550 117) 121),(R (R Z5004 u38 38) u102 102),(R Z6878 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6888,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1390,(R Z2584 u52 52),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u65 Z428 65),Z7265,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1712,(R u121 Z2955 121),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R Z7578 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2078 u100 100) u102 102),Z3333,(R Z5974 u68 68)⟩,⟨⟨Z1110,Z7800,Z1110,Z1110⟩,(R Z2346 u125 125),Z3737,(R Z6741 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6925,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1547 u90 90) u93 93),(R u116 Z2646 116),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7331,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u57 (R u43 Z3021 43) 57),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z7614,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2169,Z3428,Z6142⟩,⟨(R u7 Z1146 7),Z2401,Z3822,(R (R Z6786 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7012,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1601 u93 93),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z7448 u28 28) u80 80),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),(R (R Z3092 u52 52) u64 64),(R (R Z5711 u38 38) u102 102)⟩,⟨⟨(R Z913 u84 84),Z7708,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2242,Z3522,Z6450⟩,⟨(R u20 Z1193 20),(R Z2449 u107 107),Z3875,(R (R Z6819 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7097 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1656 u80 80) u128 128),(R u117 Z2863 117),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R Z700 u80 80),Z7515,(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1997 7),(R (R Z3232 u61 61) u64 64),Z5777⟩,⟨⟨Z1023,(R Z7748 u28 28),Z1023,Z1023⟩,Z2295,Z3619,Z6638⟩,⟨(R Z1364 u28 28),(R (R Z2503 u80 80) u128 128),Z4953,(R Z6851 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6892,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u76 Z1426 76),(R u116 Z2602 116),Z5041⟩,⟨⟨Z440,Z7277,Z440,Z440⟩,(R (R Z1759 u100 100) u102 102),(R u121 Z2962 121),Z5487⟩,⟨⟨(R u71 Z751 71),(R Z7589 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 (R u43 Z2095 43) 57),Z3373,(R (R Z5990 u28 28) u68 68)⟩,⟨⟨(R Z1125 u118 118),Z7818,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u62 Z2354 62),Z3759,(R Z6750 u68 68)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6933 u80 80),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u29 Z1557 29),Z2665,Z5312⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z7354 u28 28),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,(R u36 Z1822 36),(R u57 Z3031 57),Z5625⟩,⟨⟨(R u65 Z847 65),(R Z7633 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2177,Z3449,(R Z6306 u80 80)⟩,⟨(R u71 Z1161 71),Z2405,Z3830,(R Z6793 u68 68)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7058 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1605 u93 93),(R (R Z2848 u53 53) u56 56),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z654,(R Z7469 u80 80),Z654,Z654⟩,(R u117 Z1914 117),(R u116 Z3105 116),(R (R Z5730 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z7733 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u43 (R u36 Z2247 36) 43),Z3548,Z6506⟩,⟨Z1222,(R Z2453 u107 107),Z3881,(R Z6834 u68 68)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z7163,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1666 1),Z2869,(R (R Z5403 u26 26) u90 90)⟩,⟨⟨Z705,(R Z7524 u28 28),Z705,Z705⟩,(R u71 Z2013 71),Z3254,Z5830⟩,⟨⟨(R u117 Z1062 117),(R Z7754 u28 28),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2319 u61 61),Z3661,Z6674⟩,⟨Z1372,Z2507,Z4981,(R Z6859 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6896,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1442 u84 84) u90 90),(R Z2634 u52 52),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z479 76),(R Z7298 u80 80),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1763 u102 102),(R u62 (R u57 Z2970 57) 62),Z5498⟩,⟨⟨Z778,(R Z7593 u28 28),Z778,Z778⟩,(R u121 Z2126 121),Z3384,(R Z6010 u68 68)⟩,⟨⟨Z1129,Z7827,Z1129,Z1129⟩,(R u62 Z2367 62),Z3775,(R Z6757 u68 68)⟩⟩,⟨⟨⟨Z290,(R Z6941 u80 80),Z290,Z290⟩,Z1584,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z7367,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,(R u36 Z1829 36),(R u121 Z3045 121),Z5636⟩,⟨⟨(R u65 Z854 65),(R Z7690 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2186,Z3471,Z6382⟩,⟨(R u71 Z1169 71),Z2429,Z3860,(R Z6802 u68 68)⟩⟩,⟨⟨⟨Z334,Z7064,Z334,Z334⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R u117 Z2852 117) 120),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z683,(R Z7491 u28 28),Z683,Z683⟩,(R u7 Z1984 7),(R u62 Z3191 62),(R (R Z5737 u38 38) u102 102)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7737 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2254,Z3579,(R Z6538 u28 28)⟩,⟨(R Z1229 u84 84),(R Z2475 u64 64),(R (R Z4921 u26 26) u90 90),(R (R Z6841 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7193 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1694 65),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z7530 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2021 71),(R (R Z3258 u125 125) u128 128),Z5845⟩,⟨⟨Z1079,Z7769,Z1079,Z1079⟩,Z2326,Z3689,(R (R Z6721 u28 28) u68 68)⟩,⟨Z1376,(R u121 Z2541 121),Z4989,(R Z6866 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6918,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R u116 Z2642 116),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z7303 u80 80),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R u43 (R u36 Z1773 36) 43),(R u126 (R u121 Z2997 121) 126),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),Z7605,(R Z783 u12 12),(R Z783 u12 12)⟩,Z2159,Z3390,Z6030⟩,⟨(R u7 Z1139 7),(R u126 Z2386 126),Z3783,(R (R Z6769 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6988,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1589,(R u117 Z2764 117),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨Z629,(R (R Z7434 u28 28) u80 80),Z629,Z629⟩,(R (R u36 Z1839 36) u52 52),(R u121 Z3057 121),Z5646⟩,⟨⟨Z897,(R Z7696 u28 28),Z897,Z897⟩,(R u43 Z2198 43),Z3501,Z6430⟩,⟨(R u71 Z1175 71),Z2437,Z3864,(R Z6810 u68 68)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7074 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1637,(R u120 Z2856 120),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z687,Z7498,Z687,Z687⟩,(R u7 Z1992 7),(R u126 Z3209 126),(R (R Z5746 u38 38) u102 102)⟩,⟨⟨(R u20 Z973 20),(R Z7742 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u76 Z2281 76),Z3596,Z6610⟩,⟨(R (R Z1282 u90 90) u93 93),Z2482,(R (R Z4946 u26 26) u90 90),(R (R Z6845 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7216,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1701 65),(R u121 Z2949 121),Z5438⟩,⟨⟨(R u7 Z722 7),Z7549,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z2035 36),Z3318,(R Z5958 u68 68)⟩,⟨⟨Z1104,Z7778,Z1104,Z1104⟩,Z2336,Z3713,(R Z6727 u68 68)⟩,⟨Z1381,(R u121 (R u117 Z2551 117) 121),(R (R Z5005 u38 38) u102 102),Z6884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6889,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1391,(R Z2586 u52 52),Z5016⟩,⟨⟨(R u65 Z430 65),Z7267,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u36 Z1726 36),(R u121 Z2956 121),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),Z7581,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2083,Z3337,(R Z5978 u68 68)⟩,⟨⟨Z1113,Z7804,Z1113,Z1113⟩,(R Z2347 u125 125),Z3754,(R Z6743 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1553,(R u116 Z2647 116),Z5291⟩,⟨⟨(R u76 Z576 76),(R Z7343 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1817 u67 67) u107 107),(R u57 Z3022 57),(R (R Z5607 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),Z7615,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2171,Z3441,Z6182⟩,⟨(R u7 Z1148 7),(R u43 Z2402 43),Z3823,(R (R Z6788 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7031,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1602 u93 93),(R (R u117 Z2771 117) u125 125),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z7461 u80 80),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1897 u5 5) u53 53),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5715 u38 38) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7713,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u43 Z2243 43),Z3524,Z6490⟩,⟨(R Z1206 u56 56),(R Z2450 u107 107),Z3876,(R (R Z6829 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7132 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1657 u80 80) u128 128),(R u117 Z2865 117),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R Z701 u80 80),Z7518,(R Z701 u80 80),(R Z701 u80 80)⟩,(R u71 Z2007 71),(R (R Z3233 u61 61) u64 64),Z5817⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7749 u28 28),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z2310,Z3620,Z6642⟩,⟨Z1368,(R (R Z2504 u80 80) u128 128),(R (R Z4955 u38 38) u102 102),(R Z6852 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6893,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1427,(R Z2611 u118 118),Z5056⟩,⟨⟨(R u76 Z470 76),(R Z7293 u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z2963 121),Z5488⟩,⟨⟨(R Z754 u80 80),(R Z7590 u28 28),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u121 Z2115 121),Z3376,(R Z5994 u68 68)⟩,⟨⟨(R Z1126 u118 118),Z7820,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u62 Z2358 62),Z3760,(R Z6751 u68 68)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z6936 u28 28) u80 80),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1560,(R u120 (R u116 Z2693 116) 120),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z7355 u28 28),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,(R u36 Z1823 36),(R u57 (R u43 Z3032 43) 57),Z5630⟩,⟨⟨(R u65 Z849 65),(R Z7649 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2180,Z3452,(R Z6322 u80 80)⟩,⟨(R u71 Z1163 71),(R u43 Z2407 43),Z3854,(R (R Z6796 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7060,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1606,(R (R Z2849 u53 53) u56 56),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z657,(R Z7470 u80 80),Z657,Z657⟩,(R (R Z1919 u69 69) u102 102),(R u116 Z3106 116),(R (R Z5731 u38 38) u102 102)⟩,⟨⟨(R Z943 u3 3),(R Z7734 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u43 Z2248 43),Z3550,Z6518⟩,⟨(R u120 Z1223 120),Z2454,Z3882,(R Z6835 u68 68)⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u80 80),(R Z7173 u80 80),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,(R u1 Z1672 1),(R u120 (R u116 Z2910 116) 120),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7526 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2016 71),Z3255,Z5837⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z7759 u28 28),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2322,Z3663,(R Z6713 u68 68)⟩,⟨Z1373,(R u57 Z2509 57),Z4984,(R Z6860 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6897,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1461 29),(R Z2635 u52 52),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u76 Z481 76),(R Z7299 u80 80),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1764 u100 100) u102 102),(R u62 (R u57 Z2971 57) 62),Z5501⟩,⟨⟨(R Z779 u12 12),(R Z7594 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u121 Z2128 121),Z3385,(R Z6014 u68 68)⟩,⟨⟨(R u7 Z1132 7),Z7834,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2377 126),Z3776,(R Z6759 u68 68)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6942 u80 80),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1585,(R u117 Z2757 117),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨Z599,Z7392,Z599,Z599⟩,(R u36 Z1831 36),(R u121 Z3046 121),Z5637⟩,⟨⟨(R u65 Z856 65),(R Z7692 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2187,Z3472,Z6406⟩,⟨(R u71 Z1171 71),Z2430,Z3861,(R Z6803 u68 68)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7068 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 (R u117 Z2853 117) 120),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z684,Z7493,Z684,Z684⟩,(R u7 Z1986 7),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5741 u38 38) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7738 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u36 Z2256 36),Z3589,(R Z6542 u28 28)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z2477 u64 64),(R (R Z4937 u26 26) u90 90),(R (R Z6842 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7199 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1695 65),(R u57 Z2939 57),Z5433⟩,⟨⟨(R u7 Z716 7),Z7539,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2022 71),(R (R Z3259 u125 125) u128 128),Z5852⟩,⟨⟨Z1088,Z7771,Z1088,Z1088⟩,Z2330,Z3707,(R Z6723 u68 68)⟩,⟨Z1377,(R u121 Z2542 121),Z4990,(R Z6874 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6919,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u126 Z1541 126),(R u116 Z2643 116),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u76 Z520 76),(R Z7304 u80 80),(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),Z3018,(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R Z784 u12 12),Z7607,(R Z784 u12 12),(R Z784 u12 12)⟩,Z2162,Z3422,Z6050⟩,⟨(R u7 Z1141 7),(R u126 Z2390 126),Z3784,(R Z6778 u68 68)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6992 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1597,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z7437 u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R u36 Z1842 36) u52 52),(R u121 Z3059 121),Z5652⟩,⟨⟨Z909,Z7701,Z909,Z909⟩,(R u43 Z2207 43),Z3505,Z6434⟩,⟨Z1182,Z2441,Z3866,(R Z6811 u68 68)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7075 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1643,(R u120 Z2859 120),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z695,(R Z7502 u28 28),Z695,Z695⟩,(R u7 Z1993 7),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5752 u38 38) u102 102)⟩,⟨⟨(R u20 Z976 20),(R Z7743 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u76 Z2284 76),Z3613,Z6614⟩,⟨Z1341,Z2485,(R (R Z4947 u26 26) u90 90),(R (R Z6847 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7217 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1703 65),(R u121 Z2951 121),Z5441⟩,⟨⟨(R u7 Z723 7),Z7557,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2054 u38 38) u56 56),Z3320,(R Z5962 u68 68)⟩,⟨⟨Z1105,Z7787,Z1105,Z1105⟩,(R Z2342 u125 125),Z3716,(R Z6732 u68 68)⟩,⟨Z1386,Z2560,(R (R Z5006 u38 38) u102 102),Z6885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17906 ok17906)
