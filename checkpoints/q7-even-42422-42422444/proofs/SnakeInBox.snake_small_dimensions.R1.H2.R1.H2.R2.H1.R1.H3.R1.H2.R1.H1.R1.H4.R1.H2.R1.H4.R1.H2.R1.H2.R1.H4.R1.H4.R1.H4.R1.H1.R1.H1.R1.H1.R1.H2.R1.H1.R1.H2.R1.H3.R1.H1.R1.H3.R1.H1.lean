import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915282369413164) (lf 101166881308714) (lf 90117)) (node (lf 125905692565637) (lf 918828889097732140) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1117012562812010586) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 138004279394392) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 125353654730852) (lf 8781695125257353756746) (lf 106507)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 1130488178260787212) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 855758701897170952) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 918817893981454360) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 136351925076026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958095056) (lf 134701180551200) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 1044936278552674324) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 1008918473160097832) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 119860458373196) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 138004279394346) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391859) (lf 114354578571296) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 918836587893719098) (lf 1071957878195994672) (lf 1335431)) (node (lf 1035923583015338118) (lf 119858310889516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 1117018059967381604) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 7674512142180183867400) (lf 1007675) (lf 1007675))) (node (node (lf 13758472325) (lf 1032203) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681342992) (lf 125352782102580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675162) (lf 1130488178797658132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 76968632778764) (lf 3408153) (lf 3408153))) (node (node (lf 46732801122309) (lf 1008889886529028120) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575611) (lf 125357211287616) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 16845045792) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 1044917583901622294) (lf 3408201) (lf 3408201))) (node (node (lf 120956615032972) (lf 1026943867054456872) (lf 120956615032972) (lf 120956615032972)) (node (lf 12101532535098593320968) (lf 1117004865827848268) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315693613) (lf 1130531061630828592) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 90165859401764) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000343173) (lf 13422362635) (lf 12348751942) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1116987273641803820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 134705744666728) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 74771488571400) (lf 1941725) (lf 1941725))) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 8265042167208377647162) (lf 1466515) (lf 1466515)) (node (lf 1843421) (lf 137998775877654) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 7010555458514021908492) (lf 3162407) (lf 3162407))) (node (node (lf 1252017190627065862) (lf 918828887084204072) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115624272048) (lf 9150539933640156676168) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616103) (lf 1103492970386636836) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178841) (lf 82469278236694) (lf 3178841) (lf 3178841))) (node (node (lf 12819095703) (lf 864785690750517292) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 9150593983432754987092) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 1130514569895690302) (lf 131407076245678) (lf 131407076245678)) (node (lf 954846692946640920) (lf 936838888352776228) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1368199) (lf 1026940570868416602) (lf 8560199081786545356862) (lf 1368199)) (node (lf 130304007577741) (lf 13422362676) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 134702523547656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 837753102030815256) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 8486484160886587736122) (lf 12013854871) (lf 12013854871)) (node (lf 15101321375) (lf 1130531059885998102) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 828744804740546580) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 8456142888) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369674947) (lf 109959619362888) (lf 15369674947) (lf 15369674947)) (node (lf 57731273498665) (lf 1130517866820010022) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 1044919782925336602) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 102266124582956) (lf 3422871587) (lf 3422871587)) (node (lf 13758980237) (lf 123159932829786) (lf 13758980237) (lf 13758980237)) (node (lf 2007219) (lf 138004682096710) (lf 2007219) (lf 2007219)) (node (lf 126453166161960) (lf 999900283486847014) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 155659) (lf 102263909990452) (lf 12348604458) (lf 155659)) (node (lf 125355399856260) (lf 8043735273822407524396) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1026943868799320160) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 1103512766159634536) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155211) (lf 15436177510) (lf 1044957166320730200) (lf 1155211)) (node (lf 16040468655) (lf 1035947767908483124) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189259) (lf 1103478675124649996) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 1044909887320539144) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 8412670144302153367576) (lf 10134659219) (lf 10134659219)) (node (lf 137451705688242) (lf 8043699256020504772672) (lf 137451705688242) (lf 137451705688242)) (node (lf 140752589652176) (lf 16844668960) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 1044916484390305812) (lf 3408193) (lf 3408193))) (node (node (lf 10404368998033136959498) (lf 981901273039798312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106338197510) (lf 8486511192379956658252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930564976683) (lf 1103486374122078256) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 1044949469739221024) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 1026922978950807610) (lf 1044931877553094704) (lf 1597579)) (node (lf 26940786663433) (lf 8486511174787770613804) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085524113) (lf 15435907174) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007709) (lf 675614713043927048) (lf 1007709) (lf 1007709))) (node (node (lf 253969) (lf 1026904284635398168) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 136347495776308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 134702523645972) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 12885770304) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426148) (lf 138004682096672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 2214846487) (lf 1035953265466703912) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035209) (lf 1117004866230616140) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 16443179078) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 792723699068698660) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 1008918476045942860) (lf 1044946176573243466) (lf 11074117765)) (node (lf 1417261) (lf 1116987274044571692) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1103464381204840456) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 6493992579054663139336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695883) (lf 918817891967991832) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 8043699252721969889338) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 936849886958714892) (lf 3408169) (lf 3408169))) (node (node (lf 10671562903) (lf 1035922479140667432) (lf 10671562903) (lf 10671562903)) (node (lf 140750441873584) (lf 9150566955237920948296) (lf 140750441873584) (lf 140750441873584)) (node (lf 65427854647335) (lf 1130525563267301412) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359067) (lf 936831191771381782) (lf 3359067) (lf 3359067))) (node (node (lf 35736342749209) (lf 981879282806980652) (lf 35736342749209) (lf 35736342749209)) (node (lf 981897982156300426) (lf 1026937271729553492) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931)) (node (lf 83569997447179) (lf 8781695104366632828964) (lf 83569997447179) (lf 83569997447179)))) (node (node (node (lf 79790579942186610048679940) (lf 14630871130) (lf 1044946171204288582) (lf 79790579942186610048679940)) (node (lf 129754184654988) (lf 981896874993221684) (lf 129754184654988) (lf 129754184654988)) (node (lf 1720470) (lf 134699301781512) (lf 1720470) (lf 1720470)) (node (lf 3514795) (lf 792708305905909768) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 864774698452910104) (lf 3288604689) (lf 3288604689)) (node (lf 101167016493206) (lf 8412724206189379584058) (lf 101167016493206) (lf 101167016493206)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 81368558338068) (lf 3375413) (lf 3375413))) (node (node (lf 10330573015638421454868) (lf 1008908577555300392) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14295834757) (lf 8043735291414593568844) (lf 14295834757) (lf 14295834757)) (node (lf 66527500738633) (lf 1103509463195516966) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 792724797103849504) (lf 3424613) (lf 3424613))) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323533) (lf 1026940568922259546) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 138002265997386) (lf 1859795) (lf 1859795)) (node (lf 1138728) (lf 936839987327451174) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 548899) (lf 125353654517812) (lf 999910174259494954) (lf 548899)) (node (lf 10846892702916925472774) (lf 954857686116761644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1712209) (lf 1117015860944126048) (lf 1712209) (lf 1712209)) (node (lf 140754200461544) (lf 630578720528236552) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9887652990688889487364) (lf 868363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731410598) (lf 119855223881780) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 104576584825608357357961242) (lf 137998105100300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 8560226073697495678984) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 954846692342661144) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 16845832224) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 999880487445659668) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 116556688949288) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453641) (lf 1008918475173527628) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1103492971191943216) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506553) (lf 6494001601647080685604) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 1116994971498381370) (lf 999895880608448560) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1008900882987483180) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322190992) (lf 16643981418) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 828744803935240200) (lf 2105595) (lf 2105595))) (node (node (lf 253959) (lf 7084324427007554584600) (lf 253959) (lf 253959)) (node (lf 105564995960976) (lf 7527136375461634375738) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321741) (lf 137998641971220) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 8781397853597086302220) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235077) (lf 10201415704) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 12885934144) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 1103478676735262756) (lf 15369789605) (lf 15369789605)) (node (lf 3260753) (lf 792716002487304214) (lf 3260753) (lf 3260753))) (node (node (lf 4228112411) (lf 125352782102568) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 981901274113589332) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 138002669437008) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539327) (lf 8781442902787499622436) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1351813) (lf 1117004867103031372) (lf 1071971072872398928) (lf 1351813)) (node (lf 24741897609229) (lf 1026926274868150324) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 137997836353544) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018049) (lf 738665111585325064) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433759) (lf 1026904284635496472) (lf 1433759) (lf 1433759)) (node (lf 12819308723) (lf 918836585679126586) (lf 12819308723) (lf 12819308723)) (node (lf 69825364451359) (lf 134702523662358) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 1071933684510670860) (lf 3195179) (lf 3195179))) (node (node (lf 1302679) (lf 94566456066088) (lf 1302679) (lf 1302679)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 131407143526567) (lf 1103478676869480486) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 1044919782924877850) (lf 3490139) (lf 3490139))) (node (node (lf 10625612834976808763408) (lf 1116987273641361452) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 51132727140427) (lf 1117009263874359380) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007667) (lf 134703730999366) (lf 1007667) (lf 1007667)) (node (lf 83571944439832) (lf 792724799788285990) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 110511187370117) (lf 15033491552) (lf 1044949469739221062) (lf 110511187370117)) (node (lf 3288719403) (lf 13690830900) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 1130517864806744072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 8781442887394336833544) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 8265042148516679974936) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 1008908579568877626) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 1130507970409906202) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 101715094462601) (lf 12482723880) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369609349) (lf 954875278302806092) (lf 15369609349) (lf 15369609349)) (node (lf 136904835916005) (lf 16845832234) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 4697964576) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 8265042159511796252716) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 126458467762266) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 1103512764146368586) (lf 991349) (lf 991349)) (node (lf 94561490010123) (lf 8560199068592405823526) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 1204357) (lf 136348770959412) (lf 101166881488944) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8265123224305089069100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553310987325458780586000) (lf 1117015861346893920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056315) (lf 6124985639985762959368) (lf 2056315) (lf 2056315))) (node (node (lf 11611021453) (lf 16643981319) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605713) (lf 123153758814260) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066907) (lf 1130525561656688652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 675616912738271244) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 981890280339488832) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 134703730999328) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 101165136347158) (lf 3227975) (lf 3227975))) (node (node (lf 10403094669) (lf 119853881704488) (lf 10403094669) (lf 10403094669)) (node (lf 57730333810761) (lf 1026932873683042380) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 134701986283568) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 8560036937906308562980) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483101701) (lf 1008916276754251848) (lf 936853188446388286) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 1026915281496997932) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107603027) (lf 137999045009434) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 738665108095631368) (lf 2105581) (lf 2105581))) (node (node (lf 81605370723245044590002182) (lf 8043555118842196099096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 864793390150582330) (lf 3557187603) (lf 3557187603)) (node (lf 14832853197) (lf 1103509461987557396) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 76971719868428) (lf 3277089) (lf 3277089))) (node (node (lf 10256524826167014998022) (lf 10201579544) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926222913568) (lf 8043735289215570313288) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676901) (lf 138001058660388) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 101165136805910) (lf 3424597) (lf 3424597))) (node (node (lf 6375858207) (lf 136347495776296) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385855918090) (lf 8412724220483030745172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902862) (lf 134705745166440) (lf 16040902862) (lf 16040902862)) (node (lf 83571943735320) (lf 1044936279626416164) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 319495) (lf 14228185172) (lf 1071984267011932264) (lf 319495)) (node (lf 11068532857727317475340) (lf 954873077803057204) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262509879316) (lf 1130494775062216712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 8264979098121896673304) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 954865382698156090) (lf 12819308695) (lf 12819308695)) (node (lf 15101321435) (lf 1130514567211335702) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 8781695091172493295628) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346069) (lf 123151745187880) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295834819) (lf 125357748158536) (lf 14295834819) (lf 14295834819)) (node (lf 130857387704486) (lf 1103486373450989606) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375457) (lf 792718202718519322) (lf 3375457) (lf 3375457))) (node (node (lf 1335331) (lf 7822257251347178405932) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601153036) (lf 1117009264277127252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395718072385586) (lf 16845045830) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 109960491499560) (lf 101166210400294) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 900799099506311300) (lf 15301640199) (lf 1071984262045827142) (lf 900799099506311300)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 1103509461182251016) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 1044936277747367944) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 9150485864056349065240) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 12986944727638820388896) (lf 137999044771866) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 7674593213570546450452) (lf 3440955) (lf 3440955))) (node (node (lf 101165338640532) (lf 954873077803057192) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026932878649868420) (lf 8265123241897275113548) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1117020816129425608) (lf 138002668585002) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 114361557975072) (lf 3457387) (lf 3457387))) (node (node (lf 55528894308389) (lf 7822338316140471222316) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1103509466014089296) (lf 2040053) (lf 2040053)) (node (lf 954857684640038923) (lf 8781587019075087368230) (lf 954857684640038923) (lf 954857684640038923)))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 855780690384781354) (lf 155653)) (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 138004682096728) (lf 8523800679) (lf 8523800679))) (node (node (lf 221195) (lf 126453166194790) (lf 999913472794493008) (lf 221195)) (node (lf 7449600047) (lf 116556688949300) (lf 7449600047) (lf 7449600047)) (node (lf 12691792317210304249880) (lf 137998104789004) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 909801896486158344) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 112160387203096) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 12483280954) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589668572) (lf 137999715434528) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309887) (lf 8560145015501272629268) (lf 3309887) (lf 3309887))) (node (node (lf 50031738740763) (lf 1026932871938015272) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 9150566957436944203852) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080077512) (lf 138004682096682) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424627) (lf 5906153504) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 981886982408585274) (lf 936845484885590064) (lf 1597575)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 125352782151780) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 666607517547266056) (lf 2056411) (lf 2056411))) (node (node (lf 13758734477) (lf 774702701744554008) (lf 13758734477) (lf 13758734477)) (node (lf 11215908654132681310224) (lf 15435874356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029609626) (lf 137998641659924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 76970511826956) (lf 3424537) (lf 3424537))) (node (node (lf 10182836929063844724740) (lf 123155503644696) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115691405487) (lf 1026926276613275712) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418583777378) (lf 138003608223776) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3195211) (lf 6493992586751244533782) (lf 3195211) (lf 3195211))) (node (node (lf 14765162636) (lf 123152416636968) (lf 14765162636) (lf 14765162636)) (node (lf 15638077641) (lf 112158642618444) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1103512762401538096) (lf 7315497005) (lf 7315497005)) (node (lf 3506557) (lf 1044925280483098660) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074084997) (lf 13422911560) (lf 127555697705030) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 94566456573996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 1103458883646619656) (lf 1794259) (lf 1794259)) (node (lf 1153058959936815324) (lf 936823494652723208) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1695889) (lf 9150359763266782461976) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 900822187169611834) (lf 12550824099) (lf 12550824099)) (node (lf 14832804045) (lf 1103472078725873686) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 792710506137124876) (lf 3211559) (lf 3211559))) (node (node (lf 10268893331) (lf 954857684640038952) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 954873080621727816) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 1103496268921569316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227993) (lf 999881586957139990) (lf 3227993) (lf 3227993))) (node (node (lf 14966579351) (lf 900814488306352172) (lf 14966579351) (lf 14966579351)) (node (lf 981897982156300482) (lf 1008922873220038740) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407076245678) (lf 1130517868430622782) (lf 131407076245678) (lf 131407076245678)) (node (lf 981868290710913048) (lf 999889283538681892) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 1122313) (lf 1035947770391609434) (lf 936853182003937342) (lf 1122313)) (node (lf 130303739076749) (lf 1117002666804314164) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967005335) (lf 138001058430984) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 7527136356769936703512) (lf 2214731785) (lf 2214731785)) (node (lf 12819161239) (lf 981886980462428218) (lf 12819161239) (lf 12819161239)) (node (lf 14967070927) (lf 1130534358420930582) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 675621313871790100) (lf 3211569) (lf 3211569))) (node (node (lf 48930482233365) (lf 918836583665713192) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295867593) (lf 136352864600136) (lf 14295867593) (lf 14295867593)) (node (lf 66527500755017) (lf 134701315194918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539297) (lf 747687700647411744) (lf 3539297) (lf 3539297))) (node (node (lf 6644097059) (lf 8043645201829859950636) (lf 6644097059) (lf 6644097059)) (node (lf 14832771277) (lf 9150593986731289870426) (lf 14832771277) (lf 14832771277)) (node (lf 2056419) (lf 1103496271471706186) (lf 2056419) (lf 2056419)) (node (lf 327687) (lf 1044936279760633894) (lf 327687) (lf 327687))))) (node (node (node (node (lf 548875) (lf 105557411659787) (lf 114361557975082) (lf 548875)) (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 828739306377019400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269899) (lf 126452293746699) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 119853881704500) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 134702523580428) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 1071931485487415304) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 8486457120597125791768) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 8265060184905422045248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 134701985955872) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 909808494495481876) (lf 3440961) (lf 3440961))) (node (node (lf 10404369013426501148682) (lf 1008922871206674472) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1646665) (lf 1008918473831350348) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 122052099637280) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 102261695397895) (lf 8560199074089963962416) (lf 1335443)) (node (lf 57727649128487) (lf 1008900881645305900) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322191048) (lf 126452293779558) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958557) (lf 6051207670890045292552) (lf 958557) (lf 958557))) (node (node (lf 385041) (lf 10200875032) (lf 385041) (lf 385041)) (node (lf 105564995961004) (lf 8456585268) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869909) (lf 138001058529300) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 738667310608580620) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 1026904286380720152) (lf 14295408787) (lf 14295408787)) (node (lf 12819325103) (lf 1116998268758081600) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418583777316) (lf 1103473179177041956) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3178833) (lf 747680006213517334) (lf 3178833) (lf 3178833))) (node (node (lf 4228128799) (lf 125351439925288) (lf 4228128799) (lf 4228128799)) (node (lf 127557309112456) (lf 8265123246295321624660) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307430383788) (lf 16845832262) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408255) (lf 7674638258362913259556) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1155205) (lf 112159515033676) (lf 114361558040656) (lf 1155205)) (node (lf 26941055131685) (lf 102261695397940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 828752500516749320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302663) (lf 954846689523826712) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 8265060181606887161914) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 137998775959574) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 101164465717260) (lf 3457321) (lf 3457321))) (node (node (lf 1253527) (lf 94565113888808) (lf 1253527) (lf 1253527)) (node (lf 1597507) (lf 981894678385999944) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1103509463061299236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 8560226081394077073430) (lf 3391835) (lf 3391835))) (node (node (lf 35736342700049) (lf 1008900880973856812) (lf 35736342700049) (lf 35736342700049)) (node (lf 981896882577490058) (lf 126458065109076) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 1103509464806129726) (lf 974899) (lf 974899)) (node (lf 10201653272) (lf 101166210170918) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 79791760533807327459983364) (lf 1117012563415990362) (lf 1071967769371164742) (lf 79791760533807327459983364)) (node (lf 129753983254668) (lf 1008918473160097844) (lf 129753983254668) (lf 129753983254668)) (node (lf 1818774) (lf 137997836664840) (lf 1818774) (lf 1818774)) (node (lf 3383707) (lf 7674638242969750470664) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (node (lf 104465954029718) (lf 8486511182484352008250) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690018385) (lf 137999044395034) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 936830091722489876) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421438472) (lf 1026922976333217832) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15369576581) (lf 8265096220299510841420) (lf 15369576581) (lf 15369576581)) (node (lf 66527500738601) (lf 1130531060959739942) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 101166210138144) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 7527172396562072010796) (lf 12013854883) (lf 12013854883)) (node (lf 14832738445) (lf 125358956118106) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763)) (node (lf 136348502523944) (lf 91265371258918) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105972) (lf 1044946171204288554) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395977) (lf 123153758896224) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410180968632) (lf 5534689829625983565832) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9887797105876965343236) (lf 1138794) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357895706) (lf 1103492968776024076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326229) (lf 1044909887320686600) (lf 3326229) (lf 3326229))) (node (node (lf 12013723795) (lf 8265123213309972791320) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 8265123235300205346880) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 138001460477984) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 1044916484390453268) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1008926169741606952) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745223) (lf 8486529206778466173004) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 1130514568956166192) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539321) (lf 828753601907441700) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 102263037575179) (lf 1044931877553242160) (lf 1089541)) (node (lf 57727112224777) (lf 1026915280154820652) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322158224) (lf 1032298) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 675614715594063880) (lf 2056429) (lf 2056429))) (node (node (lf 385055) (lf 7379472332187444281368) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 8043645209526441345082) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241820749) (lf 1130514567077117972) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 101164465340428) (lf 3178785) (lf 3178785))) (node (node (lf 14295408773) (lf 1116976278525526040) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 7822338331533634011208) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906709733) (lf 792723702625468452) (lf 15906709733) (lf 15906709733)) (node (lf 3342673) (lf 792716003695263766) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 15435874344) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 119860995244116) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 16443179096) (lf 69826438324303) (lf 69826438324303)) (node (lf 83571943604235) (lf 101166076182564) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1105927) (lf 1026937269984591883) (lf 122058139484248) (lf 1105927)) (node (lf 59926403964965) (lf 105560230330420) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262711230546) (lf 1103472077786349576) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17248821441) (lf 8560027915313891016712) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695903) (lf 83569997676568) (lf 1695903) (lf 1695903)) (node (lf 12416606375) (lf 112162668904506) (lf 12416606375) (lf 12416606375)) (node (lf 12913153249393756454942) (lf 138001058545686) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 909804096448970764) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 105557411659816) (lf 1253401) (lf 1253401)) (node (lf 1859779) (lf 9150593976835685220424) (lf 1859779) (lf 1859779)) (node (lf 130857454854370) (lf 1130500274633703462) (lf 130857454854370) (lf 130857454854370)) (node (lf 3244383) (lf 828753601236353050) (lf 3244383) (lf 3244383))) (node (node (lf 10625756950164884619280) (lf 94566456131628) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 59928820162635) (lf 116556689129556) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 138002265882694) (lf 811091) (lf 811091)) (node (lf 94567328481320) (lf 8560081975002093977638) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 110511187435657) (lf 15033171979) (lf 1071971067906097222) (lf 110511187435657)) (node (lf 3288719399) (lf 1117004865827602484) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 134699301928968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 101164197134344) (lf 3260681) (lf 3260681))) (node (node (lf 14026940557) (lf 8412616101106624823320) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 1026922976736215098) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600517712) (lf 137999044624410) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 6493992585651732906004) (lf 3522869) (lf 3522869))) (node (node (lf 101715094446217) (lf 102263037575208) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369674885) (lf 116561923440716) (lf 15369674885) (lf 15369674885)) (node (lf 128108608659657) (lf 138001460477994) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359083) (lf 96761721258016) (lf 3359083) (lf 3359083))) (node (node (lf 29139809902627) (lf 109962706092076) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1130534361910591562) (lf 958565) (lf 958565)) (node (lf 94567328546860) (lf 8781559997477323096102) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1335429) (lf 8456142859) (lf 936849889374634032) (lf 1335429)) (node (lf 11745419427) (lf 8412697176895033917484) (lf 11745419427) (lf 11745419427)) (node (lf 12396576851988690042896) (lf 126459138850916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 6493920521460625080328) (lf 1040507) (lf 1040507))) (node (node (lf 13758505101) (lf 16644104312) (lf 13758505101) (lf 13758505101)) (node (lf 35737416572945) (lf 125351439925300) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610245001371) (lf 1103509461450686476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 8559964867118130970636) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 981868290106933272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935505438) (lf 1008911876761583680) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 138002265882656) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 82468069965846) (lf 3260743) (lf 3260743))) (node (node (lf 10335977612) (lf 14630469672) (lf 10335977612) (lf 10335977612)) (node (lf 48933703852041) (lf 126457528238156) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 138000521166896) (lf 7315742797) (lf 7315742797)) (node (lf 3391869) (lf 8781397866791225835556) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 1008916277022687304) (lf 104465953390654) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 126455380754476) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745107) (lf 137999716098084) (lf 1745107) (lf 1745107)) (node (lf 2105565) (lf 747672307484590088) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 8412490000317058220056) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (node (lf 1810651) (lf 1130531059751780372) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 999876089398771724) (lf 3326241) (lf 3326241))) (node (node (lf 10256524826167014998022) (lf 94561490010152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 8265096218100487585864) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 1103486373316771876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473749) (lf 1044936278686892054) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902830) (lf 138004682702958) (lf 16040902830) (lf 16040902830)) (node (lf 774702707851493400) (lf 1071957877390688292) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 581639) (lf 14227767307) (lf 936853181466984510) (lf 581639)) (node (lf 11068532859376786243596) (lf 981894675969933364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262711230484) (lf 137997836435464) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3195139) (lf 747672309632122888) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 8486340027006813945880) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 116560715481146) (lf 12416508055) (lf 12416508055)) (node (lf 123710025195727) (lf 1130517865746268182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 675621310113693716) (lf 3440941) (lf 3440941))) (node (node (lf 18143619768329) (lf 125351036878888) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369576643) (lf 9150611991234194735176) (lf 15369576643) (lf 15369576643)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 936849887898239002) (lf 3408225) (lf 3408225))) (node (node (lf 2617548835) (lf 8043618180232095678508) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285802504204) (lf 8412724223781565628506) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2056437) (lf 134705073340486) (lf 2056437) (lf 2056437)) (node (lf 112159246352424) (lf 909828290939273254) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 900803497552822404) (lf 15301927012) (lf 8560226109981379395658) (lf 900803497552822404)) (node (lf 4228243499) (lf 1026937269984591924) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 1130531058946473992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 1071957875511640072) (lf 3244301) (lf 3244301))) (node (node (lf 936845489248239752) (lf 900803496814116888) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638576115755) (lf 12483117114) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025212113) (lf 1130525562596212762) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 81369766379540) (lf 3473723) (lf 3473723))) (node (node (lf 828746454143238280) (lf 1026930672914726952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276696379524) (lf 8412697194487219961932) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 136355080093924) (lf 16845045802) (lf 136355080093924) (lf 136355080093924)) (node (lf 3285391) (lf 12348751904) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 119855224012890) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1130531063778312272) (lf 2007269) (lf 2007269)) (node (lf 1008900883591462956) (lf 999890383050309670) (lf 1008900883591462956) (lf 1008900883591462956)))))) (node (node (node (node (node (lf 286725) (lf 1116987274916986924) (lf 96762929217578) (lf 286725)) (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 1026943867457142880) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1130531064717836382) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 15436144742) (lf 1044949469739286608) (lf 352267)) (node (lf 11879702695) (lf 1008926169741606964) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987383320) (lf 1103472078054785036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 936823494653034504) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 918817895323631640) (lf 3422773267) (lf 3422773267)) (node (lf 11585104749883086422042) (lf 900825485704495168) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153045214564942032) (lf 134701314785312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 936830091722801172) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 13690830888) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 981896877409255500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 134702523875376) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 127550328717344) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 981886982677020730) (lf 96762929397808) (lf 1204363)) (node (lf 22542605918217) (lf 981879285223211052) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556937) (lf 136354743648356) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056379) (lf 8191020976244990836744) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 83566373699608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 126452293746740) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224362949183415074970) (lf 1103472078591655956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 909804095509102604) (lf 3490073) (lf 3490073))) (node (node (lf 10182981044251920580612) (lf 9150593950447406153752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691405471) (lf 126456722931776) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280612) (lf 134705744511008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 738672808166719510) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (node (lf 14027399305) (lf 136353133035596) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 1130534360165761072) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 828759099465662500) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122437) (lf 981896878281670732) (lf 130854232637510) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 1103463281693196296) (lf 1728707) (lf 1728707)) (node (lf 69826975096895) (lf 74772696530952) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302667) (lf 774702707247513624) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 109963645616186) (lf 12550824083) (lf 12550824083)) (node (lf 1810645) (lf 1130493676490096662) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 8560081960708442816524) (lf 3227943) (lf 3227943))) (node (node (lf 10268893331) (lf 1008900880973791272) (lf 10268893331) (lf 10268893331)) (node (lf 140750441922744) (lf 8265123239698251857992) (lf 140750441922744) (lf 140750441922744)) (node (lf 65428391780423) (lf 134701180977188) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277145) (lf 1044917583901933590) (lf 3277145) (lf 3277145))) (node (node (lf 14966841503) (lf 918828887084269612) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 1026937270387376212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 134702925807678) (lf 1007735) (lf 1007735)) (node (lf 1008889888475185176) (lf 1044925280483475492) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 40134926016521) (lf 119856096428122) (lf 8560226103384309628990) (lf 40134926016521)) (node (lf 96768634421388) (lf 109959619084340) (lf 96768634421388) (lf 96768634421388)) (node (lf 1818834) (lf 1103486371437723656) (lf 1818834) (lf 1818834)) (node (lf 3416479) (lf 101164196904968) (lf 3416479) (lf 3416479))) (node (node (lf 3288473609) (lf 8265006119719660945432) (lf 3288473609) (lf 3288473609)) (node (lf 104465954128038) (lf 119859250413626) (lf 104465954128038) (lf 104465954128038)) (node (lf 14967070879) (lf 137999044313114) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 8559964871516177481748) (lf 3260721) (lf 3260721))) (node (node (lf 48929945329673) (lf 954865381221548072) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369609417) (lf 13422805064) (lf 15369609417) (lf 15369609417)) (node (lf 66527500754985) (lf 137999850078246) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 792723697592205344) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 15906513101) (lf 1008926171754922074) (lf 15906513101) (lf 15906513101)) (node (lf 2056403) (lf 1130517869235929162) (lf 2056403) (lf 2056403)) (node (lf 1105960) (lf 1071957877524906022) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 286739) (lf 105562444922932) (lf 127555697705002) (lf 286739)) (node (lf 125355869642884) (lf 8412670155297269645356) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988130267224) (lf 630578719320277000) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1663115) (lf 126453166358630) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 14630469684) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 909801897425715208) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 137451705688218) (lf 8412634137495366893632) (lf 137451705688218) (lf 137451705688218)) (node (lf 6913040483) (lf 138000520839200) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 936830092259754004) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 123158993305676) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 134701986136112) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 127550328864800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 102263910383674) (lf 936845485422542896) (lf 1597587)) (node (lf 57727112241161) (lf 123156845821996) (lf 57727112241161) (lf 57727112241161)) (node (lf 8265082710607389065360) (lf 136354877866086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893021) (lf 6124994647185017716744) (lf 893021) (lf 893021))) (node (node (lf 647185) (lf 83571339755544) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 16643981364) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869901) (lf 1130507970007253012) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 8560027917512914272268) (lf 3244315) (lf 3244315))) (node (node (lf 10268876933) (lf 126454038577176) (lf 10268876933) (lf 10268876933)) (node (lf 12819325087) (lf 105561572851776) (lf 12819325087) (lf 12819325087)) (node (lf 15638241507) (lf 1130494776941264932) (lf 15638241507) (lf 15638241507)) (node (lf 3211601) (lf 747680007421476886) (lf 3211601) (lf 3211601))) (node (node (lf 6375612447) (lf 15301640232) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 8412697198885266473044) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 138002266783818) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 792723700276658212) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 999913478834339920) (lf 11074183301)) (node (lf 26941055131661) (lf 12482723892) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 738665110377365512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433735) (lf 981868287690702872) (lf 1433735) (lf 1433735)) (node (lf 11363716796102272647188) (lf 8412634134196832010298) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701903) (lf 1103478675795738646) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 1044936278015803404) (lf 3522857) (lf 3522857))) (node (node (lf 10671546515) (lf 11543085096) (lf 10671546515) (lf 10671546515)) (node (lf 5033746499) (lf 8486511190180933402696) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 1103512761596231716) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 999881586957287446) (lf 3440987) (lf 3440987))) (node (node (lf 53328528744465) (lf 94565113954348) (lf 53328528744465) (lf 53328528744465)) (node (lf 981897982089117834) (lf 1035944470984310868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 1130531062570352702) (lf 1007715) (lf 1007715)) (node (lf 10200743947) (lf 828759099599880230) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 79791760605864921497911300) (lf 1117012563684425818) (lf 114355115524166) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 1026932871938015284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14899888278) (lf 1103492968507588616) (lf 14899888278) (lf 14899888278)) (node (lf 3178761) (lf 792708307113869320) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 7822320290746845429784) (lf 5436219409) (lf 5436219409)) (node (lf 104465551376534) (lf 1008908578226700346) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 81369766297620) (lf 3424565) (lf 3424565))) (node (node (lf 84122774184073) (lf 1035930175722176552) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369674957) (lf 8412670172889455689804) (lf 15369674957) (lf 15369674957)) (node (lf 57731139051561) (lf 1130534359494672422) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506533) (lf 91264163037216) (lf 3506533) (lf 3506533))) (node (node (lf 15235080355) (lf 7822320301741961707564) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132620) (lf 1026940570264436826) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 1103509465611436106) (lf 1728691) (lf 1728691)) (node (lf 9060728872) (lf 999890383050162214) (lf 9060728872) (lf 9060728872))))) (node (node (node (node (lf 1106053) (lf 425995) (lf 127550328864810) (lf 1106053)) (node (lf 10847144904496058220550) (lf 9150539918246993887276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388905489) (lf 136354475212896) (lf 44535388905489) (lf 44535388905489)) (node (lf 140754200461496) (lf 666607513789169672) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 81000834017446539126980612) (lf 136348770959466) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 15033172020) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584816600607743361050) (lf 1130514566540247052) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 1071931485487562760) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 8412697165899917639704) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956079) (lf 981890278997311552) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 16442245152) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 1071938082557329428) (lf 3162439) (lf 3162439))) (node (node (lf 14698373275) (lf 1026940568519524392) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 1026932872340865100) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 1103496269726875696) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3187075) (lf 747687702794911780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 1026926277485690944) (lf 1071953475720118320) (lf 872488965)) (node (lf 57727649128457) (lf 125355869110316) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008921229187940496) (lf 136347898544234) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056413) (lf 7674521149379438624776) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 7527046284777389129752) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 1130517865612050452) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 855760899175432204) (lf 3211553) (lf 3211553))) (node (node (lf 954846693886673028) (lf 83571340296216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 112163608428616) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132901) (lf 1130500274499485732) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375445) (lf 8560081966206000955414) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 126452293746728) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 9150566961834990714964) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 16845832280) (lf 69826438324271) (lf 69826438324271)) (node (lf 105562176487435) (lf 936849888569327652) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 73735) (lf 116557561544788) (lf 127555697705048) (lf 73735)) (node (lf 26941055082509) (lf 12885426228) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1130493675550572552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303889002688) (lf 8781388844198808289288) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695919) (lf 10200973336) (lf 1695919) (lf 1695919)) (node (lf 12416606359) (lf 8265096210403906191418) (lf 12416606359) (lf 12416606359)) (node (lf 105785658228184424664121374) (lf 1130507970141470742) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 999876089399148556) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768341) (lf 116553870114856) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1008916276150272072) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 134702523793446) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3277151) (lf 1044919782924959770) (lf 3277151) (lf 3277151))) (node (node (lf 10625756967207516225552) (lf 7084387488397454164012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535388921869) (lf 136353669906516) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 138002668585030) (lf 811059) (lf 811059)) (node (lf 9328558120) (lf 8781442903887011250214) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 684626317392527492) (lf 1117015861950873696) (lf 122052099637318) (lf 684626317392527492)) (node (lf 4228259887) (lf 112158642372660) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 137997836812296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 936849886690279432) (lf 3293449) (lf 3293449))) (node (node (lf 11879456905) (lf 900803495471939608) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 125356808634426) (lf 136902151184537) (lf 136902151184537)) (node (lf 12986944728738600517664) (lf 1130514567479771162) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 7674584206371291693076) (lf 3359035) (lf 3359035))) (node (node (lf 828746454143238280) (lf 1026926274868150312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276964864194) (lf 9150539935839179931724) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 136904835915977) (lf 16844898346) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 1044931877552914464) (lf 3391851) (lf 3391851))) (node (node (lf 29140078370853) (lf 9150485875051465343020) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 1035947769519194202) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 134704133767248) (lf 958549) (lf 958549)) (node (lf 837764092583575563) (lf 936839987864404006) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1597573) (lf 9329164340) (lf 101166881636400) (lf 1597573)) (node (lf 15503515811) (lf 8486484153190006341676) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 1035953267077333092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007723) (lf 828743704423596040) (lf 1007723) (lf 1007723))) (node (node (lf 112711552868493) (lf 16643981323) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 15301640244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410684874907) (lf 1103512759985618956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 693631311247785996) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 8412724187497681911832) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 123158187999296) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 138002668584992) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 936831191234117654) (lf 3293511) (lf 3293511))) (node (node (lf 14765211796) (lf 1117012562409111592) (lf 14765211796) (lf 14765211796)) (node (lf 57729796874249) (lf 1035940072937799756) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1130525564072607792) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 101166075953188) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 13422362631) (lf 1044939579503476798) (lf 2483134469)) (node (lf 58827831877675) (lf 1035922480751755308) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 138001460928574) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 792708304429383688) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 8486276976612030644248) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 864793391492759610) (lf 1532083) (lf 1532083)) (node (lf 15101305045) (lf 1130534358286712852) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 1044912086343565324) (lf 3195173) (lf 3195173))) (node (node (lf 1252013892092182534) (lf 837764092583575592) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 141300197744817) (lf 954873079279550536) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 8560145016600784257046) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 1032232) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 1008922871877861460) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 134702925660222) (lf 131407076245678) (lf 131407076245678)) (node (lf 774702701744422923) (lf 1044925280483328036) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1122439) (lf 1117009265149542484) (lf 104459510792254) (lf 1122439)) (node (lf 97318390243469) (lf 1008916274136809524) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 1103478674856214536) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 837753100688637976) (lf 2214731789) (lf 2214731789)) (node (lf 12819259559) (lf 954865384040333370) (lf 12819259559) (lf 12819259559)) (node (lf 123710025195679) (lf 137998776336406) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 6124994653782087483412) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233367) (lf 426024) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867587) (lf 126457259802696) (lf 14295867587) (lf 14295867587)) (node (lf 66527500755045) (lf 137999849930790) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 1044936278955327514) (lf 3440993) (lf 3440993))) (node (node (lf 2885984291) (lf 8412553061706957799468) (lf 2885984291) (lf 2885984291)) (node (lf 14027432139) (lf 8486511200076538052698) (lf 14027432139) (lf 14027432139)) (node (lf 2007267) (lf 138003608223814) (lf 2007267) (lf 2007267)) (node (lf 123154362794024) (lf 936849888703545382) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 900803498022609030) (lf 15301640203) (lf 999910174259609674) (lf 900803498022609030)) (node (lf 7449468971) (lf 116555346772020) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 1103512759717183496) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 855758700689211400) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1116994970223198266) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490641) (lf 1130531060154433562) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 8560081965106489327636) (lf 3506491) (lf 3506491))) (node (node (lf 101165338640520) (lf 13422362664) (lf 101165338640520) (lf 101165338640520)) (node (lf 1026937276964814980) (lf 8486484170782192386124) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 128108541542600) (lf 138003608223786) (lf 128108541542600) (lf 128108541542600)) (node (lf 3482023) (lf 127555697704992) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 8265060173910305767468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130534362313244752) (lf 2007253) (lf 2007253)) (node (lf 1008900880973791243) (lf 1044926379995103270) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 548869) (lf 94566456066059) (lf 1044931877552914474) (lf 548869)) (node (lf 1026915284114751620) (lf 918828890439909420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 125359358771296) (lf 14966989007) (lf 14966989007)) (node (lf 13872496543863466164312) (lf 1130534363252768862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 614411) (lf 15435874315) (lf 8781695128555888640080) (lf 614411)) (node (lf 12819243183) (lf 1026940568519524404) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 137998104870924) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 74772696842248) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 8265096191712208519192) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668560) (lf 137999849668640) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 81369766608916) (lf 3375425) (lf 3375425))) (node (node (lf 10404224882845061103626) (lf 1117004865827602472) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12027736546106405347334) (lf 8412724216084984234060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084331) (lf 138001058758704) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 114355115524128) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 1008908577555300359) (lf 999895880608301104) (lf 1335435)) (node (lf 57727112241189) (lf 8412724198492798189612) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556881) (lf 15301853284) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007725) (lf 8559955857719852957704) (lf 1007725) (lf 1007725))) (node (node (lf 139275) (lf 1008889885857480728) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 868404) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 137998641741844) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 1044912086343483404) (lf 3522841) (lf 3522841))) (node (node (lf 10268876947) (lf 1026904285038542872) (lf 10268876947) (lf 10268876947)) (node (lf 12953575599) (lf 1035933475868033088) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170596) (lf 138004279394336) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457357) (lf 6494001593950499291158) (lf 3457357) (lf 3457357))) (node (node (lf 2214846491) (lf 123153758814248) (lf 2214846491) (lf 2214846491)) (node (lf 15638012041) (lf 13691240524) (lf 15638012041) (lf 15638012041)) (node (lf 15906676909) (lf 138001461477438) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 7010555471708161441828) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 1008918475777507404) (lf 936859785516154954) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 11543756844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 1130484879457419272) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 900803493190074392) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 7822338323837052616762) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810637) (lf 1103473178237517846) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 101164465569804) (lf 3309863) (lf 3309863))) (node (node (lf 10671562903) (lf 1026915279751708712) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922736) (lf 119860189937736) (lf 140750441922736) (lf 140750441922736)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342681) (lf 8560199059796312801302) (lf 3342681) (lf 3342681))) (node (node (lf 999903581552459926) (lf 954857684640104492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 927853687049044106) (lf 125358553464916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 138001460691006) (lf 974947) (lf 974947)) (node (lf 1008889888743620632) (lf 1071946878650351652) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 40134926082057) (lf 14630469643) (lf 1044939574134636606) (lf 40134926082057)) (node (lf 129754184655012) (lf 954875276826345524) (lf 129754184655012) (lf 129754184655012)) (node (lf 14899888278) (lf 1130507969201946632) (lf 14899888278) (lf 14899888278)) (node (lf 3449251) (lf 828759097586614280) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 8412580072309605793816) (lf 5435957257) (lf 5435957257)) (node (lf 104465954128022) (lf 981886981804605498) (lf 104465954128022) (lf 104465954128022)) (node (lf 1008928926708908190) (lf 1130493676758532122) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 101165002129428) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233353) (lf 981886979388424232) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369674953) (lf 1117002667207360584) (lf 15369674953) (lf 15369674953)) (node (lf 57731273269289) (lf 1130525563401519142) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 90164651393056) (lf 3391845) (lf 3391845))) (node (node (lf 12013838499) (lf 864785693569187884) (lf 12013838499) (lf 12013838499)) (node (lf 14027432077) (lf 8486529214475047567450) (lf 14027432077) (lf 14027432077)) (node (lf 2056371) (lf 134703731114058) (lf 2056371) (lf 2056371)) (node (lf 327691) (lf 909818389160575014) (lf 327691) (lf 327691))))) (node (node (node (node (lf 548883) (lf 109960223064116) (lf 127550328717354) (lf 548883)) (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 15033253984) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 7453115184498247565320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 1106026) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961290) (lf 134699570216972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 936823495189987336) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 9150539907251877609496) (lf 14161191059) (lf 14161191059)) (node (lf 137451504287898) (lf 112163071557696) (lf 137451504287898) (lf 137451504287898)) (node (lf 7181475939) (lf 16443179040) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 8560226080294565445652) (lf 3506497) (lf 3506497))) (node (node (lf 12550660251) (lf 14227767336) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 138000521019440) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473785) (lf 1071984262045827104) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 12482723851) (lf 8560226095687728234544) (lf 1597603)) (node (lf 26940786647049) (lf 9150593961442522431532) (lf 26940786647049) (lf 26940786647049)) (node (lf 941365585509941392) (lf 15436071014) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711434936395595868) (lf 6493929528659879837704) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 253963) (lf 774702702281457688) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 1032244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 134700107087892) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 14295441557) (lf 1035911485635477528) (lf 14295441557) (lf 14295441557)) (node (lf 864796144299262110) (lf 136352327729216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906676963) (lf 137999715483684) (lf 15906676963) (lf 15906676963)) (node (lf 3244369) (lf 1044917583901704214) (lf 3244369) (lf 3244369))) (node (node (lf 2080595991) (lf 1117018059967332392) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 8486484175180238897236) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 134704134553680) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506559) (lf 8560081973902582349860) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1220741) (lf 13690830859) (lf 1044949475108126800) (lf 1220741)) (node (lf 59926672416811) (lf 981890277923356724) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972369429) (lf 134699301470216) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018081) (lf 7674584199774221926408) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 1008889885857579032) (lf 1695879) (lf 1695879)) (node (lf 1387172460461588500) (lf 8486421110491804434490) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451407) (lf 1130500273559961622) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 1044912086343794700) (lf 3162411) (lf 3162411))) (node (node (lf 1237139) (lf 1116987273641295912) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 1008916274808094792) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 137999849701414) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 1044917583902081046) (lf 3473755) (lf 3473755))) (node (node (lf 53330676293657) (lf 11543150636) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 14227947604) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 1130534361105285182) (lf 1007699) (lf 1007699)) (node (lf 1116976279532273688) (lf 792724798580326438) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 79791760605869320014209030) (lf 119855828156506) (lf 999913472794427462) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 112157300195380) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 8560081958509419560968) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 8043681219631762702360) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 123157785346106) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 138001058578458) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 1044916484389994516) (lf 3473717) (lf 3473717))) (node (node (lf 101715094462613) (lf 102261695397928) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295867525) (lf 8486457149184428113996) (lf 14295867525) (lf 14295867525)) (node (lf 66527500509225) (lf 138000520839210) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539301) (lf 91265370996768) (lf 3539301) (lf 3539301))) (node (node (lf 1017911383462019235) (lf 8043681230626878980140) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 1035947768177016922) (lf 1695823) (lf 1695823)) (node (lf 1126034062429536434) (lf 1130531063375659082) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 8456044555) (lf 1044926379994955814) (lf 8456044555) (lf 8456044555))))) (node (node (node (node (lf 1138821) (lf 1138740) (lf 855785096081817648) (lf 1138821)) (node (lf 10847144907794660253702) (lf 954857687458938924) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750395921) (lf 15033417824) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905574121656) (lf 6051198663690790535176) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 9887797121270329483274) (lf 9060728938) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416605737) (lf 1117015860944044084) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 1130517865075179532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 8781695088973470040072) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 981868288764755992) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 119859653066816) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 16844898336) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 8781695095570539806740) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539877081226) (lf 1035947767908483112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259986953) (lf 125358016593996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 747687704002871332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 8781695110963702595632) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 9150611975841031946284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728595) (lf 16644030584) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 675614716802023432) (lf 2105589) (lf 2105589))) (node (node (lf 647215) (lf 7822194189957278826520) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 8486367067296275890234) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 137998642118676) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 909804095509184524) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 918844283602698312) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241445) (lf 134702523777060) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 936849887629803542) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 868392) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 981901275455766612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 138003608961118) (lf 69826438291535) (lf 69826438291535)) (node (lf 1105931) (lf 101166076330020) (lf 1105931) (lf 1105931)))) (node (node (node (lf 188423) (lf 14227767303) (lf 130854232637528) (lf 188423)) (node (lf 11068532859376786292772) (lf 918844280247222324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623764) (lf 1103473177297993736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 6494001586253917896712) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 7822257240352062128152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308711) (lf 8412670162993851039802) (lf 12819308711) (lf 12819308711)) (node (lf 12913288357382577569822) (lf 137998776188950) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 1044912086343942156) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 119852807651368) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (node (lf 127558852821158) (lf 138001058676774) (lf 127558852821158) (lf 127558852821158)) (node (lf 3318163) (lf 828759098794573850) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 7527109346167288709164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12249124504285802504266) (lf 14228111444) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 679987) (lf 16442392646) (lf 679987) (lf 679987)) (node (lf 105557411561483) (lf 855785095410728998) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 7379382255801213173892) (lf 125353654567012) (lf 127550328864838) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 981901273039798324) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 1130525561388253192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 101164197281800) (lf 3178765) (lf 3178765))) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261784) (lf 1035930175990972474) (lf 136352328261784) (lf 136352328261784)) (node (lf 12986944728738600452128) (lf 1130517866014703642) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803))) (node (node (lf 84122707067016) (lf 12885426216) (lf 84122707067016) (lf 84122707067016)) (node (lf 954875284611940484) (lf 954875279644983372) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 136904835899593) (lf 138002265882666) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441003) (lf 12348604448) (lf 3441003) (lf 3441003))) (node (node (lf 55528357437477) (lf 900814491930394668) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 14630600794) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 1130525566220091472) (lf 958517) (lf 958517)) (node (lf 864785690750451723) (lf 8560226090190170095654) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1204359) (lf 864793387331960843) (lf 1044936280431722544) (lf 1204359)) (node (lf 15503581351) (lf 981879283881033772) (lf 15503581351) (lf 15503581351)) (node (lf 114912858317001) (lf 15301689444) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007707) (lf 666607516339306504) (lf 1007707) (lf 1007707))) (node (node (lf 11610988677) (lf 16644137080) (lf 11610988677) (lf 11610988677)) (node (lf 11215841098488869093392) (lf 1117018059967332404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675210) (lf 1130485979774369812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 46732801155093) (lf 8486511163792654336024) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719070832476190) (lf 1026926275271098432) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1035953273856082082) (lf 16442392608) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 82469277925398) (lf 3342663) (lf 3342663))) (node (node (lf 14765211788) (lf 119855223881768) (lf 14765211788) (lf 14765211788)) (node (lf 57730333745161) (lf 13691076684) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 1103509463866605616) (lf 7315693645) (lf 7315693645)) (node (lf 3441021) (lf 855774093314965540) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 114361557975110) (lf 9463472261)) (node (lf 58827831894059) (lf 11543593004) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 16845283398) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 101164196823048) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 774702705905336344) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 7822320309438543102010) (lf 1466531) (lf 1466531)) (node (lf 15101305037) (lf 1130488178931875862) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 828759097855049740) (lf 3309861) (lf 3309861))) (node (node (lf 1252017190694215686) (lf 864785690750451752) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 141300197695665) (lf 116561655005256) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 134701180829732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 936831191234428950) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 837764092583641132) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 123159530176596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040706222) (lf 138001460543550) (lf 16040706222) (lf 16040706222)) (node (lf 900803497686532120) (lf 909817290588504100) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1237127) (lf 1008926172627337306) (lf 1044939574134489150) (lf 1237127)) (node (lf 130304007577765) (lf 109958276907060) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832803989) (lf 1130500272620437512) (lf 14832803989) (lf 14832803989)) (node (lf 3293443) (lf 747672310840082440) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 8265123232001670463546) (lf 12819259543) (lf 12819259543)) (node (lf 15101321423) (lf 1130525562327777302) (lf 15101321423) (lf 15101321423)) (node (lf 3522861) (lf 6493929535256949604372) (lf 3522861) (lf 3522861))) (node (node (lf 48929945346057) (lf 136347495333928) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609411) (lf 13422641224) (lf 15369609411) (lf 15369609411)) (node (lf 57731273498697) (lf 1130514568285077542) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 1044919782925189146) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 837764095804915756) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1008926170412744794) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 134705744511046) (lf 2007251) (lf 2007251)) (node (lf 125353654517800) (lf 101166210547750) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1138699) (lf 15301959780) (lf 1044946171204403274) (lf 1138699)) (node (lf 4228243495) (lf 14227767348) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 1130534357481406472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7674701293364533772296) (lf 3326221) (lf 3326221))) (node (node (lf 1543675923) (lf 8412634115505134338072) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 102263037968442) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564942032) (lf 1130534358689366042) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 936849887495585812) (lf 3522875) (lf 3522875))) (node (node (lf 101165338624136) (lf 981896874993221672) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026937276964864132) (lf 981896876067078220) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1117020816129425608) (lf 134705744511018) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359091) (lf 104459510726688) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565667) (lf 8412634126500250615852) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 14630764634) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 134705744511064) (lf 8523817079) (lf 8523817079)) (node (lf 1026915282100977708) (lf 8781695105466144456742) (lf 1026915282100977708) (lf 1026915282100977708)))))))
set_option maxRecDepth 524288 in
private def p37234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de3ca86cea3eb0b6488f51f381de01d26c3c5e30ab2361a8c2c05904ee46128f8c1df0a8e08628f7c7850d8947b608191a4a3d7055c09c51dd8d6e19c63c28670a3a7016411491d299930b6465591ed23d633248ee81a91a0d47b60428d4ea3d703a468351dd995633248ee912123ca47a613b91a4a3cf015c09d51e5880235728d2c0572349477607e810323b9478e07680b8a3c30b1c87d8300a3bf1ea437a51dda2ae33a21efc623011a0f2464883df1ba9476e07480e518a147562f1855523aa349a8ecc5f7058e445430451d7835206bc67251d58a8230a28e9c03700d1474637582c6a283357c2a38dd28cf31e5c33c429fa2820a7a893cce90a8e33ca852c5d90c5e42943bf466ba24e193232ec66b0f4e43fa10bc0b90d0a19743628216a39f1b0c8e6c7970da143866af8c6f237e0394870519f8d021e5433b51518c6a00fc02081a08d8310148a8466387fa10046e946618e3e02e4331868a8cb31b0436386590cc219b438e919ea3971a1405c519ba33609dc3128623233a33ac6ba8c5b08022fc457c8183239302e434086850cb219743368719233f467c03651c78f0a1c628e2c6c70eae1c728e1c05900b635728e0c08504ee189431191c107ee30a45f88af9047a0a7c37086590d021b0405c91bf030633a28e0cd611baa46fc20086c70cc21c741c351bf83be084a8dec54723794546044862322a146f61a68388a37702146b7420d834e06a4676820d199d46e62008d8ea36f162c1a6848d077546d6045820c9b0f28ec6c38a3ea34f24b449c91918b5e24c26c3c5af148d32ae16b8d7122420b5c14580610c6218940428d8706920cbc17180bf034a07140de8cd31a2246448d3815302aa01d40208caaa36726dc11e8970a36301a40018138a18b010c86246e381220a7433c87970dc5361e16b8d86a35f023420280d6a35346a405c51ad8f0a1a628d5cb31165216bc592519184ee334c6888cef00ae040c0748139232246a634c87850d09469e631805704ee03946888cef2322056c081915ca34b02e4342865d0d320502150c0b90d120a84373c6610dcd468e8d08cfb036e32fa8d0c1af0366337a8cfc00707094676041808519d5466e07680e518e146660248202a32f1e5434a519583f2273a8c9c0b9227f44fc336519199a636dc02b84030171463e16b8d708d5f1dec357518d8c4a08f44b985af12d9462e29e8388a31345cc359518782e211a28c2c0b923071a148c0c65d0d8a45128a9d1530d8145fe0d78138a2fb0a2c174517b8f2a1b028bcc05d00e945de3cb86aaa2eb18cc13451738f2a1c528b8c0b90d0a45be32e8719070545b63cb8682a2d71acc0e951358c62189489a51698c4a0cbc06b833107de459e0e891658172458e89f86b2a2c3179c02f806105d1457e05c915d8d0a456e32e91598d3204ea8abc1bd2249455609c80690d2a454e3ca866c8d1f1e5c347515187be0f22867c08d219d453e0e281c108d9453601f8074a2971eac8a4c79d0ee9450e36380b90cc21a22106c6250c46450a102c205003608328a3c08b228502c605980b1228b077c10851438222065a8a0c0b90dc244fe3ca8680a27b0ffc6f0513b838a070489cc5e508cd01ee02e807aa26f018414581e5044144d606080f522670d2419751318bfe192c8488606a25f00740178202a25b0114858512b8c0644a632591278f4e19ac3ccc7990c5d4486890911ea24b189431191238116065a849c5ff2125448616c8dbaa23f1794234511d85de052c15f82e6a1f743ec37a46158bfa18520f5c1eb03da17ba334c5f90aea1842305c4550e7a182c3348790a237052c17451198c02158c30351178bfe43fa878d0f10de944563c491138f3a1baa882c62f09ee44143cd51118bf219441788614a21f4344018510d8cd61c1a885c1cf066d442627991078e6e44163ce875aa20704bc0ce51018bfa10ec262812f08c143fe30d864c8ccf1bb419b86670e1543f63d390fb8f521ba287cc2c921a718bc86986eca1ef17c430547838f06176239cc78d0e711a9633486a4a1eb1d443b086fca1e71cd43a4c7a90e9143c63d48786861b189418650ef8f1a1bb2876c4c70136067a3aec4f3086b1e2c3c6875c885710ac0618434a1d700640168376a1d3079c18750e780ba03d403a50e5a1ca3a3c1c78e86a1cb437c74883931d09438e3278582a1c30a7c36087950dc10c3e312830ea1bf0e641c68e88a1bb1c6c86dc77b0d35436606480cf0061435e2f9852b21ab18bc3b490d38f1a1e7a868c1e703d217ba867c40b0799433620780d6a19712fc1f650c98bd2119a863c4cb09ed431602e83a900f1430e2fc8614a183101c21950bf80ba03d403c50bd80ba0e9c03c50bb8f2a1caa85cc2890b8142de31886350a1142d627e84fb0c8542ce637848d18ed42b6046834f215942c602e80f7074a01e2857c05d01ee0e9403b50ad87ba10141e2508d8c5e0cd43cd879d0e1119963cf86670dda1e6c3328789211942ae2638642a15312b430f83b10b36123c853c62f0e9242963d48798a14717c4304852521431e243b3c79d0ecd427e25f8642a13b187c25683b10929426e2548490a13304640ce5097884610a406b50958be217fc30d85570ab2156c2d690938c12192c848c787211f1ea43d3443f887e1104018508d8c16172c163508b8b3a26da303c5f10c0d) (ReplayFast.packedGroup 6 0x2bf6892810b0345277e16688e9040624d68da85e7005607948ab82ec92670a5c19c48e98c6a225e026804903451e2e14b8b288ddb176c37b85f1136e08cc11782cd00c618948dd878b0f1a1c2c0f986ed02ea0bbc5258a530f930c4c19a46f7859a018c0f986f702ea0bcc55446f78bb607cc166806302ea0bcc17789b70c3218945958afd0c9b0c4c32646ed936e07d4119822f03e207cc166806302ea0bbc2fb85db236a179c31291bb0dee1e2c15b878d1572277c385833506221bb417646f7936e08cc2fb82cd00c607cc2ed91bb0f121e7437591b50ded1bb631987c88bb707cc1668063236a189457f8aab0bee0adc37b85db0c3226dc166806303e605d43128aff05de2cb4555864d236a18cc376878d0e160ce4149829713ce09a4309c19902ed176e30c89b7059a018c0f981750c4a2bfc1778b2d15560bcc61a864d236a179c30982ed041e0adc2fb88970116176c2f18633066623a416386ef0efa1b2c11b855b0ade15942b58b611856308c10e853b00a20d6c018810b02ed23a630c89b7059a018c0f981750c4a2bfc1778b2d155619348da85e70c260bb431981f103ea279c3e4c26704d603c492a46f785921b5608e81768c9b0adc8f08301045e4432309c61906220b5c0de91e1240208bc11282871aa505d68da85e702ea481c17341f3859a07cc129d1b5037e44e20f9c64d0c260bc4198805500c60b344db86230c32189489280fd02161bd449a88dd0f92245c4698933056e23a464f8ca30dee04e434d82530ef602ac8ed86d51a1a48cc68181f303ea090c68446f7836e06d488b83010f561a363ce86f684a700dc15b85f700aa1a5434d87950ef619b434686d500d604942b784ab23761e243ce879b0dd61bdc31782c706020c1412981f30632090a64fc05501c606a491e4b1ba35a1ada474c64d0c260b3437a88d30f92189446e8935236a26dc30c86311982038c4748ccf068e08bc18891e091d30b348da8cc1066226dc19d9233245633140d5831903e607d40e88ccb24a21ae237ad125021646d437a46138c9a0b348da86350bce18c41a482e7240e06f491981a30c261bd690a8c9f02c23302309c0f10bce0b348da82e722c20a1c17489b722ae00ac110802d003218942ed83110c3218c449a88dd11a60adc18086f50f521e1c47489330c2615d42b882ad01460de2474c5f7237608cc69c464d859a26dc6508b1b11d2193419a822f249a234a326c623122e189446e89350c6a186431887090e221e7438986f70f620c042e5864d0992132c28189209943018c8da8cdc8d9f02fc15842cd936e18c41668ced0d9e33946508c4d045233bc67482d705b633c41a38cbf02b62c6a650c6cf2492328431a805d008247cc0cf4c3985b611a2367c9b7249232841668ced0d9e313411782350452339c67e8ce9009a079429b82088d9f05cc67742cda49232842f282cd00ba010407a807502da11a2166cc4d0d9e488436785e7059a32fc17382ef19ca056c49842cd8d9e492465091d5229e0a141668ce502ce33e2166c62511ba24d49248c39136e179c1728ce905e20894116893311a646ec15b91150599453e4db8635229e33a41128ce7033e03c4921514f85b633ba33fc7330e0a19fa58dc62524951b3e67c8b1b24a61b3a58dc6250bca0a1c8a7832e8d9f1b3c67e9249194226dc6788b1b24aa33a4112827f19ce013429b82050412092412e81d9190233ac8ce80db006a090c04886d78dae19f63ab867c963733e431a86310c4a03e467b8ce50a1213c45768c1306262c6a367c055249232844db85db0c62156c119822d0c2233bc6738ce9009a079416d82d705ee080c65f8cf102a6092412e91d719ca3204675919d01c600d413d806b0cda1e5434a86cf027200341215255850a0ac2929c39519e549463bd86d50485493e916870aa49b1864312893511ba23a418991e0a49724d446e831311d1492608e86350339491e02481a0a48b46d489c465f8dae004c3ab865ea487097415652418c1248fe31787890f3a1e6a91ec1d122b61ada91dc6ef24731df4365513f8bca1192690c0b9227e01aa66ecd2119b948de3bd86869a4334846608167189534860af815d18a1337666e8d2102b631d28eac63102de0d12305c5f1087211e4255860a886b10d427a51bb8bfe18228b6c53723a908368dd820d1ade46e462f824301c645b291ac50909cd48ce04586230c4a065c31a802b0032042c101825d034533266648d528e971e743a552318bca1324233522fa35a1b4a916c78d0f1548ae67891b519a948a68da8cee8e6f1e7439b52278bee0adc16452258c4a2bea4f3c62513be290c18989e6a447179c1765221867633ba886c335221a1bd290fd1bf243b14f42dc521b856e0b1a1efc3df1b8148666e083fd1b9d1996332862ea36b06ec8da5217806a00dc6468199195948560ad81571945484e1479211881216fa89dc7a90f4e445a899cceb0b1633d26c3c293226632ac6c39120a26b02fc89a5133a3ea0a4c3188625051e44ec89950b3a1663132907c40f0b7d483613882731a9d482e20784e6a4130a3c2df52078216455a902c1e5040548063129200a3c317dc8f0520380ba01d406185bea4030bbc19751ff9a3606a466c51e1856e47828fed1d7197e069c66051fb834a34240d381a919d646d466551f9848645b605c916d0da1)) (q (ReplayFast.packedGroup 6 0x3448a78db5063549a605f80d1055933161208cc50635499e19882a8a4cb094c931c1f324c344cc67f43bb8b160eea929c25319d6069402a81c324b2332a921d2531af9453e13d914ea2c7034c062862307ba0f2286ec635033d36868cf8253034a015420083ff19fe360c8908e071b9e070c17e8d2919c6328e0ad8ca2958713bc5614d6b85ae36da667c2d719a52d86338872e87bf44f412981a501a6034402a83df19da2d846c581c1038a32ac6868ccf1b3a170c6b5815b020614f46d08d8f072e0ffc09d90dd070d2d861ef80d301a22d848dc85bf1b492d861ef8b611b1d0ed613d82fd001e00440c683b5048d2d86129919d07be35bc13d81a500aa02e434287850e32034c0628623248636841cb9163070a0d2c1a68b60a2c7034c068853d0a7e458a921c6870ef61c0434287850d32094c1ef8ced227a069402a8d6b1b4a34349218d9d0386496466752439ade09ec92143df81a603442df83dea4bb08d41cb91c980aa47228ebc661070d0f7e1ef913d1956344c8eb913d19560f7c12986310c4a34a46728d09068e0bf492e8ab8a4bf02e4343877b0e020c6a8ebc3df1a520154129913d07be32ac8868d1323ae342492ec58b01a60314311924b1a35475e8ce82cd23ae34228f6d1ed1995475e0d282fd24ba1b443cb868323ae02e292ec625048a0a5c4b751b3848e00340c343df8c6244f406980d10b7e32ac1a382530c4618941ef91b316622c5c55d8b29047a360c6758d730c8e06146be81c31996496e0ad8c9ea36718941998297236635ca1efd13d01a603442df8cab221a18c41a38253034a015431a925b07be023c0cf525ba33a18941508b3115762ca42d98c3b1b9d0f7e06983331b9e496c1fb83fd08020f7a92dc33304a633c489e919d034a015405c8685247a1e1466a869924b3056c32646638cc637841fc8df2a4af37240e18cd4a4931a0405c49d586660bf44ea523d85b6369a886d15504ea35ca14fc0b9053e1a043ca86e1221a35cc1258d3ca27b034c06885bf227948be8ce8ceb03be450a89ed22f038244f4900d20105020a0c6ad52019ada09fc6e7513da47a48bc0e092012492373c7038d8304a633fc04181a500aa44f405c86830f2e1aac06980c50c460bf40c5848d249637ca924d23d245e070490082532492359c6e48cfb1afa0bf492b84011bb9495e6be81df04a633ec04181a501a6031402a862301721a0c3cb86d1048e162c9258deaa493094c06980c50c4649240f9924b22654926201923d034a015404180b924924944343877b0eaa48bc0e08d730c8e495c2468d76a4af069426b52538c8e123426b4bf58c4635cc6bb8647091a2fd2928c0d3018a4936311924aa493100c91e81a500aa020c05c86870ef61c0434187970e461aac91781c101a60314311924924970d3c1e652498106100c0d292431b8212342c592150775490e32382fd063d48ce31186252466344a91ed22f0382480412986230c4a038c06d80e719ca344c6918d29190634743608d092467346c17e858b091a2b8a917d2012271450e8a18212a42b003c0c452018bce07148edc1c305d9475e2008d16a3ab162c6b951d1838a344a3c0c79d0f02176233ec0910cfa1b1a8ddc1df05fa092412051b180aa089401c8068a33f034c8adc0d10b7d328e081808319451ab68ad86aca2db056c071822904e61a728b1c5c31b49455613d82711b15453e1418d82a21b0ccc15150bb89de10726dac331056135ae06980d10a9e170a34ec0550d3a1d5c3638211001a00148aa469d80aa19d434e91b09a73100c89e4d2f8172458c0eb4d2d817e03441584cc5866209241544cbf87f602e2651c1870c9a46b43564ca182ce36d261dccff05fa360a5b0c3cd1b251ac60d880830d611c7e382871e8e070a242df46b18636061c38187570d612cb68cf80b8960b1a0c05c4ac38172107485d8680926b35bc17e8d8a91d347740e847a786760bb237bc2d7068d1bb617e81868dd7015406d809100d61b2e338867a8c9b040c09c46138c4a176e0de82fb850e0cba106c085048107ce03185e7136e0b348da86ed0bb6184c0f986f702ea0bbc17d86cb0c9a0bb40de9233041a08b46a9464d936e1bb42ed82cd0c2624d437b806303e605d417782fb0d9623a410491b501161864312820f00c21bac2b78177021600c41ad8ac3160a193452f46eb93ce08dc91c878e8d9717c411a82291ad6279c69382d70f1237343ce83330dd62cb217dc6ed0bb61bdc2f886250ab6279c3c4879d0dd62a9c90d8afa841b0b3430988e9126a26dc03185db05f607cc0ba82090dee17c412491b5011601542f3861924661b2c17683112402424c137828f199208a48b68d6f03be0832365c2fb136e0b3437685db224a03f403181f302ea0bbc37b85f113ce1e243ce86eb165a1e3c3be86cb02a609248da8055041e0b5c11b80e5052a1e9c6608d091a2602140da8313027248bc12247a793ce1e1c3d487a70be21864199922b1ae6424c88b81a90272021420191a8965b189455c921b14a5279e2f891ba8c270b348da82fb00c618cc0f9861304d5277e143826685f7176c37682cd136e018c4ef86f703e605d417782fb05ae06f49008d2d050e08a469a42fb9a5e30ec8da85e70c4a0bb469e89e7165a34d411a829723762ae4529878905f61e748e84b2d8c6a0a1415480bf01e2) (q (ReplayFast.packedGroup 6 0x450c1148d8ea50f0a2494185bf1bc14a0e2078de0848335ec13d80830362015405c86850f0a1c6434187970da21aac17e824123664a149418382a50b0e546f452838d56020c0078186a4f7030c06a82aca3670bf413d81b10106162c8d94549a2822be2120d13f048215246f98775881e49d22a4cd7b04f6020c0d8805501721a143c287190d061e5c36886ab076a4a1c146928284834a146bd827b010606c402a80b90d0a1e1436286830f2e1b4417e913f09921864312927b1abe364c0ef8229048e09048df859d0a22163c2a487750f3a1eac3248972a4f735ec13d80830362015405c86850f0a1c6434187970da21aac188913f076a49ec9408e03052248741c452879af609ec04181b100aa02e434287850e321a0c3cb86d10d5644fc1da927b1c054a1689f9285075e37ca942cd7b04f6020c0d8805501721a143c287190d061e5c36886ab227e0ed493d8e0305124a0e93b83829c070154940838307120e5429e85c31c054a06203840f1bf949ee02a927a9af744fc3118d7b24ff023493ec40b249549e60c086351aea0fcc6bc92738d82067a6bdd13f24e6198c93c82831af549ee1c88382a37b0a0c04181b100aa02e434287850e3235dc6a78d7500aa46f293cd13f24e6360a93bc3951c0549ce207927324eb0a342df5273875e38146bd8d7523930fe46bb4e0584ea09fc6a94d7b8362020c02a80b90d0a1e1438c8d751ad701546bb834d07060e546bd43af881e1c0a18fce071ad609f4200808300aa077c6c3854724ea450a103c31f010606c417e8206863f036c07383ae840f381c13e92731bba100402a80b90d0a1e1438c9277063e36741038d498c4a2c0c2d78afa840f015405c86850f0a1c6434187970da247241c2925d045e00447028d490482079429b80510492081a18fd2731c0e3774200827d00aa02e434087950d0a1e1438c927700c21a1c3bd87010d061e5c368872b01a20a143768df724f244e429e822103b2091c2d7831ea4f30234311834b07960f3c20d52779c0e377420080551ace151c1c3527584523672939c6231bba0e448568df6a4e31564937c54715ed35ae6b58d669b0f034431282871b0e0cba933c24d24cd49ae046805524d549b605c86810f2a1cac34287850e320234935c6230722106c1e7838306960f2a933d163246549963768d1c999333246ab52579b7e0cbc19d8daaa4a7034431292439ab6490c19746ed811a188c20280f90dda0f32928c2e308d9490e19d8d569b9f44846e75233806a02528e8c0e31a3546de06182b0a30b08a48c2519985ae36b289ec055228a08a46d6833b1b2536de1f88055069a36da89cc0551b6f0e441c24da1a28a333c32c4d87867636da681c0b90d0a1e1438c8385199f14f42dd41c7838e02e264ac72b0835275664a8269049a2752651c05507220e1a640c00f07051bb601180d68cbf092c6c3431b881a16fa129c26f0b7d071e342867100d9034606880d304a6071c06d80e70636320467b86c10b7e49921d7cc990d8237da18dc1c701c644f418d82d71a210c6e0e380e301b6320c0738d1d0d82346c684919f1a52162c31186251a260c6c17e8ae3075e0f9c568431b838e038c06d8c8301ce34743608d1b227a34248cf8d290b16039468680ab04a64674689923305fa348c0e18cc102060c6c68181e504ba466218dc0550072077432f8246838f094c18d81c719e51ab617e818c87bf1a2c05c41c7838e070c0e2831b04a646740d280551a2e335c1ef810302b61ab21efccd71aea36fc08186ec863b453c93641c7863a44f412981c705ae0c6c6d5431d8636328c6ba8253233a069402a81c11b7e0bf413d80b90d061e5c35586d1233e061c006824104923774129919d034a015405c86870ef61c0418d83df017e03446f0864724ce0c72651c0d301a216fc69c8ddc8637490c18d919f0c4618946678ca315c636840e28d731b9e49442c58dc09b4346dc89c4ca3999e46dc18d81a500aa36840e291d1194633526d0d1b71b42467c129919d034a0154929926b0171333e8db831b1b42467c129919d034a015492b8ccf017249bc89c4ccfa36e0c6c129913d233a069434187970d5606240818ccf19a9495e8db831b1b42467c129919d034a01540c29257017249ac937c1c524db35cc13e8dcea4d7094c06980c50c46071c890827d1afa12349258d76a4af0c6c0d286850f0a1a6492984c9038a47446da9256a4a71a143c28699236e44f412981a500aa071c16b8d1124b246dc06980c50c46337c246924b19b146de18d8da1233e094c8ce81a500aa04dc0e092571ae6373c13e80b90d061e5c3919251236e370226bc64709ad0c6e18d9243a33e034c06286232496499218dc31b04a646746d081a500aa467c8a780b90d0e1dec3aa86850f0a1a649358d831af2342492192531afa191c27784d4a4d7094c8ce8da1034a01548cf914f01721a0c3cb86d10d560f7c05f80d105fa061c006824104920ab2921c31b04a646746d081a500aa467c8a780b90d0a1e1434c86810f2a1cac06980c50c4635e4684839124a635f424684ef1aee10648b1c3cf079136d602a815b02750c6e129919d1b42069402a919f229e02e4343877b0eaa1a143c2869922c6499418d8d831aee342492992428637467c8b1926505fa094c8ce8da1034a01548a780b90d0e1dec38083df017e) (ReplayFast.packedGroup 6 0xfcc04180550362450605c86850f0a1c646f9c383070e0d2c1a692a5228237ca8ebc39107e6020c02a92151b92356c0d992ad1b9e48042a391d6a55b03541f9808300aa10346e092ad199e36da956c7190f0a1a1405c82791ae548561f9808300aa06c4956920101721a143c287190d061e5c35581b107220fcc0c2808300aa48541c152ad881a06c41c883f3010601541e180b9253309ec641c27f1a9d0f0e02a86830d0a1e5c3c286ab0e320e0c120c1b1030a020c007834d031a0bf46bb418581a2189489f8241030a036407180e501b6039c6898d0d19060a1c19780891a3a0cec2039298830b06141e185e508d20b646d552ab81ae490e044819ea33348246e74c3d8bc6357461e8d8e9b8f188c85b84e6878706141208dbe830b0614120808300aa46641e192751b9e32ac2008d8b1b8e344c13b8395034e059c4b6c0b90d021a143ca87850cda1c64035868b800e0e0a1e1d199030a090404180550bc618941e18dcf0ab210046b2929d0e321e1434280b9034e060c6868d070a8e08a44b643c3830a0f0c129868b07f209040c086350b7e0a3c6e18d49a4e63702345c18504821a2c1ca92091b8d1a2e8cc81850106015434580b90d021a143ca87850cda1c641c1834b000e0d34952806d1b2608a46af468b8482069c2df828f1a250f0e8cc8623227e03440c284e709d20904041805507e60e441e192751b9e32ac6b9827d083a1cbc39987850e0a1c6434583870172060c6a443c387220fcc8cc8623227e03440c284e709d209040418055254e373c94e9243030602e48b783c2a487352492152a787220fcc02a85bf04de0a3c6b98d5b1b16077c114929f07060d2c1a692a51b814a7e38e87570d8e487410951998c4644fc068818509ce090404180550bca46646bd928b1b9e198c94d827d255202e4953929f1b814aa60c081a723fa0b8c68952a7869a0a1403080d100aa18d431886850f0a1c641c4853d0442009c94980f90a114a7e1718468a52303c494951c18a7a47028ccc1850482020c06880550e06373c2009199253e359438c87850d0a02e40d392911a36344c932c28724c94a4612081850e06373c2008083253e01546b287190f0a1a1405c8183034e0eb49488d089acb100402a8d6506960d349529141250a0e1a952c623254702341e6529f84fa0a046a75299a2c2035a6b2c40100aa0e0c1c483950a8e35928ccc241030a1c0c6e784010c4644fc06884e709d2020c02a839123320f0c94c854724ae09f405c81a71a0d4a6602a8185227e188c06884e709d209043818dcf0722490a92bc5471a9d490e20091c189160e1a1e1c4010c461a0434287950f0a1cac38c841907060e1c1e7834b078645028ccc391048206143818dcf0802188c89f80d109ce13a402a834d0706122e38a87950e5610720c2c241227e178c2078dcf030a36fc2458d8f1956357461ec559045215164d989b70b5e26f2245c0d101aa18941209257030b090489f840f1b9e101c2f181851b86122c6cb8cab1ac215642a382291365122e06880d50c4a090489f8407030a370c197833b1b610616120913f081e373c20583ef0992020c02a86190c4a0e4494c827d030a46646558dc1187a122c2c58afb1866060c05c86810d0a1e543c2872b0e32106c6db83d30a8a19aa8ccd13f081e101c0c282411b9e4a6413e839108160fbc041818100aa178c31285592332162c8b780b903062bea8ccc0551b26357c8a08229238145be34287850e3236b61c8805524850616120913f081636b40c291991b8106160c28dad048244fc2078dcf253209f41c883ef01860354067808300aa0d342c5929f04420764123916f0da54a7e29e8db70e2e0ab43cb82490da209120c2cdad227e102c06a824101a218940c2929f1b820cbc17183312543346c92d8cd8a53f0fbc0418241227e103c6e7929904fa01540c1925381721a143c287190722490e1a683829b5b090489f929908160354068862524a6490c6e0832f067636b2921d13f081e178c2ac82411b9e035406886250b162bdc2a39242a4a7090489f840f1b9e4a6413e83ef01aa020c02a818301721a143c286c523e2494a94cd13f081e090494c929f195635ca94fd13f081e101c94c83910482373c0c085e30ab2466a94ec2770502354a8cdc05500c635bc6a782290a8e466a94dd18f1ae515263128548a533090406a80d10c4a35cc94bc32f067635c24b7c40b1aed090612080e312de345a94ac4071ba925be12080e301b6320c04480e51a1a342417e80d901a2188c4b7929325220f841e4529380c20a1406b496fa27e102c4b752918bc6189438185591a3634a4683858b24dd49c66f28dfd0b1649c24b7c24101ce02b489f8055080e4a046f2834d1af20bf42c591b30f2e1c5c1c1862500ca25ba8d9c6ab0da246ca938c5e30c4a49c46b0527d87ee49d46f0524d811a188c93e4d7b811a4932120c241011a188c93e913e848344fc120928d1ba635ec12082fd0c4a0ecc57d528f86662ae2946c62301a20fbc27384e9036201541fc83f30cc64a146f292111a3637a4144828d02ce364c6af8229066601bc943d1dd03ad09066bd827b0362020c02a80b90d061e5c35586d104824a1c8d98dd2a50f090489f92831bc249d4943528b850a16fa943d13f250635ec13d8083036235740ef8de1250e4a262dc80550a7a)))) (q (q (ReplayFast.packedGroup 6 0x332c376827d19b2331605c83bb23761a0a356c5e51989135e1dc8011050a061404180d100aa33542df831d01721a0c34287970f0a1c8c38c8d6509ae1ab41038d7b1a0e4a141a683bb1c05135e041805500220a141dc8cd50b7e0c7405c8061030a0344311862509ae0bf457388250c8e035c07c8dfc99ab0ee4041805519aa475418e80b91ad6370c2038dc89ad71a0c3cb8723077247540c280831ad6081c203840b25020eec6f251d5881e10246fb4d659ae6370c6e786ed0776370266ac4c9227d0ee600883b90c9b06c495443b999aa004414282e305ae0c441dc864d1ac9463e277885e99ab0ee40088cd524ea44e46df4dad9b5a370289cc1850c4618946f08d7b1aea0bf45718d878b16374a66ac3b9030a020c02a839119aa0c7405c86830f2e1c8c3568d731b9e0eec6bd8dc08d5b1a143c287190d061e5c3558185010601546bd83831a0e003c3564207830a020c7038d7d040e0eec6f54d11811a492a66ad28b00210c66264831915850ee600883b905ae33546d54cd399ae496468b464d810601546b8827d01721a143c2869919a619340ad8d1099ab0ee400882e306224aa40418055072233548909231063e102c6c3827d01721a143c287190d3244e21ddc34d077544e61c1800f069a050466c4d87a31e004218fc31f1af933562f283b900220b8c662c40f08d932460d88dbe87730ee46df83b9030a188c31287019aea0bf457243b980220ee40d881af247a33521dcc3b9063a061404180550172324434187970e461c046e48dcf081637041a691d68e0300441dc831d0106015405c86870ef61c0434187970da21aac64880c3050a06146b582fd031a00346624d6b9afa102c683c6850f0a1c646b54c9187720044648923d24613246041805501721a0c3cb86ab030a4ab426bc6870ef61d540c284d71b050ee60c2808300aa103c43183b91b7e35d417e827b01721a0c3cb86ab0315218e0d881b31b910c6620886350c6213bc282831887731034207808300aa218c1dc80b91a2609ec68448638822061404180550c6a18c428283b901720c642778dc904f635f218cc6230c4a2b7c5f28bdf047e0c646b943b980220a14140cccf0d0a1e1438c86830f2e1aac6db913904823702008c0d1077200441f782810e060a1c89084011baa1bb4331428187de10441f98dc7255d00461dc8625050e0344197833b22c2061431180110502218c6b080f90dda1c0c06b8d5f224221942c58d4e90c70ee4312828701a20cbc19d8dab050200441dc8625050e0344197833b22c2061431185e30e0644842ac85471b62218c07c80d6850300441dc80d1030a18d431186310822371c28282811a0e359c2778be0850332441438311050235962df8dce8503328420880d1050e189419783310c6a18c428282811b0d328606882870c4a0cbc19d8d108503020c02a828101721a043ca872b0d66061431184ef17ca2f7c0eb85af042e019c85d4011877203441438625065e0cec00881a71a21004600883b92242189414380d1065e0cec6ab80d107720a1c312832f06760cc40418055050202e434087951a221acc65081d0802303441dc82870c4a0cbc19d84091b620ee42078c910c4a0a1c068832f067600446d54c918366069c69140118772189414380d1065e0cec0088d56843309e48a240118772020c00882790c4a0a1c06892968023015405c86850f0a1c643628c912272004410c4c91850e333a1dccd65030a0ee43818c911b7d36b631191d510c932466e78d5b0c46178c64843b9877235946e18d5b030a188c2f184091b7e15642458dce9acb0ee46b283ef0e0636b46ecc1810c6a198c9398dd49b5b188c2008663215a37f26b2d13f077236b40d8808300aa0344381920101721a143c287191be6359434087950d66188c27384e91a2e37648a0c16703a537ce02a8de124ee37ca6d6c1850c46178c203840f25024a546b08c918ab2122e2a38bf0877336b41dc8d5b22820344311921509ce1c0c2748dbf0722122c6485215830a020c207840b1b7e373c6e08547069a36dc8eb91bd8e2e46ee3cb872287730ee46d6c3ef07e60fdc3818de0877345041dc87032402188c0688703010606c402a80b90d0a1e1438c8c910d061e5c39186d10d561a043ca872b09ce13a46f08dd9073610641e78dad1ba60f2604683c89b5b06140419215077635d2648c055072237ca1dcc1b12282020c02a840f0816480405c86850f0a1c641dc8d5d1b5a357a1dcc0830362015405c86830f2e1c8c368840b030a46ec1c892831ba632441dc858b1ae946ee04181b100aa02e434187970e461b44355840f081606148dd8dd3192248541db51bb810606c402a80b90d0a1e1438c86830f2e1aac0c291bb05fa3206640818ca37746f46c15141a28246ec6df52af87ea37728ddd1bb2282061438186231bba37843238bfea28703c406b400580aa02e434087950cda01b40029142a37745048dd8dbe87a30f4485251d7877635ca8ddd14100aa06148dd91d6a55b0bf40c551d7830a188c3128ddd1bc2191c57382fd1ae946ee0d883ef010610346e98d5d04fe02e434187970d561b443918c9123ae0eda648c27f0186032404183cf07aa32440258d752376029290ac1b10106475e1da8d74a283020c02a83f30722475c3819201242a37240d99140a42b475c38192010722) (q (ReplayFast.packedGroup 6 0x81c6df418b800a062c082818d010601541408011221a02e434187970e461a043ca8677030a188c10b8dc31b9e0eec6e0808d0d8210149338c8c842f30ec002420785fa25ba002cd71000a06341408011221a020c16d91ec831704140c6808300aa0a040088005221a02e434187970d560a340c582071b8610242e1853d0a9e36fc92e8dcc840f061404192ac83170a346bc84090b8614f42a78d7524ba3602002c18b1b7e062c6ae818b031a020c02a8005240202e434087950dc20a040c286230452085c6f0899f0c4618942d78ae306260a8a0c5c18d01060154002920101721a143c286c50d061e5c3558281040e062c17e8d5b1b9e08a42a391be83170614041818a840f35cc6a78005031a480410385e30ab2061438a808300aa02e434287850e3237ca103c185020a001412085e30ab206340418055240202e434187970e46101c2028d83040e151c5fa42418bc615643118d61091637f2002c105031a0044041800509ae09048aa82530772356a129c08300aa02e434187970d5606149564241831a00146ba418d8362069c6894005800a0634008915505020614041805501721a0c3cb86ab04824ab46ad42418d0a1e14362840900aa08a490f418d850204140c286230c4a35840c68dc2800b0a040c2808300aa188c18f840904a635cc0d880b9000a1a0c1c587970d561c8c85682410b7e35dc06083b7079e10ba18fc1051af10a060828011030a365c140831f1b1e32ac6a98da50c46178c31986250a8e15645f78ae11ade162c11e8d93143a1b04134431f85020c4408280111b2e16b42049198850300446c780111b1606c46b78549072a366a082c011020a0fbc1f983f71bc249f49048d8f07e60fc40c286230c4a35746df8dd304520c7c93c418d84520c7a083c229199104161408011020a041c6558c3d2241041e14081850c4618943808dbe820b0a04082810705ae36aa083c0111b1e48240418055081e35746ee822904e606cc05c91831ae904161408011030a020c02a86230c3218943458c8124ea4434207840d10c630fc6e98ddd1b7e35d405c82fd0d062b8c57387970b12163432286ab0da21c8c1da818d076e041c08283d099030a0464882810d163204008808319a6356c13983b91ae5334e61d82811ae93206041805501aa103c4318d5d1b7e09fc11480b90d0a1e143628ccf1aba01548df8d748d1700446c743b983be4a22140c011030a178c1dc8281195644842ac871485030ee41408391030a034402a86230d1606c44318dcf09ce1c5427491c08d170ee418e818505020e4404180550c4602e434086830f2a1e5c39587230d16373c6b983bb10d2106c8b18dc08d170ee418e808300aa02e434087950e560614140839101a21a2c61dc2fd18751a2e3118d8317fe107432384e909ce35f21dcc281241200441409275077206c495343b98722004404180550772455405c86810d0a1e543c2866d0e32152461d82fd1ab608a4345806c8a93020c02a801122aa02e434287850e321a0c3cb86ab030a24d464043b980220ee42a48e0504e6356a2a4c3b905020e44002c0831a9e08a490e8004877300446b742818022061431183b9050232ac2a481b110c6373c6b9840b1b82162c5fb4549830a00441dc828119560c741c8808300aa188c05c86850f0a1c642a48c3b05fa373c5ff8bf70b5e0e1a61dc18512df188c3128ae48a93188c6b98d8317fe2fdc32385af1afa36dc4b742818772103c140886305c64682140c40f077217949288280877306142f183b90ab215240d88dcf0e2b188c5ff8bf70b5e2fc22a4c01107723314041805501721c5434287850d8a152489091f11991152600883b9198a1c5404180550172178c2ac8391030a334c6838c3b1ace356c6b6840b05fa45bc2a44d078bc6156431186251aa624d46d2854715c1334e0088cc5030a334c61d8d5b19aa35b261dc08300aa02e434187970d561a043ca866d030a0604114800500da151c0018dcf18760632669cd8b19aa3692662d201253a448238ac011030210441c883b90bc615648cd8d82877303541c8801100aa103c1dc80b30366359c6ce82291b4235f21dcc01107721c5464fd20d04f2354a38ac3b901a203543128281065e1034041805501721a143c286c50e2a44f46af47158106015492943b981aa0e44008808307710f0e33687950e2a0e0a1dccd6f1a9e09cc1148ccf00090c7e17e896685030e4418f840d01aa0044041805522aa0a0405c431f881a004404180551ade35cc13a83c3017100460688011050a0c7c1f783b9193e16fc6ec4c9f87720fbc14283f90c9a1bb438186628c9b35ec6f243b987de0fcc1f88d7b1ba50c7e008864d0772004414280610106060406880550c6a189418f8d07065e0cc41718cc50b7e448464f827d01721a143c286991aca03e49554c9f9a12332c0ad8103193d331604180551aea331413e80b90d0a1e1434c8cd29acb015468e925919b5341e18f83b900220a14030818501a2341c2df91391b86373c07c86ed1b5a035a683d2951aea33146df8ddd19ab188c31282fd0c8e2b9a662cde109af10246ea431f8022020c26b8311063e1c0c8908cd502064a6c13e91a4863f135c00882e30772061404180550d5a4484918831f080e102c6bc8de504fa331266ac4d70022034414282e307720614041805519b6) (ReplayFast.packedGroup 6 0x4147028623040e023400280d10c4a085c6c78cf31aba03948da81970452042c3264217840e188c04680d10c4a179410b8549a36a135e0cb802d079a102c2364217878635ec00284050816085c67b43c3881a35ea1ddc05522b9081e1038105000a07cc2c491b5031a0f0c8a783ba89170ccc0e843bb8b12188c312808b01a2065c08580fd236a198c00281f300aa122c04380b90d0a1e1434c83bb0a92162c26b454980aa47ac65343bb8776338a245c0551aee33642a48cb287a3364c6b7858b1b49081e10392750c320f44245464d99ae193465846198c3219868da911e8c9b055c34e42418c46189404580d1032e042c8da8d6f194e332c1208d4e8c33081c0028cf524ea0d341fc8105000a33b413a8ce9045233ac0ef8cf900aa0e5494f83828b1b45548868d6e8483055c8e94207820a103c9228005081e0614204831f07de01546768cf519ee33cc13a808724a5041600281f301a201543118625020a081c678922b1b9e022c0cb9217005a042c65681570482021413e858b1b820f346df83ef080a102c18f8dc31b920e440db8d20848335cc103c10501a2188c1208207050a0ee46888588840f090400280d10c4618942c68207011a0f34679802d032d081e2c68105240200140f9848b1bc2361c8da8d77199606d43118625011603440cb810b01fa46d400281f300aa021c1fe858b194e332c0ab81390d361dec34382070171163608292010482001406880550c46163404683cd005a0d2c8928cff19d2449c20083890e3a1d5c363800500aa47c4675458d820a17942c491b508d10ee631a86230c4a0ee2120c105000a09042c68185229e03540828619236a188c31280c901a2065c07e83ef0c9a1bb418f8cdb1af202148d2464d8186035400281f305620cc4322864d0b164a82326cce324b634a2322cccb24b6342230cc00503e6034467b8cff0dda44ca2c6c00503e6101c940840b1bca162c6bc4589800a498a120c3ef0192041400280d100aa188c31280e7048216340c2914f0b11163600281f32506102c6c38d748b13122c8da819701fa042c6ba8cd719621526042815722bd135e8f58cbc89170014679424181aa033c0648105000a07cc06886230c4a09048da81970056042c8a783d1044214f4245840b07860e4407383ef00aa01946bb8cd91966021401b81571a41122e082924504810f468da9222878706d46718cd90777162c6654281a4ae360a120c0e707de00140f9805519fe0a0c8ce9133081606149364217800a33fc67485470bc6156414180e707de01540c28cfb0c8e222c05c86850f0a1c646514105800a034431a86230c4a0a240d9831f020a33c46e1808b032e007c0858241000a48ac67886230c4a022c0688197021632b40ab921700aa0fbc2068dc11b7e0d3410b4105851216fc0d980050bca103c1dd8105050233da1ddc005081e06141f780c903660c7c06880550c4618946ba8cf3010a09ec8da81970172335c07e810b0d0a32c43c2815722b10416002840f081a17940828cf5050346d4236410585020014207818507de033c06481b3063e0a2406880550c46189408291b5032e00ac07e810b044214f46db80650e3609ec3bd8ccb194e1a6c8f54105800a103c0c283ef03660c7c1448ceb04f60412140c005081e061420683ef019206cc18f80d10c4618941dd8d5f1aee33d413f808505010eee002840f030a0fbc94c834d010e0e440d9831f00aa45c21dcc08b032e007c08582418482035a18fc0e301ce3472151d1eb19690a068da819719b203f48d2424181e2068a10bc391078601aa0dcd1730cd906ce2048702830b06d40dc8cdf236a33ea082cccf00cb015404386611b6d001600280e301ca3434032800501c63282032c00501ca038c686821701a2061400280e7020a06cc3118241050a1bb41408dcf1b82162c4cc8083030a00140568217020a0a046e780e701a209041428dbf03661bb46e083bb0e4a1e1438c834d00aa01941c14281842e0bf40688185000a039c08281b301b209043128623104a4a4c203913e8483085c0c2800501b6039c08281b3048232346e786c11b82162c129cd5b1b9e188c2f185591b7e151c5f742418c4a188c0c2821705fa04142f1855915c2041431181850c4a2b8c57385af000a038c6944217800a081e0718d088367188c3128dc31bfa35e417e8cd515c637dc2c58de508161932082c10508121c0c002818d81ca038c6864105800a039c06d80e501b2061406886230c4a365c6e18c971af20a2417e80891046035c008c40f227d00160c28011000a04140d991211956062c8f28229031906ce082800507de4822083c333156504160828dbf020a06cc0838011030a188c318862505fa0d1c55983331a2d041608281b3020e00140c0863507f2352400283ff07f200440c282fd040e493494642078c4618cc3128deb0d8209a464c824d13b504160828dd5000a04141fc83ff1bca49346fb41b38022363c002801107f20ffc6c9924d1b39062e8dc8da4820f00146ba9279239100160088185050200140c591211956041c0c6c6230bc6267c4cc85af0ab2265a0c5c005051e0414140818b04e2063490880831ac20b8c66d8103035e46920c6c281031609c4002828f020a020c02a8229228a1b1c3ab8689017206cc8ea85be8317041400292131af100160c280050316))) (q (ReplayFast.packedGroup 6 0xbf494742819c0a18941e88d531ade24d46d2882b23661e5c36191f11b1d094e00286350c4618c43128c5f1a1a3674077848d01ae10242828d9709de2c4c56f831317c9060e8cf8011030635dc17e800518de01746c986350c4618c41a38d1b0666094c077803f0502103c273850900f206de2f183a9036d0a06311862515662af431a86311bd6132c2818ab484a735dc6c986330c4a27520c1c63100220d1c0c190dd04a60bf41408207000a188c3128c5106662ae455983b107ce2ac2140c01121ba00141038c5e84a700141038c5a84831a1c05c423f8c6200441a3810721ba081e01f805d0bce065c176817123e5041e00286230c4a316c62f8c5121660bf408341f387e2478a0dbc5570b71065e2f382e4830718d43118631030644fa0c6c18d1b2e34746fb80e9197d06361f880b901da03ac68641878c6218d428286231ade34246be8d79066612342778b12830b04040c34183881e48d2008c5e705da054400840b5891a335405a40b381f2101c06b40b1965a0252008c5e30c4a00440588175036237046ad8d731b9e162c2ac8dbf04a6151c0c18af6816302c467883af030902c61d788628023179c17680b1002202cc0ba40b59c0e18d431880b4816702cc07a805f020b18d48a88104816b141405a8dfc82eb4984166413b8b162bea05ac6230c4a0bf466a8adf09de34a2059c0050bc6189462c8c6718de31fc17e858b0ab249bc635401180221c0a058cd770166360c1fe8d4f00b2001462d80f500be02c48ce86351a1202d405c80dd190e00fc082c19d01a305b403a40b59b060ff46a780590d0a1e1438c8d75069a0a041c440b3836635e4144800518b603d46758d7700be18d431186311a1200441d780d70a0a35f4246918e816302c413d82791ab502c66418d7281530a24158406389de134a002c62501a20414031800505160cbc19882e3015202c48fe817508160ee2058c0a9000a08fc08240a9820a0014068862505160b5c1978631069202a4082800501a2189414582e3065e0cc41dc81b702ea103c89040a9820a0014171806323461dd42c44005820a03443118625016202340028197005a0f3406a840b065e0cc40ba4005800a33ac09d800519da33a411480b119e6018c05a80a9016604140f980550bc606348908559224e46344a491bf22ea1964360839119ed0636082828f063502c605891b5020a063489081b780c600140f991fb0b1647fa0c6c10501a21894147832f0662483c0bac6230c4a022c068819701fa46d4031817524b606dc6914175998206b466f40b1827600146748ced0452001467a8063020a1624675828f01621b1c2df85bb0eae102429e871d19ee36dc6794063820a018c0c68175040e08fe3268caa840f0414031818d02ea0344312828b05c60cbc198808d0c46081c0cb83bb077203f4206864504fa4482103c063020a063426b8174831b041406880e301ce49940c6417580c6023406886230c4a04ec0ba8197005a0f3406a83ef081a3314151417580c604ec082800500aa33a46798ced045209cc1e191210802151c9174063820a00140f980d10c461894103828b065e0cc41718063063e4744120808b032e063407e81b30c8a162c8904063820a081c14582e305ae152431186250b62022c068819701fa04141978331000a07cc03186f502ea191411f88de8b63162435685be8a93041410380d10c4a0a2c16b832f0c6215241a483bb8c46189404580d1032e03f4082828b05c60cbc198806100aa0ee437a864501860fbc042916901720eec6604549820a081c26bc2d7000a33ba103c1050bce081c12091b5031a0c76309833b05d10906071800519c9081e08280d10c46179c312820704de0cbc1988241011646d40cb82e901fa0cec64f86448483189408280d104de0cbc0028ce904e648846764207840e04ec082800503e601540318625048244841e8840107fa47942d885b31aea08a44b9823d21c1090610383ef24120412103c207010a021c6bb4207800a07cc09d8105040e0a8c14783d12242015405c86810f2a19b4120858b230a357a151c6230c4a022c068819701fa46d40828055065e0cc437a8645010a02e434086850f2a1e14359869903a204e4660420782760414188800519da33d4674820707de0ff48cc42078452001467a808700aa02e4342918119d504ee082800501a2179c3128287065e0cec91482e8820b001406880550c461894082820719e248ac04591b5032e063401680fd021604ec6e083cd079636fc1f7840d080a102c1e78d73063a372404281b7054602e209dc005040e48ac67886230c4a022c0688197021632b40ab80fd020a06340f980870276356c6b9858d0b16373c10b84d7036e1dd46e444d780aa0eec05c421787f236fa09dc005040e48ac09d81a91a2504ee08282071b1600149158cf10c46189404580d1032e042c6568157031a474c33687950d2a03f402a813a840f04140028207042e163432686190c46023400280d10c4a179426b854919e5135e311808d01a218942f2867709ae198a151c0550d021a143ca87850e561a6434482a319b51a261c8841a8cc7001402a86628cef001402a91b50cc733b48ce8cff01ca100405c86810d0a1e543c2872b0e3235ec0028cff080233b4072840524d633da326c40d24e9085e1038005042e18669268184842f) (q (ReplayFast.packedGroup 6 0x4fa1dbc087076d024e0408092812f020404b42cb8bee0b2a164c5f705910b3e2fb82ce88af17d422b445b8bea116a22cc5f508b111562fa8454858f17dc16346098be21822324c61b0c910bfe31082fe892b187c24a44918c3e1242366c61f21350c1631083048607188418143018c420c02306c5f10c19114e2fa84528c97186c3254245810a0912295c5f30a55148e2f985228a4b17cc29240d180be0342363c78d0f051a8e3c686a28d8b1e343b446458f3a1912361c79d0db11afe3c287428d231e1434846bd8f2a4922309c7950c251ae638987108d5b1c4c37f46ab8e261bca354c7130dbd1a9e38986cc8d3b1c4c353469b8ec21d7a34cc7610ea11a563b0873c8d171d8439446898efa1de2343c77d0e4d1a163be876a8bb31ea42ec46838f521dca340c7a90ee119f638287468cef1c1439946638eae1afa330c77b0e89196e3bd86b880271e5c00946598f2e1af2317c7a50c5d195e3d1862e8c8b1e6c31746198f4218ba30bc79f0c5d17663bf85d88027196c00946138cae004a150c0e300aa0a8210cc05904311846081805722fd16c62629102830b069c0c2458d81de00fc8bc45898bee486a1e2c08d0789029604480a48a7717ec29d43c7811a0f1a1e5c08d0795088603082208617189418545498bf21842230c5fd08c1128631184a08947188c25144a58c46129224fc623093d01de02e807680fb017403e407980ba01e226bc5f90c2d0c263128308820b0eb408244d5808642fa1fec0f721890fbe0028c7e87a3001463a43cd800a31c21e1c00518dd0eee0028c6a8773001462f43b5800a316a1d7c00518a90c7e0028c4a863b0014623431b800a313218cc00518cd0b360028c7a8547169432142a191d201a20c2c08303090a7e1f3842e853b1bbc140c77d0db9094e07291d2848f09d407483330539085e27384430949081e0da869c820b00442f38105236a0c72082c217040e03d42f382e922c2041211fc04321cd034602080d0842f02e4103c0110c4a0a1c19d86cf065d07ce3ca86a8836709cc06f9145049a19f20cbc08101be095401e809080231984008413981fe055409c418d84d6062e07882b082eb0bbc158413b805a0df205cc00518c5018e0fc90a2802300440318cf502ea33cc1fc834d027646746788ce5035633cc02d8ceb04f633b407480b90d0a1e1438c83330c620d1c1468061031607948c58220831733b41468ceb0c66339c133824b127e16ec118854f19f904ee0318cf5002205d4679834d07f20a346788ceb04f646740d9807519ee33f41c78ce500b606ac0758d02820f00bc1be4075850a153c2dd406380c600440028c6700c218d486e803f032e369a031c63100c60d1c31280751b26346c6bb8333047d01d600880630c620d1c083807522a242c205ac1e5041101d600880630c620d1c083813b22a202d403a86350c4618c405f80c3246901d603085e500ea061e0a58468816b061c05a82fd1b3a348c199824682770044146921100220a340318631068e041c0d8858d233a018493a80c90186034c20790dd030e062c129803f031a1a0c34287970f0a1aac3688719076a16ec0c581b100c214f409d838b00f104ee0f983851bba375468b848d01da0c62083c00518be041c3ba82a280c704ec008800500c6319a09dc13b000a31bc031801082770044103813b00c703d414280628277001463f80050275081e89f8011050a483a0f9c3f907e237520dbc0b90d0e1dec3aa84d280c70ac407a82850c6218cc1a28063036e09ac15641b781ea0184177914c831718c431a85050c4a016c6ba8ddd1baa345c17e84ef104d018e02182ef21cd00460318cf5002233c47028ced0c620d1c6728cf119d2062c1fc8cf28317021c07481ab00b20ccc1508ceb059a189411e8aba830701148574063830600446e080831a26069c03192190315065e8f981730339062e6c58d131ab6373c318834701d2016413980b90d061e5c3688d7303be162c121878b136d018e6c58d131ab600146338063031606dc10b800518ce03dc0d38083032d06de20781b6832f03a41398059000a319c02e8197053e010c03c4197800a319c02e822300f2010c69e418b881e456c6e340639a26069c0418dc907f612340318d8b01d2016413980b90d0a1e143628d73000a319c07b84091b1609cc02c86230c6618942dc8ae517ee14f411e91bf1442099c11590c51b99018e68981a70106362c074805904e637241fd80b90d0e1dec3aa848d00c6370a09dc62518b60bf409d41838306004470285e703e6062c6af8d931a36016419980e90502476c6f5418b83e6179c8ed863100220d1c0c18005040e317c6a98d0d031636946ce8059032d091e311862515662ae4246858b1c0d07ce00881f3048d0a0668d81b1010634e405c86810f2a1acc0ea84ed1bd1091e6c98d1b066618c41a386251aee08fe17e8aba840f18c400883470306437410380050c4631fc62890b318ee0ccc3238b18832f38140d880830c46179c2468647032e2c6417681711236073c0e584d5017248dc3aa41f38c6200441a381831c0a06c404185e305220a0411f82a300ba437404480ef01ae101c8e18559063e0bf418d81f30d061e5c368824703be46cc6b642478c4a091c2c58d2906662aea18fcd831a120ccc8d5431ba4e23752151c0050c4a31fc62d8c510b16) (ReplayFast.packedGroup 6 0x174c2eb85291bd60b2239fc73b0e7e1a143558ce4a1cf175416550e58a1e148a870c5c90b96370a86fc4c10a094376221846c851f448414785baa1a717fc30350cd8c8243160cf819d008e029266dc53b00a2336a667d0ef0d8a333c16450bf8952132c24750bd8b52028c13450bb86b60dac018413b803204ea6f0c5f71bc142ce7e58fdb0b163f92858c5150aad42be044808b0335426e12a8eb2a12707dc2954fa78ca2185277dc50d0be64292760cd1b09e93aa621285089c0f02240128017011604d40d04e05898e0fb2701c7892226489a6fec2c91bef1aac3c990f69be714946f5c6850ddd37a6877858890ff1fa42b5887e9bcb09441258ec09bc3434c2c44ddd8f12444c2c44dd99d5209347d347d58faa07d40fd87de8fab1f540fb88109bab143c2924dd38762163a6e7c3b1091d37262398dc7887211526dac08d011612dc6da4dc388aa37061648dbf8d561cfa4eac089004a005c04589d5033536d621e84a49b5b005c6d5c0270405369e01a80689b4b0ac413246fb8d121bea6d0c6190d0a148a6cec269018e02ec1584c3d87f230f26cdc5150bdd365e00b80270411364e3108644912721fc2cc88929b1f10cc1f64d8b856e43e26c3c4cb0921360e046808b088612926c0c089011613040cf4d7b818e02ec1564c999932185a6bcccd908a535d61428d669ae7012c0524d71887611a26b7c61b0b3a16bc8954d6da3be0bfa6b5c74b0eb613d26b3c1e50441184e02c81db0c253596301864a9ac3010c03b4d5f8ad22d726aec5630aba2d626add13b0f0d354e85086089a9f017c2354d498a1e14a269ec08b061d34e61a683f9072a2fbe5f783829a533bec2c58f149a4700d41ea80929a43013409a4d1d887242a268dc69b0cad045e08b91229a2f015c8af4d1380a200c2686c51b0bdd027615385a9013a09a2684c27103ba092c1214d07880214fc1c24d03835246a409f4cff86220c22159c32f060e222a155c2b301820aaa67ed0ef0e1533ee1908cf9857a0c2267bc4c70146068a67acaad12ba15ac54e4cf199e20d22679d08f0c9133c63d4850899df14342924ced89ea1a6c3d74ceb8ca2190a674c5ff0c150bd632882f52185339e362877699cb0b2c1bfc5d50a510dd61ba801d06fd338e07980a499bf012c1f08cdb869e0dda66cc6950cad335e26584a909e9335625b843d08c1334e2cc8c50999f17542914cc98e6e1d9c29185d308a533161898302998312e40518195034132fe30c86890b2532f62f4853b00a20d441bb4cb5897a32ce21d84608df31be487792269963052c1734cad86220c2a651c4bb194532ae3ad84f2994f052c2334ca3832a1282650c5190061327e265849299331ce422a4c978bfe43da64ac4b90bf60a8a648c1cf09f1320e64182c8991b146428b80309907172c87b4c81882213ca63fc47108a531ee21e849e98ef065463ac44309411256255849498e304bc2304c6f8d121862635c62f0b8a43da633c799056e477c1824c63a47e181a62fc6870e9d316e15b830498a3021c0428c5098b348fc87b4c558e9a48b487b4c518a1e164a24ac4390929313600c8202989701341044c478cf21c5a61fc235187b0d341cb8385037201b261dc5fb04112fd626081a297df06e40354b2d89c6110c24f4507818603042df45018a0e18ec28047a181221e840e94b1b81ea2c6602290bc95ef17bc86880310a2e082a150c33303560a82573c443096a136424f4ae1855a03542174ab581f20ab2559c03900d92ac628f85ee943b131432149db8e260dda4eac135133f13140cf474384c21d0a4ccc439091d1e5e3cb8214932f03e4158496f87ea1af24a4c05f0382035a49ac6cb012523a607a875f80821d7a445c823065d218e2548616905703e4217482784fa472a411c2bd061d0c9619280d68f530a1c0e280b28f3707143cd47a589e210623d1c1d301261e8633c86b48f3f12cc317479d881e17023cdc28f21991e5e8e283868f2b1a4433d46d781d200ec36b478d856e0bfa3c5c1d30d6e46b409c47858b1243ec17f46d7849a1b5a3c1c02f04111dfe27881d28efb4344104477b84c6190a3bcc6d3235a1842392c7250cd91dce003838282471b74091477189da074c58d91e68ed71af48b547698d7a32522e0c28f0b811d8687482028ebf05cc8bc47578042080a3aad0d104151d468a982188e8f19b48bd82108e8b010c8bc474387d2029239ed0d50a511cce29b837a8e53043c2f747278206069c38e4725a32e1bb2391c0f307ce029236bc0910dae090a38ec67b235a479a38cc62f0d720cda389c3530e230d442f74705895a1912380c04122f11b8e06f803d04aa1b8a0a0c10302811b8e04086e2836702040d940b1810202c2335c61b0cd501961fc80648dff0fd485d46eb81021baa37ac61b21251bce2ad90e4827306a409c46ed835236d2370c1a922d91b7e04092328dbb18848f046d9809a080a368c61b22611b3e1cd90de80db0154036406980aa01a2035c05500d501be02a806e8b2b18742ca45938c3a164a2c8c61d0b21163e30e858e8927187c249448f8c3e123a293c5f30a4d14a62f9852884230164108409581020252121c085048506260418188870b016c1c24091810202421c1c05b07050e2602d8388870f016c1c3421580b20852109c0590425050602b8140827b015c09e413f80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x17c1c08e330e4a06a479f839b1e811c963c581e302c2018402f87b71fd23cfc81180ff0e491ede3c581e302c2038c01b838b00c2017c1ce91e303a61adc338869100d21edc74182531e5639047f74e8380be40a47988e418e6603fc22681249c67078c3c58e41073638cc02f8f409c830e043c581e300be3cfc719c0ff22ea0cc492d47258e4a094a710c67901211ede3db918f1c1b08947d4429f819e02f414f4757802a1d5a3c5c05d03c639cc3c58e8699bf0374049478b9f16113402e846f00be38cc0ac80ff19be01747068e4101ba1e2a66fc38b004600541bb84c71c42018402e8e5b00be38cc63483bb19be0f9c7418e85010e0fc47838e6904e603b47a68d169f17017402f8e3302b204740bb87c11f0713146594f4d835239027a1c023002a12f48ae478b80ba017c71981a900a61e2a3cac03b01ba1e5204ac25501293c463c7860c88af1cdc22b4f07a2ea3c1619f86429c870cec8ba4df580be43223f6c6ab059d078e0f187eb8992353a3e2c609222a0b2222fd06d08be0e5427dc3912095117e8208211873640fa103c39507220e5c84241e38716078c78c845f03c63c64108820709f51ed66f5852a840f0e2c8e282070f6a00141c584fd0c851ed61ca8391000a0e2c6fa86432306388227dc1e31e32084410384fb0716463227ec0cf017a3c1227dc0bd0716033c2178f1903c6084427e84fb040e47141f287b48f6f0a4c114918e8f6b001432144fd840e00141c580cf017a41d46ed839b20de3c447834207819a194c103839f0f6a13f44cb90268f6b45d4811839b20490e7e32980cd07220e5410984fd22ea40b2109d0312105081e1c580cf017a018402f8053004203941038391072e0e541cf82290dc2420c7a6908923a210bc7e18f8b079e0f9c01c81a904263b52370c05f09fa474c7c3439f9ff613f47fa420780c2081c7f684fd0f89081e13982290f6a039410386e11f05081e1cf815f040e193c3f6919f0fd51ed602f8f411e860e6c27e8f3e84233c640f1838b00ba00841c086f304221f1474491d11c9a46343299175227639a2108c05d0de60e2c01087b51d1e3a4c1f9845f23a23944284806100ba397c0ed805f1c6e014c32991751c8a39b40d480eb04e6088c10891ef0f6e472a3dac05d0de60e2c030805f00420e3472e8e351d224744727918d0ca6193c8ba8e431cd6057411187ed0fd603a402985ff13ce1e1c847864921fe100419987b51a05467e6ad89e6a31b142422fc023002a117c8aec4bf06ed41b602e8e731cee0e3473a43818716033c05e906d085d084e13981db04aa02c404a83810cf647bc109513b84461f92836cf191a9e3fac1c583e5238a42d27f5c05f223d075e0ae81a903ad3c46011801507c6117c1bb4f078c863c161f2842e8cbf197c1da4ef5803e005477a4ef9819a02f41564ef58bfa04d2082c105078538960ca830c9b8f12ac6e34df79bee489a710c023002a0dec2d283769c3f3de41c88f7690eb172c16447c580c23fac8c68fe8863b0c741cd839d20ed0c76836839f20e1078e0f1805d1c3e0c747838f04863b0e2c3e291c083c7078c1cb83951e26078c8f1838b063a45741c88875237e3bd243ac0611df208943ee431d8716078c1ca839106391f1606780bd053e2fd218ecf11196a3c348e2805d063a008c00a919e83c7017471281e31e32193c7118549071a47ac71041e3a3c60174712913b00ba078c1c683931c42389c8f587c5090221d28f5c05d188a0c741c58023002a32d48cfc4fd233e42ac1bb41e380ba388a0f0c1e303c217628f2c71b238e436c8e5800923cd478e2748f18a3c3143c2cc8524a3af145429d51d58bd211a2737ce6f1cc1474e3708f48a3a314dc62551c9a2260b3a8e2c023002a17f42fd837aa387470c1cf83952085470e820839720a947061c5915c8e67008c00a8732a2db45ac8b651bf8a6e4582783c39b1e0d3b8e0ad8ee29dd3017c78d81571dd146ee2ff86489a0709fc68151b98626445a1dbc34d076d46ce3c491aba2260b1a8d4c1f90b11380e701860ca34b07ec2d0852a8f2b024c3ca8124a34712bc27a50938b42424a8d0c66d22e60e0a623cc470125467e01180150a660dea8cdc2092333169c321518f80c2017472d8f959f2a08bc7e7518d80c201741c6839b1cb5462e11182251cd946166f582c69dbb018402f805d1cbe3cb40ad8f6e9c33018402f805d1c3238b40b28edc9c33018402e815f02b238628c1c05f1ae140c64cb90309e33353c773c0cf0196017c273844308d13b860aa8e3099e733cc0ad81611dc133ce77381571e311d666798758a3030cd48bfc6b90f6139be1118e6ea2f712ec0ca819ca2eb033405e82b08fff07d40fc87fea2e312ec321516f9b7e489a8b6c06100ba39647e6822f1f2545ae11482251f4945a603090b0a2c708a480c5161802a0084104515d819e02f4219515b8ce61c6c1c88383000e01aa8acc4bb0345455601f80ef00ed126624c9122828306bc0a05151888a0d5c2f74b2d809e0eac1bc43bf89720efc596514f81de01e28a6c4c10a0545160cf8bf50216448a89fc40d06ae0f1a89ec43b08c91d3e344874ea277017c02e8176a2730184110802701ad44ce3c487670a4544c63128642a257180430351278b460f5a890c43b0bdd44363298642a207010403d4ce58afa152239fc73f08ae) (ReplayFast.packedGroup 6 0x2d3a8c6c47108ea2d428b6c5e908c9457e87e864aa2bb43dc795c78922261cdc795515b8bae11528a7d1b30c193db630d8f6ca28b17fc6a78776a2831e2430648758c8a185c3c490ef10ea182289dd151254532fe2e98cbe99b3336422c46c783020c4436382b5061544ce19682e6a24316bc5ae50c78b5e302a844c5af1795420e2d78aa2a0fb47243c45075887242fa837c031058a0c7622385ee840f081c18e506d887212548798452a06304442365027888e053c23646d18b5e1b4208dc5e9029e046a812c4cb233d408e02882089ff733f419c4fed81da1da2031c56b00c53fa600e82089f8711c422d4fa9854e09b2675c5f919d5316e62d90fb0b113e566ad90f68b2b14442d785949f1703340184f81884a13fa7bbc6ab05913dce91689e69ee343bc1644f6f8be217d45404f6d8c8a1e244f34cbf8c3a32fa36ec3130db93d9e30d86450f12434a7a6c7890c0d3d0e22d8dbf059d3d062ac857a9e7f16646034f318b322f1a783c61d0b323c1a796caa30b5e2aba795c4551e37175c1644c678c42319a783c50f197d3be630d8ee98bfe316276ad23f0c19223e447859910f5292e310861d14953b2e237847114c53a8e30d861d15553a3654e8599154d3a162609144987f0fe461f47a181ba1e823b8c1ad0ee106ce02c81b28d23039c34841e38aba078a129c0dd04a53796073915a9bb337946ec4e838886329a721c0e322811b5e13886d680cb039c0324095807a02526e4c4ab1b9139062cc90e49c6b17f48904d5f8aba357a719c03b0121327e2548c9e8dff03ac37f4e31826e48c2375c0350dd51bd62f886f49c3f12a48634d5d8976357268dc4b71a35144e0df85129a9316646a44c77897631da3a1c0f30e8504e602b81388dbf036c36f4499837e1262708c64f2185383601f914e9c1703541e34d5d832a128a637c5ed061d3146041808518b50a0644888150bee314430e8597100618640408085050209640fa87e698a318742cb85a710fa31bc6284d4fa45a182268dc1950c25337e2b8854896af17dc637496d857a0b923f5c56103ee168467747dd8056006410447db92da00040058bee8f87002c1c147c18bd6155a3dcc5ed05d11ede02192048f67103c3c5c1c509cd1d5e82490590b164032399c733183e167c5cf47338b3616645cb471d96d2168c50446f3897a1182370c5150aa5081e10386f28d9f03d4158431d840e3a443678e92840f081c18e469796b635745ab449982321262348c39b09e21072309c43d094117662f787130b77147401845b99f2a08a470645138816126c27344fd8b7203542dd445f83d60fae14282208777471c1c1439f808a0e9c03b43898b3e148a0f1c6010a1a44cc304401380be018400983bb03c60e241ca8f2d0716017418f83911e921ccc7998229023a05dc78f81610f710e2602f805d071638dc1c68e3509fa3c646a7805f00ba312418f90b48703131c0d142bb895610e4229429f8956014e21c805284e7192484890f684a700ec3d14213823a32d20f0cd1b09f106160d4871c80a71cdc229401387163c641dd827307220e540098f4300c23fd43f590830a120eec1c883950dc20e7a009cf1903c609cc0ab83bb006e0e5407f811d00c2017c02e805302ee1ecc3f58213196a13643e087d10f8617d421c861b0956114c39a8749091e12441fc834d035e479c34b869f22ee004c38f83890c06144c0f085d91ede0aec0c242138716471400281e3023a1a4414f84fd1e8644341dd83970722078c01b8395019a01848448ffb1daa41f41098081069a094c3368613237e3f0a139cf1904e60e040f1815907163d0c1f5845f0e4b193c284445f80ba047402f81770f9d0fae139805d03c6056408e805f08ea32d40bb87c084e7078c1dd811d0716017413983f307f23a3c3488e8c84e7117c02e81e3023a017c0bb8e4504e60faa38ec0e91a2d09ce3d981a900ba03fc1c5805304e6457c07580dd1d1e0a7c708427380c2017472f827304fe39b47218e8088bf01740f181551c890fae0f1805d07d6117c0ab81591ced117e1dd805f00ba38c41ca8f3887d7117c1f583cf03c60174392838b053e382c01d805f1c6203fc71f81a90e3a337a1f5c1e3023a0e2c06780bd004600541f547258e4a036c1dd83950716033c05e8757085e0f9c76547578e4a038c70f472587760e5c1c880610e4a1d5c7ee904f236246fc7da475783c600dc392806900ba02e41c591c30e6646fc8b6473389fa471406780cd017a265c217843307c64432392c66d232e078c1dd839500be014c7bd81391e711a4601180150cb30f748568cd506ed0fae2168cb506ed0eee3c581e300c21c947bb8f6d0cb23dcc3488ef904c20fac12e8f67044a02f468a805d07760e2c0678f070fb6130421687dd08263e021f5cef904c2345402e83bb07d63c1a348c05f1e3603fc0308f6d023a3ba401b838b0046005475180db0d2219ec048809304920f3c3ab8f67236219bc3478125089a0dda348cea301b6017c78d80ff00c23db408e8ee9006e0e2c338869100d246c4092822d1ece11343998f848cb3078c392878b00be3c6c07f811d1dd201847b682530cde1964347867901ca00dc1c58125089a1edc7c08023002a0ddc1e783e701263a8a3dbc0611eda08a41c58023002a0e747c2873306f63d9c29081db03fa092c7b847258f16)) (q (ReplayFast.packedGroup 6 0x166c5de533f894e068a99ec5190a2e4c6299dd2fd0c894ce677385a50a760d7c874931896a72d4c47c533788e211d423c88f0a66b2f3c2ce8a12a49333ec9244b5388e611dc5a95333978611ec5a15331881e1562997c2c306114cb62fb8c0117f2288c6b78bf2a65712ac5f04df58322063c0ca808b0a32145c86c8df52631492632a92ba9dcf17ac1874ecb895e12ac5f14a978c4a17bc77382c494c704d40ce4a5d8c022a9252cc297066924965f184391781243e4878a63152e11bc540490f921e3b2c23d8a58921f297423a8a7891f3249447c846f121d2d165a2847108f623b25a2cb4508ea241a6aed2491ab9363e044808d017603246c74fc3895e3f0a836c4ab20d94ca61628308a3a712a45da4b4591e22d5459d8b5323a62d12545caab09962a2a993c5f10c894c9630f861d151537d62738df4a6474b845388a8d154e4c2c557532192ba15bc5304ed58be23b52537c5a314dd44ae869912aa63f12c42548a68a63b022c18651278d16449a98dc37306c244044ea843b2612460c98cc2c500624c5e0c8830e858b0b0c16280308343022c04481a0a62b068c0778176a62714640f750f98bee43e2988c61f0c3a2fe2635c79318d54c3e3cc874921394c361a783c6a6170ec485f53098bf6189416185190bdd4c1e983859b0b3a281a983ca430b462e8a982cc330b3a291a981c11d17094b86970859b0b3a280a0f0c47d03c13c6e78d8490a603440448c52ff8b5e33fc6b252fd97ee16745104ba1986216745224a059742166c2ce8a04974329042d18ba0a5f715c426b52f9a5c2166c5c052f7825e068a8c0d1810c954bd60fa82c6a5e7167451644898ac6279c7b68787211e122493a52f1851a155a95dc5fb0b4a4a0285fc4a90c3a1e643a484cb193e42fc0c085c9257619aa977d0d104054bb628a92b6a5d707e44a54bfb8c36187c5fd52e98c3e49ca973c6450e120ce2972c4af09522ec2971c62500620b0c2ec52e1973e168c51f52df869e0f2a96ecc1f0b4228fa5c2cb850b8a17446fe52db93ce4b6685187890baa46aa96bc5cb23094b5634c859f0cad4b4e25884a916fd2d3e08e8cb2924328ac60285a1098628ac60281fb25a611841b1812f169e120449052d3a1ee1e243b3911306fd4b466f58ceea56f189495b52b983ea4ae25bdc4b109522dea967c1fb03f22512966c1fb24a14b2e96584ad09522e3a965cbe309622e0a964d0ef21cd4b1e2659274a58b14742f752c383f607e44a74f7194d612b45424435839e10d25c2c5f11ee12c2e58584a909622e12589c5f118b12c2e5c884ad17c92c265848b0b095a2c4a584c4a909622c22960cb87095a2f6a95fc56908f64acc29252bd823a47c2631c5f118c54aee188830ca57317fc8f84435886a43da95bc2bd1c694ad60fb91faa567428430352b1809e0de28a2c563228a48ca7b8d20d0c2e172c7b8507da1ee07c483e4b9d8bfe18045ce52af823a4942956c1f5134149469288d48a29f172c8a752ab83ee256292ec59924b937ce6f982cea5530af4953c32b06114a86265874d0f5a327c88bd117030232b294fc29721192dbe5d784ad16dd452e2d792332296359294ecbb7095a2dda94dc5f90c4a0af42f752998bee19126a9c5991aa6439294bd233229649d294ac6850fd54a3e2d08644927f07ec0fc893ea51b0d54232528b895612cc5bd5289a1aa4392942c4ab24994a0e25584b314d1115608f845486ff0dfc1634665a50617d45fd8aab148630d4609861f0b4207ec2388664a4df1aac9375283895612bc5ef52818c4a42aa93ec4ab09662e1293cc6c50e1549de2ce86568f5f1ebc93ac5af0c061922939c4391af149c6238924ca4df172c163526d856a0c22935c4ab095e2a125bcc4ab096612bc5bc5267895612bc5f25265823e4572931c181061949860fd91faa4bb16744f252598bba154a92bc1f5131948666e0845a8edb48643b6525383f22542650c53b06e23282928cdeb059d493630d85ff2419492e2b5899083c3073c0f05249897206541f0819ea48b1ae449946a38e161a8c0b5523f888611926bcc5f51af148be312922ea47b43dc3c487671a9148be0ca922ea46f33f416752358ad23902507c61d13f2283c2cd86889e0f166c2fa86570c2e3c1c34586c507b209446a447ed8fda18ba344c6190d1248ca4ffc59913fd48ce28885af0b1d48c62ce859b138948be25085df0c8548ae15e83210615280691585a10b3e2802915ca330b462e52914c1fb1a9127fe2ce859b13fd488e2068558a4431db43b786ab0d2a487690e82caa43f11c48aed0e122b948762eb8458a4370e2485090d2a4331a5422d521783f233ba90ac6f10d561a5431785cf08b1484e2cf81e2a4233c6c22c520d8bee3162902c625057a3432900c0450755124e0c08492a3ff0cb41844839802620e28fec1f923f71874287859923e7435429249a98ade158c4d451f1a0fa43da479c47b08fe23ca8f7c5c921fd47b62f885f3153d47ae016801d026931fe2388c7f0c1944ae8958aa4a3c711c430651d38bfe182a8e8c5f90c9e190a305c11f0c1547160a5846aa387175c16350fb823a06040d04c7f8f121cdc63f478da1f61e328e0c6211b1717dc6c550f18626279c878878ca37f1a543b65115a44e44544f351b38bfe11c462a90749ee73dcc3d651b1888e00c28c7c47108ea) (q (ReplayFast.packedGroup 6 0x2e445f28b391bea23be2fb86170e7218bc355853b253607c421b921d1af2047c23788ef175f0bcc26b4b3994122ce45d74be5a63612bc5d94b91857a34f425484cb0cae3c6434c933d092210dc94d48f5941e211c47a8c6e952f31bc8b4851526360af494d8d3d152e208c0c88be4952f0af469e91690a2a16941b8853b06be2e4498c48f5a63617dc47a92e123c523d61b282bd061e060498d92e5152e4cd498292fd1b0e1d3439c82bb08de11cc26b82f311e92a5e9728bfb0cae1a645e78bf71b0e30ca507cbe326362a5c1e9924918de15c442385f7057a2e3c30e92e113f3195c34c89f9141e2e9c5b58bfe941f4a8450b49f98c3a195c34c89f9264a4caa4fcd2a1141e27e41d88a08952f31bc2bb85fb0b4a131c6c79231032a3574773837106be110c54b523198de4aec30792490ae215dc423931b057a2e3c91887af8c5a4cd498292fd0b3a361c2658a3b0d321eba918c61d0bee4be425786570d3248c4523932b895e361c51052318bee0aac9928b31137a48c45b253258c3a12bc32b86991672361c5f852f98bee4a0c50992a197ae2ce45e5528389522eca924cbe324924b8442385f72636478e5e78b8f23c5298e00d802b14c54926423931b18de4aec3078bcf0aee0aac51f8b29136e2d7c918c29708de40728f1cbfb095e195c34c8c33095e361c5fb5119a2322efa423c84710452a2e26385a506ca0dc46c7933890e313f47d84847832a2ccc0c88181011617dc637931b10e24d0c1e986570d32303c5df8a8b17c20af42fb8625087242744fe884716722e242b8858517cb2f9431c854897cb15c428a853b197a42ec5c8c1e50aad2a2e5c88b6b17c921c663783711516303c2fb808b10e24cf45168c17057a4a6c59c844518164c642b89141843a155a545c19526562a2a893c639069144662598b8c98df2f8c0294c6b8c36187461a4be3832a208a5d5c4430bdd29f620583c691fb12c45b9405380a623f454649259df22a4247ec053155a49240298a952636446453f449394fa2aac2388ef880a749240298bfd26360f4c988849311fa10e42fb89252622281432b869918d62e3e0c08822924b4c6c1e99311140a195c34c8b8f124a42a40c084c918dd23f650285f70c2e43bc3cc908f0cae1a646088c3518d6132c38ec18114820af4185831121fe172c16381f51371124e98d8bd480a74924029849326360f4c97c88fd175611c497c85f726360f4c5fb861d0e392eae98d8bb291fb23f45f2491388f2499247ec5f7166628643cc908f17be4c6c5d585f7057a2ce45ee8573249a11e4489814b17c5124e924849311fa446698d83d325c211c49744d6f89924712637cc6f08c923f615e931b07a6187c2fb93430f32423c32b8699181e10e447e8caba13a31660c0830e91fb0af42fb89fd172249347b684790ab623f40a58b3917122f8e370846b0b5a13248dd4b3999fe35ba249cbe315164c6c52d861f0bee0f4c15e8c59076232ac32b8699167211fc488814b223210dc653830f0992124a88cc5f7214f42a465fc4c908d52ce62fb861f0cae1a64411818116724272655c5f7217d316615e85f717a617fc2658cff0cd52f8e98d8b7296f3073c19c4a8ba6362efa1e9cb7907a51a1e21c84130d0e0aec1d88737151632aa5a4c43907621cee23786878826114c1eb86870e752ce62e4920c87b30ec41eb83d909d6094465f848e8ebb1d7487b4a5b94b6168c2cd8a1094b72dc42ce89f8921f429c5f14053a636014c487924916923dbc9418a6f264a0af431286450f122a2452d8a8e951329bc9744a5ba506296c88c8d7916722a22537d23114de27325a4d31b14fd014e924805316912f8e21c86cc924b2e3c4928be3213a30425a4d31b18b24b2c5a48c149b37052c1764b49940a17dc98886570d320af4312830f061206041888c6b16924cb42378585086e35e2635cd87092a2ea41d88c3498b328142fb8bb517822f445ba83b1217e2f625bbc32112d92dae21c909c96d3006c01783768c9317143244b458e6e19142e784529667187c30e8bde8733118c2f74053857a492498d80530b2e2ccc1cc4b39886e1612599cbfb0bee2de45998b79231a3be21cccbfb0bee0e641e9c3d3096212a45b443d396d612b45d54053a4920f4c5bc8bfb0bee0af498d862500a6156c65e8585061e06045a29307166731ac238871d98b219262e48d788b0b17ec6cd405396f22fec029930723c5014e5bc8f6d13ce4d0c97c878908e2014a1e9d31b17f617dc15e9249267e0e668a0839916ee4c1c5db8b431786285c5e9865708260ec489343998bee0e6459c871d07a611ec599859b16790f4e26585ff21ee1e1c3c8922d211e1a6c950864909e616141e98b7096733be423d8b3316724c2c59e43998bee2dac5058b3b17562ef49a0924d0762195c1cc9126a2832fec9a3930716862f0c322847b22814d1e2ff8f6d13ce1c749a08787245a132c950908f0c92161450885a316e14cfe924931b268e0ddc025804f267d4d1e15e85fb0c4a1c4a8d9c3b12365478e3228c6b0f12478a5fdc61d17f531ae5bc8b5517ca11d49744c5598d61aac16385d10b9631625a2cb790bfe2d149a192f908e231546c34b458c3617dc77c879908e211d423c918f168a423c6538b4d268b132493a4d878872361a9a1d3430b3616744fe53439716168c515534196d6) (ReplayFast.packedGroup 6 0xd8c5a592bf0ad2453a466c30f032a440452788cd08fe073c54885ff21ee1e4c35c8cff066d24964358665220a249450485ff0b422aa423889c917612aa62d085ff0be63be497284af1393143c0318988924b17cc4e48a771b8216842388924943f343496293189413287c5048599095e49c2547c5f303f62a2e1bf861690d721ac254861f05322ab452085f30c2e4b0c1bfc6c521de0dfa435c71d0bfa0a6452093171a7a17cc3128a8b0c3610ec1878195151e288c5fc886b03f635243b28685211e186497f92cb17e60dbc2ec4a8b85320c3c0ca8c008ccb1c742f88299220a2fec5db8a8b0cca166430c86851fda28949148a9095172edc2f88a1717a62a0c92592608e3b431c14c871d18291da60ca922a8e3b2a2c2578299148217cc6358be30e3a29243b48a228e3b0af414c8a410be631ac54584af0f321d2431786ab0c8a1eac5f19145186a2aa45fc84cb0e3a361a8a2c299151629045f18c370be631ac25787990c321a143a4830f0302361c9148a8e952f2a5c0fd8a8ea20b06541874a418b42166452050c780a642fe14c8c249fdb11c425792e89e2317ac2a94f0783f631526eac6851e2136fe23f890c90af215c3064a8b85322f52542d23d08a2494242bd0a11ba90ece6df845885330a640298c070532303c5458be30532215c51684c5150a0ecc7b84a858b3218742f986190d0a3c1c6a44857945a17cc30e859907a618643428bbf150a215c5c64a85a4522a1242bc61d10ad2a2e14c8a2d0532131c5f18a9503f62a2c90e8bbe951707ec5f085990c3a17cc2558a8a9e0f07ec9554bc3a4ce2f0a050c0a107013b068638c16853333ec14c48f583f623d2676c4af14fd2ede25784a9176d2e3e0c0819c9537132467690fe91eb494c4e9429980a62f8c5fd829913fe23d45bd8beb184e2e5c5c78a9b0bee3b025c7d30b0bee2a7247ac053053227fc5f18bfb171e23d425485f31d831e643a482bd0e6923d614c805313fe2f8c47a4b8f97c628845f18bf717c60a6402989ff170212c42f98bfb0c321a149148a8c90af0ec47834735899612a4184830f0622060433585c90d990ece0fd921c862f058c167429997c62fec02983cf21e60a646138b2117d628d443e8879183e132c2548a9d0bee295c85f869907660c5c494910110461cd45e343178bee191438481cf22163b048828339062a0c5c23e8fec8533014c26390f317c62fec2f988f5228a12a414c910110ae1da45e74857a20212a42f988570ed31e643a4876890af17cc53f924514250a665f184c700a643cc47a8bfb228a132c25485f324c60a6449881cf1d8211cc23e8bcf06c62d7a14ccbe317f6131c02990f311ea451493189d509963c6425485f30532215c46081cf08e63b0242bc4a90be6295c34c8769971e361a14cc4cb095217cc14c88c11426073c1b18ec108fa27ca14cc4cb095217cc26383cf0bf2191430c90bf0f561a1404383b324ea0a6421d8cb3025604cc1ae8d4925c607ec55142998c8a1c2448688572216073c18a83171d82441419c847d05321da2931c4a90be6295459489e9249307ec54551458be628845fb8a8d03f6451448c93011dce491693092318ab62eba8a2c5f3243a3b9c8a28bb2a43b4abc65948f58be62fec5ff8a47186612a455792610ab6135c17988f4a2b711cc08f861721f21ce48ad52198622498a8f1c4af228b047c3f650f3a5ba16742cc8a3498df1d9c29447598eb213d2591cb23125628e45f68c6f136142462d78a3aa0db0bcc86146a98c3a4a2212cc1fb234a0964354876e9dcf12bc9414df5895e12a45d64dc9a1e637226e0c4af095229da452c1f71149357688089428ec746146ea469d8d3a1d8a637c4a9101d2f968858b9199fa0b225a0c01b005604d2543c4950e9f1d3c2c74a11a2022842469d10111a50f5e1d883d694030ec462c906c92af2a1c4e492b512ad27fe4ff8a00967317cc8fd4a978c3a17d4545d0d51a912a260ce819f14d7011c09a4a69823e486252fc0510405014e5f1805294af187493b49f9a1ee4244325490f88fa2d023d7c013107d1cee2f88ef880a7014c3d78a9480a7014c1b2873a91eb2cc44de8a471272203e0e792450c5d1cee3d7931b0e7629fa343c40b0791014e34380528e6b06046c3448989124512343c7af263623d434385710f5e4c6c54a8a7f155e2a9c15584fd210629842379035139e295414b895c8d0f1ebc54a87af263629fc3438bfb0f5e2a342578439101e11bc22987350e92243c6c38f1903022a2a487d30525d1203e25785f50f5e203c4e18a6514be2a2c2ce84cb0302243a343c6870f5e27e45354a0f8e9212424fcd31b0d0e1ebc53386870f5e29a498d83d30d0e1ebc4fc846f151127e63d78a568d0f1ebc98d8a95079e1a1c53b873b8bea4c8a343c3cf07a629fc1e78a6f0d0e1cec52f48f58ca24aec54a8a7114de0f4c5468a6114fe1a1e23786868e770ec42fa8439217e1cec53248efa2120aea3a6c74d0e720aea3d7ccfb0f5d21be2098b3e908f047c6e08dc883c3104c0f047af97c6283c54b88f5108e17dc3d7931b057a208c0c08bfb25c20f4c4fc47af91ea283c4238c6f26360af418781810f5e0d9415e8d3d06e216945fd931b16722e445db886f095e4cf44774b9189522f5c974846f08e6135c17988fa9673169415e830f03020dc45fd85f72636)))) (q (q (ReplayFast.packedGroup 6 0x156c1f481a314fe0474514c1fb1be528962648c5914010ef68658d11077a433a50fc47514c22d1c507c4ab10d522de45b847508f222ca45bc9ed090222da500c43909561c723dac7b5058d1ce615e87391402287c879860d0f121d9c872852b234a4baa466c18f03324a9c466473994021ce450f90f300a6130450791051966047451285ff170a47c40fd8a21095a280a512d303174e12b45ff4a0f940215a439c8a1f00a60d8c5078b6503f617fc95e8cb4943f43cc5008739154e014c2608cb30a1e4c5c69e85fd0c4a04cc21d91830bb2287c511c55d1545287e29190a12255286e2c19054942307ec96d4a0f8ad227ca500c7390bfa014c2608625141e0af469e9317196a10ec48d8133061e460c38992e3031e066457b84fd06120cac46683cb186223fc50048cd83c62332507c2bd0e72014c260862523a216ac32785fd196a10ec8c183630266339469e8625143d282617b82e894033e847df858b1f8d2726287858e8abf157c61649578ad215ac4be4927895612cc5bf47398e7243cc5f18bfb12ae249c4e48aa718664a145fb4927948e17fc49349c98be627240fd8c5509562a144e6c5ff17fd272654689a389564ba24abcbd7179e284c53f85ff0a1e2722493c9cf144212ac90649218c3618745e948a7976612b45b948398ad625da39cc2bd0be6014c41c88a712360a644909311124e2fe415d873913fe185a493c0531072229c48d82991242014c48d89ff124e28045d24927952e288a490c839114e2f5248dc4d918ed229e02984c10c4a16ac8e848399072229a47fca4503f62ab2479c6530ff5229e5ea8c6b1482229c469d10517f92336280850909be18e431b913b219522fe2648500914f12ac939483980a61894260864f23a20f9441c48618be649844ab483980a61fee26085088e6b1aac8e1471d941e1e62358d17f0c95124e32786688843193c7544299853212ac2568b7485332ed42598b8283c7109c21080d680a7078c14c8053180d10d626284608533078c14c8053086a3084358849309522f8c5f446b188e211fc5e29101124d124e02981e3086a0a6461085f1184643cc77c443599f60af424981e300a6189469e843509521ac42fe9105087644045bd8bed10c224541b785ff08fe43dc3c3908f25fe287c5f346b183c6014c8828df4886b124c0f180530d624414880871d24ba167451c8a1b117617fc265847f08691c762f8861d0e3a11fc479891512560d8c98588fe8e3b17c477485f116451ac624981e300a64414358859d141a28e450d8471087217fc26589cc8d6317c430e86b108e228345e48bad14ae1a6439a46b18be23ba42f88aa1147231540fa89b08927014c85f81e3857a078a244c28302021ac21ecc4ad1715078e24983d903c60a64029910509122ccc5ef8c111456168421d8a8f095a2e2c49085ff1825122638e8599092644141ec81e3098a17f469e85f30c4a10ec45385ff107228643fd88bf0bae0c3c0c088c913fa0d8c1b789f10912287c51448c98c3a12b498748bf8b32187445f48398b321c7428783d9114e17fc03184930c3a44140f181fb151e428c2ae8569132612b44c0843b0bfa34f4312836306de20e450f8b4c914f078c4538a30917f22fc4f8836313fa32cc256811d21f122fe2b48d52914f124c38e850f0b32187488283d903c607ec54788a70ad2428c45ed2d70a49229e585836316a916ee28d85ba8e3b078c14c8c1489270f640f18493145607ec2d0871d182617fc96d856b134521ae2cc861d1191124e0f183d90e3a441443588a70b32143c2ff8063259e124c4c9898b128a2a146b787ba914f166430e85f314622f0c924486b83c60f6438e8599220a21ac2cc850f0bfe018c967898b150a4932435c5f314622f0c7834665a416154a249c98b08f2229a1ecca9503c721ac46684a907b2124c23f847103c6199426587bb142222fa3ddc5ff0c3e17cc2d088bc8ccb234c0f1c86b092611c423f83d9119a12a42cc850f0cca17fc26580631236357498b8d3d0c4a1eec45b85fd098a10ec659813303c5246e2ff85990c3e17cc45ec1fb0cd6185c32b831121de1a6418582c70302175c24846658b3221ac249847f07b22334254861f262e34f431286650bfa131448d8cb30876440409987bb03c717640f188bc92371664464c5f32491124e1ec88cd10d6014c4648a0921e6246c26585ff095243dc24985d300c6252a48dc4a90be6246a504c8c911a70f6446684a90c3e290c2d08a8e91930f64466886b11a623224e6c49321ed234e2cc84a92499232633284c50b320f6446684a910d64c0c65948c78872124e3c487870e96423c88b849087b32334254886b0be6273423f8471118e16841ec88d30925231e4e39101115d0f66287859910d6273423f847b119a12a430f85f3141244044638a5706c61a2c34c861711921b141ec8528941321ac4e689e388e229fa4e6c8cd0952187c43585f313c627342d08ee91555278e2cc88cd0952187c43585f31dd22aba492c5ff1f29233667d88cc9237168477c4917895e2622466c86b124a1314880830f032a233448d85ff122e278c45c847f21ee1e4c35c8cff2215245e0fd8a0908fe32cc9578916941317fc2d086251c6a142c4e4c1fb21ee31bc3c4491b924a0c3c0ca8bfb10d623343128e350a16440497e8a25123607ec547847f1616) (q (ReplayFast.packedGroup 6 0xd341fc8384a4fb00d40355277817e034c2174edf880a4c323e3cedf0f8e386a939c08501063a72925c531249549c689685088eff03ac3bf52678a2a15c429d525581ea4952931c0410269498614491b721711e961c687a4a4bb12942509253869e29f2279c40307ee13ca45ed2530b8e22f2929d2d90c11041e02881070415492e028820aa493146c2ab52458bd21284252835714f9490e20583c4a47b0ca41a05229888e11a290fc2ef0681433e8678464a41b014456052078c9e15228fec5470a82410a8fdc9b723db166c4c241c780aa071a3e9c08904ca1f4a8f2c0370202038c0c48f6f00d547761fc834d0705476e08081a70311470e27681ad1c853b7e0b0815b1dbd457e8af87088c2712dc3094f2582b63c928d2c0e500d9463e257921ea1fb43f4913517f896219128b5c1950615457e3468301856e0c028a7c0e303a2477403551459fd6190a86ad0d5071144ee030805f225717ac17451199cb2151c739511785da17b42344f81897e3e026f2c3f31bc9108625f8420939316644e44c71898a31c2882c65321bd025606f80949c6703747194cf3896a33ca466c4bb11993c1e2d38f069597186c56550e58bee47b25f6c62517d9340e327906c97df016468146ed80ae4792001c15b1bca0e4486d86ed001e000c5f74ffb9ff6489a869c5f3251d431e15382a501ad42fe2568616a14743ac51550a1808201da84dc04f06ed2e465c88b8a977b052c0bd4b3da31e2cf423d8bbca0eb30c42cd8ba49ab7356c8694fa981323ea2829c04500f540ee0459242a007053c8ea4fed829e11a27e3c14f05d13efe517831c994f052c6538fa18bda0b9a7cfc2b70626199a7cac08b018a031c445931c9f1703bc0524f71a63e3dc27b9c53b0a2e0dda41dc0c71f151f1e0b081551c5d1efe3e3847b08fe1efa3e3c7c7090220ea7b7d1770cdd3ba625d8ee89ecf13242814441887a11048914f1f898a068409789d49e0f14640ff853a9df3068c0cf810b1a413ba66c18a2500613b8615e911a8e9b1d3483a4e3f8406079488d4e1d8626457c2c44257847a095a679c4d918e92e166798e3f1dc2387257fc2b71ab92b7e0fa8b849597188430e8afe95932b2456f84ad15952b2625484b115913b8e1898b849d870c4452c4eab86262962722d00121363e726eccdd920063ad412a8f9e958302345604e37895e2642635c62318d537ce6e090051d8609447d64dc19b82092c12a8eb89b833aac1268fa09abb0c4c1804d498772004432f83ae92c7258c2598964855302ec06382a898df0b946cd82f698d728bc5d548cd8326233257ec64315fa067a10bc2170945319e0f38a5e98b3052c0be4c4d837a448a61ac02b189930867f5819f0346022c5f6810b240e013c0088ac1869e00c255fcabf158211d456a4abf88e22afa60cc5f11ecd30466008eed1dc6388a46bc47111ad30065fc8e3702c23c7a5fcc15502ae39125f9c58b04852fb6017802b0c46448c8ab80d317d34a940084be786aa0f12333c667058d2f6673b901d04523f7a5e9d0a918552f162fb8f6e9787052c88d82e7176f0a2c1104bb194fa11925c5c313066d2e1652c8cfd0b11289625d8a24970740ec829864720ad28962258193144a2dfe53e84a4944b12ec51284a1078e064c86c4b67945e17ba0f0c4b103c12d560fa8c5a94832904725916b1f252afe23d8abe96a707d42c44b4d838a11aa5a5c0c1017e0cba5a4c2d508d10e3e1c7839d1ce52cae4f8847113d928be15f8b2a8e47012c39149f593ea28bc2378a149677440417b4b33828605da2e1c0c10186170a554c443144929065548a4096570b040184b23880e10b258ac28d044123b658a88ed08fe2cea58ac47908e223c24fcc5ff13f109ce2ff827295ef131421e84a503323352487c4c9144923e65a988f9121e2f02555c59b16912aa611782231cb12a5e73c901f04523f8a548d0bb0227111c0894a57898a10fc018812b08c1294e52b8a5326651ece3d991db09cd2a3e0518e04950b052c1754a5d8bee319a52bcb6717b211bc60c4a5388ea11c45aa4a4f86260bfa520cfcd22d6399a3edc05b0fb528ae02781348e5313048e8410d821a1ca23ddc7bb1f9a08b47334a258976127a50fc58906261e32507cddd13cd23f688c84af11f9044e2f7811308d1234e04c819e919b112c25048bf82a211b2435c60913ce29723ddc22b046a396239cca7108262982192cf7323750c8e191832487d349f494e431799f60c5c5f182bd1a7a014c2608625196a0c3c8c188cc862f0fa451f873907d22f8c15e8053062e2f3c23a8bf718662a9c5af84ab084a22fc3dd43178e720fa48798be317f617cc0298bcf10d630c45fb8aa70c9e430c25581fb05e6185c3178931136e43bc35c8317126521ae5298b2b162a07ec32785490956156c86b43e9a1e61ce428783e910d6273c52385ff00c62532435cbe317f60af42f9805311a6287c2128a0f0bfe21ac5468a250a0121ae0fd8a8510d5283e5578a0f17fd234e2878bd714fe17fc430c063131d0fa65f1805307d2284c52285f30c9e15242ad89cf1442253425591fc87d30fa439c90f30a1e2f8c5fd82bd0be6014c43088d3095618643428aad03f614a2430c5f30c9e15242ad8861095649848fd81f712b921864308451259a2a321f4d0f30a1e014c260862517aa474432785490a12) (ReplayFast.packedGroup 6 0x242a756cfa31d8a3ab41258ebc868718e41a1534b837e448a9a4c2bd022d4d1e3298344a68316a4217533f80c21bb299ec18105fa12941d6914aa3a70a741634ecb8b52014a5e0cecb23a62f02966c6251439280630f85f514012a3e2d48a8ea2a717ac172500787c24b7a7d1cfa3200e09447d74fa384aa09347d14d5f8c76068a4b7c0eb12dd1a5e34b8d5f16c53e461f08d728cc700e40fed2cd00d9039e11281db0072039c0fe86630ce9085610a803922a51bb60f28d128a37146c2a9400b87e606a40ae838d0dda002c7c846ed82ba0e340d486eca6730e5c6835337829e48a2999c17122f14cb62a885eea65713ac1fa8b60958706b4561532589b2448a269c48709a54c8e071816700d54b8e29e838697e709f45f946ed8dda0e0a37fc6770dfd2d360ae92e2838307045a6531f8d3e1c7c1c3531d836a4c3a0bac0f502e94c6e1a68384a2a7454c0364ac387ea2b0a98cc05d01ea035a988c1ab04ea1af2987c08504f6472a689c7131a254c361d4807c81cf039c036530b81da107276fc3dd1dbd4c0e17c820c83ab091c19981ab03a92b8e12e8722920f296467e92f491f3187457148ed91f223b499b848108f6241a980c5a10b3e281a76dc235045e3f12524ca49146211c450b416582be05940b38edaa5f328bc1734ae38c3e188457152f181a232be6578db2a5d717ec05a52e987e613c41c6841ca55b021495652e3835204fa96ec05106f9322e2fc82f71915311e02585fb0bfa0d3c6234ca98bf20bdc6544b6181ce0e6c20e8b6100d532be0a48ca88cff0524657441b8cfe106a969cd7504d54b3e17b82e69f7317e417b8c609f23345c376800f07052a5e54b8fb91fc6089473c4a97952e08b41138e4a952f3e4c1198e588f771eec54b4e6f844e08b472a4e5789ce085c06b4e479cde395c7c88e471cde395c7c88e48a14303dc850497592a624fc4ba4e579cde08c411982271cad391e1158e46919303d444fc04500f1222607a807c90ff006c017837a90db10e442fc59b1191212e44f887f0ab6212c06480c70b7e1b82425c89f0fd2159444448498c4218744164845862621b2410c821047a212a3a7c74f109212a4422474f895a12c442f448f8762166c3a7848e913f4b3c44f42178c460324062808d0116085a967c55b0a9218ec81d52ad84f6345a42ec4b3095a2172855c5a921552e4615b8b909f2308b411a82331f212096412823d10c93a2e2a18e8aa477022c4114dd9a4761622436c0891bb12176436885c87bf1c7c1ef486d9b6a21b2650c5a519413dde7208d530ede172c7bb50818ad242027e9c62d17bf15ac7e943d9a5a60f645ef46b186261ac45c5515f8626457c5c551ab98f23fc46fc45c1881a170236fc6cb0dbd3fc61c88dde9447288c54e43dba3561754293414982920f6a549c0ff027908560ed82250429289e1f983868293052c0a449cb92b22a4c0fb89ca8f0701443c1837a92574b3c9568a26923b175416349158bf617e42bd49098bf617e42c14741a2e61d021edc5df08d105260a4816502c604741ed444f808a45e21edc63f034616346274149829217e449b41498bfa243423a88f708e2248c96e84d9099211442278149023a18fc31b8ea90a12068c7f889191206104404781810b3e0f6c62f84908293052408e863f0bf617f4484844f08a211c448e892b13ce1e243a592dd0992136448a8b8f09214b762ef8464a59b06e48ee52b58b424b32272c4e5117d311e1f0837c977703848ee83d5188d2d6e27085028d531664354490b977611fc485491f88e211e448f497b88e211e449141a18bbe119420383aa82934b6c5ad81a108ea11e4455897b0ab617ec2fc814912bd25ee2fd895712f506865ad85f91375052608e863f0bba177c23484650aa6155c0a481a096b74b6c2fd85f916b615ac95a8cf5023e24da95ac5df030d2d6e96d85fb0bf22d6c23a8c2496b7156c08e863f0bf617742fc85df256a2d6c234846503864b942a985570343103c14681a1034603cc07783aaa56b4b6c23885fb16b2177c23284690386156c2fd85dd25ba4b8c20381a1256a4b962fd85f912bd4b8e2148c068343017c08e863f0342035a96ec63f0bf618dc2848c06a5b717ec2fe92db178e17e42fe856b17a94b6e2fe898ea5b30adc11e8304a5af07e45074a1d8bfa2872966c1fb11794afe6648f4ca57b17bc16e8558a56b4bc42a952b3809e32ca7e9c1f911793efe2d3853a9f333efc0184e6f9f3239bc7294f999f3208a41128fae9f333e641178fd2a46b0154072827104811b8e19982750dc546ee320819e942317fc2d08a109f17132c8dd403f807e3e2a4dfc04919c524f64ee89bf03f224f2904cbe9069e0042840d23508ea4aca835c04f19693fce20792089fe318fc0ce4f55810a020c7aa4fe781b601b21efc1ab01d60f7a799cf331fe241a42a390809e673ccc7f3853f1fe53cce2a1854120d5257e2ae8f331375253e4d7895f03f6253a54fc1f503ee2a7a2aed2b5135a15744d952b58aca15ac60d4f33984a15846164f258ada3092037c23500dd1b9601c806a83ab075432d86e49c5f38bc0b3815b1e6538be95a8e2e9c5738ac0b38f24a56b05747364e2b9ca2057471552ab83d60882953c03501213ef672983951f794a868688c4aa53b02e4947c2d900214a26205849b07914a16868853aa507))) (q (ReplayFast.packedGroup 6 0x79402e815302ba45e470080c118961b646b385a7271502de04b80fd035e27c40d4838b23ce46b435b80b70efe41da05bc0fd0352479c34f871f01d6042c0f283f325c63d549b5409780ba079490689f1035e44b41c580431d4e45e40a98f090116031c6b3853d012e41c483d83f90e4d025e04b807f0116010c8bc81530ebe27c40d780eb0206410a04bc0c71ace14f4044808b008645e40a989f1035e44b41c580b70e4e41c404b82490f6d1c9e1c3871b21b62d343088f60812f02ac76790691ebe0f543938096820706a41f9800b1a2e040c7b04d279a4e40a2753c04303ca017479049f18086079402e89f11d4e03440848f2181763c22753cf3511d23cea6e6c10f1a5f161410449f193e234bc79e82d71e7534be02192eb00ba0b8c068810905c2373405d86ec93e3010c975805d062227c4068810905c202ec06192090dd927c60d7833304ea06ac074912d00864bac0f2805d19c23d2c7a283f300b63cec4f88c4b0ebe359c16985150176043437649f1808603048bc80d11e5e054c4f880851a5d349e817800b206506be0d781731ef906be7c2912d1f120fcc693804325d6079402e823f22f216347ba80bb018203647538d6701023c2407e82c10212042c0878f211ea24cb40d791e91f1d3c2685d82089e071b8405a4efd9e063c4c7878f091dfa09d400540b5808602d29c5d1d70a2a4e2a9d3c99701aa4e9a9dac0490411090e0ef827904853dbe8ed8f6f00d14ece2bb84d69d833b0460753b1881a2c541e4844b26594ebe05f80d3086527c67a784f11e95258623a847113e123d647a896103ee07e44e953ad8336068c25d8c4c80d300dc071816100d14eae155901aa753014405a51cb810a09c48e553a781f210ca9d2c64126a318e428451bda6a230da1dbc3b7237a47723b6c4b30eda0e22892c1bf0816449401692a4a5a316842cf8a02a35307e48d4856125a14e8e0f885889ddb11bc77646a98be61aa287ad0f5193d21d62f88874a74318042b28608a73f15cc8eb539d8626493a9cdcbcf0b362dca9cccfb7203a088c7ef539789be140a45fc4e1117d4e560b281631c270574709524f866e493c4f353938b3629c29c8ca7f08ee29829c7cafb0b362b4a08dc5eb02354e362bd8e46a717043402653899e0e42ea802cbe708d13d667ac82fd20094be62348fa105161ee28bec0c7145e45f497c4da781b6369a986c0f72619320e19b87090e16444c9168c82a2df45bc6e350dd89b243729c3cb8b155d4e168478d64a70717ac96c4763856e07e43b1538197ae12bc60b537f858242ea9becc1508e62f529bdc58525b105160a291d4a6f330cc2cc8c26a6ef2c842cc8b28a6eb24a42cc893084f709fc13d8fcaa6e732cc094d183025143f687e91b88dbb07c436e492586262492098c4d90a0504a6094813100614db60d3936c9993167c664454b8c06152a899c1cf226538f60d38e3c801703ac00552e981d64ba212bc59d04ad4b5e2b592d6a46b021491a406f81ca01ba512c02b144930863128c20862f148418b43b787f20eda9b8c0f9269d4536329914ca6df10a4280529181124a42925c1e9249549f606d927c9fcf00d47f34f818c9e3e0263dc4b718f549ce0409272a28f06ec8a352c58bc6155c27e5143a24a042c31a8feb011600b45f481a3050e450a161c2c303dd1d8e2cc87628f67103c3d94c558bee315290ac5f52429289600c8a2484b3168412c4c3f81ca30fa5fcc15917f12eae3118baa9d5312fc7544aab89562aaa6c3c4ab1b0d48be15f92c4a21f12ec917404d809a443a9b6c0dd03a54dae110826f1a2d42860b990a0a54f0934953420b809a00c4690836104154da6025834f07c20de23b8c15d0ee14d9e099812b0b754afe2588471257d44ce5c5924f2265346e2648d1aa6cb490430a536380a64d862d49280a6bf1fac93c89328eeb145485887750aa54d760e784732345483e10f920ea68f08740f74cf18ca613046789346a6b704bc0bf4b8f823a2e3a664c4b319913db62f88f6ca6b316a489851998bf646629abc18119e54d562ba84d6a6a714248968176a6a330b42d78c30a69f1024219454b8a2216bc2a54d5b835a06ac6ad534d83ea07dc54e51f9810a47e296cc2e705d20a2c95552478a1a0e2264cc5f51931490621d8cb3009e0de41a9834f08d20b6416a80111c6947ae15e8cb0a3cb17c49204e3f829644bc0bd8a2f1c7d478e0fc85258bee186431786850d5614928adc5a103f61d9c8898525923a1492899c47f192d439e2fb91e29bbb377464b4fff895e17dc8ad4f6983024b62001c3f300053d960d481d29ec7058c3bf4e3d82c247923dac2b70f6938ee02791eb06f535ae015802f16d232841bd49a98ca644c23a0c3ff09da0e0c3a08482854308bc1504047833e011c0ce4759809a491a37dc6170b9a148a34bc4df08d50bfe2c886fb05fd15a62658758892312a42658d6b0921157e34b855f0ad226a22afc55f1849149e0fc8527059d318e2388c629c7338e471d8e3d044a3da271dc22f044638ea71ccf651c7208a47b14fa3808601ea7cdc7672226439c2924ec583f20adc8ec4e6f8bee42326f5cdeb1ffe3f241128e969bd739bc73182331f35051e0a382bd2265149e6f585269d7b18340b486a50f21344e222846882f70134021817a923f0b4c10e82d724120c74689490b923e) (q (ReplayFast.packedGroup 6 0xcd414990bc8f8f16a467547af99923d3212fc5a9014609aa0afc60123c9033e4fb92f514c9033630d8b648197160429d40bd843a155200ac0f92525004e00a8f1900260bc47084015802a1f92030d0411fbe151c82b405f8ca60d2202ec11f1bed008e2cd8dd28043088c62b401f9cba393c1118e6a802b3c64009825f05de1f2c009825f05de1304011801f023a008400a8203019a02f4156883e803f008400a8203019a02f4156801f230604d4409806100ba004c71c8653017a00545fa815f019602943ff85a52289008e009825f05de194c7f5806100be01743d78023221a17842ee85fb1dea0bb4188833b1c72391c2bd80cb0f9e42543e840cb80c2017c02e87c70196331c1148c488197056c0aa8c448047004c06780cb004616a41e3884d04c233ec5738e84909b008c2d480cf078e004c329825f05de032c00f83470642460c5448ae7224520fe030805d1c72017c7178e2b1822088c70c47af9fd600540108c3b2335097e00986531fd6018402e801500421ebc41f84c10c86169c12f89f0907f033405e806100ba005401082ad040629023d7c06100be1784174425fa276033c066806100ba097c2df8f41152d1b5630f91e482bf018402e8ef11c2e08a47794013802621643f2805d02be394442691751cd9057e36a87e5045245d40af46d590b23b746fd401380421ebc00a820900261b5441f8b4c90b31ebc0098dfb0daa2d3402f805d00423804670939510b138068ba8dfb0fca018402f805d1c7238bc0b3815d1c56088c7164ce1989620fe2bb82f682bf37ec3f28061107e057c7d682251fa120fe030805f1e46089479340138fca033405e806100ba0ac47239161169a004c41f805d017a1b5406782f70756481c6704dfb8daa1f2a44dc577240d223e188916a910b0fcc1c14189890e062243dc5a71439216602f805d02ca38a40ac8e148dab1b543f2484d80c2017411782231cbd1b560108015169a1b54104887b05e6033405e806100ba0ac49c646d5969a0bcc44d887b110a1ebc3f2881327421e2439b911300be01741b3836510b2213425986d5242121ee3d7887b0ae645a243dcb4d05e61f94409888f10f62f7c44d4d2f8c3e42fa693c0a30b5209b2673c5a70e5133861b2843099b3167c95f4be78b3e143486a4b4d80c2017c549c7b908d12a460d681d2944f1ee423649f1841229024e5c22f1cbd2726562841315a5255e90a82c90ba2175c66c492b8c5a3d0a41cc5fb0c4a4c2483747b78bfa043422e804c8ebf14640f2853a8e4f339c4e4471f9256272a376c69f1b711b6632985028d3f1a7c4ab8b590ade26b234fcb631e4a26ea326cc15231a2efa09fc19b00a6448a02bc1e50086015c03c80bb25d601741e2805702963e8a05bc0b7027d125e04080871d3d112e24b840b17cd10369a484018612448a1f8ca47052e2cc21e2c46923aa17942f681ae849b0a5c52241af8e223e6208ac6230bde040e2258102821f11a422291b08207112401840ed88e2263a05ac03b1775015e05a804322f203046b381e502060e9c02180b522f203046b3805700ba079442580ed021e4bac08986ec821f45e406085e32406154a081c515041103b61608f08816b0e9c02b884b00864bac0f2805d016a08845db8baf01aa257c90483c4816b010c0f2805d074e015c42580ed020602d485d855125d6447c089410383ca1b8410440ed874e015c42581e50086017410481432175025e5908839165d015e8968057012e3d2c89682db209d025e02181e5041207941f88b150a7a043c0d7838b012e015c08183f3022a02242008ee51e8e3cd47978e9b263603b401d824d1c421c5a200c0430176052c8bc411586b60fc40f28b150aa206bc02b804325d6017485d840105c604540088b66880342ec58a855119c2044a1f8c04325d6079402e8f0304422edc06380d5241208241e2c531152106be32681ae82eb0d3c0ba41af869e07940218f0304420354104817586ca0f1a087c0971aea043c781413d9f4211a2087c04303ca08fc104835b050a1b3c1778179028643642df41039e8a0b6c82140b788024c7a02bc097225a0e2c02192eb03ca017402b8f0f210a41c46fd81591526082434f835b06ca1c7c8ee907b011a2b049bf93b10dc2382c110405787160794021805d016e0fac1108bb7162a031c06080d522f2054c104835b06ca42ec1e380fd00ae41e4814900f20be0fdc07681b52559015e09e83f300ae1a7c8d6871f23ba404c815906101da4c7205bc38b0a7a040c05b869f0e3e289a05bc0b7012e3bbc7c680ff02b204f2081cf85016f04dc04b810f016e08fc0ba8178816f1edc1c5912d0206043c6b38f030a7a03ac0d48137012e010c02e80b506b614e41b281af22f2054c0bc82d71dfa03fc09c869f0e3e0fc405b840d0c460f121f8ca27201e417c83483f1255906be0778268821f44b408180eb0352025c021805d01820354137828d05160a148bc92091a4e3bf40a980b7021e03fc83f9077202a419c1fc92ac821f03ac0d4805709e2002c807905f20f2021419983f722ca075a081d12d071641c404b8f0f02721a7c38f91dd20f637ec021805d016f079456082c125d6082429883650bde112c96f4097a25a06bc4f88097004a00b40878103016e1b640b9904e8db337ec08782c103ca010c8bc80c11a5e359a081c04325d6) (ReplayFast.packedGroup 6 0x336c2cb85a50e75336e7a380b70a2a17ec425855b1ece373466d90eb21620b5c1698011267d37362ad80b71e8e3dd47838f6700a2212c1af884d00623d7c2ad80b71e0e33dc6e6817307a13dd62ad85509ecf3d1c05b855b2162015c62c4f47816e212c2ad91d70c663d1c1b5835b109a14542fd884b0ab606bc10e90b092f311e424089788eeb475c32086390eea140a39dcf5f0e753d1e7a38f5f92fa11d44c74f47816e156c8eb85a50b2e4c8439dc985137a263c259924c813b1cec04e864d06ce02da39dc09d0c9a02dc1ad836b06ca17ec425873b1ebe27c48018c488e7702dc04e864d06ca3d9c7a389b70c3a47b439d4f679ece03b607689a49ecf15946058471179537764ae89bd1bba25c24fcc9bd0a8a27e27b0c84d22353d36110828504cd1cee39d8f4c9ebf15946148b9b179630bc60591b317e13d563008c2e9e8f297c2b28bcb095e302a6f9c2851569297e4d284af131d27b6845894c916730a42ce8a3a8dc3030406a84308c9b19344be856516b919362b785631365027605b809d040f212c2ad90b1043a204c3ba9026813b027405b855b0a2a3efc1008f071096081c28dc43b06c23fb40184207813a02dc2ad85151f7e08042d38f070bf61814425820720a623b428d83d106be27b2103c09d016e156c28a8fbf04023c1c2fd884b02960f1204ec09d016e156c858821d14bd027605b85151096156c29d8633013a0d8471a82bf1e1d027632680b70ab6414c28a853b0b4a027430288ed0dc242c43ba923f040e141c10f82ad1ae637cc45989f6930326044c74f0f8a2a0dcc787464d816e156c0a5877508d515460288f4687c711ec326409d816e18142ad8f5f1eaa44b47b0855b0a2a3efc1008f071ebe17ec42593af085610cc1f1836d06be213404e88ed07a206ba04ec0c1013a19549ac832f0aa13d562ad80b71ebe3d547b0c3650862141c3704f5f88121b827aac55b085616948eb851500a2080c05e8507269d3d4621d88be9e9b2c4c2e486011af22f327a3c2030ebe42c2599c12716653d169a1847114b533564268e34923f17ac48f4c6785de33542f58c66907f0d7c41f4c6798ce14ea48fc2e9123e0b9a66acbc30ebe446a48fc75f176d15460a58cb1123e0bb228dc5fb06ee32f4924851b0aa21192344c59b07621a22094c12919a93d061ac88589e7b167c8bf4f39896a190a79ac01901493cbe21d846c9e4f12cc5dc44e588861392792c17902fa04b403c497f895612cc4bf4981895e12cc4c04f23817e030c2734f218bfa17bc31a8460953317f4311843d0bdd29d653a84b115313c6695980309e1f17f421f8b669e130b940b882ec865b0cac19680d69dfb17b4170846c9de316341354ee5898a17a465084609d9f099c9da82688aa31544234815105c22eac90546658bfa1184959910301722d9a22bc5e90aad043e0e280d6816f18144af80b70ad61814425855b021e1a7c22b898f25b610ec8358d7106b2053c42680310bb216ec10e92c50179115e05b856b021e18144de85ff1dca22ac23c845719e9043e30280b70ad61a7c4d28665131e33d425784711096156c767915d115604740a591d5021e155a6fec3111c4a2d1a22bc11f21ee37f43c485d708ad02de302895f0c0a1a7c05b8ee917d63b744258efd178e41ac7788f0386b2087442c4efd925212ac4898a9c9deb053c1e24ef18ab6492442585fd087632d48358ca116ce3bbe96285549dd3136491f4ee58d3e3b760a5884b0ab611a42f491c50aae138426f821f01ae1ffc03983aa9d4f1ffc284412986b204a20b4c13702d133f62c48cfd0f913a7e08e90f319ee1cca74dc2ef191902de05b8c068abb132c63b8bea816f181454e869f0aba14f43328bc708e23a7c59080b71d3624a2332c84b0ab617f4262843b196611a4232836906b232840a889f10cc902de1c58153029647141778f39208213247bd8c27035202dc1394e9f9d3e24a47538c269d3f212c2ad910102962f1c23491d5095e45742ef8557023a087474f83c49d9f12bc9324ea7839e44cc64b8af50f221e4c34d86b919ae442c5f583111c49043e10e810f1d3f01c40bb4e9b895e244a72ec4b1095e2db272bc61b225138fe30d861d184538be19480d693db21340d749c3888a1762459c5ff138622cc4f6860b13dd38b65af850f00c625f21d9c4ab08720ecc913466b9ece19aa098c4bd026138ae25f85089c43028c263819e80bb11e402e4e19899206043094e178ca60d1a646cd81191a4532705c5f31b41380602581a29bf7338c2844dd3823a33da42bc857154d06360c682669ad7434481147b78d3e37fa009c0130f6d0f1600983c4822b004c08a41038026040a0d7c013035d043e009810e9073004c41c404d80260132678c01322f9338600993889993004c9bf4cc7802638fa650c01326cd32360098cf08417004c1054c6b802635aa48fc013123d16ee00985ba98af004c8d74b6780262d9a624c013191930ee0098e56969b004c8374ac180264ca254bc013218d295e0098ee8945f004c56049f1802631aa191c013064521660098a5683c7004c0f1484d802628ba162c013058920fe0098ca08bb3004c2ec4813802642ea3cdc0130f351ea600987a88167004c05940d78026035a3ffc013212d00c60098030887f004c21f47e5a6b20c5a3e8d27721bd1f3e2cc8b5e8f97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15047454ff19f263abc1288fca8e4f1c9c8f04ae181f22b824ceca9704c90e3e1c7899c8423084473a838d1ce508461ca8210933b39e482783912085261e4c383b113393fae8908b649f33104c5d24f8fa08a3f942a190589f1b2edc1744f85a47208ea6bcc6c904751a7634e816a8c3317d430c86850a46174c6bc43e3a31a0f8a5eec14b21b90f8e1f18b3e914f188c25d91988237046c4534b899892335245ccbdd16fa12a45c448b5917212b445a4613887a184c7bdc34f09493dd630085ff1819243e316923324ea0eb44874ee59dca4ada37dc6090f1248b43b386fa9b3b02246ce4f698ba611626fac4bb032a491220bc41722cd2f6e044826a97732ee46fa84ab17b51d3e6da874e9ecf16744e74b7f8b023c1a309c43d16fe184a467ceef11ed232e4658471119d3d7e52c8a3e9e9f145471a4f47944a06545444f31a2aa440c0d149c1945e2a3a49fc93f12ea07dc4e049e98b3a27a2796c59b12051f9626387e49e4f036c9534b2b804e2caa3d2c0eb0f49000e07180029d8b15cc85841299b6a04a205ec51d017937862708500944b00b45124c218c6a308224bc083092d31fe319826a98d712bc63f46fb8be61bea5a6c625169915ae2b58ec48ad312a42b44c63895e318a150c03905412cae00d8c6a941703a4988496f835a25ba10ac2250429075607481d4873b0e747f8448f895a123a3d2c3f30f4927d63108de092c327d4595896108f6282a78ac3d91c822dee5bd92c09e1f013c1be445d8bde1c4c22e909a9e171d3c76a4f0988ea120448843e38c0a0f8a777c475090224320abc1571e9d11b6008927f08d93b765658ed4977337d45dc4e5d8c8218cc2f7810d213137de25789a09bbb18e4133411b8956046a0dbc403036d064e0c98cf29b9f3cb45534dcd9e622f3a6dfcb811a53166c5fb4c13981e166c5c649e393c62a525d6c1b925052db60c8803095af4a2c5b684ad17592b3656b84b315992f3621c8dce970f39747938b86925f2f3423c892e924318744908471182530365e6847118192f7625684b117b927be2d38d2704da027c7b949eb93d612b44f74d1b9a36266a41cc515087641ac1b08838872f37dc87b811d0f1206743468f68871f0e3c73a8397207d2ba657484b1159933260258bf48ff71fec65ec72317e9319e9a482ec9857263c2b28bca94af4e4c55347118062312438849f99852166c5cd497ba45e25e61b08f0e8e7707d450946658bf62eac28c8a568c9b1304886464b857a4bfa2b7c5a722191546498859d1181115e30d861d1855081e30d861d186502de4bd8dbf177d02765388aa707622a3202ec09d00ba12f405b85fb1096156c1b3843b20d619341b6851506c227c45b392df0022440433282d71ddd046e2598b8080bb027405b85f1023615941038bcb154630bc30d85ff00ba165c31c86410b4a169c5cd8a3b096607d46f08af919f20c44335405d8bfe1594551864d016e156c22b892d08f2047c305805d0c962fc457c85e9096a06541b2925c88af186c3268565154602dc2f8855b029643745f8843909560d945cd84570aa213248548c288aa3212c2ad8467088e338222bcc6714762c940fa85a3052e37847378af9062233e2103c11b0ade02dc22b85510b4e1cec2b780b7040e2cfc47b8b6513e611e408f92b88aa3046c05b856f0aa21cee1038a608aa302dc2ad85150236115c2b78207167e23dc5b28479023e17fc3254457823615bc04e80b70be23b740a58b3f21ba2d1c21c84570b4a2d7c8538b3488af052c2fd884b0ab6475c0288f751e0e0f1208dc09d016e181422b898f023622ac23c855109fa15142f185fb20ae0bdc32984c10a5e190a325d07d0a75154622b895d131e046c455811f08f202dc2fd85510c66044c27e8a2b0c95154605b84570c9a0d942a885fb175625744c7811b1156047c23c855b0a7613f44db92df13f20c4400881131a4234a4785464b8a8a3c5208dc11b0337052c8ea4177807e068a08dc551016e17ec08d84570c9a02744ae884b06ca26dc32580b70c9a0d9402885fb1756052c04e884b0ab61a5c0bb912d00e6015c85b8501078a3c2408984e11e0e0cb401f91230335192e8f68bab17f6052c0f885f1023a0b3c34b86e90d56423c31783e90bfe192c18892091b36044c99f464b8a8a192a161d1d51f7d046e22b809d02360b0c320863902964d4a161c45712ba154408d863312f2052c05b85fb1096047416185e92192312496c84c902160bbc187873b12ed0b0e08e845712ba154408d86410c7218cc4bc814b0c9a027405b85fb109606bc74d93a512ee140c34b84290992138406b873b04360b0a08dc979013a19340a590dd016e156c1b289b723da212c29d90c918921324093811b0302263c500899a92f319341b580b68e7726f487e89708aa3115c32680b71096141615f8cc888af02dc7a3853908ae3d1c05b884b0ab6154499b8ce088af3d1c05b8515013a17ec302884b0e76115c17b865312f218cc32085a50b4e44bc61a8ef9151226fc024850519f612645b349798e7622ac4bc8f4703e202dc2fd855b00a2377465e8dcd06ed37767a380b70e76181422b82f7115625e40f8809d0bf612fc4d48ddc88af1cec4558f471f4625e40f880b70a2a17ec22b83511b9b48146ee445790960144426855b01722d9c22b8cdb843a06ba39dd321016e) (ReplayFast.packedGroup 6 0x7742d382a7113e0dcc1b0835125be0f0c044884d081a053c22081051e9d11062fd8581059a3c1448f440da2c200c47df83970b010f0e2d3826a86a30d841b985fb0c4628946da843d22c22d9a0eec1dd00ea0d4408143b5898a4bda1a8c351076a03c46b943b5a4d249ec02985fb076a267c8a384412692450c9bd43b5898a0cec0cf81a3025610321a8cd7b06c20dcc18fc84d0cc90c6e79a8e8483bb040c03a8653098a17ec46486d10b4e443445392df020b004419d80b880eb040c02e874f054e227c875807511fa33ec5658ed50c0a040c3a785a719f609ac04f837706a217ec7b982a7113e43ac03a805d020a2ef41e88d0d11fa10ac9cd8a5712263a2c4558e8f1f82089482582d31fe9041656588fd023a3b549cd8f2b14ad01d62d382490bf6194c260864d21fa42141d78c21200e0ed400883c3020a07748ab807505c62a2418d83ef063e054c3bc8bf28e9f4b8402e86d100a623f476e46d182062b8447943d989824312088c8fd1da9040e0ab811102060d04029805d0da2131409790af034600fc1ec46d18a0e16c682983d88a0f4b842d843d986e60d8428a884d15324b7c6a4839712f10d0626285150bf6017c6c08e1705a20c8419482d715323a1401f83d90c6642fc2c28441008d0b7602e9129130225ca081c1110a2a17ec66480530da243ac91e8341069218c431d82dd2026040c85142dd9ae6012c283837706a24af2081d0eb16d2404c0cf812d08ba022c8918a2f02060b7424f8ff30ab11b462fd81111992014c875851505de414c51583d1202635cc025850713b60b4c2ac45b19b6a212478543d98ca617ec32190fd25be35221cbc2bf268d044608881578b4e099a0a1c3d916161b4445c4111872e18140ab917d00a613142c0874f0c7214ec48f83730bd6050c5a1812b022206720a1c3730bf604bc90f85b1028642bc17190c9228d1d3e30281570b0245f40298acb25c2131402e85f1210a18343c486450e9e33521cbc60502ae45f40298acb25c2131402e85f105de18342c08789245a19143a7837319aa14ec5a18a2507b23dc45858ac913f617fc1cb4cd58c660d841b9852f19a945f6262865300be360470b82d105ae160484286330bf60dcc29790bea10b17ec29d85e30c8506ce96f801082af18140ab858100ba41520abd17d00ba1814177842b0b0242147458581036619042fd90eb214614bc8298157033a0b6416a8151175610320d9c5811ee614ec82990a323aa0b6c0d94f738b02012c7b9491f923e14ea8bec5fb199343ac260805f1c2e45d454482d11456455c66489daa2eb0bbc02f4179829605e28b8cc5911d92ef61778bbc98b30bbc62c5169857a2eaa1ccc39905cd25662d18a4692ab25646318954a2cf12c47b649fda2ca47ec8f249fb93fa12c425489faa2cb269425889848a370dcc28d4a1994de2a346978a7093fb286469789fc9b7f4e6c15d8dbea2c3169c624915d813e09aa8a2c59b18653cae8708f2b0c0d44ee2e78ed4a26703d413651299f6e39dc117901ca23f169c13649739eda3b543108972a1972a5423d8a608dbf1b7c6d34d4f9c1a2c6c1324c198b8a353a229c45314b630645eb4fd184360632777c5ef251e11a2497c93908f22f5a467c8cf1dde11e459f490b925e0fa44854f098b02440c166845c968714b48658c48921718047e848fb9e122d0c23c88fa85530dcc1b08e35171214b406282a9121543f63298f38a1a711d415d4947a5a2251a80ac5ff0c36279c8f28789128e434c2cf89409fa347945898565125d251e4a385a313053b5e1168fd083673b5c7498f13202a3ff4819803b045206ca86aca2d095e284a126c24d1375057e0af8ed4a1970314485c0bb018e032489c91791215432662481ef0229409e81389b69217212c04490c882bf057c48550bfa17e17ba6d2c0890176031c6d250c99d5a391c3e94029804e00a428f50bf83de10fa121c6e1132d086610c91cf0485088e2dc8e5b044639a2126c24d165d2ac68688ab091af11fc46b4ea7a17e26b246cc47911b10a961528ea6a18f167c5b950bf8b3e261285dc94d0b462612858c8c10b46240a854c1e32195429e6188599184942662ad905e8e7b17cc39e50978b462e9284acc070b3e2e32745ce8b11ed4226980908896fb057c7b6892e96df2dbc25584b316f93b9e56984b315b513ce57784af15b513367738be109562efa139c4f3099a09ca845c59f0c5d23860e788e0a1132e642d18a38a08b4114522507f874614224dcc9b90a0541f65ea84ab17f941de83784af1d8141be5eb9069a1122f3a833c62322e1007600e802f011a04541e450619206167c4944f398c463ce282ed0631d020e4482e505f8be647ca490c61b12412f262388bc8a0b32f5c2388c16851f46f41475057a6fa24da817d02f118141162d08c24a05f1684494502b89fa40aa128c251148940ae7f59058942b16ec2ac49c381f226e6203842e82af3c4c0ab8e92930f08947fa48c3930e26e218ec31d138600c245bc8b7142a11dc46150278b3226b2811c9a508262612809cd5f275a0d1a27dc21109f53a2e74589229f2f3e5c72c4feb9fd62d7a745c4131205150674585410a864112745cfd90a7e3f92731ce8b1cb614fc73144fba08213ec73b4f979fb20e447ee49cb9396462c72882291f59272e7e889cb1f2d403e027837a9d17)) (q (ReplayFast.packedGroup 6 0xab64a3861b13ce1e2415382a914222572154c9411276250c2599298854f260c4c684b32029088e5ef8f6d138e12cc4e241439342260c067c4b12029032e1ef838281530654887906709921784656919e807f032c28a80cf0b4e00fc135826701320ac4054821f0ab1033e0678367007e017406580cf0286181417b92e104464bb41088bfb055616c404487bf196a047415382a91c8a20942568820855327ac24088b4854f3db443a881c844700fc30280cb019e050c17b82ab0b62414c894901d011237043e942118bf6188c6da843d12f5050e88080cf8196050c02e80cb019e233c10885fb0a2a046c82982a704462eaa153c5fb00ba00fc0658515019e181417b92e1119e084408d916905560b72111cae709b20d3c1e38efd2445057e25984750881033e06580cf02870a9c970805d02be050c7b69058819f0a9c970805d04462b2c067874f07c5033e2f88f6d0c2e479487785cb17ae11d4067897c844717ec31282bd00a6130411189da84234b8410842a780ba0a9c3a788fc854f4b8415692e11dd22fec76a42118c1a1e2439b913b08a5039e4ac8a068197032c2d3803f1092039c6d2933706d60d6c426881303bb31240f7414d909a07ba065c0e706ce032a088c1f51f49032e065805300ba044447e81dc82870c7c1e9411195964b840884103829e4b62073c0cb007e181432a80e704220a9c30280cb01ce131402e85fb02061efc659837306c204ac0a641038c0a00fc06580e7020601741a082a91592050c584831316150aa602e80cb0c0a00fc0738103144a141c3118104854f44040734211898a169c2c090848207040c02940e78c0a032c01f805d0caa039c45383d307c618343c4873717f60faa073d2e100a62b2c1f181108197032c1b386050196440401f805d01ce36941b9843b196a3fb415341039f2a0dcc1b08b7f10b1039e30280cb220200fc02e8f51196a41ac774836125be04ac073912302060a9c05d80c70192222c03b82af085e35c400882a905aa0b841088a410fb10a9e1b085fb029b21346248f088207181402e860681cf18947ca8b888197130401f86050196039c0818e07029a0d6c1b5884d0b4e212417b82e503820d420a6c0e70206032c01f84c11c0e17ec31287792006044a081c03f01960b0c073c0e700ba4b840818acb029a1d3c5be414d82062b2c970805d1dd235bc2f8811b1eda47942e48601173a2f4c4e6410381960dac01f8f95057a040c98b8c48820713040a686250bf6044c515819d031e032c1ad836b007e3e545a68ee917f60af497080e719f20c4419587ff26260b8c9a88605007e0bdc02e8103170a11ac264919f121622b20a6c0cb007e4b8402e8f95098217c4774814b17f61a5c67c8311065a4dbc98a84c9023a467c1f485b881cf1dd4332803f0c0a032c260836b0da2381c0738fbf18923efc2d385fb05ee0a9c4249153029a0d42073c5a704920e2c29083a707460bdc7db8e772096039c7ef88499fa23d32368c0cb0eea00fc161c14b0586052c1b5835b1b0221342d385fb0a5a1b441e247758cca01743ba47798b4e0af41b5881318921b467e881ee8ccb00fc7ca80cb00ba181477486d10b4e19941b5835b0b4e0af431285fb05ee415429683a3169a17bc2808fd108c61ee2332c14b0d2e33e4196809904d5088e0968e008197181402e86650ef2088c06588ce84473ba41118acb25c2233c8e284c9064a0fa47aa91e48ef3199402e86050eea169c26090eb019628ac7b981a28eeb2b2c9708ed50e9f3ba408d46d197f64b8408d8ed48ccb0af431284c10bf61c4c4ed909b1c01192656984ad15c9181e2c082f720a916e643a86450f1221aa153c2f7054d11062f88b450f121924303440d8c42187456c40cb8b4e066c065435185f6099a19ec31315f107767ba8f4503b9088e83784751fd5077649091e482af16e41118e4c807f00fc0ab851506d64e7c320839720760d6c2fd884d1cba204a0afc5730ee9055e01f836703ba0d440ab833b191a02dc0af835102ae0cec646833d114e0c8402e840c82af055c0af435182be169c1a881dd016e00fc0af85a700ba33ec1a8840d063f12ec10b831e881b18343c4873711fa2b2c1f5cdbf1da90d462fd864d21fa06ca0afc35106520c8419381dd007e01749708acb02be0ed66c087ff11e50d461a881dd007e01741da88fd016e0d021dad2691dd223cc2148df319f60f648a38c6686a3385c0298acb03ba0174970815f91fa057a18fc36b06b60c7a1a0d2e1055b014c76e41dd807e07742d382ef0bf6052c62c82a70205077601f81dd064e0bbc2fd814b18b20a9c0398103055a449a0eec1dd243d0a9e2f485e3270507761778a85223a0faa081c3a70a7501d60958104807f01d4302810303ba00fc153889f22e20dcc1b083c301122164015840c807f01d4081860503ba01742fd83e3098a00fc3df8cb306e60d84095884d10b231241cb8f0883bb23cc4e1914c82ff10ec7f6810586e60d845c441038206055c26280750c0a00fc08287bf19660dcc1b0812b109a31245c48a9925be414c6a44105868245f201fc2ef025e0ed401f817e820701d402e8605020a169c13681031f52027c03c9170820b01d402e860502062cf4476896100a62afc8b882ef047a00fc72241039c2e45348ba83110992467c47d4075820601743028075098a) (q (ReplayFast.packedGroup 6 0x8d41148fee845b40a4734822d1f9d013608487130099275e2ad84d6939b156c90349c782a6270a4bac1a3033e042c93145c98b9225d452881f513c92716234846b08863c8a4e1c3a720a526fe31c826b055526e6506925714f5215e45e88568bcb189491d85e4934f01742ff91e4864712b419149518bf625423f6c5f70fd926860978bf4933f02dc36cc4d9096a1b62131c9bf04c642d208bc307022d264e4c9899f11610596608816513422fe40b18e28934305947098e14933f0a5c460499594260a5c5884993852e23aa4c6ce7d071a39fa4c5c93313e5260e2608265013226e24c0c0d5236d25ee986872492e708ac73649618b1a44cc03e495980fa03dc28449518b4a427a4a5c05500b639ca4a3cfd907fe3f820efc05d0de9016602c81de928b45e402b913505c9250e4d682971469250627e83ee927f0dac1ad88fb102524ee20584e683bf077c13c91f8923f16a405184c715f9245e15f8f0703fe169c2b888492625242e5db8308820717ec2f485e30a2e040a41fc35f266e3c1c0188201107d040e4268103006123ee0a7877919e20882476c373087d1f1e26591091b8d12e631184b90f8d236666b91071b8d235e693803e919f3b1410e85730bf6480477a8812919730b461b8bfd174a0c8c61842e7826e0b9a247c511091d231e311817e887b10f431185fd00a24bba45cc577175d01d630a84c5196618c403a48b593d22ca2457ca51039e2342456cbed15110a8e26382a287730ee41d748a58bea17dc53f48a386be0dc4426487992be15ec7d7487585561a7c2c18fae90d717cc79e4861982a12bc5ea482586c64b2a248c439092116062d085808e9b2a3c1d6874c904307ec87347fb8ff6262c25589928ff712a448b47d983f22ce23e8cced15291efe58e84af16211ebe14b89ce86532a9c0fc83288f4707dc8ca894c83ef07dc0fd895c8f230afc9598f408ef716844a64329954e07ec4a542eb8652054417546138c26228c0fc88ae8ef30b047e34775a2a20f2a3aec3691e811d3e60a84b117491bee310861d11b91b462f984b317cd0dbe1ae836f10b11a262d081fb20bd19962648e828cbf30547cc8b628b03186c2c0461383f622922c0c1fb0be61602303ce37134d179615e85d88b93148449f45b9a1062a9a099c4c5196604cc6508f030aad0f160a584690bbe1ee410e83c500e205f22d8c0dd0f4516463658fe68b03185c964905e87cb0f941f38c210c990ee632f83b88abb232c23c847f14f1141e9358a7e89eb160c6ff44b7805e3fa2229c8d711b22b52220d227171e0c0220bc77b1df10f660df87d086370f6418d912287d716844e743df99de4e143b241298bfa10f4917812887a717c4384870b183219121cbc59f0be21bec2e385c51b4107360e68a9c86a312dc30943418a3a0e5a192c4ab118d0c8e30e8688863f03ac56142ad8ca61fea139c1a302163132109c23d1ad907362cf8a7082874ad44a640cfa2921642054c1f51469018e02e80a900c6050c0678bdf1379033e2cf8ba68153018c01f8c2680c7050c01f89e70f121d9c05480630e6607340679167063d07363998c0722ce2e5a067caef25ae2692031c0a9028600fc3998213019e17fc30d81cd0a1e018c4fe41cd93ce1e243b382ad136d033e1989101172e0be44f387910d36301c43e88791252033c258847f233e0c9413984f50506356c0e6925e842700fc054814304261ccc4f387890ece0c8c156898486471ccc4f387890bfe186c16e83230a1e2182191c9e70f12186c16e8bce842700fc1098b97178e307c60391b317d612ec7a34213807e2e5c0a9803f170e0cc45e389e70f221a6c2ff8c0710fa21e40678471233e0c9427a875d04e60a0c0d58416819f13242ae8c068153279c3c4868d2226050c067803f01521ccc67d832315ea084c4b843238982194c913811d17ea06740c083010622385c1308a1d0bca1bca054c9e70f121d9c30d814301520c8c1a082dd063d0d064c792d703f2478456c4323807e1ccc5cb8f6d09662f1a054c32313ce1e243b38143015226140fc91e1173d02a606780a9064600fc39989e7245a1e2430d814305ba17c45ef8d2f13110c8e01f80cf0e6617fc30d80a915ae4792054cd810982194c05481952376234c1308c771c2e136c19142dd89660b7218fc98525ae07e48f08ad085bb167c94c4143955e00fc3028cf502850b0e3c482a98ece39020a1c14313ce0a9e3c48767044739045534143807e2a72067c03f0286033c111908900ba4ad45ef895084472abc067c14300ba00fc2ff8223054e28444ff80cf12824b5c03189d70a164ada067c03f0552017450882c3019e2512161c03f13fe01744f387890ece0ab60fc852a855327fc02e8a11129a279c3c4821383f2084c7cd42a7828625744e7805d0585088e02e89e70f12186c0a1803f054e284411189470551088e02e8a1113fe088a153c2a700ba0ab4161c9e7055f1e243b39092854f01744f387890ece17fc4e289c70b3e1ebc15784791d3622ba0a1c03f184e017401f861b0bfe279c3c49113146a27fc54e91e5054e050c5a9831e854f00fc153805d13ce1e24889922d0ca600fc2f882dd130634bc0988994854f01744f3878922260b0c153431f95d21da45bd42dd83ea084c16742c393fe3db456b8769159a2d4c53684b314f50abe66c871f0a55) (ReplayFast.packedGroup 6 0x23f244bcf070aee2da2423c4a70f7e13cc42384af182e0c0454a484794fe0c045eb4795978e12bc60346a786e227c215cc20505563eba129d2f5059e0ae414b86b90d4e2964499823b02c206ac3ca84af04a520fe42682e48f971f2c29b825e8f9720fc04680bb01923604547836508651b7667b811d244e444c38487ca86030c4c05186dd0e12444c346922721f60c0236ec7c90526388469381810db9210e2fa895685970b2c91086f10a52210634a8f68907b444c3a58f1a904f17dc6c947cf81c61daa20bc7dd112e105c45682088e7f047c495873e882f105c10247b18b8601f2358d05d0d6226323c6cff5205a08a474747118936490a087c407021d1bd604288268d630e6c1ca905a8ccf199c4a7466b912e080a333c667153e4b0c4e84667935e2a7c51b440380c6230a1afc35f007d01d603a8b6300ba100c5b2454b8bf61c42201c07516c627fc2018b0714c201d45b189e70f12444c91685f10bf6152c0f88589158a18943338b350cd619342cb8d2f0ed22d1a335cb510cce2cd42018b0714c201d45b189e70f12444c2a581f10b122b145af86b10cd62d1a358c9e70f121d2c26583b1233e486464f466b94c207c42c487691589199e2018b0714c201d45b189e70f12444c2a581f10b122b142fd85ff098e16944d48b5100a60db459f83e318d647c421c811d19822d1a2a5ca6100ea2d8c4f38789222600fc2a58ac5222a047467b89f316a625f22a5c07516c6100c58389e70f121cdc2fd807516c600fc26385a513522d441b68b3f07c63f0c15d811d22f62d1a201c40306220c4c67c8ac4887f12ac7b644038a96199c26084e900ea2d8c4f387930d721e243469113108220f437a919f249e0cd413b8403035a03a43b58b5f00ea2d8c19a8293108644844be8a5913e629842208ac50c4a0af42c288d703e207fc10082cf087e2832333c07516c6279c3c986b916a21e242a58a6112fa01d419886550f0e423c8898b630cce27cc2d388a7168e132c8dc8ac5057a4b341928b3e8ccf296475592f5062249b4562454b80ea27fc5b141318c5e49bc8f240cd8f1a489a03aca6102622d4433588f7019a2c1c0e786b100ea2d6433381f103f6097c4f940cd819a1ac433588f700ea2d642fc865114c21f944c18ac4819b2cfc0988b510cd623dc3d88b07039e12bc2a5807516b217cc06687cf0e311ec60988b51095e1ac433588f700ea2d642fc80cd0ca229843f287cf023e362c56246b1a2222cd40988b510cd623dc58381cf096201d45ac859f0a9617cc06687188cd7298403a8b5912fa0bcc0988b51019a440426b8b3f0ab612bc3e791e28ccf2d940988b510a960cdc33387070b960adc8478ac521fe13242658a06826317e4327866b00ea2d643f281308cd719ac098c131158919ae03a8b59166a167c260864f0a962d940669365240e246c2ad811b0be619ac2e38e0a8d0313149b2454b862201d45ac854b158a1a0447b8a6112fa07e43588b3f023e49445af46b180ea2d64530897d03f24adc285807516b203345af87cf243a18ec25390990a911a0615e82f31961152e5b2831322222c1a03ac54b062201d447b86b116ca32c417a82bd160e0c4c562454b96ca01d447b86b10a9641b417a92fb160e25f45ae88470c0643fc3d587b122261ae452c89f3122e29845db81791dc204749138ac48a9701d447b86b10a9647ac562454b80ea23dc358854b0dd2298415b82c9023a05e22a5c07511ee1ac45b28681150a135c97d820f0ab62d742a58b5e908f13245b2864f16a2132c91f8b4680eb29845b28847158a247c5a89111160e073c03a831122161c1c8478a110a2a2d747f58d6480eb247c5a88847158a444458381cf057a1ac45b2884300ea2cfc08f847311b245ac5a34a0798ee2d1a48fc6b11c21211e3588e11056e1ac42fc80cd16a2247c5838651140e2cfc08f84af108e43e45a3859720cd281e48f8fa7160d247e5b282b70626073c5f2811f167e131448f46b196ca298417882f3160e23dc3588ac50626260c15b8131167e2d4408f8be48d631ac428a82f311ee0bc45838a61140e2d440e78a10940f281c358498b83ea48da358ca6105e21ac44c58b510c9e2c1c5b2897d13e60a5c0fa8cfd158a18945ae86030bee254459a8b5f1fd60c8c6fe918093170bc4583897d13e607d417988f7039e262c3849113059e047408f8f83167d1ac62d38b5d14c217dc5b285f90d622d4432781311e722b145a3862512a22cd41918b5e8d632d945ae860305e22c1c17988f714c2073c7f586b1158a0af450891d505b20c22508c2bd16ca17e495b8bab167e2d1c08f847311b1276e889873713b5283608f8b3e940f15c49034983898a04c45a88b6522222c1c0e7891f969e2e42098ce1102620bc458341318c9e17e417c897d14c2260c25e8f5102622d941898adf13e63a142848503123e026426f842e93072d945308d0311ee2cfc08f922722261c2437491df12fa481c32785f915fe1f247558181052627cc26090bd1512067c4bd85090a06053c66e8263130527fe5b285ff16b229843e78e2c93fb16bc2cc83de93f707c403149db8592175c22a429d852e0a724bcc5fb0c4a25e415e89da853b07d412b829d16a527ae4a18b2093d3288414b899a9317262c4be49e58b3648ca116c20103fe00c2115c22d13ca3a241158e5a93cb)))) (q (q (ReplayFast.packedGroup 6 0x49f404986731fc2196c54841d783ae3d4c7b581831cb2001c7ef808b01b613a406c8fd9072a49f433786730cf2196c0e991c303563f847eb87a909e5075e0478007098206040cf41a987363f7a0c1cf6b03063f7400381d7003a3f7c27480d91fb20e341f9816d82da0344794416d83523d940b686b28307001c0eb801d09d203641d284b903063ca40978f6b1eca1adc8d6839f095d075e06e8f6a826f49f406d8934801709bc06b40078016001c1c580d9074a39647ec81371e52075c7ed841923ba3abc38d90db033212ba0ebce591fb23f7c20d8484826f002c00e813707ba133209bc00700163f641d28e59071603647ed8137033210647574137803a001c00583a31fc6212c7b58f53034e3f647ed83f9074a39640718fdf0716036409b8fe1080e070c06b826f0fb504de1db91c280173f747ef84d31fbe3f74003838b01b200747b580eb026e03447ec8f2907e6002c0d4826f02da1acc39581d726160cc43678fcc82db45cc8cb8383001e479a09bce591fba3dac09b8fe1000e0e2c049816d1d5d024e07580d9006a49f433786730cf2196c0498d2326da0f3c138416d9cb23f7c7ee80d903323d4c0d3877f0cb637947ec41379fbe3f74003801d026e3ca40688e591ed60e2c8e186ff0d7504de09b8cbe800f3f647ef83f51cb205b41e7841b1fba3dac1f983950f4a1cbc8e386710706001c991441b81b20f9c1ee8eaf08363f6a0b6cfd9072a05b406c801d21360d3c7ed841b23ba3abc38d81990cb63dac7a991c3034e3f843bf8b231fb90fd6027801d00f10ede8c491dc873f013c0858f25026905b67ec8fdf076e3f746b884d31fbe0edc7ee838d073e113406c88f1090605b43308de51cb10e7e1fa838b1fbe0edc7ee844d01b2007421d8fd918e20e7c72c8de50cc2120c269c4f11ed50fd609783b707ea0eaa242c01d09990ede1db801d090a13362028430890b12141c583b7003a3f647ef844d1fb613347f08407086113361a680d90e823daa242c42b076f3f647ef80d907ce0f747578fdb076e121425cc16d03050ede1ee8fdb1ed63f7c1e7844d003a3ca41db83931fc604bc1ca839f1cb10ede1a680d90e8247741db8fe10e36121c20384e721b606fc257c6111ea5121672c841b872a10661a683f9234249f206cc0d91ed50fd600e844e87933f6c5dd8fd88777019c03a4333816e415a18fc0e10836024a16fc6a102d503660a9801d0972396406c8f2902aa1c0477b40d98972396400e8fdf02c6034477b404d87aa0d3c7ed401d899a3f74026801c81970174242401d819600742f6846905be0072065cf6b1fae0c7c72c8045063e396407a8fcd04ea03647578081003a1a442668fdd01763f64426805b0696032a18fc1ab01b23abc34884cd1fba00d47ef84f101df4c8c339865b1c85036634884cd1fba036407780f11cb23f347b5833303563f7c18f800107750c7e2788167250e4c8a00ec4cd1fba0074026c3f31fb100767ef831f1cb23dac0b384cd1fba13c45b08f6b063e396400e84cd1fba02ec6aa8d57006e00e477b8f931fb2000c794846300990eee02a8a0b095d0c7e7ec80ef1d5e00742668fdd063e0f3c1ea92531fb50c7e2668fdd07e63dac7ef86910f4a1cbc39691c70cf21dcc0778eaf01b2024a138cf5325123f6a00ec4cd1fba3f8400e84eb1fbd00767f08fd9003a3abc7b5808100b613347ee8691063e0eec72c80f51f9a09c47e543bb835a13347ee83f50d22036406183bb0e5e1d4c20c83cf07aa3f6c26983c8877700d434886710d4d00767ec8fe1003a3f847ed834d1ed606b40788fcd00b613347ee83f50d2203647e583bb239500760788fcd099a3f741fa869126163dac02d84cd1fba0fd4348872f0e56471c00e87c312dd00760788fcd0186355413b8fe507c20f1c89f801c8d4f4c8c7ef4691899a18a67ee86079fbe141e1c68fd8899b036407c80f301ee3abc72c8035099a141c0358da717b215961ca8fd88a0f19bc33c80f71cb203cc75780f909e73f347938fca899b03dc72c8f6b0973059c7ef44af8e561a421a1ccbb1972190a178d2790fd5095e0fa8ee2819f1f4425c824900a6033c25c87bf09e6141c14e8a5e84a70a5c0fa862d0f121e4c361911304a6096a067c8fd019e095c02e84b90492014c314862d05e21fec30385ff12aa4ad45078df713710bc617880cf819e13341a184b9049244bc28a85fb094e085c3534343899a033c28a84a70bf6085c12b835f0d4d0a8e2fd82a2819f033c52f42f184ae1e547e987d0819f12e4124805309e64e0412b84b9019e302c2b289e70f12444c5a987d0819f4e0483b84b904ae18b42578c2b1796279c2838789047a144406742578fa2095c43084cd0c4617ec32882a311f9095e3ca84cd094e188c12b8ceb10c1095e43084b903f6092402984f3056e141c11e825706221e1212bc25705260bc41a147fb92d212bc4b24257856e12e40fd91d304ad1b6e12b8de90db5141e5e784af181d12e625c87fb178223f486a87cb0a0e2ee23fdc8fd077e129c42390d511fa085c2728a97217912e686a88fd108e12e426645078c5a141a228cf771c8211446ea45078a0e2f7c3fd47819ba6380a315c05d233d0bfe15b8313094e18a4316862b0c0616bc2888d6505fe1eac346878115fe10dc99e4847a1aa133447e8847115b06547104847908e) (q (ReplayFast.packedGroup 6 0x137c26c80d716de19341558f6d05220f4c4da8b271d8628f2034cd730086015c08391bd185a01a479989f125bd01a60498ba500d20f5476885431d61041e0b98cc6820330c45d2848f17f903fe02b80d90196204c0f38ec51b361e748e240eb819e2f149708c2d00ba19143c489e7019e2a946068c5481bb16344ba40d98196010c8bc80bb19c202fc2c68367145603648ac82ad027d0366005804322f202ec06582f706ce28ac40981d9018608fc2c680571d8a170c0ba80ab185a01747be8f011d9a1d5c80686d7203d032e02185fb016b00940158ef48127024c83c8f17016a3b62055c03b000d024e7fb90870a8e41c2034cff90a8641ca01dd1fd1f1d002e99b920709ae002c01d89c505e6113a01dc4d706ce1524005803b02e216346af40418a760dac22780bb189100ee02081730269002e2a486310c720d9c26b9207007645b4235853b001605bc690403b86d60d941d585fb080e10c405d89c51026312423192848017152431c8651001615241d5836506d6338c6af401d9cbe25cc749400d97ee303c2658c328017367467040079ed6036400681ad000e3f7407584ef03a61adc0038fdd1fb2002c1c68fde8017032c7ed834d238e001c4428fdc800f00340d680071dee03640058f29027246b486d86b70ce6007413780ab03a20cc48968e5901ba01a200ec00d00163ca40038ef701fe00ec1c580cb1fb60fec0d6808701b2345c0c280e31f9a232472c400ba25a39640808f53011606ec7ef80e300aa032c7ed800d07f606b404380d9003a13b4049800b0f9d040672c80e3000e3bdc02a80cb1fb600341fd81ad010e03642468f6f23b61abc0f982410d6609bc0e8833101bb0a544cb8fcc80773f7c00681ad000e3bdc27681d7001f00dc077400d81963f6c00683f91fb1003600686291fbe00342b281d6801b00347eb81ab1fbe032c7ed8087000e3bdc0078e59006e038c13d8124801f00347eb803b020209ec007403b81d644b47ee400f801e3f940068fd71fbe06ac0658fdb010e1af435980d90ed603a43bf84e91f9a3f741d29370801f00347eb81ab1fbe032c7ed8087000e3bdc14181071d5e00ec06e800f0246075c092c0550249048e7ef81230aca3962091c1071d5e003c0038ef701ba00347eb828303563f7c0658fdb010e3f6402d8393160a3f8c33c83fd073e38ca083cfe1003a35546ab81070716181c7ee84070e460f9c0914107801a3f5c14181ab1fbe032c7ed8087000e3bdc0838e5900aa00dc0718125a3264c8a083c00d1fae0a0c7ef8fe1003a35546ab8fd900b6041c7ee84070e460f9c1d28123a68242d421641078356032c7ed808701b203ac278876a8203016c7ec400d8202075c7ef856501c6001c77b80371fc204047e58fdf264619bc33c800d1d5e024479382491f9a0a1c55a400d8cde1a3c33691f70ce2038c0038ef7006e015400e8fcb0622032c7ed80d901121c8c3cd810f0f5209247f290b304de3f345f986f5048a342400681a7024504067ef80071dee03647ee84f10202396401b8b6082033f7c7ee801d1fc2003c75780890f363f943038fd901963f6c1a681071fc60e9c0804107820e341a080c00f0201041e8e3872f25d104067068eae81c3121c95140cb819606a475740cb800e007404780cb001e3f840708f53037e315c1c08bf50dc103867b580071dee003c08081a702da1ad485691770311032e1d680cb000e060c00740cb9fbe3f6c0038ef71cb200dc06c8edf26563f72049c0071dee00dc06c84051fb634e47ec404d897a0dd2007c00f1f2e003c72c80071dee032c0808f531fba00ec06c8137079e0f547ed834f0e223f840498f6a801f3f7400e800f00a2001c77b80791fb20fcc7ef8f6b071600ec131804d063d003e0478ff11fba03840038ef70076024433d91c7024a3f8c0838045019604047a9808b001e036400e807907163dac7ef8fd909e21e841f98385035606b42a08fd70f363f82092c107003a2c62083c39f1cb203647cb86ea81973f740038ef7007603647ef8271069e141c0658e59026e49f437583cf0cde09243478125089a0e7c028810706ee14dc1d5439f811e3fc2065cfdd1fbe09c428380071dee00ec06c839f079e032c09286930cfa494c7f084eb0905032e7ee8271069e0e7c1e78045089a0ddc1d383b71fc63f747ec83f31fbe141c07080d9083a1cbc35f80ca876f134c7ef439f9fba3f641f98fdf0a0e001c77b803b063d09c67ef8fdd000e3bdc01d80d9003a3f6c1ea82711cb20e7c1c5889e873f001c77b803b07923f72138c39b026d098e1f980071dee00ec1c6831f07aa3f6c1e780e101b213c497487310cb6074c9b681ad1ea61c447f041a9800e3e0c02583e1069e0df404681a9200e35544668c4913e106a61f09252812713bc049416d800e3f7c0b68e5903070d3c02283a50cb105b60038ef7034e3d8c7ee90ad1fb2121c1ca8e3c81d303a4245400783063abc7b581991ea6069c003816d0352075e8968e5883533f6427480d901c6074c35b865b0ce206a47c986e5072a3f7a0d4c3e71aaa355c57182631f9a3f2c4a3923482db060c7578f6b03323d4c0d3800709d203647ee80eb03a61aec33b8fd907e605b47cb841c82db3f747ec83f31ed6001c27480d901d600747ef838d02d9060e00384e9030639647b581d71fba06a4049c0db01b2) (ReplayFast.packedGroup 6 0x26ec31583111c2e083c07c8a9719f6263c18d85fd07c9083e107823f136e194c25984ab130a266c7548623137a01d44a885ff210226b211fc05d047e09167b689bc847f409c4db89ed0f9647b211bc5f70c8a1e240e9820fa22226ea0f9ce111375077e31285150bf6169c783816d057a0c72098c5f10261075e69e8b6d061d074e02e89e68047144401141d187e226f20e6c993115506c605589b2835b0cb418441a9a552265a0d3c981105506260fc829722b635e20c2caf5199e1aa438587770f5a061455b890f1579061619c8185121e2384578418595d6073c46d418395da2ae446e8af3039e333c385833882ef30dc1898b2e82eb0bdc7c6417386da00fa005c577001505be25e936482db014429d41458c0646020a1ce65200208bc7ce4141a0423eec1178e7a827f168c30b413991ea26c451c81f51541024e3098092826f0d7478c412380ba1822083caa7020e048c9c94107820e2a340098a7f09562abc02e85ff0da904a62fd856e820f041c52b805d002629fc53884b31eda2aba083c01314fe041c4f1847917ba2352083cbe300ba18343c491490d1a2934553861d020e004c53f87cb0246273c11e8129075a164c2e385d518c60c149ab8a9482532a9c30e801315ce2abc06789a6824b0c4c526401380ba04a454e812514e2004c54a84b1027229bc09f8a4d0c4204da09fc1390026014a09cc12502522a7401f85fd102e07fc10088ed0272189415e88590a2e17ba09cc129153a04945388013152a12c4526862114ae04de76a8367219504a602e8013152a440446a847f054e1832009c013020f2a7455785ff013b2a9c02e8d528027041c0928817007e145465a83610a6e004c311805d013a4b7c6f74107954604945388817020e484c4638a9c820f2a8c3008129097a04942f88817151a041c01f836706c22984240856311aa18249b9922d03fe2862083c12514e212b430f8605154618040e6810723c904a60948a8d026e08440928a7102522a345578c970f1245243c3908f154604e463d9345154d04e61d689e5154d04de54e805d026e295430687890d1a2abc02e8129151a0494538921b0a16175454c82bd149a249470c8d5c826f017454e8125039a018c0f8885682530494538861f095a2abc2ff8129039a2c4a094c125007e2abc24385f1102e325c9168a1903fe146a092caaf00ba17fc553836d1aa62a72091caa71d1a1f2c7b341138f5e2572088d387039e2352083ca231559040e25f91d0820339ec114902081ff446473d40eb9f46258206cc1f124cd032e18981de812f33bc3b786ab058e17442924093917623440fa88a8801f025c00782050556032c4f58a35135a2a740fa809305ee3eb48799101178e11c40a58c0721ba2fac21f8c268197025c00787a30196273c87988bc8197003c04b80cb01b20abc4f38aae81b3003c04b92b48197050c4ae409780ba003a049c2ab13d604444d6400f948a0aac12682050cce3e9417b800f19ea34cc82290e5012e024c61b8cfd160244045f1907c812726ec94f89f5062233e4580400f840a0934333887501263094522824d05563e9417b8fad09d20e2c5568b2f1376456c61b86c90e1233f411d823712662964580820f062206ac15e82ed02de003c77940938556081412686671f4a0bdc43a8d3510f2032c0498c248197033c094882481270aac102824d0cce34cc8228525155901a69798c0e807701a4762800b000e00ec06c805d185a150c0658ec700d2010476280d900ba002c0038c2d0a8639cc06c8069000e002c762805d185a150c1c580932011036601d8069000e01041c58e7901963b34049900c80770104034803b0ef2338439183aa8197032c03480410f7600ec06c801b005e3c1c41f927b050e252407c83aa81b301a4762803b127d032e034803b0a0a0ba2049c7511fcd00ee02080691d8a024c003803b0192031c0348ec50b79024e046884b01921f8444187bb21721d5a034c0410716024c29e894b00d2022c044808d10963b3473c900d2092410c7ae80db25060fe438d91c721b6050479d82e3207a06c498740698bf6024c28a806903ca010405c81131025024e0348d67018e079449f406986ca00fc00589bb00d23b149cf863306d617ec28a800b06ca00fc049835b16ce17b466d406986ca00fc020800b00d2032c1b3829880d317ec3118443237a13f46f5845f00d1032e1b2803f00160d9c45288ca80d301a40658e97045e3f22065c23504623952034d0371ce208cc7d84041801601a41b2803f0082024e04483c3109602246bd8ead100901060348365012601040b8817323aa14ec7df864102ed0106049836b00d2002c2fd844f01ea0bdc05a80410c721904938834705b22712049c069012601c4065853b028a3122065c3a5119e01a404980710a5e0d6c1b2803f001617ec61689f1030e471421b84c9237a0402049c0930b1a01a41b2803f00160dac22780f5223e032c893824d1f4a40041288ebe819714ec8eb875f0205024e0348365007e002c762844f185a030406185bd015501a602b804301b214e40348dab1b3a0bbc0c3814b0f7101a629c853106b60d9c1b280d90196015c762800b0bf6204c11680ff071601cc1d281e700d2010c02b80930c02017497089f11b3647145fd8311099218ac1f491e48127017497081f108ae03ac6f090b70a02))) (q (ReplayFast.packedGroup 6 0x440403d83c887b7130c2d4813706da365c13543d78f823c449078efc87ab131495943d38abe15e481543c989f601d2093c43b1692049a1e2d155226601da1e1c9d500610ede3d18a3482eb053c160802b02ea4b3a1d2cf67154d0a9e1538a9486d74cd44898550841f0dac1ad884d0bf615cc28a820f06390e7e14685bc873717ec2b98365016a0d6c1b5820f0082436440983ab017610c21c2d0a720ea1f2c5d043498dee0d221c0c92d0ac224a21bbcd21186a1f2c3ee433f873601d2196c39500e90b2e25981f90b3e0b2a18dcf310c8203aa182c58d0e8a09b217ac6351e620f42178c7dd1a410bb61648aa685cf391c06c42bb8d562472157c11f10850ab62e886d0854f162457742a58a1a1a2214cc5cb02450a561788a58852307e4167852710821bc213ec26311a909ee73789f5052607c413342718ae2077a131c1f901b1093e3b381f907b508de23e8477177d04be52080d8824f32cc31d861481db13048cc40d9824e26f406c8ea70c36051c096897122ca2614076811d12ba17dc3f482bd21f21e6432b85d7211e1a5411f898f136e4bfc77289b281b3051c096897100a6049c0968971136e47b42d389bd0c36051c8b280ed023a25742fb90f9134e1e6430b82b51376423c87792ff059e03644d9412d828e049c8b280ed023a257431082b723f643e2093c95d024e25c415b8621098e03b408e8147134a489c374911323be1c2409689bb025e19444bb89bd06022e2c3e48a4f129a073c12788ab2202033c87c412f824e04b44dd906d024e04b44dd85f912ba03b408e8971056e18840a388ab025e08dc4c780cf22de266c31190ab13da43e211bc8ab025e049c09689bb01da131c3f4812b0bf210ec1b683630a9204dc4e1857d07a248ba097c147134a11cc23e827b131d04b64b880ed023a25740a389a5231e01744c78e03025e11fc4554127828e33ec11b89bb137a25744bb8ecb01da04744d282bd04e2263c067827d21c2049c45581cf11b2098c4cd831108862a6c651412799f603b40a3823713761fa4093812d05e60af40a5911b1a2600c40f2825f00a509f6076811d12ba051c4d2847308de22ac03a814b05e622e426b935525f2446c4d6855b1ace1604424894c84e3051c67d89bd12ee03b44d2812f115609c423e827b86c601d2138c147134a03b409788ab039e257408e82630622442c5f287070e1e172c847869b21fe335c68d4263857a03b408e895d028e2694712830b1336060425484cb19ae20f43ad423792ba25dc076811d028e2694302918f131e04bc45582f708fe073c6418311057a01741738ebc81db03b42628cb301db051c06782371376263c076805d0c1a1e2439b827122f6098a138c9bb00ba18343c4911312ba25c4413858903e209c401f8ea684e325744dd805d12e21e044f642638576266a11bc26305ea08dc1318651137a17e40a380cf131e25744d288ab023e11cc00585490cd226b465b855b136614343b68581130a42ac4a6426392ba25dc4de898f028e269413188ab023e11cc0e788d91722266c8bd897084c708dc13189b30aea2eba131c23704c6002c4d6426392ba26f430d8147019e263c4d2827119ee25343bd87a31042098c29242718a4225740a389a5130a3a9c3688fff04c7156c5d788aa846f09144c78147134a01d423785f9019e2574455811f04c6073c4bb8651137a08dc4cd87c722de408c9b18970846f186c11b895c84c7098c03a4237a0ce165c11b42639156263c4ae811f028e3bb44d24251895a2f32074c1ab01d102d600c80b4848b0bcc0bc423f896611620dbc4ad036d084e2558998841f14748a041bd820e2ab208bc1bd022d07ce19f82a483df14740f741cb874e353a0dbc59b07ad05f61c588b6828f084c0f98245131e051c455820f12ee26f40be84e90fce1f8c23c805d03a61e243468ce9133633cc48d818112e233149ce8925019609f40e581c9036d05f608f895c828f26f410987e91c2226ec2ff823f00ba2574128811d0f8a445415a8971029605f403983c522364be434b8147227109461098178847f084c70889bb04c601d4122898f137a17fc11f424584260914128935b1c1a2682128c24500ea09444dd82131156120402e827106da415429b803e84e309444dd824500ea22ac240821300ba286a122c251048a26ea128c2131c2109164ae805d196a0d9c08e89ad1eee26da11fc47521ee0a7c3c44213841e25dc11f898f04a22534122895d04e226ec32782f31156047c4de89b704f625c415b92270626084c374427b862e4aec4d64271841e094411f860505ee26f402e898f13da3db4255826397ba266a122c95d047e263c4c28251217609144dd82f31156261485d826284df002c03a4245896601741224251847e263c12889bb00ba09bc3e58985137a12cc8fd8f6c84df09444dd805d047e25744d689bb131e26dc22886a884a308fc4c784c1041e25dc2fc864f05e622ac4ae89b7023e09448138263130a4d844b883011379098e08f84b31085094630e84c10f96169c45391ed2262046c6c58970847f130412882f3047e09444ae843b136e26b481392070ab617f426086f3256604740958ccf1c821eb43b786ab244e0b244b882b50bca26cc97f89bc84a3083c59d423fa40e25ec2b887e902fe15144a0420f8fd226f48a684e10db223cc20384c92222) (q (ReplayFast.packedGroup 6 0x20c042809f105e331437e869b005231d427184e510b6132406b935d0f9a0bcc0a592f8813f02bc25d809f00fe02242248f7a815f02bc0858873032a20dc41788a10332020c0428cc50dfa1a6c0148aa910b613249ae82450f99042e0858873028f020c0438085106e2284417886721ea3312085c09f0146021c0c7819102161324273840f005221cc427814711422244433885b0b362aac94b8075110e15d42a9414780fe16ec62488870e66228404392971121042e05788731142219c043808509964042057c0a30a2602ba077c513093a1192057c083010a21cc42784b1015e2244417859b14ba2052057c195251a0f2a000c001015e193c01481a6815f46748da8087010a332c6bb8e31224a35f2000c64f010e02040428001233a321c6bb86c1224a437a000c4c10e4a1ca40d881470852130432784e90a06433465e819900020ea42a440018716000424d871106ae112c085929b2695000600080af010e02047698ea501de383a0d8c421028f205439492070a66481c2ad87290502193c0408085028e0f3c259868110a609643fc4147909e193c2fc887d0fca200c4178083010a316c0fa8146834f17e439490ab0502216c259884e830b1be46284183a2222272093c60500ba4ad40de4111864e38ba082c6b100e902ae32a887a804b009c01283c281130b14187402988760414014910101120d8c1ac80ab0c460f2c008805108d2060c16c8944815700a42fe8077087635aa044d1010bfa10ec08280770052022408880ab0abe15fc059cfa3059902ae25b8ab0811300a4028843b0bfa022403b877d00510226880802900ee044421d8089005244047d180b901560b5c90440ab80524404082811100ee02ac7d1802f0c46178c31985590e06312c1348cb526d21ecc94e8f2e815710ec02885e30bfa02245f492a5024d022631185e30186358405c808905ae0b6c23640898b06155a014d10100ee041421d85fd034e02ac044802918fe17ba055c18506b210ec1b48f83025602ac08885fd006202cc0f582f70c663bc405c40b3887611940558111020a28240c2836306b23e0c0d380ab00ee0444082815105ee31bc0d8830f25520664132857b0d9e02cc59641b196960bec2278a410af606c20d3c18506b20da47c1812b020a069c018821d03dd069e6d280ab887610d40d38077020a088c71a8029030a0d8c26280ab09ca49148b6819909c62672055c43b08d217f4111818506c604143ba81a700ee38d4014875d19f607b42628111228e234c068857b06c6018c0554223820a10ec31985e31e423ea423480d10305069e0c28363020a10ec2fe8469227a069c2f186231e421a1c7778011253a44d406841a7830a10ec2fe922f0eba061421d846902a244f406380c91b6a0ed42734185898a10ec2308077020a10ec2fe81850c6638d40d381eb04461c4c28f4223820a061431985a900ee10ec2fe8222834f06142d4863300ee041421d85fd034e088e68692b0834f01dc0c281110b5215e432081a72206391c92081b189fa06c20d3c077020a061431981110b5215e432081a71dd210ac88192410445069e2fe87750af2440c055806305ee069c111c38f07a502ae27e8c2d237a02ac7998deb08060bda0c2cd7100ee041421d85fd009e0f140c1871304be0de20c1c623253a0d3c867407783060d9c1b987cb0c46041496f8076824f3bbc05c913500f101de008843b0bfa440409380b9226a01da093c5e31ddd0446082843b0bfa04441b681850c62178c31181270c29061608881838b4e041471a853117b605fa088d101020a044431885e30c4618540c180a31841060e21d85fd024f4b7c7774111898a32cc21d81050bfa1c4c950825f2562090c31c854907461c94082843b0bfa13149598cb30e26049c88892a11b4a216412f82430c72152423482d9061238d48b692531386156c39981ed0a160474088826515ee23e40c18a95030a2bba0c1c8f90e66060c0c28f711c1626b44578e38830b489c15b86ef21f21a1478a418391f21ccc5648e0b15e90446082843b0bfa13149598cb3024e44449508da504be090c31c854908d20b6418481511c6a45b4264855b0e6604ac2ec850b023a0a4c130819f08022b2c1608111149a06140c141118e660b44111870d02222952111c68504462a72168d227056e1bbc87c86850962148c5868b99172a0bfc5c942c1952a2bbc91386ef0dd21a1484785231806302493a8c04848713142fe8127087632cc95081050e26444412f92b123a2190c133860f11d2090c1d54127820a17f43898e3519664acc09591110c2a0f0c81d863903d207b441f826704d644ac143819902a2222a082c2c1057e179c1ea8a2f07b60224018810506ba0d64880915507c2049c88884b700c610ac2c183d70cbe1a7c16a82d305a23a4483d906520e23e247a58ff701c6021c1fc815b17dd049e1f083d5057e0b041ed808900620d641ae85e7020a10ec1f28127227a11a40cc815105c20b541a8920b142a15f426b43e587aa0afc16083db011200c42f3810507c20d64880915506ba0bdc1ebc42b0b060e3c1eb83d287c30f5415f82c107b602240188359220245541ae85e7020a10ec25e84652482137c04c8e11085e142427d83d321c60f5a1edc2bd08760f6c45f8ee91d090f6e21d83d5057e0b0478f803108d20b541ed83590856) (ReplayFast.packedGroup 6 0x265c0c586cf04920d4429e85f90bfa177c1c5818705ee3ee46458d0f1b5e36a41f98003070e334438b814f0cf228ac7198ca886a301d42c1869f235503e62fd85f90af603e218fc63f0c6e2d6a07cc5f90bf6257c07c85f909fa46f470442c383b608943a38ab28433307c2d78c2681f317f402e84fd1c1241bc1a880f9185217ec60d81a180ba0b0c00440f980ba35fc2fd80f90b5e161c6138aaf00121e243b3808701b103e6300805d188217ec5538c1f00121e2439b82dd063e086407c8b9f077e2fdc1ec90d319f601d436781a08433017455392b51afe4aa41428d69043215ac57d40f981ae03e40788c9a863f17848ff84e507b103e606b931901f231e46fc8035073a0fdc18f43d98bf6307c5fb84ab154e17ec059937915f64b5c06c43518c7e17ec2f085f90bfa023406380c91096360c69e8c411afe37b42de88931c12162c441889510aa2a9c416886510ee180415b8350810711cc04143d389820f4a041c4cb01050f0e31a8dbb07860fba1ebc6250e52014a1e9c62523a10f16316808703f246121e1c2f31e610ed639c8a9487570c4c220439b8ca6229c0d980ec86a310e41a8438f85563e92098c6450c4e18740988aa6853311d414c438d80121e24067932686f32d4c06c40b5816a27821b5c0090f121cdc02e836b1daa173c20684550df50da647c933a86af295c2c4938e86a312ac77d43278052014a181c61f0e390bfe034847126690b56067855d13ea114a139c273033d0b2e06787ec828f398c0a342399bb208e2098c05d0261090630f88628423169c108820122b9084691d821118920af498b4211857a48ec31285fb042200fc0ff81ae84231d2c15e923b0c4a17ec2f782110bee0b2c5ba8bd10c3a09045da8449032a0222165c2bd247618942fd8897035d09062cd8704842317ec31285ef086e2a045338aa7112e04546558a768323039c28a82bd247618942fd82cb035d048e87c85d7193100760c8801c81d306ac13a80e90cb60902073c1ff068102d62ce8afa816700243c4805d0be219147b6861f17fd004e17f8a8280130174091860113ce02d40148009111a28f455292b5183a0d9c0b9817f220214dc0594009816a00a402e89e7148e002405a805d13ce004c95a8c26801302d4014805d13ce0db41b38173042207c45ff80e7166e27dc53284ad0011039e05a802900ba18344f3848106060b544e980e702610b5605a80130013048c2e2805d13ce17c400482d4860712b4880890485ab04fc5d342d18fb2303a05ac05d0c1a279c05a8bd708ea01d2165c20106e200fa05ac107059602d402e89e701b24de45ef42cb816a01744f38c26816b0b2c16885fb0b4e04b405a835b1b3a08b2165c05d0c1a048c30089e70c0a0b2c02e89e705aa3ba45ff84ab17ad0bfe2558bfe85ab01744f39305020e048c2e285f10c2e43bc02e81230b96279c52392f501b10b2e5298c0d14920e6c0938bc905950b4616a814b05de0b4402e860d024618044f3860514a6303423491c52452110c2228fa10f721e2c10e90d900e2316216ac2d100ba02dc30642d19d3601744f3892f0c190b2e604812714610b065a5920884b718b419c833504b606ac2d8429f8c9a06745f6866a801343bc9168008826304c42e285d123b10a6623d8bbe800300043e7428180021daa0e3c001038d0906000824084cb14dc7da426193922bba12cc5730075090e7ab900105fa405a11fc5e32412488c008423790760882111c1f90b3e0b2c2ea85d70a5246fc11f41b38f9606ca0f7c9e9162d074e0f8812c8387094c8f241b1951a288495a8bea834f047c4ed4191832208a411a8ffc83233b5c819418586ae15620c1c38d00e9051e7308e890a8e3a5a096c365007d045e23b807482171304329819f07b23a12077c0a317e9021e2b09216810b17d43cf4083853e1d343ad8c8080130a64163400191220024000805d19a61ddc3628e408013224400080090eee48b40854009800203bc1988085110e020c043887d1142074c3c4868d0e96002431282bd0b0a110c43384951e9e216a042c087010a165445040ef81de0004085c1d3114103be41b8cfb105e1e243468c51020e0002069c1f501b102be14b80d8814f17cc845407f896a4742004c083010a20bc6628836800322740c180010012014c03f409f846e01d2040c11f177d01fe03f80090106029c04087f50fe2457c0c2811d013d029e00487f7103e020c04280a6810301fc040882e814f202c62d81f50fad02061898080813f1ff43fb81cf048a1ef2040c083010a0c0c34687091d5604b203fc009100e20cc041808510362d543f74009815e002403f8081092e451c053846a810301fc9398081010a321c00480af0bf2027c2ed8117217a1dd204fc08100fe0214004809f1d69029e057807f014e034c0df81c3092e388480240a7815e01fc05386870215029e2d484e70816101c7024009815e01fc08580a712760022053c10b01a63442004c0ef1c4201fc0538009010202140a38ebb1d660b647508e990ee23ae20a3d32f032201fc07785f926c6051c4e0804f1abd051e1ee810b8102021c0428eb681df01fc0438081010a3adc05792de813f027c41b40af80fe020c04080851d3a01fc0438081010a03bc75b409f91420c4c417407f815e01fc4398823028d01fe05788730976228441b809900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2fc89090d3e00e401080452142000c31f86370c7a09ca001c5fb0bf2000c3db8909000700841d385f91bfe17ec4af8017000636646ff80210bba155402b8d450462036200bc0210c7e17f406e80170042177c8c34017802e012c02d802100e605c202dcdb30bf217f4199404b802e00840258045804218fc2fd85fd0c7a01141ba837b069e38341f6404b81ee4d3a00bc0170c7e18dc2844017804217ec2ee85f900720ea46dc8017004200e41d48db910960a3418f87fe807317ec2fc85830bf217ec3764037927200d608f8bd68043036431e80030bf600d4010820504d212dc2fe80a325b9008601b802118a608a46954021845e008201bc00318ba34c41128d50806b000c2fd85f90c7a00d42bd895f18f2367c01c80371a96099c117894c807317ec12482050006367c6a5824b1afd00d62fd85f9006a081401c8c53007b06f406c87a3015100e601a804b0bf608142ef80d9045e30e469b40358bbe00d461c8c60806b012c01a80d9045e00dc69f4035809600f429e8035000618f402d854f1bf246ac01b826d1a96311c01c814900ca37b202dc04b0a7a00d42fd85dd0bf2154c2c1838b000618f401b826d188e016c6a18de300722eb40a4405b80b635346f88039029201960dc8db680b709dc06c822f1a8234dc03282d705b634ec0da8cc2809700f429e80350006367c6ca8c5d0a9e36346d1805b1912361416b82db1b12333414181b500ca012a02dc003006e17ec31b85f90c7a023c1368349001d00f601b8003007a3174698823301b1012e6238d90807b02b406c823118a600de02892ea806b00d401e80371bcd00f662383dd029d00de01a8c730006366407a8d450072375c01e8c3f0a7a01b201ac00301be012c01a817d01c6342a01ac0f5006a00f405885fb0bfa025409d804b01be016c07c838b109600dc01c8149031619cc32d867f01e617f451581531a2a0a848e18dbd021e376a01bc0e501e6015407c838b109617f469f83f9031600dc6528a2b02a6340403780e90ce634ec32d810f2386351a01ac04b01be03d401e80b1042a05f40cb8d3f190a00d40c54197871600e40a4866f0cf2062c0cb8c8e831717ec2fc818b187d05f607a803d000617ec2fc8d8d1a6208cc01c818b1879025602580df01ea00f4058805b01f20e2c00183cf083e0f9c10a80951b1a34c41198662812b085411a80951a7e321401a81fc812b00e40a4866f0cf202546478c3f0a7a14fc2de8c9c8097037c058838b01ea000c02583cf07ba0f9c6a08d91048e324a025c0df01ea00f4058805b01f20e2c42580030bf617f40be80f3188e012c6e88d411b220df401c8149069619b433991730cb64ce46f884090862035c27481a51c8634620bec0df01ea00f4058838b042a000c0a78d411b22324c1188ab30d96065a0a7c63f0bf617f41a7814e81bf00f402d80f90c7e17ec2fe80df18da0d3c62383dd029f3c3c0d140f98ab61774146855325c9037e07c803d0006317407a8c530462037c425863f0c6e053c07987230862035c12484e9189e140c0ea81c518c9053e0588c6901ea314c0018c5d071600f42fd85f91886065c33d91c703164a0a07cc0b118d20d3406f80f518a6000c62e805b071600f41e783e71886025433d91c71a0e4a0c63e853d073d02c60a7803c80db4b9401e405b807a156c2fd85dd0bf2005a01ec0b100b600f405880f501f20e8c0364149845e4692036c38b0006367c6a58ddf045e039401c806d0cda45cc9418edf1bd903e601e80b1071603d4001863f0c6e18f40be8d9f1a96377c11780e5007205240fe83431bda013c07c417d8a7a245206fc5df080e119201ec03d0bbe11a416c8c60816303d42fd85f90b0631e46a5817d1bfd00f607a803d01620e8c6a540b1807a02c41d18c78816300f41c580030bf618dc2fc8039016236346de822f01ca01b433a86e7068e076c68a40b1807a0e8c0e38dca80b70e8c6ff403d81ea17ec2fc807504fe13d407a80030bf617f40be8c5d18ca31a413a805b06ea0f741f383cf18da310c1fc803d01be095405881ab189d05f603a80030bf617e42fe863d072a36341ba83e7045e0f3c1368c8f04aa1b7c0a9817c84ff314c69f83951a8909ce0a48342848f08bc2c88094842b000c07280db1911076e1238249001d071e63c80390006367c11782751a4a06ac0e383f91bda311c3718c9a838f31e40018d9f01ca071c1ca8dfe831714f44af414f8bf617e434f40f98bf617f41a783dd06f903d602880030bf617f431e8205096e0df41f38268815b08d406c40178aae257a001c0f5002e000c0c58273050e053c0a8814b066203e429e85fb0bba17e42fe85df08ca4cc42c1838b051209fc0a480ad14563292056c039015a34146ac81670356453a056c1db044a085405680e30f2e345213fcd1f1ac637146a280e304fe0b0a144c5fb1b2e2a5c10240f5831603e42ee8556802f17840c5827305ca0a1c0a880f90bba177c2ac846505124cc417180f52666005c98c42e3850e053c0a585fd18e605245158c4484e70a1c001833b04e6318407a92f084e7000c190833b050e053c0a58d0f0c7e17e42fe8db3195e059c5358937133e09ca143c18b000617843d382e88317177c23482e3000618dc16d834482e3177c234817125e1000e2f085f900060a1c1428c6e800703e42fd85f9001e) (q (ReplayFast.packedGroup 6 0x6a485e412980121e24889809d153a06d44568114824f02746138733001248b40938129004202742f88d2f172d04a639980090f121a34889805d013a12ec54e8b9707563db408a84b30205049e04e8b20822b027457a410b897606543ac8760813b04a408580090f121d9c09385210e66017408a8523013a049c290873300121e2488985cd0baa143c5688ba3134e249c8bd811d05d9027600487890ece01741c485c70b9a027208ac6210216049c08a85ff013a06845cf409d80121e2416e809c822b049c02e810b03422e8c25983968217049c5b98127218e00243c3908f0f121d9c916805d0be2042c5e78bd723c2192c0f88bcb0682076c15e923b097606546fa80470229042e09390c700121e242f8840d0c8a29fc5ef896300121e24889868d021610344358bbf00962c4409390c70be2191453f8bdf094e0eac4c841298052042a093c10b19ee041c0048789023a098c8e4410b824e00243c4876700ba1e8c8f08a3e8173127c010405f890e12ac059404b8982194c02585a702521f2c45381210366042c1cd80b904ba47d402f40b9a222130402581290b4e1f2c01f81b31d36048432988a7021645541cd89370172071e16c8cdc8367194c02588a70f96130409485a72222071c9cf803f051e06ca0e3c04b06ce13040948e9b1df209740f0404b838e385c0f7804b1b0223cc2038429022107be02581c71c2e36048828429084604420f0c05f23ea385a0e3c04b1b021304646914d09c207ca025c02900960dd20b6d17b0041046638487070e96423c8f786cc820701fc0148bc680ff078415e807700fe04645e5810300ee04645e5923b0aee22945eb87cb038e085208cd23b057a18942c280e710260464411410397aa00240f7878680ff078403b85a70c4a22940fe816d179601fc5ea80090f121f2c108407f820601fc5eb821596e60c8c010416d8b4e48ec312819117aa040c0b641fd83c201dc0fe861d247608541388bbf162201d45e581df17ae41bc3018225121a11f40e7856904532f8c0104225857a0bcc5e14215977e033c3128bd500ba00240c883e31daa1e1c5eb906f0caa4e6c8478f8b192a00820fec077057a44445ea800903221e1c5e581ef97ae423c97f41eba55206320efc5a7057a077a0f0cc1f00ee2f3a0efc1ff262633ec42441db9a5e00820b7c1f900ea15b41e78521225a05bc2c180751f7a3f120b7c42b0c9e05bc1ba41d7a3c233bc61441d58c8209b2026c64f1c56013439241c7944a33820b6c5a70a2a15c4783816d12f106e60108623021d06d62c481f104bd06c671280208007000c14f41af8006105a0d5c003073106960018eee8347000c22e4197800645420c5c003063905f6001864c82e3000c3f24115800604520a7c003035d052600193628277000c9b04121800626a208dc0032555043e00190aa821b000c5d540f9800627c207bc00315f903d6001810c81df000c94040e9800644c2072c0030bb1038e00181ea81bf000c38940b180064342056c0030c8502a600185ee814f000c5a485ee812b4cd43224067800601443aa404b8006194c2d480ef2156028c710804f17da08241354021804244440254021962e2a3402580211a06019c04a9101019e1aa45fb4095a462012a010c067123202540e78021014e07ec2d0893306fe1c2a053c02104920254274891917fe073c0fd8f9f00a6259a04ac06717c2012c260802103f6148412489190662481c2ad820503de0aac8ad8fad0e120ce40b38725261a3922047c44d023e0b2a010c02100ce2f8448c8a2100522ffc30d8bb31ffe16645fb403988fa01d2010ca2117fe186c48c80670042000c03a804b0c9e130490380290ab62ecc23b82f50c8642ac01c8597011e1862010c06700962ffc2498095240e156c0148020812b028c2d48f81084a0ef2047c97f131101be56f80d880db0c4c13d406780ce28840368beb0096339c44d864f19be13f438a83c280db2fac025826f00ce28843e58b811a52019c0258a210f960e2c2158be11702104c5ff861b0bee078448c82f300522ecc237904a80cf019c5ff8249066207bc06c81f519fa014c572406797fe092402583310982340c5f58919113607bc15580d900ea07d40338cfd15ca0f4c7988e490a6a481a032c2970bee33fc846406380a62b22025cbf700c62ff402587cb00121e242f8861d1702166c32280290235018e5fe80090f121d9c02e8bf71c822faa025ca8d17f62ff42f892fd00121e24322911300ba06c40258053019e2b949d18172809728840698bfd17ee00243c3908f0f12444c1638589056a2b940258bf125fe2ffa025cbfd009600243c491130b122b9458b8a21059e13a402e81b117f617c497e864510d21e4c35c86c310722ecc08f8121096607bc12d404b97fa012c02e8bff0bfe354c5fb404b97d601945fe8bff0be201744f38789222601b417c8a8d141e07c403181730096033c1b4406d99f62b92032cbfd17fe01745fb87cb007e07c45468a0f15ca279c3c3908f0c962fc45fe87cb007e07c45468bff00ba283c57288690a6e077a02dc59f0c361cf415d80a68097000c25f85a5144203644d48b5315c901160d3875a807307e439f40218c362e045f886d11765005e28b851906e6075a001c0390006005c010863f0bf618dc2fc85fd0bbe0e9c92c895f1b7249c48c383328073) (ReplayFast.packedGroup 6 0x1294010420387820082100c4db004107fe26e802083fb13640104195832a00820f9c449004107be25d802083c312d401041df888600820edc6230041074e2638300835b0af40d640e781ce077a0d6cd3d0359070e25587c6826f130c09b41b38a22180c30d8023076210e43bb8a870d8e452a0d4c62d14510686706826c833727740fa896a8327237c06c88bb053a239a000c00118490646000893682ef00040bb418780021d3a0bcc001185905d600088fe82e7000484b415f8002197a09fc001140904c6000824c825b00048de412980022172090c00110a104560008818821b000444c410b80022cba083c00116e9040e0008a7281f300045d240ef80023052065c001186d02de0008ba8816b000458040b3800220c204ec00117a9025608f91c080ef0bbc0bc406380020c5c95d8c2480bf00041c2405d800230c202ac0011489010610c8c1a8077189415e80a88027132c5df400d9c1a1354134400994760a5c5924001801a045401080ef001a05cc0f8800100260db4004878922260a9c91685f106ae0902009c00d00020c9a006c10701de0004067800d00260bbc01d8cfb06d633ec5658040807f237c2c488d48077003400982ef000202da009c00100121e2488980ef00260a64490807504b2018c01d844300aa1f2c01f81f106ae061c16a4055819e17c417f8644807703bc0008013053201d412c8063124200243c49113019e17c401d8371007e07c41008054807703bc000801312420a6403a825900c601741ad803a80bb0a6403a80090f12444c06785f1025a07c40ff8055854e11c404a403b802603bc000829900ea0964016800d046e436417584e7144e052c05b402d8056006401688fa80270004006833101de017401d802100be018c02a81d30025010600487892226033c0204063801a00040778053057a077c4858b7680bf0004077825900aa06440294055804200243c48737001a0cc400080ef00ba041c00981f1007e1f2c0d04013820e00243c49113054e1624581801315b500ee006800100121e2488980cf01de017406c87690076145412c810d00aa00fc21581f1020e0d5c413826104ca413a02ac4bb0002085c45180ee80771da40678055159600243c3908f0f12444c06785f1020e00ec322836b260a22cc332927480ab1da456580090f12444c020c5f10f9600fc0f883570c89004e23880090f0e423c3c4874b0e6e371c8128f8b0912361a006c00101de004c00685a70c0a19540048789222648b42f888a70f96008401f81f100824b3412082a68083181432a88a717f60e32006c01300121e24889800101de00343e5803f03e20d5a006c6050caa00243c3908f013a064408182bd001a166c0a488a713f22e9c5c692c70041003661988a70042003419240138c0a000406c8013008206f445a805500a602d202ac0090f261ae402e8eab019643c42c38a3e808318140de80ef00ba004c0008f6d008200fc06781f1141e045403140418002033c1b680ee802700040048789222603bc06c85f1260a004c094864506da033a009d30500121e242f8803f03e204c401f81f114ea01dc585400381861894160400181de01541b2805501de0dc403a805501de0db4000810b260a12fc2d2805d01b200243c491130e6e000c1af80410042434c50b8a8300262d4c0908adc8083360c0c98040802700243c48737079e008405990d30026285c1298b10800700243c986b900aa03bc1b6800102164c142d280d90c0a36b48978c350406312442681e501f200840018c6f00be0c4450b8a591621000e25f80031d360dda094c5d10c3a290c97a8ea2821701543e580ee80ab3ba402a407780121e248898589059e04748bd8b0280ab03bc02a800100ee0fa45d38001228a02ca02ac001001248b498380210be234bc5d34041909a3124086403b947e2d4c57d400181de1814000803f00aa169c02581ff0402367401d80750082189415e8191029e152c0cd8174808303bc01f81f100ba041c50789e70f12444c2ff861b06ae2b4c0af91e515b60454324403b80aa03bc000803f00ba18142d3804b1b3a08040ff85370076141402082f7059a2ccc2a5405580aa0006077836501de1f2c0838ee900420db42d283cf098201744f387890e6e17fc30d84e901b204fc0858121034204a4000933503862c42000c2bd00ba279c3c986b90f1e48e42ff860b00be0c9445a859d09a2133c7af829712660c54000823a825301d401087cb06da1e2439b8128834301d406c81f5025104fe03a805d13ce1e2439b911301b22d4c094d0d31425042e05a805f15b50156077810700ba279c91680d90be200fc97081f1141e0154010810b1a5e280a085c02125c201744f3922d0bfe186c2f891e51a5e094c3248cfb161d0156083805d01de00fc0f88a0f13ce48b430d85f1022a042c5698ee7027e2782000c055000104560778077087a05ca077c05d01b20274077812913ce1e243a581a1022a06a49158769030200846038d87020506a608a80ef0252017404e810715ea279c3c49113141e06d44fd411581b203bc09481a100ba279c3c49113013a014c08a41a180ba279c3c49113013a012c67d8115822a2a745a98a34825302746134127911e0082077c605001e049c09480210b5200243c49113013a181454e8c27036a045407782bd0206195419284c90a02))) (q (ReplayFast.packedGroup 6 0x12ac32b86990a06132412880f8807b077c0fe803b832a0082014cfb7067e392a012c59b1651005e8808017007600f44e1933700524444155836d08760dcc1b08537176235240128b88807700f400b8baf0a9218c431d8361256600940bf401787aa10ec21a812b007a0db401e843b009e005c01d404f805200f409f808d023a013c7a8836101262e2408a80b300ce4702049c6330c6237ec07b406782520482027c029027e06f40c381a8807b1314014803d2222013c0338811100220d44408f950fbe1f54771882880cf013c659803d2202444408e80290876019c2ad80a5240e328492583530a3e014c15589eb09fa01040f68fb11faa024c113895a80cf013c54e804f196600f48809111023a00a404c805300ce0aac4f58093040a3eba033ccb3007a4404014809900a6013c888811d00ce08144e18093075d019e04c843b0052019c659803d2202014c0279111023a0aac4f580931f4a183c05380ad194202da049c9eb0b921c7c04981cf1ff6066a04cccb3007a02642f18ca1240e00a439480b78afa0d8c2d54099805200f432782051c2249c40278cb32202444408e843b007602640c980a7075e172409c80b7127a0c4c0e38318816f07d44b5823d019a0c4c2e489eb0db502666118a3315e62c7c12b89aa809f10ec01e804f0a1602942878099154d02962ad84d70a9218c40534099809e1754659811d00520b2437786850a1e43cc194852a809f00a41028099196600f4888843b0556029488080b7009e178c65083530a3e038c06291030afa0b9a062c099005202dc0298a4b07d60d8c06287a30e79031654a84b114e1013e01e843b009e0d8c1ac8791015218c40ed8615044a0692027d10111aa2a54659804f0876440c01c83d101520afc426836f04c60ed4920904a816f00a4659803d22220814052811d01b207e429392510ab608cc2b0813318510296155811d1096205c293877b0149026601e864f240e384404c907f24810266014803d0c9e08146598d030256481c4e1855b1ea2013c888811d08760d8c0b88ce50556026404580c7111602dc44980a4816f1fcc4068809108a2072052c52714521f4a04cc35d026e2134072821d077208fa01eccb3023a00a402e8001037a00f4928407f8a4201fa046c08d0132166c02e408d83de187c25384c5178a1e643a4808d01320274128805c8133131c07c408d898207bc05b80ca8113017c044809d0bea0234255861f057a02641858311002648ac0858131211902660c78181011202740468013014a003c3128099054633ec32a805f1402132495481e30a0102660c0805d011a022404e84390bea217c07c4089837a022406980ba802f17ac00b40898176022406281728113004c31280990111032630f85f70c5e1cd41814089811a031404484ad01f103161b6800e81134b3432a808d0c3e32d408e87ed0379003e044800f00c60314065400f8c4a05f400740c5802603142d5808c818b031408180bb0002031402e861b0b4207ec13084ab020e4abc65a40c580ba12b400080bb03ee143c30d85a10e79018e31c801300c502ee00980548157019406c408d832a0232052c6251f2a02660be8052811b18940f78099011a02ec06280c701923e540df817d187502660f7809903be084204cc0890c4a05f40f78013015600840cf8047061e026416280c104060292055c089015607bc00981f3078e43b47c8819e815707bc10080aa8113004c029400f8026003a025c22f1345004e02e80130002208c67c83070112012c0ca818f030218947ca85f3065600a406b80f910da027206bc04b0b52028c85e80df2152260407040ab83be0082044c229104603bc009800101560224065861b095217cc96a408981560604065808900b902ae15e80f902921954190830881130ec464f8b6b00522efa011c1951c41004e312805f0f9633ec7ca8089004602ac06581bd0bee017406b8179025a004c07c40d781f2017404e83b10c4a083c0af81b3016f132c0774023811233ec7ca81bd0bee017430e87cb00be18942748023016e03e4256862f0cae1ae434580cb0b6a16cc086810b0052083c04e82690c8e134415781b7066e094c14040b7837a169c07c84ad076217dc30e8d2f0cae1e6487786990d06163c2e985d5213a0b1c0c081f1061a277c0c64023811206f402e87cb00be05e409680b70c3a008c2568b56816f14442fb861d016e180c014810701ae10e4255831124da429206bc5f7016e041c30184ab1cad0266187830d038a0aca044ccfb1f2a017402f8625032a07bc10a9199099219540ff8201008e067c04c80d7061e0c3404485ed1fe60a2c10883ad030a05e494b80ca8367084c62f81b680270ec40d98013252d09be1dd80d884d3347404e421583de06540df8021011a0d540238088837f06540f782148353470405a41118966045c22d40f38a1a06a41524019a29a047432980f3068e2fd447984c1033a06fc3299397228605f43a1801919f64c92079cbf511e603cc32984c1272e360408842679d92406c12a8fb484c70d641ae842a84c317cc545425f8ab6481c4af40b983be02e2035c38b00d509761c5838284b70e2c1c34075874201d2129c41500e909361c88074848f0e4c03a42418ace01d2119c56d00e908be2378074844b121c1e54217890e448a010c4a10041085625180208423) (q (ReplayFast.packedGroup 6 0x7a007ce3b0a5a003a02fc63b01b90176142822102062d02026c05f00b9009602f80248007017c0014001809a00020ccc05f03d5002602f800883270f4c000419187ae00020c7c6690001063602f81d0830f017c0e6418580be26fa0bfc05f13d505f602f82b882f30914000417780be26020bac05f132905ce02f899282c7017c696415fa5f600020aec97b0001056e02f93a682b3017c45a415580be367209fcce7000104de9d980008267017c17d413180be4dda096c05f0d9d04ae02f92548253017c93041218e4a000208acd030001043602f8b4a8217108400041099f020002083cce50001040e179800081fb183c00040f98c9e000207bc05f162103d602f8b0e81df017c19740ed80be2c82072c05f0561038e02f88e281c3017c47540db80be239206bc05f1651034e02f8b24819b15c400040cb8aea0002062c05f055502ee2bb8000816f430c00040b580be22c2056c05f163902ae02f8b30814b017c55d406b8a920002028c0e3046d00ee29b87828017002c000402180422efc035803b00a202762cc8bce80a301440108bbf00d600ee000805f00620bcc5e380d9121a226c1dd803b132a0aac5098e6b03ea3e8c7d5403b8002193c01d80ec80a300040108bbf006201ac06c81f905e62434290809d077601443c18e4e813b000430d809123c6124c5e591a9010e0f1456d8765056a423c97f8bce81232734000403b86360f32010c05f00022c44035803105e600ec188890d039e0084885403b806201ac00082f3121a017c58881cf00422e2c67c8ada8043017c27480cf16221c3c34d8e1f09ee077c0f784c9007600840c0915f15b501ae53f800100620bcc46a809100d611cc831805f00d6024427480cf14aa000401882f311aa11cc1898c910eb61d2c5268095857a0c2c0c08d870329024601882d90002017c04e806b0062024458882f311aa073c04a4091800200c417988d508e602540488f48813b01ac04e80a508e629fa052c05f013a047403580a503862c440e78f86814b027405281ef00d6054c7c381cf1f0e2a2406e80fd02123a3c92d8f48814b017c0a981ef006201ac0cc80dd1df23a3c7e08f8702b6073c7a4895305b6261a04ec00100620bcc46a40998d3a13e204acf1d1f0e05640ae8eea81230554786406b80d62a5203ac11700e901ae000864f00d619a444d8a9d04be0004551864f098213fc2648aa724ea0aa43d5406b94fe000401882f300d5022e903800080d7235408b805104de3a3a028c0010982193c4ac404980be2952018c0010156010c2bb80311f6a0364024805103f2309a028caaf0093000405580430aea012427e90508093000405580430aea00c47da80d9009207e42dc4049800202ac02185770aea012402090508093000405580430aea13f2021c4d7000100c600080ab26aa0004018808b0156010c82785770fba08141248049209a40fc028846b08ca0ffc10481bb03be07640f282172016001c17c809504f2083436991c704ba096c1a68547208e17048284049800202ac70885770062144c8238205049200c40558db1207e01441fc834d041209740ec81e501621c5c80580070932473413c93028087275c00040318002135c06c800100623ed4055857726aa13f4828804103f2373a019c05f109100c600080ab0aee365c3ee84b700a200c40f281e722360004055809d11aa036405680a5049202642bb80b503f23ed48748209008600cc0248e751d92036c04886cb00d502d604e8928813302d405b904f1096027406c80ab013233841c040b780024d5405540b5800202ac9aa802c815b3d6c04e80d911be02b405a901b005a0004055857504b2413c3ee82311f6902d602f8d2d05f640e417e900a815b000400b90c30c762a22055c00101564bec8618639015a3834006826b0002017c05592fb015a430c31c800d1f6a3834708904b05561c7c133822f0167005c509400d801a0812056d04b1cea0cb481f40aba09640fc1968e751c1a412c123832d1cea3b2444f805f209e2c6c80d85c30afa4144132853704aa072c0e89091147d029e00b8782814b026404ec0a51cea02747bc40a59ef2054c825815d02c63cdc77f8109002e498a04ec1672095026602f81cd275502560178ac08127017c0e8838e811b017c102813903a20aac7d64089822e3a02040c18302ad01de70880008077132426581ef007501be10b84472061018e0408a9480bf44440004055832a0c2a00cc11f034e0b7a007c0f51455000600b805500c602d4310800f019e015404e85f500be18bc3558001036a06f2000c00f0032000405a80cf00be06f40ba89f48033017c04e85f500aa02d400780cf0f96188404981bc801f06f40378019013a003c05a914d076607f202ac0d900aa092404e80f90966017c0de80bb016a02548e08191023a01dc0374055837a027407c84b30bea017c065861b0c5e1aac037805503ea2d4c16780b50032014a042c3130c3618bc35586ad088101be03780ca80c7018c044406f837a042c04e808d00be026405a8177010a03e436e806f00a9021630d80850d561ab41d540998c3602ec04482bd00c603e425980aa8127185c877837900a9019e00b80ce80bb0aac0e6824311bd013e76781e51bb9004e1088a7d0041003e00981bd002e027400780890bee014c320803d00ba18742d2863900be) (ReplayFast.packedGroup 6 0x2b400f80e101ee11cc08f800b01da15840fc8fc500a30bc4789404f8016045a026c931179e0eec044400780ba001a023c2d3000d010e07e800680770b64003401d803a001a018c0f700624b9a019c18109220652018c0f7005f02bc509402180422442016c0f7142602bc19c402b8776388c70d811702e9009e0e78048803f040c003401d8206061a00dc0f90b2e1304074401599ee2a3c1a7900e801b4d341db400980120362003c01f001a02dc31d86310c72005c0168007011a046c11085e90bda077c0138cf9196206ac0378a62800f0054003815f040a0072003c015005a007c00680b70c6218e40218077002e001c27e811b044215f40ef807b003643040138cf91706329c037809f0099007600a800d016e18ec3188639008601dc00b815f0a9a087400e8031085600ac6c7814b05c238ec050818a803b057c062801d0306406403c8fb2802b00b400680b70c72010c01780cb002a04b402b81a0805f359c0194015816e18e40aa801f001a00bc0bb8015079100be00b80b70c720034021803b0066057c6938374805b4be405b800d25520b8410d828b018e007c31d8631005a02a40a781ab03be01bc023402d8bd202dc00692f902960b8410f93370c7618c400b80df145638040284027851644dc07780330321007e0a881c10279003600681c102a2445a006c017016e18ec00680dd02f2007c0068017016e18ec06e807301a22a4a006c01f026e003405b8639004e055406c8a41096e00bc00680d91482005c00f8137005a07c45ec808d0086156c03b80070c36013c6038bc708e624a2027c0cf0073417c8f1850d154500b600f8137001a036452084b717b202dc31c802702aa18ec03b8017005e00b484a906108e6431c5e3402fa236052c0bd884c805b028c77c4027803e04dc00681a2803f01dc00f889f0162414a00fc043002e003401d812e801b02dc03b800d02b600c401c801e801b010c2ad8077002e033c003861b026e003430180d9009e00b40308027005e29348f18af4805f03140bb80b70c7618e400b802f035a03c477c819880c300b406c81370086156c03b8017019e001c30d80ed23c60122016c1370262013c00680070c0604dc0468293016e18ec00b802700e22bd4016802f00c22a22013c293000e0c4c3e48707004e1972038c599009e023414980b70c76005c003802d005e2a2457d8061830225b40ca83110996046419a404f81b204dc021855b00ee005c0678a9505a2301a013c4c90996077c232400d81b204dc0468c1b011a010c2ad8077002e033c55187d91851001e003800d011a058c0bb80c5004e02dc31c804f00ee005c60b802f127211cc5eb404fa5224b4a017ca851dc204ca013c00d011a30bc0038129016e04dc31c802f00c1003606c80bf155e00340af8c2703f2029c7db400d80ee001c0ad8031017e04a400f8c2f02560182003c0070086032c05b80f9002e18e40af80d9004e00340404007985e010c04d80bb0126013c00380c1018602dc31c830500e2377406384b71ec1030e04d80bb01b2013c5208093217a12dc00b92dc8137030c027c007051a03540608077043602dc31c804f0866026c018818d003e015c7a6404f8c7202ec02780928137408406d901c800f001c04d8d6700ee010c27e818d204240747d281390176036e60b8017045e41ba003c043000e0e9c061c0d903364e6405fc01700ee009a003c4fd01b2001c08080ff0a8e458a049c2050272024a05ecb9f174e16bc5cd409b9ace377405b408d8196010a040cbd9275244a200ec0b70c72010c065815f003a003680e8e0d001a3edc13680798f4605fa01cc4d51c1a0612017c08d006635d4027402b938a4304235402981f2140a013cc17045e2f5a00fc0bf003b39dc12690408037009c062802900f6006c03c801f01b200741158183048e055a00fc029004e031400d807b00f214dc00f40278052006c28c802f0056009c116814c805301ec00d807916d216943af81e5019a086c072802901fa38ac0198b690b4a1d7c066809b01b2006c015807b00f2079410d80e50052040c09a82d7020a0b6c017803907a20144235849902ca05cc7ac88de807311a40ef8081007208bc4864081982e2bbc07d831301b500a627e8077006202dc06c80291bba0504894814320de0204125822f1459026e5b485a501ce0642040c031067e399a03dc0810036026c03d80770163052c4e2409b820601ea040c017010202f42be8081018602c45b485370136109c0868ddd00a504365b4809b084e052405840c3810203c400b887f0a6e14cc13580c4817f0cfc0c18e728103020400b8b688103020405885a51e0e0642058c02f018604540868be9017e00ac00b8b2b03d202c40ef8217033d026e04d8b68822b02f42be80c3034a006c0178027109a00ac624810d17d202a400b8115017e27140ef82db0296085c05b81350c7606720d2c1a5003600bc013884d005602f40ee857c81f7018c07d41a5817a066e29b857c822b005c08a84bf16d1045608a801b0056005c09a80bf0336085c0ce419b81f207840fe850281f72bbc54a83b3177d026e3e5809b018a03ea05ec19b0179068e102812e817b030c06085bf0179067e2f6806b0c7618c40ce819f0136068a00fc01f01b1066e0668081802e21fa00fc01f0102272a0abc32d1d21007e3c68157065a)))) (q (q (ReplayFast.packedGroup 6 0x11c46f4033800a005c5eb400580020364002811d023e007c01f8043118a00cc67b89048067000406c81f90ac212cc0194043806a007c0fc85610b421fac8d4876f11be1aac0b882c7055a241201fc035003e0004002811f01b2158430d803f02e21b44481403f8086000c301801f0002001408f80d903f2237c01f8e1d0dde4a5405a4043800a047467b80030c06007c0008005023e03640fc85610086237c01f8e1d0dde038c34292468087000c30d8001000a047c06c81f90ac20af402181930b2e0f7c86b831109560152021c017019e186c00f86d11672240201ac043002500ce2cf8096804f007c49c4005800203642b0850d0a4d000606c8001002600cc0668aa280030004002800b153900160028003155d001600b80350a7a000454e8a7f000a007c01388d4806b14f401a8aaf0006007c46a8049877600ee01d812911123a5201dd0350f6239b201cc57d002500d60098033002e02ec00f939111a900ce54e8001955e005c019803507d6031429082050092044c00980430ab6186c0068fad0072063c11790d7152a129c255837500020f740fe80b88073005c00980350a42003430d83eb0086156c2be8039094e41fc0674035802e004c0218a7f007600d425581b8806b004c2ad80348097004c021813a8077005c53f80130ab629c425980358d522a9a019c01714fd00c60658012805b132c4774027802602ec2d383bb022e03ac012c4fd1d29007600e89c70025008e25581fd0051004e00f808b004a004c46a89390046230406c818703ea33f402988de8047005c01185a7002624e430d8923121a033c46a802512621f2c796806d11be00b4005804a804b004c0704023802e004c46a8939121a24a413e8023120612cc02d4023802e004c49488d5127209f430d8023030e40bc0be8091019e0982011c017002624a446a893904fa186c07085a903a6237c0c980cf19ee04749ba87ec8027022c00b80250c36008c009811f01ee17dc0678063039e009c99a8030804f005c0098023023e03dc03181cf019e009430d8027178e169c3e5807f15b64e6c0364027802e0364067861b01ee17dc0fc8f9f15b60af4013871906220c2c02a818109960322013c0170139009600b8023006a004a011c08b152a009c00b8a7f004600945578125009100960458a9508e6008c18882bd061600cc5574023802e004c0458a9514fe11cc02481cf02a601ac02f8f7f00763002009c017004603645578a7f0092004c52680250776045c02b86a31715009600b8aaf00920c4c30d88a50116033c54a81cf0e32002c7464013802e008c0248a7f155e009415e808b152a073c23988d90025015e0e7808b1529009600b808b019e008c54a8017155e186c02488a5139e03641d2880e8047022c012401383de008c0094051857a01546e48094805b07bc15e80138c4a077c0ca8211032e004a011c017019e020c0114025802e00b407b805708e6033c06c802501da07e47a14025802e00b407b805708e6033c0268051004a1f2c07a4051802e00b407b805708e6033c0ac804c805b005c028861b0116033c02c802d01b2002c0228bc703f237343f64045839e11cc02288d9034e13240ef86a102d2119a016c059039e022c06c8015802e027c06783bb003205ac04c86a5082221bc387802d16e61f2c00a40598116015e028861b00b2015c0344059802e03645df80cf009a023c04f81f90016301a02bc017011603645df80cf00ae0164603806184660a4202cc08b0f96304a02bc08b00163cfc6074051802e02ac04580cf02a603645eb8c1708e6073c0d380190e120eec5bc800b1db608d4028404d8246173c2e88dc2800f270c72440058f5e0122001c01f000e010c2ad85af0b6e14f430d8aa7000602ec06c80d7126201040fc8047147e001402b922500dd001600380030b5e186c2ad8aa701b2035c00f89310a7a02ec0208047147e07e40218005009a0b3c377868503ae043c399404d8b5e2a9c00f89310a7a047c00b906e808f06249af816101e5000e02385af154e000c003855b0a7a035c06c8a3f07760a5c0fa823b0d9248e4889870d059e2de408e811f1d8232d48374047803e4642001c01f0a7a469c29e800700b2000c023801f0b5e036400b804c808f14f40038059000616bc06c83bb00c2011c18480d706262bea001c01f008601f42c68fa31112000c0ea9199020d0186038854700c2397a038ce8700c3005c08b853d20d1016602c85af000e036418880430ab614f430d80d7244a018405d8041052a28fc037c017179e1b4408780bc80c3005c00f893107762a9c06b8311179e047c0308a3f13163d7a030c11f022e010c29e8107003e169c075800f1c4501662d7800701b20c44553801f056e035c4988907147e1b745cf8059043202ec00b8bcf0966045c53440598b3e46a202bccfd143e3e7c11c829b03920162003c05701b2018412080170b5e14f42d6801f179e16e4498811f0776001c0f88fa3059e389c37883770d2a04445cf4007979e24c406c83bb023e090429e90531ca6051c71381f5000e27bc51f40618016015a022c1cf08e601148d14057802e036402b85af0a7a01045e7801f0b72022c49881f9023e3b048e481cf08e61c243ad91a30c8e442a02bc0d9002e03dc02b824100ba007c1dd811720a63a4a02ec01f01c1015e02480170116) (q (ReplayFast.packedGroup 5 0x237a00bc0130ab6018474f91e28023009400080d9003a004c2608121000203640fc855b000a007c010815d07760624059801702de0ebc0138010803b004c2ad80670fb2007200bc035002e06ba013c035021d008600b890c803b005c5e74019802e2f2a007c01f1251001e1dd8074800b0004076800501b2004c01a855b02e202943b180d6800b005c07680f7000203d406c8223023e0172001c005000603b400b800301ee036400580070026000400f805d0636047c1dd81171c460bd40074003803e00040028019003a00846138025000611cc6034003802e047c00180cf034e1eac6b283110626301c0288af4804300640008007000a14f4009803909fa01040138021184d009e01a810f074e0fba010c733004200942598b96804b005c5e340219c7e13042fb80850c8a307c57a87ab0c9500760198019802e001c0058019003a00943e58e8b085600841178922804b169c00580eb0a7a04fc27e91a707dd007600b8019000e169c005853d022e027c075813f20de250200cc0070b4e002c00e80d9001600040038027077614f400c800300160c6c0124019802e033c00583bb182e073c00c8bd6804f24e400b8035004e033c005890d12461f2c17a91991d1600b40f740278b4e002c00ec0eb07a204fa003c007148e0004002800701b2007c0c681f5002e004c2ad8037184e009c167800b0dde0eec7c2400781b200d401780030c3614f4000802b000e002c00f801d028a0c44189803b11be4aec15e81b1216212ac03288c08077045c024401d801614f40b9801d009e0eec0124007805600bc0028001003e05fc019811f000d00ce0028928800f004c062801f040a000400682cf1f5a444c003870902ce0ce2015c033005e000c000801f0056047c070402b802e0314005853d000200fc0f881f5016a045c1dd803b003a00ac74a89cb16822c5201fc0e1002e0314005853d022e0eec01d801d005639445a08c351b5a082a019c00501d900be06c8017007e00cc56d8035002e03dc00180050a7a4aec10289b9018a00bc438403f802e03dc000831315be284a019c001002200fc019801714b500fe00b873b000100ce00b80f70006180c70e861b005e05141888adb14260af403284ad00a9004600b8b72800b005c0028011218e005c00280f70066000c000860301b207e470e85610022186c04391e30eca0f1484782b5007e2dc43258ac6807f005c773859f0006025c1ef84ad024d004606c8035002e001407b80330006180c000856103f2387401f8171021e2b644fe872706220eb4008403f806a005c00280f70066000c000860303f2387430d8171002e158407b89d9003e) (ReplayFast.packedGroup 3 0x306c08f8189044628ec5cd81d300962be2006c01f1259002e19e8c2e8013002c003c01f000e004c0668003125a00340038013019a036400183bb0032045c26082f502ba04fc00480c51cd900360038013019a000c6058007003e004c066800101b2000c0698019125a047c0e78014800f081c0088001000e003408f800e801b001c00b8011000a0004613801d1286003200ec021003a2e5a010c04b03a62bd200ec3cf0e66210a006c0d90022003410280c51f5a045c00740178022129c0118066800f036400880010026156c127872103f2005c31684a700ce12ac29587b502421dbc20886ab000e0b3c08e816d003e))) (q (ReplayFast.packedGroup 2 0x47c00e401f800e130425584b303fa00f40848ace803b001c00484c1021600a439981fd0956013200bc0030032000c6058009000a005c03380150002047c02240178006003200ac003185d003e0038031000630bc0038009000a00040018031001e0032008c10b000d003e0048007002603642ad80310032) (q (ReplayFast.packedGroup 1 0x2400185f5002e004c06c855b002a186c0078001000a047c00e81671722007c0088709066e002c60d801b23c50046004864500221cca00ec0170002) (ReplayFast.packedGroup 0 0xe00c40018019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37234 : (runProg 6 (evenMask 217) (s37234,get4 s37234 0) p37234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h85 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4232,(R (R Z7633 u28 28) u85 85),(R u1 Z4 1)⟩,⟨Z909,(R Z5264 u117 117),Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z5837 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6696 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4692 u127 127),Z7842,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,Z6040,Z2262,Z2262⟩,⟨Z3382,(R Z6852 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R Z4855 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R (R Z5584 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6294 u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3610,(R Z7135 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z599,(R Z5141 u84 84),Z599,Z599⟩,⟨Z1771,(R (R Z5729 u56 56) u120 120),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6488 u85 85),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3835,(R (R Z7469 u80 80) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4380,(R Z7696 u28 28),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5289 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2058,(R Z5858 u117 117),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6743,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1206 u56 56),(R (R Z5407 u90 90) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2344,Z6108,Z2344,Z2344⟩,⟨Z3433,(R (R Z6934 u80 80) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z460,(R Z4885 u117 117),Z460,Z460⟩,⟨(R u91 Z1580 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R Z6336 u80 80) u108 108),Z2560,Z2560⟩,⟨Z3653,(R Z7200 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5172 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1844 u34 34),(R Z5748 u117 117),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u62 Z2790 62),Z6528,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,(R (R Z7508 u85 85) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4503 u56 56) u120 120),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u65 Z63 65)⟩,⟨Z1044,(R Z5308 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5947,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R (R Z6786 u80 80) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4781 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5525,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6176 u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3498,Z6983,Z3498,Z3498⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5062 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5670,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2620,Z6378,Z2620,Z2620⟩,⟨Z3725,(R (R Z7274 u99 99) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z748 71),(R Z5195 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z5772,Z1902,Z1902⟩,⟨(R (R Z2876 u120 120) u127 127),Z6580,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4010,(R Z7557 u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4626,Z7785,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1118,Z1118⟩,⟨(R Z2185 u108 108),(R Z5990 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R Z4825 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),Z5561,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u107 Z2434 107),Z6228,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,(R Z7043 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z557,(R (R (R Z5087 u84 84) u90 90) u127 127),Z557,Z557⟩,⟨(R u98 Z1746 98),(R (R Z5704 u117 117) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2670,Z6432,Z2670,Z2670⟩,⟨Z3763,(R Z7393 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5232 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1957 98),(R (R Z5820 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2953 121),(R Z6652 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4172 u84 84),(R Z7594 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4260 u90 90),(R (R (R Z7645 u28 28) u85 85) u99 99),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5269,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5842 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6710,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4700 u56 56) u120 120),(R Z7849 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5392 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2297,Z6058,Z2297,Z2297⟩,⟨Z3388,(R Z6867 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z4862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5600,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6304 u80 80) u85 85),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3615,(R Z7156 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R Z621 u14 14),(R Z5149 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1791 u43 43),Z5733,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2729,Z6498,Z2729,Z2729⟩,⟨Z3859,(R Z7481 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4400,(R Z7716 u99 99),(R u65 Z30 65)⟩,⟨Z976,Z5293,Z976,Z976⟩,⟨Z2074,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R u62 Z3182 62),(R Z6749 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4762 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5413 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2351 62),(R Z6130 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨Z470,(R (R Z4891 u56 56) u120 120),Z470,Z470⟩,⟨(R u91 Z1585 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2585 u34 34),(R Z6348 u80 80),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z710 7),(R Z5178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1863,(R Z5752 u127 127),Z1863,Z1863⟩,⟨(R u126 Z2818 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7515 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R Z7757 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z5312 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),Z6795,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4788 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5534,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3509,(R Z6996 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u107 Z526 107),(R Z5068 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5685,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2633,Z6392,Z2633,Z2633⟩,⟨Z3733,(R Z7283 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z764,(R Z5200 u90 90),Z764,Z764⟩,⟨(R Z1921 u117 117),(R Z5778 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4035 u117 117),Z7566,(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4640 u56 56) u120 120),(R Z7821 u99 99),Z162⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5365 u90 90),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z6002 u99 99),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3337,(R Z6832 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),(R Z4834 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5566,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨Z3563,(R (R Z7075 u80 80) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R Z569 u28 28),(R Z5108 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u98 Z1753 98),Z5709,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩,⟨Z3778,(R Z7412 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5244 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1966,(R Z5824 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z6660 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7613 u99 99),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4292 u90 90),(R Z7675 u85 85),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z5273 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2030,(R Z5848 u117 117),Z2030,Z2030⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6727 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1177 u85 85),(R (R Z5396 u90 90) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2318,(R Z6076 u99 99),Z2318,Z2318⟩,⟨Z3415,Z6876,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),(R Z4867 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5614 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7167 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5156 u84 84) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1825,(R Z5737 u127 127),Z1825,Z1825⟩,⟨Z2741,Z6510,Z2741,Z2741⟩,⟨Z3863,Z7490,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R Z7727 u108 108),(R u65 Z34 65)⟩,⟨Z983,(R Z5297 u127 127),Z983,Z983⟩,⟨(R Z2080 u120 120),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6754 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4771,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5510,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),(R Z6144 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z6970,Z3447,Z3447⟩⟩,⟨⟨Z481,(R (R (R Z4898 u56 56) u117 117) u120 120),Z481,Z481⟩,⟨Z1606,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1606,Z1606⟩,⟨(R u98 Z2596 98),Z6358,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3692,(R Z7241 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5182 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5764 u117 117),Z1879,Z1879⟩,⟨Z2837,(R Z6552 u28 28),Z2837,Z2837⟩,⟨Z3886,Z7521,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4548,(R Z7762 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1082,(R Z5346 u90 90),Z1082,Z1082⟩,⟨Z2149,(R Z5972 u80 80),Z2149,Z2149⟩,⟨(R u126 Z3303 126),(R Z6802 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4793 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1368 91),(R Z5538 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2417,(R Z6194 u28 28),Z2417,Z2417⟩,⟨Z3519,(R Z7021 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5072 u84 84) u127 127),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5690 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2652,Z6406,Z2652,Z2652⟩,⟨Z3739,(R Z7305 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z779 u14 14),(R Z5206 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1926,(R Z5784 u117 117),Z1926,Z1926⟩,⟨(R u57 Z2944 57),(R Z6630 u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4046 u127 127),(R Z7584 u108 108),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4662 u56 56) u120 120),(R Z7825 u99 99),Z182⟩,⟨(R u7 Z1132 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z6012,Z2254,Z2254⟩,⟨Z3353,Z6838,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),Z4842,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1427 91),(R Z5571 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2472,Z6260,Z2472,Z2472⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨Z580,(R (R (R Z5112 u56 56) u84 84) u120 120),Z580,Z580⟩,⟨(R u98 Z1757 98),(R Z5713 u117 117),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2694,(R (R Z6456 u28 28) u85 85),Z2694,Z2694⟩,⟨Z3784,(R (R (R Z7427 u80 80) u85 85) u99 99),Z3784,Z3784⟩⟩,⟨⟨Z864,Z5251,Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6670,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4191 u90 90),Z7621,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u90 90),(R (R Z7690 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5285,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2052,(R Z5852 u127 127),Z2052,Z2052⟩,⟨Z3124,Z6735,Z3124,Z3124⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4721 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1196,(R (R Z5402 u90 90) u127 127),Z1196,Z1196⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨Z3425,(R Z6905 u85 85),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4880 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,(R Z5631 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2542 121),(R Z6326 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R (R Z7192 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5168 u84 84) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1835,(R Z5742 u127 127),Z1835,Z1835⟩,⟨(R u62 Z2777 62),(R Z6518 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,Z7499,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4486,(R Z7736 u28 28),(R u1 Z38 1)⟩,⟨(R Z994 u28 28),(R Z5302 u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2089 57),Z5890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R Z6779 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5517 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2382 126),Z6162,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R (R Z6978 u85 85) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),(R Z6364 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3710,(R (R Z7253 u28 28) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5188 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1895,Z5768,Z1895,Z1895⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6562 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3978 u84 84),(R Z7529 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4578 u56 56) u120 120),(R Z7768 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5353 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u34 34),Z5980,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3318,(R Z6808 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z334,Z4819,Z334,Z334⟩,⟨(R u91 Z1373 91),(R Z5547 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u107 Z2428 107),Z6212,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3528,Z7036,Z3528,Z3528⟩⟩,⟨⟨Z550,(R (R Z5081 u84 84) u90 90),Z550,Z550⟩,⟨(R u98 Z1740 98),(R (R Z5695 u56 56) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6414,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3758,(R Z7349 u108 108),Z3758,Z3758⟩⟩,⟨⟨Z811,Z5225,Z811,Z811⟩,⟨(R Z1949 u34 34),(R Z5788 u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2948 57),(R (R Z6640 u99 99) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4144 u84 84),(R (R Z7590 u28 28) u99 99),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4681 u56 56) u120 120),(R Z7832 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,Z6022,Z2258,Z2258⟩,⟨Z3373,(R Z6846 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),Z4847,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R (R Z5578 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2480 u64 64),(R Z6280 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3593,Z7102,Z3593,Z3593⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5128 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u98 Z1761 98),Z5725,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2713 u120 120),(R Z6476 u85 85),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3806,(R (R Z7448 u28 28) u80 80),Z3806,Z3806⟩⟩,⟨⟨Z879,Z5258,Z879,Z879⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6682,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4215,Z7626,Z4215,Z4215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4243 u56 56) u120 120),(R Z7634 u85 85),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6700 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4696 u117 117),(R Z7843 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2264 u43 43),(R Z6044 u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,(R Z6863 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4856 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6296 u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3611,Z7143,Z3611,Z3611⟩⟩,⟨⟨Z615,(R Z5142 u84 84),Z615,Z615⟩,⟨(R Z1787 u43 43),Z5730,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6492 u85 85),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3837,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4390,(R Z7713 u99 99),(R u65 Z27 65)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨Z2061,(R (R Z5859 u117 117) u127 127),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6744 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4751 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1207 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2345,(R Z6112 u80 80),Z2345,Z2345⟩,⟨Z3434,(R (R Z6939 u80 80) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4886 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1581,(R Z5642 u127 127),Z1581,Z1581⟩,⟨(R Z2581 u34 34),(R Z6340 u80 80),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3663,Z7204,Z3663,Z3663⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5174 u84 84) u117 117),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u98 Z1856 98),(R (R Z5749 u117 117) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2792 62),Z6530,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3878,(R Z7510 u85 85),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4504 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5309 u117 117) u127 127),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5954,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6788 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4782,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5528 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2391 126),Z6178,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z6988 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z522 91),(R Z5063 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1654 u94 94),(R Z5671 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3727,(R Z7275 u99 99),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z749 71),(R Z5196 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1918 u117 117),(R Z5773 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6584,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4018,(R Z7561 u108 108),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z141,Z4632,(R Z7787 u108 108),Z141⟩,⟨Z1121,(R Z5361 u90 90),Z1121,Z1121⟩,⟨(R u107 Z2228 107),(R Z5992 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),Z4827,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1384 91),(R Z5562 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2438 107),Z6232,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,(R Z7049 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z559,(R Z5104 u84 84),Z559,Z559⟩,⟨(R u98 Z1749 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2674,(R Z6434 u108 108),Z2674,Z2674⟩,⟨Z3764,(R Z7398 u80 80),Z3764,Z3764⟩⟩,⟨⟨(R u1 Z827 1),Z5239,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1961 98),Z5821,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2958 121),Z6654,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7595 u28 28),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4263 u90 90),(R (R Z7647 u28 28) u85 85),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z5270,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6721 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2304,(R Z6062 u28 28),Z2304,Z2304⟩,⟨Z3390,(R Z6868 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),Z4863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),Z5601,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2507,(R Z6306 u80 80),Z2507,Z2507⟩,⟨Z3616,(R Z7159 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z623 u14 14),(R Z5150 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1818,(R Z5734 u117 117),Z1818,Z1818⟩,⟨Z2735,Z6500,Z2735,Z2735⟩,⟨Z3860,(R (R Z7483 u80 80) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4405 u117 117),Z7721,(R u65 Z31 65)⟩,⟨Z977,(R Z5294 u117 117),Z977,Z977⟩,⟨(R Z2077 u120 120),(R (R Z5865 u117 117) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3189 62),Z6750,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),(R Z6132 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z6955 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z473 78),(R Z4893 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1590 91),(R Z5648 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2586 u34 34),Z6350,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3689,(R Z7220 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5179 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5761,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6544 u28 28) u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3882,Z7517,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4540 u117 117),(R (R Z7759 u28 28) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1077,(R (R Z5336 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R Z6796 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4789 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z5535,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,(R Z6188 u85 85),Z2404,Z2404⟩,⟨Z3512,(R (R Z6997 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5069 u84 84) u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1659,(R Z5686 u127 127),Z1659,Z1659⟩,⟨Z2635,Z6394,Z2635,Z2635⟩,⟨Z3735,Z7285,Z3735,Z3735⟩⟩,⟨⟨Z775,(R Z5201 u90 90),Z775,Z775⟩,⟨(R Z1922 u117 117),(R (R Z5780 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),Z6594,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4038 u56 56) u120 120),(R (R Z7568 u28 28) u85 85),(R (R Z4038 u56 56) u120 120),(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z163,Z4642,(R Z7822 u99 99),Z163⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5366 u90 90),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R Z6004 u99 99),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3341,Z6834,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4835 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5567,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2459,(R Z6248 u85 85),Z2459,Z2459⟩,⟨Z3564,(R Z7077 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z572 u28 28),(R Z5109 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u98 Z1754 98),Z5710,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2681,Z6444,Z2681,Z2681⟩,⟨Z3780,(R (R Z7413 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),Z5247,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1968 98),(R (R Z5825 u56 56) u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4182 u84 84),(R (R Z7614 u99 99) u108 108),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7676 u85 85),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5274 u56 56) u120 120),Z940,Z940⟩,⟨Z2041,(R (R Z5849 u117 117) u127 127),Z2041,Z2041⟩,⟨(R Z3119 u123 123),Z6731,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨Z3420,(R Z6879 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z427 65),Z4876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z5625,Z1557,Z1557⟩,⟨(R u57 Z2522 57),(R Z6316 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7168 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z632 78),(R Z5165 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨Z2744,Z6512,Z2744,Z2744⟩,⟨Z3864,(R Z7491 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R Z4419 u127 127),(R Z7728 u108 108),Z35⟩,⟨Z986,(R Z5299 u117 117),Z986,Z986⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3197 126),(R Z6757 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4772,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5513,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),Z6148,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R (R Z6972 u28 28) u85 85),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z484 78),(R Z4899 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1614,Z5653,Z1614,Z1614⟩,⟨(R u98 Z2598 98),Z6359,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3696,(R Z7244 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R (R Z5765 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2839,(R (R Z6554 u28 28) u108 108),Z2839,Z2839⟩,⟨Z3895,(R (R Z7524 u28 28) u99 99),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z88,Z4567,(R (R Z7763 u28 28) u108 108),Z88⟩,⟨Z1083,(R (R Z5348 u90 90) u117 117),Z1083,Z1083⟩,⟨(R Z2157 u34 34),Z5974,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3306 126),Z6804,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4795 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1369 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2423 u43 43),(R Z6196 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z7023 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z546,(R (R Z5075 u84 84) u90 90),Z546,Z546⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5691,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2660 u99 99) u123 123),Z6408,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3753,(R Z7322 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5207 u90 90) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1927,(R (R Z5785 u117 117) u127 127),Z1927,Z1927⟩,⟨(R u57 Z2945 57),(R Z6632 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4124 u84 84),Z7586,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4663 u56 56) u120 120),(R Z7826 u99 99),Z185⟩,⟨(R u7 Z1135 7),(R Z5371 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R Z6014 u108 108),Z2255,Z2255⟩,⟨Z3355,(R (R Z6841 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z364 71),Z4843,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1430 91),(R Z5573 u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2475 u64 64),(R Z6268 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩,⟨⟨Z586,(R (R Z5114 u84 84) u127 127),Z586,Z586⟩,⟨(R u98 Z1758 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2695,(R Z6460 u85 85),Z2695,Z2695⟩,⟨Z3801,(R (R Z7437 u80 80) u99 99),Z3801,Z3801⟩⟩,⟨⟨Z866,(R (R Z5255 u56 56) u120 120),Z866,Z866⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6672,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4192 u90 90),Z7622,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4311 u90 90) u127 127),(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z5286,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2053 u56 56),(R (R Z5854 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6737,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4722 u56 56) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1199,(R (R Z5404 u90 90) u117 117),Z1199,Z1199⟩,⟨Z2336,Z6094,Z2336,Z2336⟩,⟨Z3427,Z6915,Z3427,Z3427⟩⟩,⟨⟨Z436,(R Z4882 u127 127),Z436,Z436⟩,⟨(R Z1574 u27 27),(R Z5634 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z6328 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R (R Z7195 u80 80) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1836,(R (R Z5744 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u62 Z2780 62),(R Z6520 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3874,Z7500,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4488,(R (R Z7737 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R (R Z5304 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5898,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3202 126),(R Z6780 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4778,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),(R (R Z5518 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6164,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,(R Z6979 u85 85),Z3475,Z3475⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5057 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1637,Z5665,Z1637,Z1637⟩,⟨Z2608,Z6366,Z2608,Z2608⟩,⟨Z3712,(R Z7255 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6568 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3982,(R Z7530 u28 28),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4579 u56 56) u120 120),(R Z7777 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5355 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u34 34),(R Z5984 u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3319,(R Z6811 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),Z4821,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2429,Z6216,Z2429,Z2429⟩,⟨Z3530,(R Z7038 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z551,(R (R Z5082 u84 84) u90 90),Z551,Z551⟩,⟨(R u98 Z1741 98),Z5696,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3759,(R Z7357 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z814 1),Z5227,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u34 34),Z5817,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u121 Z2950 121),(R Z6642 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4146 u84 84),(R Z7591 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4682 u56 56) u120 120),Z7835,(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5376 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,Z6024,Z2259,Z2259⟩,⟨Z3375,(R Z6847 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z386 u80 80),(R Z4848 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1458,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1458,Z1458⟩,⟨Z2482,Z6284,Z2482,Z2482⟩,⟨Z3594,(R (R Z7114 u85 85) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z596 u108 108),(R Z5132 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 Z1762 98),Z5726,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6480 u85 85) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3823,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z882,Z5260,Z882,Z882⟩,⟨(R u7 Z1992 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6684,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4226,(R Z7627 u108 108),Z4226,Z4226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R (R Z7639 u85 85) u108 108),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5839 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4698 u56 56) u120 120),(R Z7844 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5390 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2267 u43 43),Z6046,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3385,(R Z6864 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R Z4858 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1472 u30 30),(R Z5594 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2504 u80 80),(R Z6298 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3613,(R Z7153 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z618,(R (R (R Z5145 u56 56) u84 84) u120 120),Z618,Z618⟩,⟨Z1788,(R Z5731 u127 127),Z1788,Z1788⟩,⟨Z2722,(R Z6494 u28 28),Z2722,Z2722⟩,⟨Z3854,(R (R Z7472 u80 80) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4392,(R (R Z7714 u99 99) u108 108),(R u65 Z28 65)⟩,⟨Z973,(R Z5291 u127 127),Z973,Z973⟩,⟨Z2067,(R (R Z5860 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6745,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4752 u84 84) u90 90),Z296,Z296⟩,⟨Z1210,(R (R Z5411 u90 90) u127 127),Z1210,Z1210⟩,⟨Z2346,Z6114,Z2346,Z2346⟩,⟨Z3437,(R Z6940 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z462 u14 14),Z4887,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1582,(R (R Z5644 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2582,(R Z6342 u80 80),Z2582,Z2582⟩,⟨Z3665,(R Z7211 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z705,(R (R (R Z5175 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨(R u98 Z1857 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u126 Z2815 126),Z6532,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,(R Z7512 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4524,(R (R Z7753 u28 28) u99 99),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1047,(R (R Z5310 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5958,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3230,(R (R Z6789 u80 80) u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z324 71),(R Z4783 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5529 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6180,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3501,Z6990,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z523 107),(R Z5066 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5680,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2630,(R Z6386 u108 108),Z2630,Z2630⟩,⟨Z3729,(R Z7276 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z751 71),(R Z5197 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R Z5775 u117 117),Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R Z6586 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4022,(R Z7562 u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z160,(R Z4636 u117 117),Z7789,Z160⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5362 u90 90) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z5994,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3331,(R (R Z6819 u28 28) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z340 7),Z4831,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5563 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2440 107),(R Z6236 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3548,Z7051,Z3548,Z3548⟩⟩,⟨⟨Z561,(R Z5105 u84 84),Z561,Z561⟩,⟨(R u98 Z1750 98),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2675,(R Z6436 u108 108),Z2675,Z2675⟩,⟨Z3775,(R Z7400 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1962 98),(R Z5822 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2959 121),Z6656,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7596 u28 28),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4264 u90 90),(R (R Z7650 u28 28) u85 85),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5271,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6724 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3412,(R Z6870 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4865 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5602,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6308 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z7163 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z625,(R Z5151 u84 84),Z625,Z625⟩,⟨Z1823,(R (R Z5735 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2738,(R Z6506 u99 99),Z2738,Z2738⟩,⟨Z3861,(R (R Z7484 u80 80) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u117 117),(R Z7723 u108 108),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5295 u56 56) u120 120),Z980,Z980⟩,⟨Z2078,(R (R Z5866 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u62 Z3191 62),Z6751,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4767 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6136,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z6957,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4895 u56 56) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 Z1591 91),(R (R Z5649 u117 117) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2589 98),Z6352,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3690,(R Z7223 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨Z2825,(R Z6548 u28 28),Z2825,Z2825⟩,⟨Z3883,(R Z7518 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4542 u56 56) u120 120),(R Z7760 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z6799 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4791 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1313 u30 30),Z5536,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2409,Z6190,Z2409,Z2409⟩,⟨Z3515,(R Z6999 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u1 Z1672 1),Z5688,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6398,Z2643,Z2643⟩,⟨Z3737,(R Z7287 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z776,(R (R Z5204 u90 90) u117 117),Z776,Z776⟩,⟨(R Z1923 u117 117),(R Z5782 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),Z6596,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4039 u56 56) u120 120),(R Z7578 u28 28),(R (R Z4039 u56 56) u120 120),(R (R Z4039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z164,Z4644,(R (R Z7823 u99 99) u108 108),Z164⟩,⟨(R Z1128 u94 94),(R Z5367 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),Z6006,(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3351,(R Z6835 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),Z4839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5568 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,⟨Z3566,(R (R Z7078 u80 80) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z574,(R Z5110 u84 84),Z574,Z574⟩,⟨(R u98 Z1755 98),Z5711,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2682,Z6448,Z2682,Z2682⟩,⟨Z3782,(R (R Z7416 u80 80) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z853 65),Z5248,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1974,(R Z5827 u127 127),Z1974,Z1974⟩,⟨(R u121 Z2963 121),Z6666,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7615 u99 99),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7683 u85 85) u108 108),(R u65 Z19 65)⟩,⟨(R Z941 u27 27),Z5275,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2043,(R (R Z5850 u56 56) u120 120),Z2043,Z2043⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6733 u80 80),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z270,(R Z4716 u117 117),Z270,Z270⟩,⟨Z1187,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1187,Z1187⟩,⟨Z2320,Z6080,Z2320,Z2320⟩,⟨Z3422,(R Z6880 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),Z4877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1562,(R Z5628 u117 117),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R (R Z6322 u80 80) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7169 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z635 78),(R Z5166 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1827,(R Z5739 u117 117),Z1827,Z1827⟩,⟨Z2745,Z6514,Z2745,Z2745⟩,⟨Z3866,(R Z7494 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R Z7729 u108 108),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5300 u56 56) u120 120),Z989,Z989⟩,⟨(R Z2082 u120 120),(R (R Z5871 u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3198 126),Z6759,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4773,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5514,Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z6152,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z6973 u85 85),Z3470,Z3470⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4900 u117 117) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5660 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2599,Z6360,Z2599,Z2599⟩,⟨Z3707,Z7246,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5186 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,Z5766,Z1888,Z1888⟩,⟨Z2840,(R (R Z6556 u28 28) u108 108),Z2840,Z2840⟩,⟨Z3923,(R Z7526 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4576 u117 117),(R (R Z7764 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨Z2159,Z5976,Z2159,Z2159⟩,⟨(R (R Z3315 u120 120) u127 127),Z6805,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1370 91),Z5544,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2425,Z6200,Z2425,Z2425⟩,⟨Z3522,(R Z7031 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z547,(R (R Z5078 u84 84) u90 90),Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z5692 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u123 123),(R Z6410 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3754,(R Z7341 u85 85),Z3754,Z3754⟩⟩,⟨⟨(R Z782 u14 14),Z5222,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1928,(R (R Z5786 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z6636 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7587,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4666,(R (R Z7827 u99 99) u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R Z6016 u108 108),Z2256,Z2256⟩,⟨Z3357,(R Z6843 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z366 71),(R Z4845 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,(R (R Z5574 u56 56) u120 120),Z1439,Z1439⟩,⟨(R Z2477 u64 64),Z6272,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,Z7090,Z3589,Z3589⟩⟩,⟨⟨(R Z593 u80 80),(R Z5121 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u98 Z1759 98),Z5715,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2700,(R (R Z6468 u85 85) u99 99),Z2700,Z2700⟩,⟨Z3803,(R Z7442 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z875,Z5256,Z875,Z875⟩,⟨(R u7 Z1986 7),(R Z5831 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6674 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4199,(R Z7623 u108 108),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4312 u90 90) u127 127),(R (R Z7693 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z5287,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),(R Z5856 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z289,(R (R Z4723 u56 56) u120 120),Z289,Z289⟩,⟨Z1203,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨Z2339,Z6098,Z2339,Z2339⟩,⟨Z3428,(R Z6920 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z440,Z4883,Z440,Z440⟩,⟨Z1577,(R (R Z5635 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u121 Z2548 121),(R Z6332 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7197 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5170 u84 84),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1837,(R Z5746 u127 127),Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6524,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,(R (R Z7502 u28 28) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4501 u56 56) u120 120),(R Z7739 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R Z5306 u127 127),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5918,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),(R Z6782 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4779,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5520 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2386 126),Z6168,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R Z6980 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5059 u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1641,(R Z5668 u117 117),Z1641,Z1641⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3713,Z7263,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R Z5770 u117 117),Z1898,Z1898⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6574 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3983,(R Z7550 u99 99),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4584,(R (R Z7778 u99 99) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5356 u90 90),Z1114,Z1114⟩,⟨(R u98 Z2171 98),Z5986,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),(R Z4822 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1378 91),(R Z5550 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2431,(R Z6220 u108 108),Z2431,Z2431⟩,⟨Z3531,Z7040,Z3531,Z3531⟩⟩,⟨⟨Z553,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z553,Z553⟩,⟨(R u98 Z1743 98),(R (R Z5699 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2668,(R Z6424 u99 99),Z2668,Z2668⟩,⟨Z3760,(R Z7360 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z817 1),Z5229,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1951 98),Z5818,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2951 121),(R Z6644 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4162 u84 84),(R Z7592 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4683 u56 56) u120 120),(R Z7837 u108 108),(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,Z6026,Z2260,Z2260⟩,⟨Z3378,(R Z6849 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z387,Z4852,Z387,Z387⟩,⟨Z1461,(R Z5582 u117 117),Z1461,Z1461⟩,⟨Z2488,Z6288,Z2488,Z2488⟩,⟨Z3595,Z7126,Z3595,Z3595⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u98 Z1763 98),Z5727,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6484 u85 85),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3830,(R (R Z7451 u28 28) u80 80),Z3830,Z3830⟩⟩,⟨⟨Z887,Z5261,Z887,Z887⟩,⟨(R u7 Z1993 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6688,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4227,(R Z7628 u108 108),Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u127 127),(R Z7641 u85 85),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5267 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3092 u64 64),Z6708,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4699 u56 56) u120 120),Z7848,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5391 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R Z6056 u85 85),Z2295,Z2295⟩,⟨Z3386,(R (R Z6865 u99 99) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),Z4861,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1485,(R (R Z5595 u56 56) u120 120),Z1485,Z1485⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6300 u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3614,(R (R Z7154 u99 99) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z620 u14 14),(R Z5146 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1790 u43 43),Z5732,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2723,(R Z6496 u28 28),Z2723,Z2723⟩,⟨Z3858,(R (R Z7479 u80 80) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4393,(R Z7715 u99 99),(R u65 Z29 65)⟩,⟨Z974,Z5292,Z974,Z974⟩,⟨Z2071,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2071,Z2071⟩,⟨(R u62 Z3181 62),Z6746,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4761 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1222,Z1222⟩,⟨Z2348,(R Z6124 u85 85),Z2348,Z2348⟩,⟨Z3439,(R Z6944 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z467 78),(R Z4890 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1584 91),(R Z5646 u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2584 u34 34),(R Z6344 u80 80),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3675,Z7216,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5177 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1860 98),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u126 Z2816 126),(R Z6536 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,Z7513,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4526,(R Z7754 u28 28),(R u65 Z66 65)⟩,⟨Z1049,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5960,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R Z4787 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5532,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6182,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,(R (R Z6994 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z525 91),(R Z5067 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5684 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2632,Z6390,Z2632,Z2632⟩,⟨Z3732,Z7281,Z3732,Z3732⟩⟩,⟨⟨(R Z754 u80 80),(R Z5198 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1920 u117 117),(R (R Z5776 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6588 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4024,(R Z7563 u108 108),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4639 u56 56) u120 120),(R Z7792 u108 108),Z161⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5363 u90 90),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5996,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3333,(R Z6829 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),Z4832,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5565 u127 127),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2451 u127 127),Z6240,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3550,(R (R Z7072 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z564,(R Z5107 u84 84),Z564,Z564⟩,⟨(R u98 Z1752 98),(R Z5707 u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2676,Z6440,Z2676,Z2676⟩,⟨Z3776,(R (R Z7404 u80 80) u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z845 65),(R Z5243 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1963 98),Z5823,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2960 121),(R Z6658 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7612 u99 99),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u90 90),(R (R Z7671 u85 85) u99 99),(R u1 Z16 1)⟩,⟨Z917,Z5272,Z917,Z917⟩,⟨(R u71 Z2023 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z6725,Z3115,Z3115⟩⟩,⟨⟨Z247,(R (R (R Z4710 u56 56) u117 117) u120 120),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2316,(R Z6074 u99 99),Z2316,Z2316⟩,⟨Z3413,(R Z6874 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),Z4866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5605 u56 56) u120 120),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u57 Z2512 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,Z7165,Z3618,Z3618⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨Z2740,(R Z6508 u99 99),Z2740,Z2740⟩,⟨Z3862,(R Z7488 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4411 u56 56) u120 120),Z7725,(R u65 Z33 65)⟩,⟨Z982,Z5296,Z982,Z982⟩,⟨(R Z2079 u120 120),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6753,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4768 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2360 62),(R Z6142 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z479 78),(R Z4897 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1603 u127 127),(R (R Z5650 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u98 Z2592 98),(R Z6356 u85 85),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3691,(R Z7236 u85 85),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z716 7),(R Z5181 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,Z5763,Z1876,Z1876⟩,⟨Z2836,(R Z6550 u28 28),Z2836,Z2836⟩,⟨Z3885,Z7520,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4543 u56 56) u120 120),(R Z7761 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1080,(R Z5344 u90 90),Z1080,Z1080⟩,⟨Z2140,(R Z5970 u80 80),Z2140,Z2140⟩,⟨(R u126 Z3302 126),Z6801,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4792 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5537,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2415,Z6192,Z2415,Z2415⟩,⟨Z3517,(R Z7020 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5071 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5689 u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2646,(R Z6404 u85 85),Z2646,Z2646⟩,⟨Z3738,(R Z7288 u108 108),Z3738,Z3738⟩⟩,⟨⟨Z777,(R (R (R Z5205 u56 56) u90 90) u120 120),Z777,Z777⟩,⟨Z1924,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2943 57),Z6600,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4042,(R Z7581 u99 99),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z166,(R Z4646 u127 127),(R Z7824 u99 99),Z166⟩,⟨Z1129,(R (R Z5369 u90 90) u117 117),Z1129,Z1129⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),Z4841,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1426 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2463,(R Z6256 u28 28),Z2463,Z2463⟩,⟨Z3568,(R Z7080 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z575,(R (R Z5111 u84 84) u117 117),Z575,Z575⟩,⟨(R u98 Z1756 98),Z5712,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2686,(R Z6452 u85 85),Z2686,Z2686⟩,⟨Z3783,(R (R Z7419 u80 80) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R Z859 u85 85),Z5250,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1977,(R Z5828 u117 117),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u123 123),Z6668,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R (R Z4187 u84 84) u127 127),(R Z7616 u99 99),(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R Z5276 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2045,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2045,Z2045⟩,⟨(R (R Z3121 u108 108) u123 123),Z6734,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4718 u117 117) u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1193,(R Z5401 u90 90),Z1193,Z1193⟩,⟨Z2332,Z6084,Z2332,Z2332⟩,⟨Z3424,Z6883,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R Z4879 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1563,(R (R Z5629 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u121 Z2541 121),(R (R Z6324 u80 80) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z7172,Z3644,Z3644⟩⟩,⟨⟨Z651,(R Z5167 u84 84),Z651,Z651⟩,⟨Z1828,(R (R Z5740 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2772,Z6516,Z2772,Z2772⟩,⟨Z3868,(R Z7497 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4459 u56 56) u120 120),Z7732,(R u1 Z37 1)⟩,⟨(R Z992 u28 28),Z5301,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2083,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z6760 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4774,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z5516,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R Z6156 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z6976 u85 85),Z3471,Z3471⟩⟩,⟨⟨Z493,(R (R Z4901 u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5662 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),(R Z6362 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3708,(R Z7252 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R Z5767 u127 127),Z1893,Z1893⟩,⟨Z2842,(R Z6560 u28 28),Z2842,Z2842⟩,⟨(R (R Z3963 u56 56) u120 120),(R (R Z7527 u28 28) u108 108),(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4577 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5352 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2160 u34 34),Z5978,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3317,Z6807,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),Z4816,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1372 91),Z5545,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2427 u43 43),(R Z6208 u99 99),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3524,(R Z7032 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z548,(R (R Z5080 u84 84) u90 90),Z548,Z548⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z6412 u28 28),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3756,(R Z7343 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z783,Z5224,Z783,Z783⟩,⟨(R Z1945 u34 34),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2947 57),(R (R Z6638 u99 99) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4139 u84 84),(R Z7588 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨Z189,(R Z4680 u117 117),(R (R Z7828 u99 99) u108 108),Z189⟩,⟨(R u7 Z1139 7),(R Z5374 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,Z6020,Z2257,Z2257⟩,⟨Z3372,(R (R Z6844 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4846 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5577 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2478 u64 64),Z6276,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u98 Z1760 98),(R Z5716 u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2706,(R Z6472 u85 85),Z2706,Z2706⟩,⟨Z3805,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3805,Z3805⟩⟩,⟨⟨Z877,(R Z5257 u127 127),Z877,Z877⟩,⟨(R u7 Z1987 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6680,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4203,Z7625,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4371,(R Z7695 u28 28),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R Z5288 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2057,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6741 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4724 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1205 u56 56),(R Z5406 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2342,Z6104,Z2342,Z2342⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨Z456,Z4884,Z456,Z456⟩,⟨(R Z1579 u27 27),(R Z5639 u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2556 u117 117),(R (R Z6334 u80 80) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R (R Z7198 u80 80) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5171 u84 84) u127 127),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1838,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1838,Z1838⟩,⟨(R u62 Z2789 62),Z6526,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3876,(R Z7503 u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4502 u56 56) u120 120),(R (R Z7749 u28 28) u99 99),(R u65 Z62 65)⟩,⟨Z1038,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z5926 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4780 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5522,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2388 126),Z6172,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,(R Z6982 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5060 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1650,(R (R Z5669 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2619,(R Z6374 u99 99),Z2619,Z2619⟩,⟨Z3715,(R Z7273 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R Z5194 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R (R Z5771 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6576 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4004,(R Z7553 u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4624,(R Z7780 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z5359 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u98 Z2180 98),Z5988,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3325,(R Z6814 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4823 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),Z5559,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2432 107),Z6224,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3534,Z7042,Z3534,Z3534⟩⟩,⟨⟨Z555,(R (R Z5086 u84 84) u90 90),Z555,Z555⟩,⟨(R u98 Z1744 98),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2669,Z6428,Z2669,Z2669⟩,⟨Z3762,(R Z7381 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),(R Z5231 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z5819 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z6646 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4168 u84 84),(R (R Z7593 u28 28) u108 108),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4684 u56 56) u120 120),(R Z7838 u108 108),Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z6028,Z2261,Z2261⟩,⟨Z3380,Z6851,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z389 1),Z4853,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R (R Z5583 u117 117) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u108 108),Z6292,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3596,(R Z7132 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5140 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u98 Z1764 98),(R Z5728 u117 117),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2716 u84 84),(R Z6486 u85 85),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3833,(R (R Z7457 u80 80) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z897,Z5262,Z897,Z897⟩,⟨(R u7 Z1995 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6694 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4230,Z7632,Z4230,Z4230⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37234 ok37234)
