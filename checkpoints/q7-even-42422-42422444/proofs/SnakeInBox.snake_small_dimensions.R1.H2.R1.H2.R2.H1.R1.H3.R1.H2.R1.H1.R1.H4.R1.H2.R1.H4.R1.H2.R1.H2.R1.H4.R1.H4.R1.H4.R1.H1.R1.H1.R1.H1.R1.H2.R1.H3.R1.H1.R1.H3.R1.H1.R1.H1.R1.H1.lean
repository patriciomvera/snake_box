import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28003 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112161729380396) (lf 155653) (lf 155653)) (node (lf 11068532859376786292772) (lf 1103492968776024076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 855785094336987158) (lf 14698586323) (lf 14698586323)) (lf 2056381)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 7986470935) (lf 1130525562998865952) (lf 7986470935) (lf 7986470935)) (node (lf 120410684874907) (lf 104459510792254) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 48929945346057) (lf 8412697176895033917484) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171377) (lf 1130514568956166192) (lf 106115557171377) (lf 106115557171377)) (lf 59930430971973) (lf 3195205)) (node (node (lf 10625756967207516225552) (lf 8412724220483030745172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 101164197134344) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055) (lf 3473789))) (node (node (node (lf 1409359877) (lf 136351925076026) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 134700107366420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 855785095008075808) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884563640414)) (node (node (lf 1187981) (lf 126456722931776) (lf 1187981) (lf 1187981)) (node (lf 105016045559979) (lf 134701180829732) (lf 105016045559979) (lf 105016045559979)) (lf 15101305037) (lf 3244315)) (node (node (lf 720660063086346376) (lf 8265042167208377647162) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5570650179) (lf 1130514569895690302) (lf 5570650179) (lf 5570650179)) (lf 61029808365607) (lf 3178841)) (node (node (lf 2886000675) (lf 9150612004428334268512) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 136352864600136) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 137998776467478) (lf 12819243183) (lf 12819243183)) (node (lf 16510501014) (lf 855785095410728998) (lf 16510501014) (lf 16510501014)) (lf 2105593)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 1130507971215212582) (lf 69823350956091) (lf 69823350956091)) (lf 14967070879) (lf 3244331)) (node (node (lf 119857371898002) (lf 8265096213702441074752) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907571876035) (lf 16442523718) (lf 125907571876035) (lf 125907571876035)) (lf 66527500738633) (lf 3391845)) (node (node (lf 125905692565667) (lf 134702523547656) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 765688908372852748) (lf 121509793800333) (lf 121509793800333)) (lf 2007253) (lf 8264916047727113371672))) (node (node (node (lf 1206988890464952324) (lf 125358956118106) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 106114751783085) (lf 1130534358689366042) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 104465953243198) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 7084387488397454164012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9371810785588751483038) (lf 138001058709546) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101321377) (lf 3408183)) (node (node (lf 10805829783) (lf 9371954905720602493000) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 134706147213416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 892973) (lf 3391859)) (node (node (lf 3959791659) (lf 1130488178260787212) (lf 3959791659) (lf 3959791659)) (node (lf 15101190345) (lf 101165002588180) (lf 15101190345) (lf 15101190345)) (lf 206716307161192) (lf 9372062965723380514840)))) (node (node (node (node (lf 548883) (lf 125355869110316) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 134699570495500) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 855766398478565398) (lf 1728707) (lf 1728707)) (lf 2105533)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 170432221462550) (lf 1130534359092019232) (lf 170432221462550) (lf 170432221462550)) (node (lf 9224371956382669815962) (lf 107758045675588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195157)) (node (node (lf 48930482233353) (lf 9150593961442522431532) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197695665) (lf 1130534360165761072) (lf 141300197695665) (lf 141300197695665)) (lf 13134568226422340206628) (lf 3211591)) (node (node (lf 123708011454623) (lf 8486529211176512684116) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 882780298453483528) (lf 1663051) (lf 1663051)) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1130491477466808342) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 101165808025632) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388959)) (node (node (lf 11879587985) (lf 119860189937736) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 134701180977188) (lf 105015911211163) (lf 105015911211163)) (lf 69825498701915) (lf 3211553)) (node (node (lf 828750302635262088) (lf 9371864826031473524794) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235326147) (lf 1130534361105285182) (lf 15235326147) (lf 15235326147)) (lf 108203214782563847118798886) (lf 3440987)) (node (node (lf 15235063971) (lf 1130480481410842632) (lf 15235063971) (lf 15235063971)) (node (lf 51132458639373) (lf 7231790286609372577804) (lf 51132458639373) (lf 51132458639373)) (lf 2023651) (lf 139648178307096))) (node (node (node (lf 1188963496839159812) (lf 123158993305676) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 16040452267) (lf 1130494776270176282) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 101166210547750) (lf 66526963769429) (lf 66526963769429)) (lf 2105537)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 1103492970520854566) (lf 8523341883) (lf 8523341883)) (lf 9371954918371161129118) (lf 3522861)) (node (node (lf 1302559) (lf 9371900858127027437632) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 138002265997386) (lf 125907840344261) (lf 125907840344261)) (lf 7449976875) (lf 3309929)) (node (node (lf 1026915284114751620) (lf 1130511267736879112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 101164465848332) (lf 6375989323) (lf 6375989323)) (lf 991351) (lf 9150449835259330035736))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 1103475377931894816) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 107764488273988) (lf 51133398212635) (lf 51133398212635)) (lf 3227913)) (node (node (lf 1252017190694215698) (lf 7822320301741961707564) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 35738356162593) (lf 138000118366250) (lf 35738356162593) (lf 35738356162593)) (lf 1859683) (lf 3391803)) (node (node (lf 12819095707) (lf 8486457149184428113996) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558448218178) (lf 828743704423596040) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1941733) (lf 3408249)) (node (node (lf 837765199746654370) (lf 1130493675819008012) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1679561) (lf 81370840498196) (lf 1679561) (lf 1679561)) (lf 1153058410315284664) (lf 1638472)))) (node (node (node (node (lf 1335429) (lf 105565599039546) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1130485979774369812) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 101165405241370) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 2214731789) (lf 109963645616186) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261784) (lf 1130496975964553252) (lf 136352328261784) (lf 136352328261784)) (lf 6241869901) (lf 3162391)) (node (node (lf 88520954929289) (lf 7822284280641524072506) (lf 88520954929289) (lf 88520954929289)) (node (lf 9445602264933595480224) (lf 16443179078) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1099008066820260004) (lf 3342663)) (node (node (lf 1008894837821472912) (lf 9372062998708729348180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12175256455500821782594) (lf 74773770584072) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2105521) (lf 1245208))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1130500273559961622) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 909815091565248544) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099734106302)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 1103512761596231716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 12913288357382577569822) (lf 3195173)) (node (node (lf 1270064574955216914) (lf 9371972912422530613306) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1613893) (lf 134703328591940) (lf 1613893) (lf 1613893)) (lf 1108016365720846502) (lf 3277151)) (node (node (lf 12013887651) (lf 1130491476527284232) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 8191020978444014092300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056403) (lf 116558433779736))) (node (node (node (lf 1188989885655154697) (lf 139651667968076) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8781505959783715651750) (lf 138001058578458) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865689) (lf 855785095679164458) (lf 66526426865689) (lf 66526426865689)) (lf 3227907)) (node (node (lf 5704425491) (lf 126458870415456) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117051) (lf 1130525563401519142) (lf 140200686117051) (lf 140200686117051)) (lf 53332690018337) (lf 3260721)) (node (node (lf 6375612447) (lf 9371972915721065496640) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 138002266128458) (lf 125908377247941) (lf 125908377247941)) (lf 7449698347) (lf 3441003)) (node (node (lf 1324114368627269666) (lf 134699301928968) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449862223) (lf 828750302298767380) (lf 7449862223) (lf 7449862223)) (lf 17114800375) (lf 9150485864056349065240))) (node (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824099) (lf 138001058627616) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287955625001034) (lf 130854232637510) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178765)) (node (node (lf 10671546515) (lf 8265060173910305767468) (lf 10671546515) (lf 10671546515)) (node (lf 175926222913568) (lf 1130525563669954602) (lf 175926222913568) (lf 175926222913568)) (lf 15504023779) (lf 3277119)) (node (node (lf 14966841503) (lf 8486529206778466173004) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 675614716802023432) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 3506553)) (node (node (lf 102266259726498) (lf 1130496974353940492) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101141137) (lf 828750302432985110) (lf 15101141137) (lf 15101141137)) (lf 2089211) (lf 1835104)))) (node (node (node (node (lf 1597603) (lf 119859250413626) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 134702523645972) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995624981) (lf 828753601639006240) (lf 51132995624981) (lf 51132995624981)) (lf 2089087)) (node (node (lf 3288604689) (lf 136351925076026) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1103486373316771876) (lf 1531963) (lf 1531963)) (lf 15101305051) (lf 3293463)) (node (node (lf 101715631349909) (lf 8486367067296275890234) (lf 101715631349909) (lf 101715631349909)) (node (lf 4765294659) (lf 138003608961118) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3277139)) (node (node (lf 1008911880453030032) (lf 9150612001129799385178) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 113263389532354) (lf 5682263784414951669772) (lf 113263389532354) (lf 113263389532354)) (lf 811091) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1130511268676403222) (lf 7449468967) (lf 7449468967)) (node (lf 16577716375) (lf 999889283538681892) (lf 16577716375) (lf 16577716375)) (lf 17249067257)) (node (node (lf 5570256915) (lf 136353133035596) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 1130500274633703462) (lf 12953559213) (lf 12953559213)) (lf 15101321375) (lf 3309863)) (node (node (lf 120407194820755) (lf 8265042170506912530496) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 138002265882694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108016365720846502) (lf 3408225)) (node (node (lf 3020202019) (lf 1130494775062216712) (lf 3020202019) (lf 3020202019)) (node (lf 121509793849485) (lf 828750301761896460) (lf 121509793849485) (lf 121509793849485)) (lf 1728691) (lf 126454038577176))) (node (node (node (lf 109960827576452) (lf 126458065109076) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 1130514567479771162) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 999892582073565226) (lf 66526426767385) (lf 66526426767385)) (lf 3318163)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866527) (lf 1130534359494672422) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401457348640) (lf 3424565)) (node (node (lf 4228112407) (lf 9150539933640156676168) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 16845176920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1630363544824922154) (lf 3285391)) (node (node (lf 15436464295) (lf 1130534357481406472) (lf 15436464295) (lf 15436464295)) (node (lf 14966972619) (lf 828753600833699860) (lf 14966972619) (lf 14966972619)) (lf 2089207) (lf 9150539907251877609496))) (node (node (node (lf 385055) (lf 139653412798566) (lf 385055) (lf 385055)) (node (lf 2523156) (lf 137999447277600) (lf 2523156) (lf 2523156)) (node (lf 121510733373595) (lf 12348883032) (lf 121510733373595) (lf 121510733373595)) (lf 3293453)) (node (node (lf 13745439023113) (lf 8412670155297269645356) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 1103486374122078256) (lf 106115691389089) (lf 106115691389089)) (lf 15504007331) (lf 3440961)) (node (node (lf 53330676293657) (lf 8412697198885266473044) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 828753600028393480) (lf 48933166964745) (lf 48933166964745)) (lf 8523735119) (lf 3375485)) (node (node (lf 24741897609229) (lf 1130507969470382092) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 828753600967917590) (lf 1728595) (lf 1728595)) (lf 25502253148) (lf 2080894))))) (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (node (lf 11068532857727317475340) (lf 1130514566540247052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 909828289865531414) (lf 14295916739) (lf 14295916739)) (lf 2105589)) (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 7986274327) (lf 134700912672800) (lf 7986274327) (lf 7986274327)) (node (lf 9224371956933029675210) (lf 909831584239665214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 18143619751945) (lf 8486484153190006341676) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171361) (lf 134701986283568) (lf 106115557171361) (lf 106115557171361)) (lf 57731139018789) (lf 3227973)) (node (node (lf 87046201075363972919787536) (lf 8486511196778003169364) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745161) (lf 101164197281800) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023) (lf 3506557))) (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 137998642249748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 882806692772347936) (lf 51132995510293) (lf 51132995510293)) (lf 1720444884563640382)) (node (node (lf 10805715081) (lf 136352327729216) (lf 10805715081) (lf 10805715081)) (node (lf 105016045559963) (lf 137999715713060) (lf 105016045559963) (lf 105016045559963)) (lf 14832804045) (lf 3277083)) (node (node (lf 828750302635278484) (lf 8486403096093294919738) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6644392003) (lf 138001460691006) (lf 6644392003) (lf 6644392003)) (lf 65428391780391) (lf 3277145)) (node (node (lf 11208532131) (lf 9372063005305799114848) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 6493920523659648335884) (lf 42336231399437) (lf 42336231399437)) (lf 2007251) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1130534358420930582) (lf 16040468655) (lf 16040468655)) (node (lf 16510599318) (lf 882806693175001126) (lf 16510599318) (lf 16510599318)) (lf 17249018081)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (node (lf 8523358271) (lf 1130511269750145062) (lf 8523358271) (lf 8523358271)) (lf 140202699612319) (lf 3260715)) (node (node (lf 119859250970779) (lf 8412670166292385923136) (lf 119859250970779) (lf 119859250970779)) (node (lf 117111747289283) (lf 16845176902) (lf 117111747289283) (lf 117111747289283)) (lf 1621353597059760200) (lf 3424613)) (node (node (lf 125905692565637) (lf 1103486371437723656) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854107422429315212) (lf 792710506137124876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543) (lf 9150359763266782461976))) (node (node (node (lf 1207006482650996740) (lf 126458467762266) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11879702701) (lf 1103472079396962336) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 909831590682116158) (lf 52233044189211) (lf 52233044189211)) (lf 3383707)) (node (node (lf 116558232961156) (lf 7379535393577343860780) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287591070) (lf 1130507971483648042) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15101304993) (lf 3424567)) (node (node (lf 12819112095) (lf 9150611991234194735176) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 138004682096744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7315693645) (lf 3424627)) (node (node (lf 10994520702001000833058) (lf 1103469879031496716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1695945) (lf 101165002719252) (lf 1695945) (lf 1695945)) (lf 206716307161176) (lf 1409068)))) (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 137998105378828) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 909809594007109654) (lf 1728659) (lf 1728659)) (lf 2007277)) (node (node (lf 113261375897744) (lf 136350985551916) (lf 113261375897744) (lf 113261375897744)) (node (lf 136902151184537) (lf 1103473179177041956) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 107759119417412) (lf 1810525) (lf 1810525)) (lf 3227925)) (node (node (lf 88520954929301) (lf 9150611975841031946284) (lf 88520954929301) (lf 88520954929301)) (node (lf 7121298999747529801888) (lf 134702926594110) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13134568224772871192612) (lf 3227975)) (node (node (lf 106113677861009) (lf 9150611997831264501844) (lf 106113677861009) (lf 106113677861009)) (node (lf 6107537483) (lf 882780299661443080) (lf 6107537483) (lf 6107537483)) (lf 1144045712428351662) (lf 3408255))) (node (node (node (lf 4630618117) (lf 119859653066816) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1130493676490096662) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 855771896036704288) (lf 121510330671253) (lf 121510330671253)) (lf 140204310257855)) (node (node (lf 1319057) (lf 123158724870216) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029098) (lf 1103503965503078436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 69825364451407) (lf 3244321)) (node (node (lf 1269787) (lf 8486484160886587736122) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 134703328313412) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3490139)) (node (node (lf 11476983971) (lf 1103463281693196296) (lf 11476983971) (lf 11476983971)) (node (lf 59928551661581) (lf 666609715362562060) (lf 59928551661581) (lf 59928551661581)) (lf 2023635) (lf 94568200896536))) (node (node (node (lf 9740205143287027277828) (lf 125358016593996) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12819226791) (lf 1130496975293464602) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 999900283486847014) (lf 53332287332377) (lf 53332287332377)) (lf 17248821441)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608856825886) (lf 1130514568285077542) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1843297) (lf 3178801)) (node (node (lf 2214846491) (lf 9150566950839874437184) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 1103503968053215306) (lf 125908377215173) (lf 125908377215173)) (lf 7315677227) (lf 3342697)) (node (node (lf 125355399856260) (lf 134699301781512) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 855760900920426508) (lf 7449731147) (lf 7449731147)) (lf 8523800679) (lf 9371810764144247308312))) (node (node (node (lf 112711552868493) (lf 126458870415456) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 1130496975696117792) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 107764488405060) (lf 52232909905947) (lf 52232909905947)) (lf 3260681)) (node (node (lf 87421443301523) (lf 8265042159511796252716) (lf 87421443301523) (lf 87421443301523)) (node (lf 1441187619047604256) (lf 1103492970789290026) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6913040483) (lf 3440955)) (node (node (lf 14966579355) (lf 9371900864724097204300) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850879559) (lf 7453151213295266594824) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1941709) (lf 3424633)) (node (node (lf 95669055742114) (lf 1103473177566429196) (lf 95669055742114) (lf 95669055742114)) (node (lf 1843405) (lf 1071938082557460500) (lf 1843405) (lf 1843405)) (lf 1153058410315284664) (lf 1671244)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1103472078591655956) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 101165405372442) (lf 48933972369477) (lf 48933972369477)) (lf 1941693)) (node (node (lf 3288473613) (lf 119859250413626) (lf 3288473613) (lf 3288473613)) (node (lf 16644513944) (lf 1103478676735262756) (lf 16644513944) (lf 16644513944)) (lf 6510321749) (lf 3211543)) (node (node (lf 101715631349911) (lf 8043645209526441345082) (lf 101715631349911) (lf 101715631349911)) (node (lf 9445602264933327044768) (lf 134703731900490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1099004218327990436) (lf 3162443)) (node (node (lf 1008911880453079192) (lf 8412724223781565628506) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 120410416455883) (lf 909801897425715208) (lf 120410416455883) (lf 120410416455883)) (lf 140753462198448) (lf 94568200896536))) (node (node (node (lf 9463472261) (lf 136352327729216) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 134702523662358) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 87967910264864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099733975230)) (node (node (lf 1812111379) (lf 116561923440716) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 1130534359360454692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101321435) (lf 3162407)) (node (node (lf 1270064576834289691) (lf 9371981919621785370682) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 55530505183301) (lf 138001863475268) (lf 55530505183301) (lf 55530505183301)) (lf 130857387704486) (lf 3318163)) (node (node (lf 15235113123) (lf 1103472077786349576) (lf 15235113123) (lf 15235113123)) (node (lf 13758980293) (lf 666609717644263436) (lf 13758980293) (lf 13758980293)) (lf 2056371) (lf 119856968712216))) (node (node (node (lf 110511187435657) (lf 119860995244116) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 1130507970409906202) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 7453340383171314171946) (lf 66526963769417) (lf 66526963769417)) (lf 3252619)) (node (node (lf 5704458261) (lf 139653010145376) (lf 5704458261) (lf 5704458261)) (node (lf 140200686117039) (lf 134701315325990) (lf 140200686117039) (lf 140200686117039)) (lf 53332555800609) (lf 3309873)) (node (node (lf 2080595991) (lf 9372062987713613070400) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1103512764146368586) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545496207434) (lf 3457387)) (node (node (lf 11678310562) (lf 1130525561388253192) (lf 11678310562) (lf 11678310562)) (node (lf 1695947) (lf 7453205263087864905748) (lf 1695947) (lf 1695947)) (lf 16712130791) (lf 9371846792941266337816))) (node (node (node (lf 253969) (lf 136354743648356) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1130507970812559392) (lf 12550824083) (lf 12550824083)) (node (lf 12765561280206010400794) (lf 111063023157322) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195149)) (node (node (lf 86871620378770) (lf 8412634126500250615852) (lf 86871620378770) (lf 86871620378770)) (node (lf 106115691421881) (lf 138000118644778) (lf 106115691421881) (lf 106115691421881)) (lf 15369789635) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 9150611993433217990732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 828750301493461000) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301) (lf 3539321)) (node (node (lf 1417261) (lf 1103478675124649996) (lf 1417261) (lf 1417261)) (node (lf 1646737) (lf 7010483406417541988374) (lf 1646737) (lf 1646737)) (lf 2056411) (lf 1867876)))) (node (node (node (node (lf 106663500726404) (lf 123157785346106) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 1103486372243030036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 765699903489130528) (lf 46734814781461) (lf 46734814781461)) (lf 69826975227999)) (node (node (lf 9731940489) (lf 139650460008506) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 1130507971080994852) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3326231)) (node (node (lf 101715094446217) (lf 9150449853951027707962) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033730115) (lf 16443179112) (lf 5033730115) (lf 5033730115)) (lf 61029942616135) (lf 3391829)) (node (node (lf 1335331) (lf 9371972930014716657754) (lf 1335331) (lf 1335331)) (node (lf 119860593524939) (lf 5903624713299868942348) (lf 119860593524939) (lf 119860593524939)) (lf 203417570787410) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 119860189937736) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 137998776188950) (lf 7449600047) (lf 7449600047)) (node (lf 16510599378) (lf 828755801064947750) (lf 16510599378) (lf 16510599378)) (lf 2105599)) (node (node (lf 10134659219) (lf 139651667968076) (lf 10134659219) (lf 10134659219)) (node (lf 105565801365676) (lf 134702523793446) (lf 105565801365676) (lf 105565801365676)) (lf 140202833862815) (lf 3326247)) (node (node (lf 120409073901723) (lf 9150485886046581620800) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 16442392646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500755045) (lf 3440993)) (node (node (lf 6778298403) (lf 1130496974085505032) (lf 6778298403) (lf 6778298403)) (node (lf 14832738501) (lf 720652912099065868) (lf 14832738501) (lf 14832738501)) (lf 9224480056518695862450) (lf 7379472332187444281368))) (node (node (node (lf 109961364447364) (lf 136353669906516) (lf 109961364447364) (lf 109961364447364)) (node (lf 1369121227842879504) (lf 137999044771866) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691792317210304249880) (lf 93465468403754) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3350935)) (node (node (lf 83572884127876) (lf 136354877866086) (lf 83572884127876) (lf 83572884127876)) (node (lf 864796144299262110) (lf 1103478677137915946) (lf 864796144299262110) (lf 864796144299262110)) (lf 1585320401323098144) (lf 3473717)) (node (node (lf 6375596055) (lf 9371900862525073948744) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 138004682096728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 3309935)) (node (node (lf 126455515504802) (lf 1103463281961631756) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040714443) (lf 765693306419363860) (lf 16040714443) (lf 16040714443)) (lf 2023655) (lf 9371900836136794882072))) (node (node (node (lf 647199) (lf 139654620758136) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 1103492970118201376) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066955) (lf 122058139566174) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 48929945346069) (lf 8486457131592242069548) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197744825) (lf 1130507971886301232) (lf 141300197744825) (lf 141300197744825)) (lf 1035953273856082082) (lf 3522881)) (node (node (lf 53330676293649) (lf 8486484175180238897236) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 765686709349597192) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 3391869)) (node (node (lf 26941055082509) (lf 1103489670241091596) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7453250300183650320406) (lf 6107603027) (lf 6107603027)) (lf 2105595) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 119858310889516) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1103503963892465676) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 101165136805910) (lf 14295916691) (lf 14295916691)) (lf 2105581)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 170432221659174) (lf 137999447556128) (lf 170432221659174) (lf 170432221659174)) (node (lf 9224371956933029675162) (lf 999903577189843006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326223)) (node (node (lf 48930482233365) (lf 9371927868729675431980) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115557105825) (lf 1130525564072607792) (lf 106115557105825) (lf 106115557105825)) (lf 59930162274341) (lf 3342661)) (node (node (lf 106113677910169) (lf 9150593983432754987092) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490495625) (lf 101164197412872) (lf 13490495625) (lf 13490495625)) (lf 17114718415) (lf 3539325))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1130534358286712852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429731908) (lf 909828290536620064) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1720444884563509310)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (node (lf 103916399583387) (lf 1103492970386636836) (lf 103916399583387) (lf 103916399583387)) (lf 1008927827197329612) (lf 3293467)) (node (node (lf 828746454143238280) (lf 9371846811632964010042) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 1130525565012131902) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3342681)) (node (node (lf 11476967587) (lf 9372063007504822370404) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688525) (lf 828743704692031500) (lf 51132458688525) (lf 51132458688525)) (lf 2007219) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 116561923440716) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1130491477735243802) (lf 11745452199) (lf 11745452199)) (node (lf 135254830104726) (lf 101166210400294) (lf 135254830104726) (lf 135254830104726)) (lf 17249018049)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 134701315047462) (lf 69823350956063) (lf 69823350956063)) (lf 17114587343) (lf 3309867)) (node (node (lf 119859250946194) (lf 8486457142587358347328) (lf 119859250946194) (lf 119859250946194)) (node (lf 125908377182403) (lf 134706147213382) (lf 125908377182403) (lf 125908377182403)) (lf 7449976931) (lf 3457381)) (node (node (lf 94569074278532) (lf 1130507969201946632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 855785093665898508) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 7084387477402337886232))) (node (node (node (lf 9887797121270329483268) (lf 136354072559706) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953460911) (lf 1130493677161185312) (lf 12953460911) (lf 12953460911)) (node (lf 51133398278219) (lf 104465953390654) (lf 51133398278219) (lf 51133398278219)) (lf 3178761)) (node (node (lf 116558434312324) (lf 8043618180232095678508) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019321196232862) (lf 1103489672254357546) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 17248821409) (lf 3522871)) (node (node (lf 14966595743) (lf 9372062992111659581512) (lf 14966595743) (lf 14966595743)) (node (lf 1468216364308684866) (lf 5460866824533992112136) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 7315693613) (lf 3252619)) (node (node (lf 102816082665643) (lf 1130491476795719692) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843407) (lf 855765298966937620) (lf 1843407) (lf 1843407)) (lf 206716307046488) (lf 1523770)))) (node (node (node (node (lf 1161964990027153412) (lf 136350985551916) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 1103512759985618956) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 7010483408616565243930) (lf 14698569923) (lf 14698569923)) (lf 2007261)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (node (lf 12886417560) (lf 1130494776941264932) (lf 12886417560) (lf 12886417560)) (node (lf 6510321755) (lf 107759119564868) (lf 6510321755) (lf 6510321755)) (lf 3277077)) (node (node (lf 84122774184073) (lf 7379562422871689527354) (lf 84122774184073) (lf 84122774184073)) (node (lf 9445602264933595545776) (lf 138001461477438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 125909316706469) (lf 3260743)) (node (node (lf 123708011454617) (lf 9371972926716181774420) (lf 123708011454617) (lf 123708011454617)) (node (lf 6107553867) (lf 882780300735184904) (lf 6107553867) (lf 6107553867)) (lf 1958065) (lf 3441023))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1130494776001740822) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364932) (lf 882793493800976416) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140203773386943)) (node (node (lf 1450129) (lf 125357748158536) (lf 1450129) (lf 1450129)) (node (lf 9224227824150620029082) (lf 1130525563267301412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 12913153249393756454942) (lf 3277089)) (node (node (lf 50031738740763) (lf 9371927876426256826426) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 138001863196740) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 3211615)) (node (node (lf 12013854883) (lf 1103464381204840456) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153092) (lf 7453151215494289850380) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023603) (lf 102264782405656))) (node (node (node (lf 1188989885118226436) (lf 126457528238156) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16040452263) (lf 1130500273828397082) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 101166210678822) (lf 66526426865737) (lf 66526426865737)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 139652607492186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405487) (lf 134701315194918) (lf 106115691405487) (lf 106115691405487)) (lf 53332690051161) (lf 3211569)) (node (node (lf 2214846487) (lf 9371927879724791709760) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 1130525565817438282) (lf 117111478853765) (lf 117111478853765)) (lf 7449894987) (lf 3359083)) (node (node (lf 125355869642884) (lf 137997836664840) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 828744804740546580) (lf 6375989319) (lf 6375989319)) (lf 1040503) (lf 7822320290746845429784))) (node (node (node (lf 94567664820356) (lf 136354475212896) (lf 94567664820356) (lf 94567664820356)) (node (lf 12953460881) (lf 1130500274231050272) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 12348751942) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 10268893331) (lf 9150485875051465343020) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028272) (lf 1130514568553513002) (lf 175926223028272) (lf 175926223028272)) (lf 827491) (lf 3522875)) (node (node (lf 12819095703) (lf 9150566957436944203852) (lf 12819095703) (lf 12819095703)) (node (lf 1468229558850871362) (lf 666607517547266056) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1941677) (lf 3449251)) (node (node (lf 102266259734699) (lf 1130494775330652172) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679505) (lf 5903651740395191353366) (lf 1679505) (lf 1679505)) (lf 136905708437688) (lf 1736788)))) (node (node (node (node (lf 1335443) (lf 112162668904506) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 1130494775867523092) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 84669375381530) (lf 48933972369429) (lf 48933972369429)) (lf 1810621)) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261784) (lf 134702523777060) (lf 136352328261784) (lf 136352328261784)) (lf 6510321741) (lf 3227927)) (node (node (lf 101715094462601) (lf 8265006138411358617658) (lf 101715094462601) (lf 101715094462601)) (node (lf 9445602263833815416992) (lf 138002266783818) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9003074083391570215076) (lf 3195211)) (node (node (lf 1008911880453079184) (lf 9150593986731289870426) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410282221763) (lf 74773770731528) (lf 120410282221763) (lf 120410282221763)) (lf 974947) (lf 102264782405656))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 138001058545686) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653250196) (lf 828753601907441700) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445881521099197104318)) (node (node (lf 5570207763) (lf 125358016593996) (lf 5570207763) (lf 5570207763)) (node (lf 12953559227) (lf 1103475378334548006) (lf 12953559227) (lf 12953559227)) (lf 15101321423) (lf 3211559)) (node (node (lf 10404369013426501148690) (lf 9372062984415078187066) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 55531042054213) (lf 1103512763743715396) (lf 55531042054213) (lf 55531042054213)) (lf 135255434215590) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 1130493675550572552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738507) (lf 8781316788803793485836) (lf 14832738507) (lf 14832738507)) (lf 1859795) (lf 123155503644696))) (node (node (node (lf 83572548509828) (lf 123159530176596) (lf 83572548509828) (lf 83572548509828)) (node (lf 35737416622125) (lf 1130511268944838682) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 855777393594843178) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 10182981044251920580612) (lf 126459138850916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200686117023) (lf 137999850209318) (lf 140200686117023) (lf 140200686117023)) (lf 1585320401457348696) (lf 3375413)) (node (node (lf 4228112411) (lf 8265096218100487585864) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1130534361910591562) (lf 125907840311429) (lf 125907840311429)) (lf 1630363545496207402) (lf 3539307)) (node (node (lf 126455515504802) (lf 134699302060040) (lf 126455515504802) (lf 126455515504802)) (node (lf 1827023) (lf 720657310145576980) (lf 1827023) (lf 1827023)) (lf 2040055) (lf 9150503878454858579992))) (node (node (node (lf 385041) (lf 139653278580836) (lf 385041) (lf 385041)) (node (lf 102266595197074) (lf 1103489671583268896) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610379350171) (lf 111063023288394) (lf 122610379350171) (lf 122610379350171)) (lf 3244301)) (node (node (lf 1253401) (lf 9150503889449974857772) (lf 1253401) (lf 1253401)) (node (lf 106115691421857) (lf 1130534359763107882) (lf 106115691421857) (lf 106115691421857)) (lf 15369789603) (lf 3375425)) (node (node (lf 1318945) (lf 9371972922318135263308) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 720650713075810312) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 3187075)) (node (node (lf 26941055131685) (lf 1130500272888872972) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 720658409657204758) (lf 1843345) (lf 1843345)) (lf 2056379) (lf 1884262)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1130507970007253012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076869) (lf 828759099197227040) (lf 51133264076869) (lf 51133264076869)) (lf 69826975227967)) (node (node (lf 10805715085) (lf 119859653066816) (lf 10805715085) (lf 10805715085)) (node (lf 172627486793770) (lf 1103489671851704356) (lf 172627486793770) (lf 172627486793770)) (lf 14832853197) (lf 3162395)) (node (node (lf 101715631349897) (lf 9371810782835944980538) (lf 101715631349897) (lf 101715631349897)) (node (lf 5570601027) (lf 1130511271360757822) (lf 5570601027) (lf 5570601027)) (lf 61029942616103) (lf 3490133)) (node (node (lf 2617548835) (lf 9371981937213971415130) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 6051198665889813790732) (lf 119860459299010) (lf 119860459299010)) (lf 2023669) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1130514567211335702) (lf 11879702699) (lf 11879702699)) (node (lf 14899888278) (lf 7453250308979743342630) (lf 14899888278) (lf 14899888278)) (lf 17249067233)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 138001058676774) (lf 1564735) (lf 1564735)) (lf 14967070927) (lf 3162411)) (node (node (lf 120409073868947) (lf 9150503900445091135552) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115941660810297348) (lf 16845045830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273498697) (lf 3490145)) (node (node (lf 6778363941) (lf 1103478674856214536) (lf 6778363941) (lf 6778363941)) (node (lf 13758931085) (lf 738667310608580620) (lf 13758931085) (lf 13758931085)) (lf 2040053) (lf 7527046284777389129752))) (node (node (node (lf 109961364504713) (lf 139652204838996) (lf 109961364504713) (lf 109961364504713)) (node (lf 11215908654132681342992) (lf 1130525562596212762) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900403601361141784) (lf 855785096081817648) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3449251)) (node (node (lf 954846693886673028) (lf 139653412798566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287689390) (lf 1130500274902138922) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 15101321437) (lf 3522869)) (node (node (lf 6375858207) (lf 8412724213885960978504) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 138003608305758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 893029) (lf 3482023)) (node (node (lf 1400875) (lf 1130484879725854732) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 792714904183635988) (lf 16040845519) (lf 16040845519)) (lf 2039929) (lf 9150566928849641881624))) (node (node (node (lf 1216014783430770704) (lf 102266124582956) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4228177943) (lf 1130514567882424352) (lf 4228177943) (lf 4228177943)) (node (lf 122610245066907) (lf 130854232637544) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 18143619768329) (lf 9150539918246993887276) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 1130511270421233712) (lf 106115691323553) (lf 106115691323553)) (lf 1876069) (lf 3547567)) (node (node (lf 10625612834976808763408) (lf 9150566961834990714964) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745221) (lf 792708307113869320) (lf 57730333745221) (lf 57730333745221)) (lf 13503584176538181550126) (lf 3416479)) (node (node (lf 59926672416805) (lf 134699570216972) (lf 59926672416805) (lf 59926672416805)) (node (lf 12470404363979179180050) (lf 765694405930991638) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2056429) (lf 105564659515436))))) (node (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (node (lf 103915728511147) (lf 1130525561656688652) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 101165136936982) (lf 1794259) (lf 1794259)) (lf 2105565)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 170432221659158) (lf 1103512761327796256) (lf 170432221659158) (lf 170432221659158)) (node (lf 9224362949183415074970) (lf 104460584681534) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178773)) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288670369) (lf 138000521297968) (lf 106115288670369) (lf 106115288670369)) (lf 13134568226422340206660) (lf 3162439)) (node (node (lf 123705863954585) (lf 9371954912317672259668) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490487432) (lf 855758701897170952) (lf 13490487432) (lf 13490487432)) (lf 17114718383) (lf 3359103))) (node (node (node (lf 1409392645) (lf 112163071557696) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1130488178931875862) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731860) (lf 101165807894560) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 141304358756543)) (node (node (lf 1187977) (lf 116561655005256) (lf 1187977) (lf 1187977)) (node (lf 105015911276715) (lf 1130514568150859812) (lf 105015911276715) (lf 105015911276715)) (lf 1826911) (lf 3178785)) (node (node (lf 828750302635278472) (lf 8486421110491804434490) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161584323) (lf 138001460822078) (lf 14161584323) (lf 14161584323)) (lf 65427854647335) (lf 3359067)) (node (node (lf 12013838499) (lf 1103458883646619656) (lf 12013838499) (lf 12013838499)) (node (lf 59928551710733) (lf 7010429357724455305228) (lf 59928551710733) (lf 59928551710733)) (lf 2056439) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 119860458373196) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1130493676758532122) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 909828290939273254) (lf 53332287332425) (lf 53332287332425)) (lf 2105569)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 137999849930790) (lf 4228341807) (lf 4228341807)) (lf 17114587295) (lf 3457325)) (node (node (lf 981886983952621714) (lf 9150539929242110165056) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117111747322053) (lf 138004682096710) (lf 117111747322053) (lf 117111747322053)) (lf 7449976907) (lf 3457383)) (node (node (lf 125355869642914) (lf 1103489669972656136) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 101164465717260) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 9371783742546483036184))) (node (node (node (lf 1207006484530069517) (lf 139652607492186) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 106114751766673) (lf 1130494776672829472) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398278171) (lf 104465953521726) (lf 51133398278171) (lf 51133398278171)) (lf 3211529)) (node (node (lf 1237015) (lf 9371783753541599313964) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1130511270018580522) (lf 1581121) (lf 1581121)) (lf 1153045214564941984) (lf 3359035)) (node (node (lf 10671579287) (lf 8412670172889455689804) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347394) (lf 630578720528236552) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7315497005) (lf 3375481)) (node (node (lf 102815948431523) (lf 1103472078054785036) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101173961) (lf 909808494495481876) (lf 15101173961) (lf 15101173961)) (lf 140754200477940) (lf 1572928)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1130534357749841932) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 828753601236353050) (lf 14698569875) (lf 14698569875)) (lf 2007229)) (node (node (lf 1140957193) (lf 105565599039546) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 1103475378200330276) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 6980042822) (lf 6241869909) (lf 6241869909)) (lf 3326229)) (node (node (lf 101715094462613) (lf 7527136375461634375738) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445602264933595545760) (lf 134703329247300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1099008066820260036) (lf 3293511)) (node (node (lf 864779649745617040) (lf 9371981933915436531796) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6107521091) (lf 74772696842248) (lf 6107521091) (lf 6107521091)) (lf 1941681) (lf 3539327))) (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1130496975025029142) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 87966836375584) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 134701181108260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12913288357932668928030) (lf 3178789)) (node (node (lf 1270046982769172498) (lf 9150611983537613340730) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1017928978064244931) (lf 1130525565414785092) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 135255904018658) (lf 3244383)) (node (node (lf 15235080355) (lf 1130488177992351752) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 666609716570521612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2056419) (lf 112160387203096))) (node (node (node (lf 1188989885655097348) (lf 136353133035596) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16040583343) (lf 134702523695130) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 1071957877524906022) (lf 48933972287513) (lf 48933972287513)) (lf 3195139)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 137999850078246) (lf 106115691405471) (lf 106115691405471)) (lf 53332690051105) (lf 3244337)) (node (node (lf 4228128799) (lf 9150593972437638709312) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 134703731245130) (lf 125907571875973) (lf 125907571875973)) (lf 7449894955) (lf 3391851)) (node (node (lf 1368103) (lf 1130514566271811592) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 675621313871790100) (lf 7449731143) (lf 7449731143)) (lf 974951) (lf 8265042148516679974936))) (node (node (node (lf 112159850864772) (lf 139653010145376) (lf 112159850864772) (lf 112159850864772)) (node (lf 864788446912544912) (lf 134702523744288) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 12348883014) (lf 50033349713947) (lf 50033349713947)) (lf 3326217)) (node (node (lf 10671562903) (lf 7822338316140471222316) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028256) (lf 138000118513706) (lf 175926223028256) (lf 175926223028256)) (lf 843875) (lf 3244351)) (node (node (lf 14966579351) (lf 9150593979034708475980) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 828744803935240200) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 3473785)) (node (node (lf 102266125508770) (lf 1103475376589717516) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843401) (lf 7010456384819777716246) (lf 1843401) (lf 1843401)) (lf 140754200461496) (lf 1785946)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1103478675661520916) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 738678305724858400) (lf 51132995625029) (lf 51132995625029)) (lf 9445858999802391134396)) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261784) (lf 138001058660388) (lf 136352328261784) (lf 136352328261784)) (lf 6241820749) (lf 3277079)) (node (node (lf 88520954912905) (lf 8412580091001303466042) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 16443179096) (lf 1597507) (lf 1597507)) (lf 1099008066820014244) (lf 3490125)) (node (node (lf 8265006124671624741008) (lf 9371954915616207143002) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 981897982156300482) (lf 5534689831825006821388) (lf 981897982156300482) (lf 981897982156300482)) (lf 974931) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 112163608428616) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 1130507970141470742) (lf 4228243495) (lf 4228243495)) (node (lf 14967005335) (lf 909817290588504100) (lf 14967005335) (lf 14967005335)) (lf 9408965512754617893054)) (node (node (lf 1812127763) (lf 126457528238156) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 1130496976098770982) (lf 12685107373) (lf 12685107373)) (lf 17114603743) (lf 3227943)) (node (node (lf 102815008776339) (lf 7822320312737077985344) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 1130534361507938372) (lf 55531042086981) (lf 55531042086981)) (lf 135255904018598) (lf 3375457)) (node (node (lf 1351717) (lf 1103473177297993736) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 675616915825278988) (lf 13758980237) (lf 13758980237)) (lf 1859763) (lf 125354526933016))) (node (node (node (lf 900803498022609028) (lf 125358553464916) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 35737416605713) (lf 137999044624410) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 909820589123387434) (lf 66526963769369) (lf 66526963769369)) (lf 3293443)) (node (node (lf 117108257235091) (lf 136354743648356) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551866543) (lf 1103512761730449446) (lf 140200551866543) (lf 140200551866543)) (lf 12986944728738600517664) (lf 3391797)) (node (node (lf 6375596059) (lf 8412670170690432434248) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 16442523736) (lf 125908377182341) (lf 125908377182341)) (lf 1630362445313294378) (lf 3244399)) (node (node (lf 15436406946) (lf 137997836943368) (lf 15436406946) (lf 15436406946)) (node (lf 1958095) (lf 738671708655091732) (lf 1958095) (lf 1958095)) (lf 17114783975) (lf 8265096191712208519192))) (node (node (node (lf 647185) (lf 136354877866086) (lf 647185) (lf 647185)) (node (lf 2523172) (lf 1130511269347491872) (lf 2523172) (lf 2523172)) (node (lf 121510733439179) (lf 122058139484248) (lf 121510733439179) (lf 121510733439179)) (lf 3260685)) (node (node (lf 18143619768341) (lf 8265096202707324796972) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 138001058758704) (lf 106115691389105) (lf 106115691389105)) (lf 15504007363) (lf 3408193)) (node (node (lf 53330676293663) (lf 8265123246295321624660) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745223) (lf 738665111585325064) (lf 57730333745223) (lf 57730333745223)) (lf 8523735143) (lf 3219847)) (node (node (lf 26941055131661) (lf 134702523580428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008919579920498832) (lf 738672808166719510) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 893021) (lf 2031736)))) (node (node (node (node (lf 872488965) (lf 126456320278586) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 134700107087892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076821) (lf 792721501253402656) (lf 51133264076821) (lf 51133264076821)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (node (lf 172627486793754) (lf 1130511269615927332) (lf 172627486793754) (lf 172627486793754)) (lf 15101305045) (lf 3195163)) (node (node (lf 6789122479188201341064) (lf 8043681238323460374586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033746499) (lf 138001460543550) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3539285)) (node (node (lf 2885984291) (lf 8486529217773582450784) (lf 2885984291) (lf 2885984291)) (node (lf 119860593516738) (lf 6124985642184786214924) (lf 119860593516738) (lf 119860593516738)) (lf 2056437) (lf 119856968712216))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1130525562327777302) (lf 11879702695) (lf 11879702695)) (node (lf 135254830104726) (lf 828759099599880230) (lf 135254830104726) (lf 135254830104726)) (lf 17249067201)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (node (lf 4362592315) (lf 1103486373450989606) (lf 4362592315) (lf 4362592315)) (lf 17114587355) (lf 3195179)) (node (node (lf 102265185853586) (lf 8043735284817523802176) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111478853827) (lf 138003608223814) (lf 117111478853827) (lf 117111478853827)) (lf 66527500755017) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 1130500272620437512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832738445) (lf 828753600296828940) (lf 14832738445) (lf 14832738445)) (lf 2007269) (lf 7822194189957278826520))) (node (node (node (lf 1155085) (lf 123159932829786) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430800) (lf 137999044902938) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12691900407449987383320) (lf 101166881636400) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3514795)) (node (node (lf 116558434312338) (lf 139654620758136) (lf 116558434312338) (lf 116558434312338)) (node (lf 1144019871287689374) (lf 134702523826218) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 17248821471) (lf 3359031)) (node (node (lf 10805829787) (lf 9150593976835685220424) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1130534363252768862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 893005) (lf 3359091)) (node (node (lf 25841543503907) (lf 1130485979237498892) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695949) (lf 855785094202769428) (lf 1695949) (lf 1695949)) (lf 1693419988264484952) (lf 9150593950447406153752))) (node (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (node (lf 7986470951) (lf 134700912541728) (lf 7986470951) (lf 7986470951)) (node (lf 122610245001371) (lf 882809986475393086) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 48930482233367) (lf 9371900847131911159852) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744801) (lf 138000521019440) (lf 141300197744801) (lf 141300197744801)) (lf 59930162520101) (lf 3178821)) (node (node (lf 10625756950164884619280) (lf 9371927890719907987540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 855785093397463048) (lf 48933166948361) (lf 48933166948361)) (lf 17114718439) (lf 3441021)) (node (node (lf 59926403915789) (lf 137998105100300) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 792716003695263766) (lf 1745107) (lf 1745107)) (lf 2056413) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p28003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba271bcd970d5538d608684409c67010406d4e31813e084c1374e2f8ed61be2716c1ab048a07c2715c37514a938a611f81d29c4f1784712c5f90ed21df43bd4e238b4e16c421d4e219ace060270fc7590d01345e1fd8451091e345a70ec23f1a55386e2e285e09c33094c2ba85928ed71db43b54e178d0601f238dc77d0e3538560f88ae29c270b0c12f4caf995e17e2708c15f1a89350e0b38d429c1f17cc2fa8e0a9c1b17cc2fa8021143a382e05e81449c130b2414f4e07877a01c23c3c7890f0e3452344c6890eee199a702ca4b0aa22962701c0a30222015265eccbd135d38062f985f1197137fe1eb808a9bfb26ec5798ae901fa0dec0284dfb879a2b1a6fcc16905c937de0d181c49bcf17d41724d359bce093c69a4df582da03ca35ec7750d79379e1298dce9b9b379c6e689f09be7026c02a4df1879e0f146ea86849bdf03f4024464d845e01f433d864d0d9617d42f882dd05ce097a6f6c5f3073637541d08deb803e018a6f4c7650d6d379e0fd81f71521379605380549bc7045402a4de18d56377e3b286689bbb15445654ddb879e2b1a6aec0af016e3572685c2771a160a7a373c7890dcd376628e8525168535766ae8a489baf021c1724dd58be60e6c1db89fe9ba7026404b89b09ba309dc36cc6d90bc1373e2fe85fb0b2537360fa89e899ab00d466a4dcb804201226e4cacb1b8f149459c4d9d9b3a0192339c7770ce534fe69f825a9b8b353c4f64dc3949237062928a569953166c2fc8ca90ebd198e33186249b7f198c68a4d5b8142356a6dec7770d7d36ee0a5807d00c636e633d87750ce1353e1e98d4e8d0b0f2c1e78b388cb71c4403e865b0d09196635986b90c9a1964332870f1b1d36de33f807c8ca701f433d867f0c9a194c332870b1b1f363c0264db58eca1c2a6d9c6b90e661c3a6d8cd9104b536be0cd81f09b5b06840e84dab95fe36a62928da69a9f17cc6a74da7863e0db26d2c01503e1368e1e78afe9b4302bc05b8d5d1495367e2fa85f102c60b926cec6731b371ddc3664d9987a6022a6cacd9500f9365e3b286949b2b1a543b2867e9b2716bc2d3852e9b2319643694d8f800a0d9a6c6c1a3007a07126c5c7750d213626019806c9b0f008c04a80fd1a7b012454fc07d1a7a1992351c7590d4526d654f89b506ea2a8a6c2c51906d9360e2fa85f105ee0b726c0c24705c935fe326869101d135f63ba86b29af717d42f882e49af31ddc34f4d7788da04c26bac6010bfa17d41108225048e35c26b9c2251ae306940f84d6f8eea1c1a6b6c7770cf935ae0b185f50be209046b4c2fd05c1358605b8d609acf01f469e86a69acb01fc1374d6380fa358633f8d5f8ca61a540744d5d82d234726adc03d00d9356605d80f29aaf1a443ba86649aab1aa46a9c7770d1135462fa81cc9a9f0edc1cd4d4d8cb21ae26a5c78b1a931df43a74d478d7201f432c86829a8717d42f98d42839b091c0f641c7838e00440e64d458bea17cc0a14d438186051a6a0c2591a7f01f43658d3d8eea19ea69dc03b00d934e61e68b469a6f17f42fd8d350482164a69ac5f50be20b940b8816d1a6716c42d3843e9a6317d42f88d2f80fe02041724d2d849634ae0d181d29a53092c693c1a303a934960098d2380320712690c0391975347e2e586230cc71e1c33187798ef217e268ec5f50be6051a651c5c519450b7e2d885a708810b7616f808505b9346e31d857f0c611b962e08347094610b2330c6610dc9342e68586e69a3317042f541af835a06bc2dd4d17884e197e38e85e30cbe1dc268ac5c50c49341668286e68db31da436bc77d0dad13662fc84d90db21dea689c5bd0c82179a688c1a90035343e2e686248e730bbc14386f50dbf1e2436f46d98efa1ce232ec6d905de197437c4d0d8f0e342e3c486d49a1309e4666c5f9199a1b62683c56b0c2d1d8e3b1859a8e4f1e243934d058f121d9a681c5bd0bcd340632e86e3050d33fe2fa82ad055e09c40f54cfd8eda1b6267dc26d04ca022a67cc015002e13ea67bc1b3049207aa0f4c24703d11cee12281ea89ab13543b5876d0e7517a631c85e899eb1734161828499e7003c00b835a99e3069c0d28cda99df091c0f54ced834a082c0f44ceb85a20ab2674c0a500a9339e3038615093e064c0c881630619339605f80da99c7042c05d80da99c3000c66fc22b19bb074412d86b30eea1b2a158c5f5056e0ac266dc5f5056117b62ea85ec99b317c431f8cd78572185a66ac0a3022e015a669c70d19a31d6434b4ccf8bf21d0c666c76d0efd06a60d381a90b75332e1ec839e999317542f34cc781460584088818e998b0f740454cc38b5216d421f45ef8c8a17ba660c0a302c204440c841998146047402a4193833201fc0c94cbf814a0162221c4430b5610f2272c4e509c6185a26fc4df09ba185a65ec9cf08da274a659c325196532ee053838500b132e60b284e1196f0f542644cb5814e0e1402b4cb387660f4c1cb4cb18bf20bb43bd877d0ded32be3bf865d0db209da656c437024532ae2fc872719531e243bc4ca7849207b2652c5e10a121d063b486c78efa1d02100c2010bf21b1c3ae878087e3128430b43e187c20fc40454ca38bc232863118c9f8ece32763c487869937032c0a04c998b6a16ac29a852f192f09340e94c958b92178a202c403080a006a649c2bf053932460d5824503b5) (q (ReplayFast.packedGroup 6 0x1b2c190825f1cd50c860b7828302ca28a404a81db144e28b40b88a37046e052435c87330d0601f435b87650dde19e41908a2f05360b2c2bc8e74864305bc0b28a29012a02142fa81ed1cba07cc6f789de858f0f3c53c42838d2209f419182c70d2202141758d5d05060c8459480870be236be0428d9f8b1616bc2d38534864338540738149010a08e41e88d511cd60c840e886b90e661a0c387807d1ce6023c59089f91cba15445714d518472025c73b4323810a0b1c1758d5d05061a446cf8e55064608ac1188a6d14d62bf61348d508647052404380850be217d453882f714da025c1918a890b16146412f86cf0eca1adc0e88dad1b5d0c8e53683d10c990a0e16381db010a2bf4175828314a6367c52242eb82ca05c45394283810a039c1638afd1aba0b9c3488e55050608ac11c8e471cd50a0e1418e15016e0c8c0e886b90e661c3c7398b2107920baa739c0870be60e7c58f8317079a0db2191c087010a17c428c858b16520c8628e8b2685d70524341865700fa025c73d82eb001a1bdc19083230ec31df43b0859a9c8f16345944d5d964a367c5404afd84fa1a4256aca5d02ca291254bc5f30be217d415f82c312591a562f985f10bea253416489128d230b1c533816501ce34ca163c2c71c8e1a446ae80fd012a052456a8d7f00a20e0c567469181fa025434886ab0eca19a434a804901fa052400080e88d232a5c07e80951d161a443ba86650d96012400e801f004a2bf4115825e95fb01fc4fa8e7315f93a2e0a4809501fa060c0b881db1d1629742688a5a9d1705246b0c0b701d12a5e0b880fd012a076c0a48d8314a22c6405b8d61152e35fc6f54d6183b6294407e80950292021c7298ae102fa358411886ad00fa1d641e483cd0cee37b458a4deb80460122163cdeb058e2b02744cddf0d9d0b1e74589ed03b6292472380fd012a052404285f502fa3a2435682c705361d6455b86d103da39740f9825915713a2e0ed8a491c8e03f404a8149010a17d40be8e890d5a0a6c3ac8ab70cee37ec0f64e89816e3842723c5f10bea0b9c16e8e471bd709f46f581db14a602dc07e8095029239ec0258d7f9afe199273dc07f003a007c01289f91ce62c7270ac0850bea066c0d08e149bd70dbc6f58b1d06fe2c8a6f5c1db14a602dc07e80950292021c03f80e90d221dd433886a702fe132c1fb83a1077a37ac4fc4e73877a01ba723c2e70bea17c416e8ac11c1f0afc1618e0e9c2304bc6af86a09c1f17c42fa88229c1b01844f64dfb83e637be00f80609b0f14d42c54a918a32162a520caf51ca62aca50ec58b16111a5e119822915f5076e5208e0d02be05ac0b48149010e02142f9869715a22c945408e3b012a03f457882331d0a2ab40118d87009219943ba8707142a2d341cf8b3f00320c5c19281db165e14641ba8368942b0f1c59f46979c1a02142f985f50d2e28547238ab6942b383450a8dfb1482057c53380fd02d22b047088149046634f250ac0211c1e28524dac0250702012a34bc0870be617d434b83c9079a39ec59c4697948226d438687590d2e28745488023136a1c1c3ba86651c7629040af8e7314d602546f74e8184762bd2739ca91136a1c2c3b2867f02be0524023823300fa02546e98a6d1d0215447394a91936a1c2c3b2867f02be05a40a48e8515222a6c5328233012a01f2741ce3b15d22bfc53c8b1f0466025c553c2e904bd26d60428e831d1234ac04380470be62a9c1cf8aa3062e0c944da8364952338ec7428a909d133a0c7404e87810e02142f98b21073e2c7c00c83171b0b36140ed4e819c7629040af81690292021c04285f303a600641cf8a7d16423a045764e839c7629040af816902923a0c2a88ae314d608ec7428d8715213a160428d2a9d0702147418e850a32369c6958aa29d0b021c04285f103b6162c0d18ab29d0738ec520815f02d2052404380850be23a0c2c58e3b0a32369c58f8a791d022ba2741cb2915122bd4740c2331b0d39fe04380850be60e7c51d8019062e0c940ed8a390a3239f61ba83669483350c0b58a3f1cde05a451b8e0d145a38ec517823302be28a404a814900fa1a0c399875b0cfe1d94385867b0eea199404380850be629045218551147a0e7c00c8e7d1b1f14640ea4a41810e02142f8858b0a3228ec520837b1b1d39f630f857c9cf70e7c00b81449b5f36bc5354e7987a234e2739c58d151138367068e729cef01f433d87750d96097a73ac58d148539ce6a1816b147e39bc0b48a37046e057c5148095029201f433d87750cca383c508802102060122738ce5d13bd39be1e68a3a9c1b057c0b4827d1c1a29cc04a80fd009219943ba86911439391e72381f0943b05a40af8a7301fa05247078a1d1cdb02c40744e6b95f609f45184e698be217d41208df89ccf365c3504d6d801a01f46b6864e8d8b1ccc3624e659cca2982729c1a51ca5399614d8af49cc70e7c58047038eca1c0a730c1a50441397e11e8ab68e231bcc3884e5d8bea08240f64db99b7201f272dc1a50389396633e807c9c2302547088a669caf2b7414d8afa9cab17c42fa82dc9ca717d410281ee9ca337840be4e4f811e01840258e4d9bbe19d2725c29b03c5392612082e09c8f00540a24e1f9c3e01f2722c5811b25390e16082ec9c8318042fe85f51c7f08941118e3d847a07c271dc5f51c5938e63c586e98efa) (ReplayFast.packedGroup 6 0x162c28c8e3b0292058c7238b27163e2c9469cc37b079a299632d836a94570a0c71d8d371c8e09740ed8149010e17cc5158a6514c22a24732816102ca290c5af80b71a7201f433e867f0eee1d9434f870b026a11b45aa839f168e0c5c1928a7786ca0dd459b4a6583b60a0c12e8d371c76391c5158149010e17cc6fe85511aee01f433f87650e1629dc5328a59073e295c6a8c317064a38ac1b24a779aee021c2f9861f0aee35440b28a7d073e29e418b832506ce0dd453b4d51810e17cc5a6839f167e0c5c1928d509aef0b1c1e88d7694cb0a6c12e8283029201f433e867f0eee1d9434f870b14ca058472a80b7025d299671d86010be217f42fa8e8514ca08740fa88e69cab0a0c73f8a3c85030a046544dfd8b4e16c45358da182c205942224d77879e059459f4a2b82920bac5398a53164a05841908a3700fa02dc33e87770d3e35dc0a4832100fa19fc3b2870b1d0d1a163428b47078e2d52334cb2502de28da12ecda1029209740f98dfd045207d40fb8a2b0cd205c45ae8a071caa353c3328b4d0eea28546aec67b00f928ae1418a2b02de3a14556466984ba37f40fb81f3050605243348e551686357450583c71a9e2d42334c25d1bfa07dc114828302ea052433286690eea1d9433d86cf00fa3a0c55383c713f236366a78b20945703f44ef8d8d1455395603f8051136a01241bd8b2d003a381c4ff4dfd8506368471d804715e205c40b78e4715c628bc5538e891bf909762fe82831b4238ec0a486011ce208846a7825d15e22ba45768171078e391c69f425d8bfa0a0c3008e3b1ce208846a78da103b605241148e7302e2395412e82e914ae29641e38d409ce7052459f8b4d078e34fa12ec2290bf617f414186011c7639c41108d4f1b4205d40a485f30bea0c4472a82e90536350412e89130d9e1b341c687650eee2d4459c86690d7e0dec0f18003009939c61418da102ea38ec30085fb1a6a0c447238e5505d221fa72acb25164e2c7c0b7837b146e096c07e86d300a21ccc33648e185d20a6c4704da1850638ec04386010be617f46d083c9079a2ba459c8b430736353c6598dd507d2088459681f707021ffa6d0c2831c7605246d08e471d0a3702723c697045a2b8a6e0c07d1a7e19ec3ba86cb154e2b8c0fa8a9a9b43052472a82e71b4208a473b4da1850605b471d8149008e28bc6d080fd1afe37f26aece3b15e608a403e867b0eea1b2c553825f164e0b9c72a46ef879a295a357c0970b1a29b2141c087010a17c46cf828286430f3458f4283850605b41908323864608e411d8ac086472b6411b8b2886430c8c141816102da0c840a480850bea1bbc56c8a8916522d7c69c807d0cf61dd433286af1aba2bd40f881ed033606940f98ab3004628e402681bf0a7a2d8a6aec1db14c2052469c807d0cfa1ddc34f80870be60a6c0978133000211b45aa839b074236ec4a6cd4f141d1bbe19183210dde2b444a683cf167d25364a68af10292021c2f9807d0cfe1d943858551169a0e7c59f8317064a14946a8ce7d165d25360a48087010a17cc2fa81f10032066c1cf8b4d079628e42928b3e8ddf0c8c141816102da052430085f30be217ec1e88dc106221bbc723807d0cfe1d943858d5d1aa2299c5608acb1572187c174846d129935461e8814900fa19ec3ba86cb0bf618040b68161062239cc30f8e711aa229f42368a969ce702142fa8ae315f607b40f9825a9ce3187c6a882e91cde2a5a6a8c3d10be617c44a68d511cdf11b45804e47850605b40b083d103b6052472346ef850605b40b08dc107a2076c0a486ef1c8f29245298a45149a0ba46a84dc187a20c8c0ed8149010e17cc7238a491b82381403e839f0cfe370c52b8317064a1d9452a870b1cf937060ed8149010a17d40f8819b1b8228e2723c3d10646052403e867f0eca1c2c3778d5d0d021d64398867b0eea19c4141816d010a17d4737861f1c8e11b457681ed1cba07cc6f78a029cdf02142fa8ae303da39740f98def13f1391e0a484b09c1f17cc2f88ae315da187c236899c9abb021c04285f30bea0e7c00c8317064a07c45738ab7146a2ba2377c3d10646052403e867f0eca1adc33d87750ce20a0c0b680870be61bbc1cd839f07420c946a78d5d1a8e37b26aecac313da00940314d478a4a36b251ac5251cf91bbe3778a118aa22c82377c5f30be217d430f829b125a19e6236846b08c6153c2a48acb04fe32a2191c28302c2021404a8097011e2a2453689e51cba353c535855114f90a0e1908283029202145168a3f064639bc3778a2f1422290c11c86791472025c0478e71146128461418321147e021c0428a2d1cde0c8c0a485f10b16146451a8a390456284251ccd4703a11bbe1418321147e39bc51683230292021c04285f104621bbc521858b0a32074435c87330d0601f451ac0971423163451846ef850628b41188321147e39bc377855114791bbe19181db144e052404385f307360e7c51d83a1002e004c18b83250a4a28e4012837506ce1c1c384870b0eea1ddc3b286ff0c9e19fc19c800d00fa10440598095142228a451a811901b90c86141816f02e228dc70783208d230b0c44d4321850605bc516832302e228dc11b8087010a17c419081d10a32162c52186798a4a28ea191c0850bea066c0d081f1145d0c86141816f02e228dc51681651452025411b86b30eea))) (q (q (ReplayFast.packedGroup 6 0xc940338e3b047e2ba45738add004a0dd404b8e6f00fa017c33d82210eea19c437f80650676373427e81c880cf065c2f982eb01120e7c00c82270bea0a0411e81ef00ce1bc66a78e9a80cf07cc17085f3032e0e7c1928e7902ae01f433d87750cca193430f8d4f00fa19ec3ba86710be60e6c1d080671bda27b42928b508c9b2d1c59b802506ea0132140c281011e39ba175c19705c239e40ab85f30cf2193471d8ae911c601f465983d315ce0bac1cf467983b602346cc464d8be6065c2fa82810a9307c400c832187a60e7a165c01f00c90a061708e7902ae0af4191807d0cf61dd433885f3032e39bc1e9801f1b1e018a0cbc46d05c239e40ab8b550642065c59082411d2e19320cbc46d1b8e2bb4190822701020b845aa846308d639e40ab81db0536187c2a4854f0cf208fc580809700fa1a043ac86f10e620b2c17382e914fa2c541408e550226065c26584ae8cf30b842368b551b8e19e45764dc785c239e40ab8321044e11b411e8b01012e38ec5658b55048e2c8430f8dc716a301f434187330eb615f2190c46d03b617c42fa832116a23a4c7474e97812a025c74c8a7c9d27022c0568e9296a30b842368b5506422bb411a8e7902ae3a5c03e8095012e29f45808d6b16420a6c30f8b390be217d47228b510a3624ca74bc2e108da0c8457681db0be217d474786830e661d6c5aa82351cf2187c59c8b550afa146c5a84b4396aa16bc2d385f10bea2d0a190c2e108da2d5473c81570642025c0478b011cba280a326c64d16012d0e29c8dc912650c862fa8e3b03e22b2c0cd82391b9228e2170c1db0be60c841708b4307b63a0c1cf8b3f15e20c94597802506ea353c503808f16ba089c121824d160a2b440fb81a103c601346ef86c096bb0f6c7434b4385c22d345a18227048609341278249160a2b445928af1012e06840aa8b3f078e28e428f8b5c96870f5c1708b4d03b616345828e8516ba2bc45a1814b150202ac0454b43845217c42c58519167e248604b83c71aed0b86170808908da055c19085f31d2e0e6c1d983eb07d224845998b2d07022d0a599c37b06ea2cca74dc097011e27d2492c1571cde2ba4573808f003e0f344924e97849a090c1138b0115962d4459c8e7f812e0f3428f8d76924b0dd473f807c8da70dd432942e188da055c0ed85f10bea3a5c1eb858d1d0a3a1c5908aed16020b8404b822905ce097c36987330d0601f41e68b38924317c42fa89250952248274ccd6b16013a5e23681db07ae3a1c74ac1db07ae1634742808b1d272c0457682bd0c0217ec2fe85f50156028453e83111d23280c11088e183ee2382743c5f31d253a1630085fd0bea07b40f8808b034a3a126ddc00906c90c861908dbb049e3a1c5924dbb83b617c42fa8e8705ca2c92190c12d1b763a441138243049e09246c68ae306422bec047801f03ee36e40304e9187ae076c2f98e911d273a2c1cd4e918be236ec23681db0bea3a3e1728b209d0f076c30085fd0bea0a6c578824903da07c40d283d71d0d3a362f885f5049e0b92745c3ed011536ee236829b1b762ba47418b389d0f022c2c68e8581420892741c5f5049207c400c85f307b60e7a6ddc29b08da04b40ed85f3079a36ec05583d71d022bb4737839b011e007c04583a100c6089c6dc4dbb879a11b42f983d71d022bb45358e6f0736025400f83a11b760a0e11682829d030f5c2d785a70be238ec1248d869cff19fc73ecddf009939ee2c68afe83b7076c73bc16502c234ca73acd4f140d363659289f908da3632737caf113e211b46a78aec8d5f16344fa8b051a9e39ba141c58d15b9076e0ed8095011e27946a78a7d050638ec53586af1ce7154454446af83b602543574e7194862ca405b8e63853604d272aca3f08da28f2328c7650ca138ae4718ae3046a2ca26fec61f0961363e1d0839a9a7303f40744a858176038a0edc1db05060214518c5af0b4e14bc0ec4a2b9c0a298250ec5f30be2187c236886691c708cc74042eb8cfe1d94385831700320dd46c7836684bb02140e941db8b1a076c0a48087010a17c412e8a4d05d62bec0b1816d02e234dc5368a31160a162c07e80b70a322c1c57f837b079a03a4669836a85d70a0c71d825d15ba076c52680870be617d414d82eb160e2bfc1bd83c716020e6c1f4881285d709741758afe871f0a6c004838f02690bae1418e3b04ba2b74119814900fa19fc3b2870b010e17cc583837b05d60d9c18b831f1cc50bae04380850be2146428d8a1c84bb052404380850be617c412e8a2b0b161464175822d150a05840b288e300fa19fc3b2870b1a7235dc6d38b5106da0c5c1cf4d7786f6194a69cc1db050638ec116814900fa19f43bb869f010e295c59f8ae914760a6c05b81351a7e11b40fb8dd51671238e2fe82831c76076c04386010be617d469c8a57167e2ba45a183c905362ce41cd8dd51a9e32cc1f481f704422cb41c088e29a7317f41418e3b03b6021c30085f30bea0f341e38ad515e22d745a6829b06f60e6c6a783e9140e088469c4a8585d608b404385f1010a28ac2fe82830b16146412e81db1c76052430085f30bea29145358a8514f20a6c1bd8653078e29f41cd8d4f07d208844f28d3983ee238a175ca2b0506021c04285f10b16146412e8e3b02920bac6bb8a6b150a29e454082291a7135de12e82eb14560a0c04380850be2) (ReplayFast.packedGroup 6 0xc5c18f8b371b92226c1b54b378be60e7a594c22703912b3e1e7836506da0de42928ace958708bc11c8ab88507019c1418095011e2b0c04b8aa3148202340ed874f15de353c5564aef847e022a561c5f30be232e44f24aad8be617c44a68cb91ce629f2551c5f30be232e45364a418be617c465c8a6b0da627924a6c5af0b4e17c44a6428380ce24a41414a35849a2d72494c5f307b217c40ed84c90a4f0fac1cd428380ce0a0c1c78b39071a0a0a1c7c5f30be2076c1e284c9099605541e38685113632e474a8a7d1692090c0848b0105d201446f0818285070a0c1c7852711c7154459c4527871e2ce42f980670be2076c29384c905060a6c15e86010bf617d41c588e319720fac18889290586243a471c58d168d149e1ee8b46871f0a0c119815500fa19fc3b2870b0cfa1ddc14d838f0aa2226c293836491370de45a445278d3e149a3a7c3d500cd149e004812e871f149c1c78b55049a3a521c7c2830466055403e867f0eca1c2c33e87770d3e0e3c471824d1469149e141823302aa01f433f87650d6e19f43bb86bf0536019c25385f10bea290456581a103c636b42b084ef0aa6149c3a7877d0f16188444d4a41850608cc0aa807d0cfe1d94385867d0eee1a7c1c7836506f60de45ac48e3850608cc0aa807d0cfe1d94385867d0eee1a7c033838f11c525361218d8691c717c41ea836506da0de428c858b16b50a0e0aa80670be617d414183d907360e7c1d08019064a238c4f48e8303e207bc11e81f3129a2d1c57f8b2d004a37546ce8b28929b0f3c59b894d0c9a0094726806493d317cc1ec839f064a17c40ed84c907360af430085fb15d22b9c1e7837515ea2d7465c83e7048629ac1888add05d22092471c5f307b20e7c192831700320af42fa88e31c763a0c0f88323047a01f433d867f0eea1d94332870b0c9a27a45518ac693d30d941b683750a4a2b0a471c5f303b60f641cf831715d22ab438587650cfe01f41138b5d11c50a0e03382830d0a290411d815500fa19fc3b2870b13d238ec5768ae91c760c7c556c36514ef0de457749e9948208ec0aa8a7713d22ab40aa8ac7047601f4551c67b0eea1b2c33281db0bea2bfc59481f303de00540d28aa304fa37ac51d8b2f81ea03ca594c23b04b52ab611d815500fa19fc3b286b70e162ab45658dc903a2002c1b64aad80fa19fc3b2870b063e14841b28379159d148618f807d0cfe1d94385852093d301f42fa823d1ca61b4c0f681f103e6066c4f4867b0eea19c455189ff004601824f4c07d0cf61dd433889e900463834548c525147127a633d87750ce237bc4f44a778476055403e867f0eca1c2c5768ab71b522ba2520c06705062d543428af51c760af4191815500fa19fc3b2870b168e0c7c51ac3650a470de45ad42e18cf61dd43328af51c762b640ed85f5148208f46f581f101ea005413e80f314850a0e0aa85231c762ba449982e10e161d9433f828300f9148e2c686f10a4624ce0cb8e8115d1065e1e381968de308b411b8ab88a470f740aa85f100fa19fc3b2870b0d6e0b8457485230d070924548454984923a12291c5f5158e2ba412481f103360742170c5f107ba065c18f836d06ca14641bc858b04922bba0cbce8115d9019e1708067032e148c2a481fd8d0605540fe4683811e39d20fecb5f046a17cc59f83cf00fa19ec3ba867103fa2c146a783d3124a281a0fec1fd16be2cfc1e7823500fa19fc3b2870b0d062d7c59f83cf15a219e6292836a8a470b840338b5f032e2cfc1e78af11c762b4411c85250cf2148c59281550de119e60338af1032e025c33c823d16091bc60fe8653167d07f62f98b3f06ea32cc597419785c2019c5af8b4d032e025c0478b05140e07f4369c23d1cb9065e1708067169a065c2a4cd371649148e0ed85f10bea36020cbc2e100ce2d7c0cb8e3b03f9065e170806716be065c0fec55115e1065e0338ad105c22d7c1e58155047601f4234846f032e07f458245218a4a0db20fec23b0bea34fc0f981ef0336069451c8aad0a4614840fe8ca8832f19ec3ba867100ce17d411e8e5d03da37ec503406785c2065c03386d30a921bc40478d371b191bc603382e1032e1b4c2a48281046a39e40ab85f300fa19ec3ba86710de234dc57d89331b1924960fb89248de3065c369868383b608fc175454982ae152411f86f10be61524044839f003208fc1198e7900fa28d4341861f0e661d6c2be851903ad28d673c823300fa19ec3ba8671161217cc4a6893383ee0f4c492cd8f05951b4e033819705c21b4c4928933011e363412086f092670b840cb80670da624942f98089073e0c9418b82271cf2055c03e867f0eca1c2c69b82e105022c7c5608a35163924962f98089073e0c9418b82270b4e16bc29c8e7902ae17c42fa829b124a01f40478dd5129a187c49985251b8924962f885f5124a187c44d49258cfe1d943858e7914ee2d1a369c1970a93076c1e98e8685d70f4c0e4c0ad0115019e0ed85f10bea019c0e48e3b15c6092c17241c985c2019c14081971cf2055c2f981c905d602241138247047a0e7c58f8ac115f60c9429280970da62c72175c1c9032e17cc2fa8548850334dc59441c980ce2b8c0e482e115ea2adc11c81970be602241cf8325124907260ed8d7a80cf065c1708e7902ae18042f985fd05d60224113839b073e0e8400c8013062e)) (q (ReplayFast.packedGroup 6 0x4d400381e303ee0f5c5ae858b01163a5428c80a1141624844ff49ed849a38ec2f883d70b1614645748d7715e5193653b813313da0c8c03e867b0cfa19fc3ba87770eca199434f86bf0d6e19345678b1f00ce077459e832314ee0a6c09a800703c607dc6ea8b511bba2b625a8ca7700ce0a6c09a8001015e17d42f985f1125a076c6d680490aee03d40798e70959f193458f864d158e193453b89ed064604cc03385f30be22d445678b470aee23325a8c64d15d12b3e03e867b0eea1b2c2fa8a3903362a5c0f781f304b1193653b89ed064601f433f87650d6e19f43bb86bf0d3e19ec3ba866502662b3c326829b1582351c140464d8b4e16bc29c80670be617c42fa892d026a24ac00380b30aee078c512864d03e607dc0218a0f160f02840364acf93da0c8c53b81330bea2b3c5608ae30502149451c819b03de07cc69f4acf80ce27b453b832300fa19ec3ba86cb159e04ca4f6ca77039227b45838697163e04cc03385f30be217d414d892d00fa19ec3ba86cb1c252c1e1eb81c903b62c1c2a48ae2960f29dc0998067045a01f433d87750d962b3e54b825e94ef05540a58b51120527b653b81c90d2e04cc033807d0cfa1ddc34f86bf159e2b0414d8135000e078c0f981f703ea27b46ad8a8c959f19fc3b286b70cf61dd43658dad0a3e097c54b8b2694ef04cc1eb8e811b0e2b8c0aa8a7716b104ce0998d370e9e04ce0e48aff03922bec0aa8133161208ec03e867f0eca1c2c0338acf1c762c1a567cb091b3a0f54567413383922bec0aa81331c7639ec583cadd1af60dec583413383920f5c57d815500ce076c378807d0cfa1ddc34f85491cae04ca6cec5a70b5e14e42f985f115f62ae45848b05133b187c292899c9af7072434b807d0cfe1d94385867d0eee1a7c0ee80671cae36ea5acc07d0cfa1ddc34f867b0eea1b2c332806715c601340008135057e097a170c04d050719943ba870706c907260ed8283047e0b841e281c885c30a0c11f81db05c205545ac8d6b1c02240a59ec3d515d2247c58f8b3f165317cc2f885f50536187c496491f87ae2d1a170c283047e076c2f885f505ca0a0c11f82e103b60722170c2e1123e0f54592491f87ae0a0c71d83d503f90b86141823f1c76076c1eb8e2b05c22b8c14082eb14210b8603e867d0eee1a7c0338de705c107f65af8af103fa15445a642e18d021d6439880671bfa0b82481c15502ae2c92141c1db0be217d4556806703b60a0c056891f078a240a48fc283015a019c0ed891f164a0f54481491f850602b403381db02ae247c481c58d163e0a0456085f30b5e169c2fa85250a7224ac045823d15c6098c0f08902923f0a0c56083d307ae2c8458f832305020c7c292807d0cfe1d94385836706f62c9a141c06703b60a0c594858d123e2cb62f983c50be2076c26480670d0a0e6c65983e7165a2cf41bf883a923f17cc1e285f103b61324033812b0bea0f3c342839b05d632cc1f3823d1666399448f4b29878a163473c8b5f079e3672141cb2907aa05540ed858d064601f433f87650e160a0c567867b0eea1a9c2f985f10992132c65c8a79167a148e084817e85072d1c29182829653019c0ed85f30be217d4594858d1af62b4456c861f015a24b4045829b1cbd35ee0aa8b290b1a0c8c6bd807c9b1b02b46e24d7b80ce076c2f985af0b4e17c42fa85391b3a35ec292892b133a0a6c30f8d8d15e135ee33e87770d3e05546f64b2987ae0c8c594815500fa1a043ac873100ce16bc2d385391af6019c2f985f10bea37ec292892b059226726fdc15500fa19f43bb869f1bdb019c1708de7853604ca6e3c7090e2b1ddc38a4dc5847a022a6ddcdbb026936762f985f10bea2cfc5a3861f125a0a6c5748d8d847a36326c7c07d0cf61dd4332804d000628e26c6c5f503da3606135808a9af72b446fe8ad89653019c2f985f1167e2d1c591c61f11992b0e55b86d313d90a0e1b2836b062e0c7c59b8dc916a904b64fc86d315c5019e0ed8067050604b40468095012e2d445518241112f0f54045412d912e15d469b812c955b09041724897850604b4140874f8be2093c0ed8de6825b0a0c58f80670e9e0a0c556812d112e0a0469b83cf15f62c8c5a8822f06f2052c084807d0cf619fc3ba87650cca1c2c44dc04b000a0d9244bc0670be2076c141824d0b162ca428c8e0116ba2d647468afb0d2e2c9c4908b20825b2ab43a7828300ce17cc2d785a70be217d444d82810a720f3c5678ac30e161d9433f807d029604b465c8a670a4a225a5a8c5f30be235ea44dc1db0e9e0a0c6c38d81078e2d441bc889b1646093c7434b518e9e2ab46c38d81078e019c2f985f103b6132414186010bfa2d44127824915f62c845718d4f073627e411083e703ee1ffa6c3c5af0b4e17c41138d869b0317c43a782830b5e169c6c083791646093c6c34d818e9e360403e867b0cfe1dd43b286650e160d94002804c9b030a0c03385f30be2052c5a8824f1af732e45394b518b5e169c2f88d86955b1d3c5a88aac96b317c42fa814b05ca29ca5a8c1db169302b45774b299c7617c42fa82e515c52ab63a7828300ce076c4a68281079e2ca4567870b0eca19fc03e814b155a380453e8a7304820baa556c2830e9e253414083cf03b62ca40338acf0e161d9433f807d02961c1c3ba867107122ab4520801f0716018a567c3cf159e) (ReplayFast.packedGroup 6 0x5840b787070d661a5c0f8868d061e148434a491984fa28f2481c00d0c9e1ddc3848da68d1b029434641db83b608f47118893815a225a383c5a70b5e14e400485f30be226e44ec89cd197a26744e946518ca219d2346c0111bc501966dc806483b71a340ed8a2b02aa2c843838ae283b7224c52981db00cd224e0ed8902907711b472a827d15a1187616188108a9b09f435c454788de11a430e854d0a8e32a2346c68d0b1a28ac41d88930e0e2c82449c5a70b5e14e42fa829b11262b2c59c8b551686149467d82c31231224e14d85f30be21acc26485510b4e16bc29c85f30bea2b645a38b5b16c60ddc28f892b12460e2c1f389268d6715442d385af0a722d1c5af846d0d6520ee346858d07aa20ec5908b4d16aa0a6c30f8b42907720ec2a88b5e9077169c2d7853908da2cf435987078aa20a02359c5f30bea0a6c594892b15b2147c5b1468d8be617c42c6868d1972292c34bcaf115ea16bc2d38ae90a72224c707468d95da163457a83cb156e00244dd80a514961a342f985af0b4e17c453586970d6601f404889f100661c1c2988dd91c1e2bc426483e700dd1d3e08680548e0f00cc65f46b395ea0f2c33f87650e162ba418f889306d91a5e57a85af0b4e2ba41ea889315e214e4707468d8d1a08cc1188ac08d1b20ec571464d962a14862368b188013002469b874f00110b863ac868c83b70f744a641c9878e2c7a004c009039227a452941c9839200240ed85f30be214841708e3b05d628d4326814f00ce0f6426482df1a861384522464d8be600240ed85a70bea16c432686b314ad19362f981db0b4e17d42d887070d2e002432647078012350c326ca4d14c2025c1e7807d0cfe1d9438583d31aa22cda170c52100121934039807b00ce0f6459b82df062e0c946a18a5514ae2ccc01282e08c9b00243268a57158e350c383464d839214842f981db0b4e17d42d8864d0d67350c34bc147002e0e7c1ec84448c9b1bc4326800914c229345248dc3079e025c1e98b37064a29541ba8d8e8c9b00240ed83db1d062cdc00b83251a3a29545268a571492292c0128375012e013433287750d6619346d64521923e1a5c2908e3b13d224a2492c2e902f91ae64928a428a43072434b832313d21a1400485f30be2298452c8a490d72002452680970a411a5e34b891e90fb21fc43e82c111191c1e13e8a3a8d2f076c6a283d7039200242f985f1149a29641168697049a162c28c8a5f12421ae60a780671972291234bc31f078e07240048a4d012e1a5c52d85f30be200241bc83650e0e1dd43328cb900a20424522469780122924116806714ba39fc52f42eb8d2e391c56e41c98012076c2f985f50b1a0bac5298281028e005c0e4855106422c820e4c2eb039208f457142eb8b1a076c35c8e3b047e351417546b98d72247e0ed8d450012295a35cc58d0646247c00481db0be617d4496839f0032005c18b8d1d14c229246e183cf06da1c3c39986b91c7a00246d68a4a925b076c2c683231a8a24b24f4c1db1a8924b6342800914c2292452c89290a4a0c7c729836d148e1c3c0ce87330d720742494c0091455247e48f80890b1a38ec17585f30bea076c0a380151b260752175c00903b629841758e04923f00241ea808903b617cc2fa8929123e295c0a3801503e22ba42a882eb167124a604481db05d60024033858d0646076c6a283c5011200242fa8a611492381436981f113c2066c0478a90924b1544517489395ea149455b483b846e2ada326c51f14bd0e3e6b78664839300240ed85f30bea294c5718da5028d019e0ac815d147e350c52e400983b6002404680671a6e04ce1278dfe80cf0e3c004808f0266019c4fc82811a9e2842033c5f50be6019c0e4838f80ce002404b8133012a17cc2f8838f15462bec5848b2316090e3e004808f012a290471141338012025c03381db0be617d41eb858d0266072457d4009801234dc3a78008832f0ba448940098012065c58f41c98536224a0cbc197053617d403385f311250026326819700120f1403381db0be617c41e383cd03922c9459084c919660e6c1f38b331075072600483cd078e0724033829b124a24a41c7492583ba18042f985fd0bea2d346a78221140e238e0fb88e48c9b07243268afe913b0c4434aca970d29193600481c9078e0f3458089291609065e00481c900ce065c73c85490c9a0f3c5968b3e8d3f0ba434a464d8c0217cc2f885fb05022d7c65c831115120ba444e45499b462c220cbc0090392076c0fe8ae315d20f340cb89e915e107f61e285488267152456e4009801234dc3a78009826607240338a770c9a38ec723807d0cfa1ddc34f86bf13da07f40048b1f167a391c53b829b026a001c05981e303e607dc0fa8dd511c627fa004c1fd13da29dc09981c90c9a38ec723807d0cf61dd433885f300120a042a88b211a9e0f4c49289f8801307f44f68a77026607243268e3b1c8e01f433f87650e1619f43bb86bf0d3e019c2f985f10bea0a6c49681350012001c05981e303e607dc0fa89ff0aee0db24ffca25141e2acc0208b0683fb193471d8ae313da2bd453b81330392391c03e86810eb21cc403386010be617c42fd8a970d2a0c4465c8dfd03f927b653b81330392193471d8e4700fa19f43bb86bf0d3e17c412689ed13fe0f5c2c58519163e35dc59349ff849a019c0ed85f10536)))) (q (q (q (ReplayFast.packedGroup 6 0x76c02f869508da1abc5408a1505d202641408d40832f38ec00485f30bea26ec4df89b10cfa0a6c1748913139a0e2c48789d707d20ef448683731391060603e86810eb21cc4256412d80ce163411f8a3080cf0e34700838d030204b452986f100ce29445268009135e18042f885fd0bea0c8c0fe8a47149608740fa887c80cf294c0338a4d14ba1bbc00489af0c0217ec173830d0646291c128819713c10e360c08a59025a294c3788a4d0c0217ec1888a4514a619441c6869e8ca302640a7846f80fa19ec3ba86cb154d060609685f30be20604590846f19722c94236865116191a0e01c8cb48ca300244e2832303fa2bec54d86010be617f4571821d03ea220a237c181025a2c842378dce8a9b1734654446f95f629cc560846f0ca2072400489c5014e152454d819d07ba02640a5822b0be228e4341854c8d0b09242c5454d80122714053814b0a9919461ee85f30b4e17c42d883ef099205bc220454d813208ac00489c51b82152601b805888df29cc0a58b2507923a0457d8099045601f433f87650d6e2b8c5938dad0a3e2c7a234c46f08d232a20fec0a30bea047419181fd00a90b1e00489bb197a2ca44e9425183f6024c6a041fd802200cc72081ee83db08746c44197806615320c0c83b03fa04b430085fb062206040cb8acb160229f41748251169a05bc48c4197830202142fd8601025a0c440fe85f5032e05bc16381ed0a9207cc34a86f102aa19441748099071a3502328ce6b15711526533827d14510b1e35c82c70aa209f455b42c784fa2b620cbc5fb0c0204b418886510d0906062fd8601025a0c440fe86f102aa00242f985f10302273c5808b5514fa0ba404c819704a22d342a4805f07aa132416386ad0eb21a046f8807c8a932c0453e80990be617c42558089106a13242bc84cb1c4109465aa85f10c3e20d20cbcb0114fa0ba400489cf0bf61804188825115da218c14d809b112e22720c0c5fb0c0204b418881fd032e152432881810d2e29c400489b10066169c2d8866908811a5e3788155001217cc2f882e901321a5c56c89b91bb60f542648d67058d1a5e04c82e902aa17cc2f88697079601f433d87750d4e1acc1ea82c709911ace0aa8099079601f433f87650e1600246d489cc8d2f02641748155001217cc2f889d907aa132416386ad0eb21a0403e83c7168d0b1e265809b0066060c07a806f07ce015a0c0c6f102aa17cc2f884ab01121324265818114ce2a2416389e5012601f433f87650e1636a453c4651825a07f42fd8601062219445448a1d150119462f985f105d219442a3c82b0a8e20d2328c5f30ca22d7a2a4c6f1157229b42a48b090d2e169c2d88441001226fc019866915ed1a5e0aa89f5012201f433f87650e1636aa255c6010bfa17d46b981ec832f04b40fe8251032e12ac34b809b112d1a5e0cb85fb0c0204b418886f10be617c41ea84c909961aca255c00913b215444dd41fd895639dc0fe44ab8bfa180409684ab049217d40f681f1034a08940fe809d1bfd07f609684ab049217c40fe80871b3d07f62fe8601049217d40f681f1034a08940f981fd0de205543838697001226c46e982e91a811c1e00489bf0d2f026c6ff44ab8be212ac0438dae8cfb18042fe8221001226ec38389be895704b4378815500121a5c4e78acb15da068414d88e1095600cc0cc8b1489572bb458086010be617c42fe85f50442280c0fb809311ca078c47386bf0eee19f403e84ab19722d32470caed053600244e78b010c0217cc2f885fb062229f41748863013600cc44e83dd09920fbc02c489d8be617d448985f1123a17fc2fd8b4d0952139c48a486395da2c0430085fd0bea3a4234bc697107717cc2f88cb91c451b4e00485f30bea32f447189a88d2f17ec300812d06220f5c2f985f10bea065c264869705361a5434885f507160fac48746978be60f5c2f884c9099617ec30083110de22b74535818185d2026434a81550d2e0602359c6d30d651c1e00485f5136223844d446d3853617c42fa861d10451ace0aa85f315ba27c4535809305d2060441586978d5a0e3470f468d8d0201f20cbc5fb0c0204b4188819703b600cc346846d107619a458c468d8bf6180444e4685960a11b434a4669822a37ca0edc6010bfa17d411086690536076c342846d1502238450346858be617d448988e505d207dc4f241db8be617d40ed8b048cd317cc56e8a6b15e20ba4328c46d1055065e00485f30bea26ec4df89b1197a0a6c0cb454d823a37ca191c03703310a060f98d8883b711b440c412d8b4e17d42d881db010a05240968a5314b2292411b858d1456298472986d303da07c41e58a4713c207cc0088029050201940488ad5148a129c0b0843e850300244d783a319762952096c1db010e2534342832316422b041408b1f1c2a0c7c292854d146e02dc2a88ae3025a394c54d8029120515365608087129a0a0458f85250b4e16bc29c85f301ce19a423688628647076c1918acb1232021c4a68b551b92169c2d785390be205bc5a6861f10f10c8e0ed8087129a0c8c3428149010a17d4346869702ca1acc2a681dd1ca61b4c0f681f103e6066c3838ac7145a299c5618a8d063e02dc0148091001a1944030470784fa28ec51489df0a4a024451c454d8a9a154455b46b395b209f452146979a661a360ed8087129a021430085fb0bea) (ReplayFast.packedGroup 6 0x16ea4efc0a9031d2766042818e858f0b1c63149d786520d6a4e9c3ff0859273e2c2862e939b33c40e549c982c2063a4e2c649061d26fe03f82da937705b404543018602185a4dcc5d90c7a12dc31949b1809626be72680628e9701043a549a982de03ca4cec1151bea003c02a4591822a07f22c7c5910b1e185a4a6c08907ed24ce2308134925b13840ca492b8c7e18c2494c4a30c2d249e14d8155025d248e167808a9233090448c490f82e2243a48fc3ff0dc9247618c8364923305c4449413382da04ca489c6730d51243e1278cc4921b1a2c33a4903894610ba473cd8b0ef523960d481ca91c703a466886548433086410b861691c302841df806e85f70bec30b47658eca199244ece3701d1220e0e886bb0e220da243ec42101a9218e0748e6702611dfe3bf82da85c30b8432a483b82a635fa3c1c1630f051e262cd86d48f0b00dc02a478385f2063a3c0c2dd05b617643bfc24f0c5d1df617c828c8ef7054c6b0421f804e018210dc21f0c26086a3bbc62d049e0b8a3bacccf0a151db614c82e705b51d966c5873c8ec70284703475f806e37923aec5f90df60bba194c329064e16ea3adc63d0bb212dc31747598dbe1b523a9c0a3022e1d3e01a80548e9b02ac1fb43ad875a1c5c357474b81761d2608780da8e8f36cc1b34745845a2a9a3a1c3d11bf91cfe1e48da68bdb16f42f6473d829a34e239ac04103891cce2fa8cea8e6316f4664472b8eda1d8a371c76d0dc51c963b687428d3f1df434f468b8eca1a2a389c7751ab91bf63ba87128df71bf437d46ed8dfa1bb236ec6fd0db91b2637e86c88e471cfc39e471d8e7e1caa38cc73f0e391c5e39f87168e171d743a947078eba1d1a382c75d0e89166e3c4859a8e031e243a646f38de61d2a378c6f30e691bbe37987248da71bcc38246cb8e661d6a35fc7330e910ff63ac83fc8d731d6439846b78eb21c8a356c7590d59193e3bb864e8d671ddc38046b18eee1ac22fcc7850bf11abe3c185f88d3f1dec2fc469d8f0217e232bc77f0bf1166e3af859a87fb1c641fe400d8cae003232ac6550019193e327800c8a8f02542a34697848e0b440f8446f829611ba34ac09b00660152340c5d51a3119fe2f88d1a8bd316f42f4467d808233922f7c5bd0bdd14462df85108c6f17c431b46358be218d2318c5f10c610ab62fa82ac8c5f17c431746338be218ca217c5c1085d12162f98484890f17cc24344838be6120a287c5bf0a1d145e2df85168a2716fc28945158b7e145221ac5c1086910c62e08430885b170421644338b8210ca2f5c5bd0bd50ace2fa82b2855f17d415742ab8bea0aaa244c5f3091109461c482508cf7174c6894669806e32fa004c009139d194600489be8c9b00244eb45fb8ade185a2f3c161022603ca2a3ce51009114860b0810b1ab111be059812e8787025c6e5438d85720872189c22d01320ba412c430b806619a2175cd9b0d7d0b7e189860906150b1e623827d180509460338e6900ce17c42fa82dd15fa019c6c18a5100ce09446c185f10bea0b742f98ae104d220640f0880484a3019c12085f10bea0b940b88d830a4107f601b8ce883db00d43a741978eea1a72096c09303f600a4030406d82d6224a033c06d00cd01f605e801a80db350c2d385b11a8a05ac21f406780ce38ec0368a591456295c1e3831f025a01f45268a5314a200244d780a31c76292c119811d06460154523800f003a00cc01c81f504a2278452a8a2701260e8c0ac806480fb38ec5298a45029e295c5258233149a026403e867f0eca1c2c17485fb0c020c441268197034636120cbca4d1c76292c30085fd148e08740fa887e80db01b4586806d00ce065c0f68afb001227140518e3b15c62c8430085ff0bfa0474191805515360874019803903ea27e41638b1c83db00244e280a31c7618042fe8e1d03da088c0198055023a2c32036c19700da07f416f86951c02193216fc59f0b4e17ec08e85e7052d07f60cb806d03fa18042fd830d023a167c2d385fb0bce0a4a128c16101e501b616f829b03fa065c0338e3b04a2019c64b80111c760bac04e86010bfa325c0d1821d00d90bae00489bf0c0217cc2f885fd044232e436942df832e019c71d81fd15c200244dd80a315da2b7430085ff0bfa04741918055043a00cc01c89f11b9a2b9c163c3c3074620020fec067032e163471d82c70c0238742fe81ed044600cc70182de83db02a411f826f03da07f2163ce3b04a300242f985f113b232e416341fd815208fc02a818503b2391457741ed802238a20edc1610115072600c8360832f019c09681971642373c57d8a730132052c00489c51c760bac2f8824d03922c7c18f807d0cfe1d9438583d70b161464593836706e6348458e41978bf61804096831100ce38ec00485fd032e273c5808a7d15da218c174829b113a164c01983dd0719065e033812d0bf61804188819703fa094414d846f03b6065c14d846f014e38ec300859f0b5e17f465d850f03da068c0e541db9c76076c1ea838c84a317ec30083111c762b7457a8a6b05d217cc2f8854683fb019c09685fb0c020c440cb81551c760bac1eb81fd04a20a6c1c6846f8bfe17cc2fe85f5006600e41e18819071620521c6c0a70be6169c2f885b100b201541f784c9050303bc220425195ba29ac499809908dd07f605381550bf618041888e3b05d6)) (q (ReplayFast.packedGroup 6 0x18b42644e418bb2101c25f843a9c7b12fc52c4e3b8082038a715c48f1c5538de19b8b0c9c57125c4234aed893e10ba507c01f15d911f6065847c8137026c5074e23806a02ec08680dc9c43200440483371005387e20084849c2b05ac0724e1389f2006a6a2c2e505c60ad466d473b83561cea576c08f15da012216dc1690552091c06182db146a051c2038d451c23176421d4e0f87b211fc2644e0d8fc606f43f94e078026036a702c5db0a5d380e0b682e29c03399c09a4dfd8322335c0c745078b8e13ac28385e09bf717843b087689aa314946a84df9891e0fec2124d67833a359a6f9c47f028137c62d18ced8b3a1112150c2a119d9379e0a68de69bdb071428a489d82fe0534058889c9bcf02646b14de58c76185a6f1c14d1cd937760ad80e89bb70ecc6598a8906b52cae1c08b2a9bb302540bf4dd5804e02440314dd3804e03526e7c68b0d412436013809112191bc62ed8444861312b4378869a86030c241804dcd847201926e5c1e1192537262d68444991f025c1158c8b8e26358c332800100912e261bb837d171132266478c890706322a647c37f0702323a646c37506f60de46464dc3834228e26d6c2311b592e463c38e1a971b2e441b88b8c95730ffc55c4d038ba2340a36cc6d904f109461288008884f123c2134dc18946274a6ddc7690dae09e2321c5d50c86340a6dcc4ed0aba14226d9c4f10a2136c62da85a9088136be15c8a5e946328c433245378c923462299c5370b5214ca6d5c4a314e136a61bc8c6e95030ffc2518a809b4f17143104da5858234526d1c31f07212436031890d01a9289e0058003144d367e2b4850e9b3b0cec35986669b37123433147898f1209da6c9cc0304ed363e744825a9a2717546894d8987fe11026c3cb8301fe2dba6c2c0f716dd2b1e56380fd02062f32563cbd101f22fc239bcac70e6d360e1618d0f05da360637d878e9aff0b4415a83108bd317442f44d7b804a0dd47274b518c1e2d426b9c0550022074a6b3c22b1471196632c81d08e73054c0aa87389ac30adc1564d5d86320dc41b24d5b833a354611c81d09a9f00cc04d8056939f18ec4e74d47864a0e5a23ec47d028d351616884bf028d350e0d781d29a8311b409a4d3982a602dc07b88629a6f026c02c4d3394a2179268fc3db065a0e62629c63d16c62cfc2908c529a3b1a7438585529a371e8c06988568a0f1da436385069a3317d415a86169a0315fc2eb862e99d7171c2ef4ccf8ac6333a66bc64b19ad33a6276850696b3165c5ac4ce5880e1112667c3330a82141a664c16315f532fe2e285de8837166420d850a997b13c42874a9b8a22143c0228a9a99771234254847086830d041a7801a996b0b0c1774ca39876311c2a88c4e993713c429a467f8bae19fa629c3ff096e176421f4c3d84f21b743b985e298071c1436d4bfb8bb611025b1c49f14e12d7e1648ca296bb1da436b8276884f0fec21346458c8a1cc25adc1e10716314c5fd827d18792d66213871f84f21b7438f4b55803e01225a8ca1d044528a61e38a2896872d0c2f04b478b922d1a5a6cd010f192d1e14385e3168719843b94b3f896e139a59ec407090d2ce600f804b1c9a0b2a3acc5c904f21d641434b33857209a418a4a9195221092596c61506292ca61c0850311592c9e11f8d26860f15842bb8d1e836306c40d985ba84df02a4183826e964b0f2c6d44b2387320e7c24e8a58964302a458ec16301152c66054816501151e160518784962b00dc02b47878f0e1d9a3a0c7410bc12c36276850a9613389464a4b07975e04045cb4b058baa0a3614685ea871f0e3c1b54b018082038257fc24105b52bf6120826e90fb00bc43e4afb848e022a57bc37f15eb108422d468986fe1084344804a95e702c405b8b988d131a2406a464f8636193c3334af18dee0bba576c6670ce60182574c1531c212b9e25b82dc95c701ac11042eb8452096417581e295c30f3c28d836695bb05a4154824705b52b6615481e880e3027c0384ad599fa1be2568c2c9159f325464f8624959701bc1104ac7993a1882561c6450c2d2b0624f86169573127c21640e5817a04fa06fc0e5001e037a55bc33108492ace12382e286c71004216435986b2004c1b14aa38c82185a54dc32506b52a5e68185a90a212a4638c86ae951b12a424684d69513126c200842e95030d442194a7d869629e61ff843094ef11242f14a7385860a1a2abc69d0e16155a193c5b50a22143c022832706b529c61ff842e94db0d4428a4a6b866210b2533c5c50bc529863b485e294bf192430b4a5d89ea13cc00d4a5b8802120a52cc4070909295e1318d8094ab0adc30b4a37891e28da529c5870115294671782ee85470a8c30b4a4d8bb218ca525c4bf0c65292671285de948f09240d281ea948b1dac3a84a439c4a178a394c72914831dac2f14a3f87aa28f61fa808a947713b42ab4a3787f611ca51ac247055237e231bc5d90c6d28c61e58712945f003c0e24a2d893a121a515c03f00dd24b6055892c94530c7c1bd8a2786ce0e3e1c7804c944b05940558896943b16fc0e54a15804a025c1c0804c94230e3c0254a0f806601ba505c4bd140f101c2414a0382ce030c09f49ff88fa326a489c061122605fa4fcc407093212cc24149f5825203ca4f8c0bd02be04fa4f6cdb10d3127a6011804c93cb06a439a49e189f6) (ReplayFast.packedGroup 6 0xa9602f8ded12ce0a940ee83891cd515662b0855f11e50a9602f8ded12ce0e240ee8e690ab23b8476e8a7709320a922acc64107a60e6400c84819cee07aa152c1dd0bea0e2452c8481054a39fc32385590c2d37b600a80171cbd259e7328967003228f619683251bd9259e0d9801a80bf259c1c9805f09160adc72e805f12ce122c1f683931cde29624b3c05f09160adc2fa89671ce23a6416b8a3d1cab333c422849510a9333e24b84931091259e15b89671ca92a8e01e806e92cf017c1c481dd0bea0adc2458aa31db6216c422849510aa259c2df885709da28ec3a88725199e3bae1f788389db7125c2498edb10913ba6050822080bf390402f4ee584a6087251ec4991b5e28f202fc2b70772017c72acee91dd63b9415b8e5496b32d6461e4e559c9610ec1718e549dd70204044826307320884009806e9dd309a4773c21d044200f46814ee58b721204158465d85861972771c5770e551c662af855d12e510962fc86af0d3e290c36e87190ed2165c2e285e504ee109428188749dc3157c2ae884a9dbf15dc68e4ec38682143c28b832d0386006a75ac1b704ed017e02f8ea187723a7e1e98eb50731259e323849914a90ebe207813d0909017e02f81dd071239a202fc2b712ce079c1dc884b0abe09a41c486af0e2e0f4c1d7839900be3b0a399c5ad0e6538461e983989c07101c74f49898a7617824b3c967080e38424b3c1dd07720e242038e031cd2259c7508e9f1311380e0ee83891cd2101c0f281dd07720e2421d84430b5a16742ea8e031ac211e452a86471db93a862af8ea09dbb212c434855f14ed3b6e323849914aa3b5e2d185598b3a10ea19ac82f066a20921dcc3b5077216fc2ac8ed687730ed41dc4ed59caa18ca725cedd1c950ee676a83b9010e0e7c19582b70ab23b6c76ec16902da372466d4edb856e021c1cf832b1c970aac15785ad1c950ee615b85591daa08641dc82af19b616941388a550c760b8c0448263073e3a4c10e4ed987f637ea1dcc5f5056e156476a82190282005c139839f055602246d782e284330adc2fa864904d2087411083df077208641cf85a5002e0ac4155816902813b5e15b85f5076e163c1104ed58ab20e4c24e82b71cbb397409d8a57076e088268ec4ed0aba3472571ca5715c6022a769c5db0b753b4625183b307a610b42018401073d29562fa8a549d9f14842214a418be22902766c53f11a93b2e04382e280fb10b4217832500f929062ec85ba8dd71bac2e28a409d9302f406d49f193e2139a763c2bf1d213b161618e909d873a4c1124ec1810e03ca75fc1e5139e18cc75ec2d91d153aee06782789d73176c21d85b51c09345e0698d169477157451d4ced852e2a52395c5cd0586188a2acc72b19da156274fc5db087538b62ed85389bf713bc2e38dfa8ab307741c48eb91cd2215c75c8ebb0712077473488611d3e38b41fd88750ab214cc438455989de172c2ac4ebb9d3e18dc12381f100320f7c1cf4e9f87b6092474f44738ef2155c39384729d7306cc0f880891d6f0e7c75ac32d064a143a73bc23d1ced06ce0d981a50a213a7e0f88019073d1ca62e284490e523a7a743ce870f193ace076801a9d6316d42d4843a9d5f0d2465e4ead82ce030c0a04eab8892290a32ec65d04f1394e729875094ef39a434f855710e61da42ca8a769d5332ac74f4ea78baa10ea752c5d30a5d3a8e06987a89d4313bc2ab4ced87be33b274fc3fb19753a762ec89ce9d37006c1398e97881616ea6d7c9cf0c7636ba74ac045039533b63958e971d2a0ed41cf826b06560adc0f285f50b1e16946b089bb19d93a662fa82d91ce13a5e395839f002e0cac15b85f50282059c74a83b519da163a74ac72b073e0c9419681e7056e0edc112850f1d260e7a551c5bd15453a4e00981ca9ce318ec3198daf8b3a185a491c2b703ca192413483df073e005c73883b50bea36bc2d283ed12463582738c2a90282057c1884ac38b7a2b0a395c49d1ce229622acc72b09de15dc2ac4dbb9b763252748ca5119293a3e1aa8e8d83861452743c76b1c351cae39587509d0b057c0454e83808a0892740c69f0ed2386a73fce6910d133ae34f8769197d29165228cea9cf7111c224884092c7111c22489629cf3072c1124e719ce2280c240843c9cef09242c94e75817a038a739c1a5039539c61c983ed1cdf079409d808a9cd7215c734c55d09da155a733c5c51485389671285e49c97059c2224e37851e2c5a568c5cd15a1244e048891293eb05bc4fa45078a76141a5a8c60b16a1148e04a852299ef16dc67b4dd38aba38da6b9c0b31ba5323611f8d72991332346444d4182ae350233cc3cf0cf12c861208b20967f18f459f4ae9816e2ba23a2c2331c951d0e04c874482bb05743a14e4f803e393a707c16b1c1d37ce0b58df2966719245994b0d8aba2c3269bc2c31a1d1dde0b887769a070284037492d82ca24b2165c08f05951cce15a873288fb05ac23e42a1848e0a82680c6391a0517be31d8d00806700cc69b428b851617ba4ffc16b13fd238601d88e09ccb00440098e5f83d602241cc45998a4a1962239c59908e5397624285b919b5395e1ee8249011539562d682aa9ca71dac2f04e51847e0762726c015001e072a495c5d9125533de15682b3056e33da723c1a303ad289e18c8368862707d41894659944e1962722c3dd02e2))) (q (q (ReplayFast.packedGroup 6 0x12a424683b90b9717141618662877315841dc88f88a9b15742e3853b0bc21da46a4869f075212344c345078aba0ea429d8a44839f0ea46a581ce875b18ec02f82d1075a18d428383db0735149e0de887e8a0f15ac31d85f5056e0d7c52a8daf1ce23a642ce82d71d7e2b8a1d6c63b056a0b4431a8ed507b6161c283839e81a3034429383ac88e311c431b45278c76176431989cf08e30b5c75e43ad81a2017c199ce9d0735034602f80d10ad617da068c05f01a20c84209838906661f8c34e8716866721a443a88611012124c19940d181a219042de805f14aa17dc1afc48b0771034602f841301a104be022835e81a3017c068812f06410a962e38a42825f04bc06841cf8aee172c310412f80be04bc33d8ea0825f017c24983b9073a006400b832d1d862a6a068c05f07121984068812f039e15742768865091e0fec15284711a3a1de430d859a854b157465541cf9332123c1d6412f87121714097855d09da073c24783fb19510a263b08a60839f217c2ae84930bee15341f488a8825f171414c812f091e0fec68b8729120e158432b87790dc61c9c3808a3707522ba44cf85db19520a2427481cf0a6904be2e289931202124c15240d187121c2c43d83fb0a4e0a6443a855d1a3a39a42e786570ef208d4068876b0e4e11c451b83d102ae04bc35286cb083615f2385c52713361c5c482469d891e124c42f466180be17dc02f8661077219ee247885e8cc3124c1dc45f787a60e6a293c48f0926265a283c01903d5104e1e9852686431b2419043af802a07aa1d6c9a112162664199c5611d51080e2d685b70a5d017e02f82030ad2215c2b68803037a156c276856b108a0eb424a885507de20e41998d930a150eb62b488570ada200c0de855b195d0e560528c8c8407017c2b4856d0406125c2ad865719fa0e4e706827685471afc387420380be15ac3f5413b8a6613e4714405f8406017c24e863b02760a8c2c383931d1504ee09d82d9090a16ac31942a38c7617d431b862f0b561674151848480bf017c3f6435591f23b7c47d4335980609ea02fc20307d6017c1018335093a0ebc2df8537072a17d41c483ad105a20d43fe84930ac21a7438583a9080e0d5441843ad9a26017c101833507d20e241d685070bee124c41e886d089a17142f187690dae35241d4841310d5141e3308507089a112441e4661871220342b085f90d3a1b7438583a9082621da283c5c5148615842e285e30ee61bec3b386df193a1da436b8807058619ec76243ad901e21bc43d84930ac217e41d686dd08273ad46d9435589e236cc2ed850f03520d5400d433584060fac209820300be198424e85070aba0e4c39281bd0eaa16f429b882d09261a7438283e9066a2c323aac389106621b432485370926168c68e84850aea04ec67d85928e4b17d440689670ff9141e417850710e5198602f86610fc606f438b849310de13b42e682770db61b54382859b082e2c3238bc1bd0aba32ba330c86910ea202424985610bf21de437d86dd0cc232742e682c3196a19ee395828704f20bb40bc84798af615e40588de6884b2d7464a44138406017c1f5847909da1094224886f100e17140de82770db61b54382859b08262c32212c55d084a124c43788070b8a06f42e8c5e30ed21b1c36b8b0d084609ea23cc86910ea202424984788b9f1574684454d889a150467545078b7a14da23cc5c5054b1584755420380be0e24101863b0bde1c5c15288451006216442b855f037a13bc13b86db0e0a1c2c28485530a7615d442d84778ba218ba1d8c2530b250a9602f8203071217bc1d885590bde18ec23c82a509da200442781bd0ba211dc13b4479909621c4439849708f10a9624b82a487631564283854d092e0ec42e3884c8a9b156432b82a519fa25cc4004507909621c424b84ef0b9e195c6548a4319fa105413c447788ee1b6a23cc4ef0d3a174423bc70b0c5e15d42a9441b8b8e2622101c05f0e2e017c101841b1006215c0de8845092a215442e85f708f211dc42d447989da171465285411dd5106e38b849710a2106c427847787a60e641958ea68837125c42585c50763125c40081bd09da333c2fb8ca50a820fbc41b42038fda017c38b8202875b21e443785c71d55080e02f82030712141c77085f507120eb434e870b0eaa0ad420d83b110ea21cc1d485bd158621c423b84790ba6336c15785b7059a350c29a441b9dc2195c392884b10a219ec27681bd083615323aacee10d3a1c2c34f878b07121d541d88875105e21cc1d483d310e20e642e9832d0a5e15d439547559dc21a743858389109e212c42883d31a3a0ea41cc8575109a0cb475243ad9dc20e244008e210759141e3aa850692e723cc42547559dc21a743858755076221d41d48e0310e11d5677086570e4a17e436e884b037a1d5421284211619141e77088091c42141c701880a8e2f1b2470843b1866e157c35786571cd21c5c39283b103f2374a4b8c1b71b65259e15a8ac28cf7156434e870b0bf21b741c4896707521d544b9867b12e1259e2ac85f90dba25d43aac1bd04f515662ae85588d9300640098a3c875313bc2bb8552854b0cdc1d6420380be0e240ee8ded12ce0a9453b85f71006211442b81bd14761d443aa87250d922c341d4820294ef0e240ee805f1bda259c1528497109628ec3a88cfd092e2004479c1bd04ed) (ReplayFast.packedGroup 6 0x22a4a1c943131d32ae5f08b8301f230123c3c787197d32a62548d0e994b00e402d498d99122e2c4c68b94994316047024c8d849a164a643c5ab0b5a033262dc4f3068a143a60ac5170a2213cc1ad4c039ad6019a5c7cd790ccd2cde29685ba961b129c2734ae989ea070428841b3836607c24c8c58303e1254e4c8895295c725340f84ad58736019a47cc4f511f12b3e07680cc958f12cc52c4ac3958e2dcc6c28b688ca334d43284ab38bb63a5a54dc171055929de304859294d70b0414f40d181a20e62483c07f120d25564aa859294c301142874a4d810a35920f7c1a503dd24de2db81a7126d29160b380c301e52536040894c947b05a40a34a2f802a28ba51bccf30a1d283e192801a934709a4112499f9d6604824cdcb3700cd265e195839688d71ba43b0846b053d2656127858a932717345394991857e24d24c7c2c105dd26361b98b8e930b1c1c2434965816e379a4a7c94f0b251f4616187d092c305c4221430785820c1a474c8eb089223a2476c3b514851d8e01f8762888f23b4484844711f9255604080830b15253e1eb83f6928f0f541fb488f85860b24447493b849a07523e7c7cf0f9a115c4aa47cf88a211243e749238b8a248a48dcc5b190e0a6c60a485f892609dc2af8ccc8fa30b2448d445590be1f4422a8984906325944b0883082e703bc0b949399706283c5e347d98fb224ec4a38447129d1f663ec844d089224e24b2c9651322111c4d14961889a11244b0498998ca317c1748c268f8f0afc3e3498784ea0ca2488c2c91221260e05f80c10b7525fe204832e92fb0314220497b9d0e369a3ddc97b089a11443dd497b91d211643df43f98b920fe24bcc441135210ea4bbc08100fe0b8a2a9c4ed0aa525d62538d3692e70904171497185860bb24b7cd810c4525b616b85870c611c7616b871d0555259e32483108e6724043994789885e033c68445099b261422382c5db0b7613dc70946db88a21ed2283c5c5159d0fe60de85650f120fe40de82770db61c14283495f857a1d7237ec0f5052917be31d857f0bde24642c946718dfa19c24acc63b0c61174629d88d08513172414443358ba2107420f8334929318ec68348c78922231a39bc1bd1119135e39b84d6928b34dc686827692872b5413c49418076038249fc24d1a8524de28780450389248e65085e288ab11544ac4907810e0fda482c409148124061ec839a91ff354c384476f9a460d6a12bccdb15660ab212ac25704aa1a32392c2d10e491c1e1ec83988a531dbc38385288e4f0694393451389e2144a47dc5691b6523e62b4851091eb1764380465f8b92197c6fc48f18ad225c226ac4d50bc523be2af856111dd22a6008801906b521fe2af856111e1217e42f87d090d7112422684510f9d217e225844f12bd20c64c3845312b5203e2e482849013148421e47d99282114c49b47d18fbe1f4422387d88ffb1cec15547558e760ab23a0c3ff14811cee138827300351c9615685ad0e491cce1cd8ec108891ca639987008e4f08f40f547258c7e0b4467f82af0e3b0924318470b81aa35540bf47018c7e0b4431946c98b7e15a46f246af8b8a30f2352c5bf0bea09c427a85ba8cf7157c2b088f48c730fe431c46618ade3aba31ccebb086518de0d481c485e31a7c37b82f08c6b0c941ce44778c7211da310c56d14a9174e2b4851686c7126c1b145cb847e164a1d4c3a9092212344b743a9932a12544b6407d80fa0ea42fb4557837a222a29cccdb19de0ab2285c82b091a20b2283ca6b0a1511ce1928e10876b17141da447186a210b21dcc56919790ed62e38878875b06dc2884335866a2c3203ec05f0802126c242807d07533b4402f435f8aba1584404407d87a60e6400c801300f90d561618c951d8a1d9c2678c9d1a1d0cce434849510950cb60678a888433086413c4321892a209a10cc0cf085d073e437849510a103462b486c880bf017c310856b04320c8410c8621039e034402f83d3073e006419683330ba63a9429a858303a50cce20985cf07120ccc2ba8d1d117d0cce1e98471071221741f585cf06aa15843bc87010752216210cc6210ad6073c32085bd06be29520e7c05f0a0e073c1d682b50c92034402f83890c4215ac1f5821912fa26444c589850aba13b424685570d5e34740ee871d0aea32ec2c983f907a6392c67d421980be15ac10c833307b60e7c00c801707720fb41da86350b4a14da1dcc2b5010a0b341248141055d0cce02f856b04320fac1d682b501a20e241e983ed076a0e7c29b8019065a16942ce8635059a0aac15681dd0e7604ac29c85cb06661584239848d130e26041dc89828c6b0ad404581eb059e0aaa10cc56b12460862310c05f0bed186e0de88be8b9723e447f83b911f50cce4bc897f077225ea0e7c1cf00be18ec19985cb07b6161c74582d91499173e2e788528b970f4c23841cf80be073c283c56907a63ada0e7c05f0826073a1dcc5c50aba14ec72983a8839f034402f8389077215742768507127e25244a389410952073c4a285cb0aa6352c6d345078aba141c4be8991130a12a42468779193a34da283c3890a0e214c45e848d0b9634722e7c48d10a9172e2ba8eb88a9b15743a08ce88a0f1574283854d131e260c254848d0b95141e2ae897712fe25ec2838577039e133468e43b980be03442fb856b12f226344c589431302)) (q (ReplayFast.packedGroup 6 0x2c2c0e9827d157503ae07c80eb0f2103e656b82690b7a03ac14b8f1504d603e40818a33139229ba075cad7008e16942de85a304d23c7407580cd02be0a3c08f4f1d84c63c72738cf171ce13c762ce85a3112603b42224e378b7a38da78ac5bd052e28625a2c56514312b5e135800f1e3a09a478a8263001e01642ce85a307c6022c0758440958b2b1428e851f16892b1656b851b15893c761348f1b8b7a0a3c4e04f1981d6033278ac0551e293c5e1348f171e3104be2df860f0b82088c5a8812e9e3316f4147861b16222c3c1bd8d2113813c5e134861b0b7a09a41b9828f16213c562de82971381186e2de861a96a300640098b5085630ac40b482aa8c83061c273447582d611d40a1428d8c820a32789c937038d3c3e78787909e23124c3f64f0f8fe205e43f347cd88420dc43e645278a4e227a786c0a50aff00e402c45318afe14c2769c3ff1da5341664a8d05192532d665a8d369a5b0d2c4e945318bae13c4298867f1a5a23ea785cb9d0a062ea2784c407091115be2b7850e9e0f035c07681249e0b088c6e282249e07206c24988169e03216c249886c9dff124c42b4efd9032123c40b4ef79032123440d4ef5892a206a746c57106ae3a32778c2231dab027c037496f858225bc4c74d238582348c4c745658aca3bca760caef0a612d0e2e48dd08c370a3c58d45658c3615940898ec11635186e2b28ef50c363b045a184491da92d0e067812101ce04a477885c916861fc414382bd1df93bc62de828f01ce1834301886d09ce3bc477e84a71dee21ea77ec6030c1e16f4147831101de18342738edd896a33ea30dc61b1db93bee12188928c3715940678ef5024216f4094828f1d82039c2e485e10ed21d9c36b86df050e0af413b89670c361704440461b8b7e170430d4ef7857a2d3277ac5651d823bcc08a8b1a9de716742d184409b4316fc01b81cb034a071c307860b006619a411047219ade1c822b2cec10f22041454187911d82159422884570c1e182c77a86950f0a028c02e8ef31dee36841f0818f01123be465f82249df316fc7064ef78b8222f277acec10f22041c4ea4ef38f0a2aba2b2c0d31db914262b285089de326e43ad8b3f05a60b5438e4eef8ce63752776c3871dd70284772c3bd14553b7e0ac8e6c9c07061c25c84e694a3172452849cf898a273a4c5c59d0b46380a4b1c98b12c626824c0c44d130125762df85bd0b82255e4ae896312ad260622989809b4316742d18da09dbb16f42e0885a9db7034c42d4ec191863b5422687e90b7e1fcc29d8ec10fe93b562de87f69d8316742d0852f0b4610ec1ee844102de3b02761c5830b25230e2df85a10b3a16f42e085a3117e230c2a0853b114e2304220852f087605bc1ee8ec18b063afe1f9808a9ad700bc6b54ebd989a301c13e8c668e5305940af87289d7302f46f9447b857e324c17681dd1dc90cae195847b073d28b65168eb79c2a120a284c1bd0a113ad60f382b09d333a645384d438496350a238c4a308e12c661ee8b189d5f17642638632953705ac54d4ea9812e08a4346425984b237aa753c5c10be6126c30b470b816205343854ea58c2218541104ea193360c94033474987fe29c43a4842c8cbf112432f4e9d96c6127c74cc04308593a5e164829c9d1f15bc28b4e8b817a03042424e8984921c72630cc610a3e31022ccc3cf0b313676012831b07463674047804c9b0309240f84cb59b0232d2743c0ab09cd2fae28f852517d539fe5d48b9f17560f3c0ce831906e21d1a41cc371084220e22abc55711ad39de01b86369ce3008c0254d879b0e042407e8c049cdf0fbc3f447498176010c3a442599d1209625f7c14f17dd39ae00f804a85d7067c0fa82ea930f006400b89869cd303dc5d24e658452097a014c02900c532de0b78cb69cbf06ac12281d281c300d40704d5b8a3a356c35d86f30a85397632d83671bef002c51c438d8ada0e326e4c24d03b1165624d8e3c8a1337442ca85089b1f025c6c7804c869f176c27883b911f60d3c6fb8534921313dc29a47c18b7237223dfce5d0f8211243df444b91fa242422587c29cbb115c22888f69ca7102c2204e4b856a0abc188815f0e39259e15c826912cd3886665843a941f01145074e1f8ada14da709c5250a3a31ba5a6c5cd169a343a701ca25087537e60af80ab1b3137b618d80310ca935a60b18d68971f0084059809502622e3c0254de582b639b26f1c3cd1ab9374e0538171112d36be122808a9b3f0f1c18f83649b2702cc0a5813093630dfc1d189b09b0b030c6f9468980421a2217ac2ff05ea185a6b5c31906e2108419c439781420f4c1db806f00260e5a691cd230ded359624d8e1e9abf15b466c4d55812e01326a5c28f18c934d615f829e9a471ba414f4d1d8256382268bc34b1b3d34362038d07897e111231cc6d70b361a7c245863899ff126c2414cef8ada19241348592997b0d2c65e496d81ee378a364c63b12d9154e2ae85528d3b17c436445cf8d3a173a675c5731d1d33a62ae8ce894db15bc536421f8122087a563c499158d2ba62b88ae8999f03ec6af473982961ce2666c02d06ee0c64281842106791d1e29287471aa132fe13382610115195e248865698a7127c62945898bae1624318471d815637fa064c63104921c7415780c90281294652885e094a716145294b1984862c6265dc2d505a6) (ReplayFast.packedGroup 6 0xc641514199974a06640088bb31a420c8c785811d0afa397c1ca81d70a261d5a2becb9f1766028c4a88bb511062e8c2be81fd00ba01545ce836f00723c2c6ad4951973e16345d18883975615f45d98baf1a422ea418c83770a3e08ac3c28b9d033a220a498c51906de29945d5491784520b1248ac0f501fa03cc5cb476d845207d412c876d03c50dae17c836a922302ac5cd48d18a3a2eca003c70d0e1e33446a680e9000e0742461c0a50115226e1198db6910f044c5d2486b845608c45d18d8d1741217e28f8bb28eaf2e845ce8ba3043607d4443457d823a2e92162c1f504b50a8e28d8ba91e160dcc57082a30a850a866958b9c8007029c001836f0a91000e001809917360c8c5d24003976608e41e785250a721d5c2be86cf014e397412f8149058a2e9c0018bb107aa2bec15045398a4a0f3c6da8de906ce002c6a84473876611ca150cba10462068429281d10d762ecc388867906ee2eba0f4c0a7121d000e115851d0006074435d871107a20dac5d540038a3a08ac0cd800303422e8412381eb03e207cc154825b17321b3c6ef804d16ca0a845d883d102ae07a2150c2471ba507a61158a391ace34fc0cd81a1173a07cc5d082a115b207a4153853890770b6c5d247d7975e0ddc5d947cf974a1e0e08a874796ca0be61bc8bae85b70b6c5cd85e70226030c5cc815702aa2ec45d382f90f0625dc25b819285b7052c0a8814f17322ec45d38a4501ea04545b28baf17560de416d8db51bbe226a16dc437087227744ed86cf05b6350c5cf42db85b62e845d58a45022a2d945d7837901ea1d1c5da877705ce0bdc12f8ba28e8f1d1c33c800514211d1e1e781a10e8d1f2e08a8ba48f8f149418c83cf06d91efe4e7808a88ab11543e7886b08b2114c3eb46cb8f3a1e8422487a68d63254415f89308ceb0b0c16489168a031f1c3e5444b984e2dcc0808bf0883b1f444a942b18fa20b0c488844905922452104c2b7056104be3df844a81d718ec757405f80be03ac2e082691e3604bc10442cb86322b82104c2690b7a076e1478a190aca38da0dfcb45162d04be01a80e280bf017c13485bd051d03e63498dbd0e89017e02f8269025e03e40c983ef037d03e6097826b04c609a407c81db02c220ea07cc5c101d603e41788047024906fe2df85c107d62c6c1ac8b29161d04be07c80eb0b8209a409789411e2a159458b412f81ea29bc04a805f01f2082456f819f004609ac0f980490cce1ac40df82cb025e0ef458742cb94562c3c097c503163503e62de85c104d203e407a829701be140207ccf170b7a09a40f9828f1c9e27da02fc0f9059608145a885bf0b8215b402f812f008a0fa41b04065811e2ce202fc0f900ca098c78b841d00be163450683d1144a281202fcf17083a01dc13480eb00ca0b2c36580f9040a2d440f98b390742017c2c6892d0cea2d4c1e88b4a8ceb0f2c1d18b34883b03e4165820516a2019430685a304d610742c68a0910be28041e98e11073e0fa433a815f02ca121233ac5a10b3a2bbc297867490bf163450682050aa227ba20ec26901d60b2c36581f3011e107459c46cb8b7a170407a82971602140678a8107162d107607c82cb040a2d4413483a1083a27ec2c68025141228347088a010636140407a804b0cca35bc57089fc8a0316f414b89f6883b0e8407c82cb040a2d4403280eb04d609a402f841d07462b942c685511669107600f8aeb0b1a2d4c11a841d01ea012c3328713029239bc0ca441d8b7a0a5c589405f8c1a17042d183990e0e0e74043805f027e1212165c0f913ce3c5c13482cb01ea07cc72742cb8b7a33b207cc41d04260824547806504c607cc2c680f91e2e2ac411a8aa1079e0b2a20ec21304122a3c032826b04c607cc03a80771e2e3b94165ca9d0b1a2ac455785a10b3a180c550852f06322b8428d82cb0e121c3c0ea8dbd0d9628940cd81e30afa18bc55582990c3e35a454c406584c609a40328095011e298c71889e2866f010c07142f18076038a032c26304d203e419b8a6314ea38c4102802516a229a453f858d150e08d44f18a8314ea3c5c2de85c104d2094c032885f07d61f644ae88c30a021074178485f9c22154453d40658b1a2a1c0f983e907c6384452b8a7b02920f2c1d18064866f16342d0859d0a5e0cda3b2c02513610cde78b858d04c60cdc59381d519222abc5588019151e1d94550851b115d1d962c68ab107d238442a88aa4866f3c5c2c68269066e186c33acac5115d0cde2c68f1701f20b2c102826904c638c45a881f307de0fa41f1839914ae052419b8b3116c228245a78ad3004a0e8c1e58dcc866f16f433a8b35141a2d4c6ce83a3066e14ec45c4675866e147456689eb156a2b240848e6b046a28c219bc5c11182234442f88b6859716fc2e08aaf15622a2c54e851d11aa22bc46083e9066e22da07ccf170b1a16fc2d0859d04c603e429781c903aa3a545588aa1151608e42cc41c98b7e170400881c881f33c5c2b681f307420fa41de812f040a279c00f82cb1cfa19d2075c5bd04d20a3c56b800f04d603e452b80eb011e27dc1ef806e81d703ac05d8a3315ae09a413585bf1c9a2a5407c8a57107629bc07e80af0eca39c241dc3e5032903e607585c101f203d406f40f9810e2b5c131801501d602ec2df8e4d152a02f452780f9164229bc04a8a33015e20ec73840f99466))))) (q (q (q (ReplayFast.packedGroup 6 0x196c6fb836c82bb01cc0958c871ca504d613e8b9e818f00540eb4073975605740638bb5049a2e7c0398249174206842c8885f03a101ce0ae80c7176a030c5cc824f174e09245d0829b04862e8c44d80730112164405780170d6a37a46bc82db1b6d031e09a86b502ba031c5d1823f173e08f40f5413581862e640ae80c7174609045d3823d17420a6c0398089015e005c6bc81350aa209fa063cbab07962e7c44d846916ca03140638591002a14ac0eb446982ba020400787ca879721ac44d807302ba164470b8d911a9a0f2c5d3846916ca06643a18b9a88d301cc2c88db717560be429c43cb848e07ae5d081a11aa22eaa039c15d0102030c5cc859100e6055c0a5815517622e6c5d3890f0332092c5da8b65173e2eac17c859882bb05240f5808b122205745da886b01862e640a5846907962eb40a481eb011602343798b9f0b2202bc00b80150d1a1a8c6e18933174111a60ae8bb50de623445cf43cb82ba2ed40a481eb011602343798b9f01862e642c883cb17561494258415d88d205240f5808b02ba2e9c00b89950a322eac2968bad07da0e62296c14903d6022c04686f3173e030c5cc8591078e12c6258814b122112c63eb8e5c88d305240f5808b011a05745d380c31732031c2c880170c3218b45d8815712ba2eb41e4846d0d1a1ae425841eb88d207ac5d083c5010605745d386f3173e030c5cc859102660f545d58bb5176214940ab8dc288d31bcc06180c70cf20f541e9848917320f4c5d683d5176211b45da8533173e2eac29288c883d70f142c8883b03d60f6400a807d03e107ae0618b990b220f143798b9f0d1a1a8c0f58bb51b6e36d45d68bab0a4a0c7c3eb836683d702bc00a83dd07b62ec45d686531a8105760618b99018a02bc00a82bd02ba1d1c35181eb07ba0f6c4b08bb083d71d1c351815d0cf2030c5cc82bd0de62e7c062801503d614645d5852d02aa164405780170536370c16dc135078e09fe230839f175907ae3a386a301862e640aa82bd018a02bc00b8015136209fc5d681eb19962e842308e6284ff005c0ae89b10cf2030c5cc859102aa1bcc5cf80c5018e052404582db1c2e1b143a386a3057a02bc00a89dd13b607ac2c58ba10c52068414d87450b7604d413f84e90ac211a24d8c0c31732005c06280c70e8e1a8c15e80af002a2ec44ae8961975a350414d852c92bb0e7c1cc849d09090b6e4ae8bb107920b6c5d6495d93ba276c5d5895d078e2eb24aec3ed1a3e10e42dd474782ba030c5cc81550b2219e43468149078a022c4e48bb10da202ac4498b9b154e2e8a33cc149011a37fa0aec0c317321bcc5cf8149176a19e4046808b07aa0f4c5d58bb1175a11b40ae452d83d62e820aecb250a5a057233ccbb501862e640aa86f3173e16444358db71b6a03b45d587c70cf22ea41b78ca50e8d21ae1e78baa83d707c46b081ea8ca70a640f8452b93b627742958bb5079e14645d9837b1076194a2c8c591044e1bce00a81d28a5714ac59b4591973e161611c8bb502920f5c43542db87b62c8a03cc07905b50cae1278149014a0bdc171858501150a8e1218dfe83d30254084804a82bf2ebc05383d5175606645cd814917660ddc045815f1746026415181e9049a09245d38b9f17420ba428f8dad1bd21b3c73242a39766029c5d58bb51a421524151415f87aa029c0a4808b17562bbc1218b9f17d614cc457414992ba2d940cc8b9b175e1bcc34d8149172e03fc0af8b9f0656254a0a4c149174625745b28ba512c22ecc0af8b9f02da16445d38b9d046e06744f581d092c32ebc35d86f3976625745b2815f173e34844f5895d16ca05245d1871112c219a43798bb317523c2c1be854292c32ecc4ae8b6502be2e7c1b7838517562ea428f8a2682932ecc4ae8b6503322e6c0af8b9f029208ac04c896106de2eac28f89b11cb927ae28f8baa92c32ecc4ae8b6500fe34842a48ba91e16174c456837d175d25765d9815f173e258404a8b9b02c2058c4ae496192c2057c5cf81491756147c1bd8e5d046e2e9c4f5832b1aae01424f5c16302da2e6c07e8b9693c706c40f8496192c22ec44e4c3cd175525860af8961173d26c60af8b9f079a2ec44b0c16f02e225765cb895384fa2e9a499c1f1073e0a64499489b8132025c5cd819916c90cae0a4816d02d226c45cb425d845e097a0d7c0971bd506b61bd8baa82bf057c4ae8b6482bf0cac0d6815f02c22e6c04a816f176205b45d38149010a01243368ddf1b22074c72f81a317422e74189889b17460f442c68bb4835b021401182a082bf25745cb81af010a074c5cd8163174e057c5cc81ad035625845d041af96ca025407e825d03462e7401180490cca362c0d7814912a526c657980e892bb02140e98e5f035a2e844ae817102d62e9c5cc896185660a6c3f2495d810a074c03f801100aa03bc22147cb8f9601524a9c0e902d22bca4a8c16d12c114b635c870c86570cac5cd8161160d0cae0848bae835f2ecc4a98951176a2d9404a8ba70292021c04289dd13b638745ce80231b92074c72f80490a3214b45d08ddf035e2eac44d8a29079a2eb41958bb092a702145d1825996ca2e9c174822d012a34ac5ce825903e607d45d081ab03d525465b2809512a205245b28bab0a360f3c6bb4951810a08d45d081ab03a5220e1f18aee8afb08a40568ba2872b397c5d042a39752) (q (ReplayFast.packedGroup 6 0x2e943be8b9a809b02a40398b9f000a02340018b65009a34f2039c00b172e00140018b6500e603f4488407380162e5c002807900e502a6002800b172e01e60a6891080e701cc5d1800b172e000c6478b6480e7002c5cb800501522e6c0a6808d0006322c5b2400780162e5c5d3813500062d94003804d80462e740d180050102074a003c00b172e2e9c0ac800316ca00140468007029234f405580c6801700140568bab174601345cf822b00e619946b78d7d0fae217c0e8800b06d101ce0018b65000a0234003814901e603d43e78050809b001c0a480f3175603d4002808d0102000c5b2804d0cca37ac150404d81ea2e8c002808d0102000c5b28d6f174a1e0c6958d9f173a2eb46f5827d0a32289c2398ba8800b2eac002800316ca01cc44d804d173e08ac42f8199176500161e38bad00062d940a48d9905f201cc0268b9f0456000c5b2889b0b322ed45d982490a3e2e846d686bb1afa1c443328369000a3552026c07900e60574113824d176a09145d0824b174e000c5b2889b06de001c2a88bad08e62ea4012804d0cca19b46c88743174a2e6c2f38b9702b221ac389415d80f209145d0824d176a01cc44d800316ca2ecc0ae8b9d122e15443678bad1bbe11cc50a8ba882bb01cc03c824d176a2ecc0018b6504962e9c1228ba1044e226c00381a302ba283c5d48381142a19b46c8825d0e86096c1738b9b03c22244496807c82bb01e41228ba1049a2ed42a88bac80f305246cc8bad1756052403c8897176101e65d983c700e6226c0018b650292022c1eb8bb50a3608bc4908079174901ce5d18073176501e603c815b172d032e72f8e1d0445031e48a8b9a80e7000c5b280730a32031c5cf827f164e057c5ce80231756146c1bd8bb5009a0f6c33280cb1759031e4f5807380e62ed40018b650292031c5cf82391b8a022c5d081a11b5a35f433281eb000606b45b240c780e62ed40018b65000e05245778bab06f60f4c5d6831f018e1c443378e1d173a008c12c804f165e057212cc00316ca0dec01183c5071d07ae02880f503d62c1a11cc23900062d941e2815f175606661bd865882bf000c5b2825902b901ce0a480728007029c1518003176a05240af80731745057e5cf8003176a05246ff8bb31756147c0018bb503322e6c124824f17422e9c0af8dac8547000c5da8149049a029c6ff4299806e396a0afcde90d9e1d0a001cbb30006146c5d540039a422ebc14c80031cfe2e72001cbab079e2ecc6908ba906e60c641b3870f1a9a057c14c8b9f014e05240018ba3054636b45d042a387c6371214cc29919222e847288e471746086c5ce81f511110a662ba80070a660a6401b81a3003613dc70242998aea14cc0af8d21014e0524289829907c636ba14ccbb31a423c2c0af80a70292220c3ab415f97662eac6908ba906e62ebc1e7831906ce1c3435c80a703322e6c0af8bb102a21344257861f174e2e944ce844284ff05245a4427d8cca1af413e8ba70102349c5ce866d1b2232445d080ab06262e6a13ec0811a4e2e74046814903aa32440cd876d1741096604a82591735057644d8ba30292011c0d0815d11262ec20aecb07172e011c0d08bab02ba0dec386871119a219bc6ee8001009d06865b280951736068412cc88703d7001c0a480f283432e5c44d8ba3047e0b6c5cf415d8292023444d8ba305462ed40458bab07a6031c18f8bac819735bc6cf40c786f62b82039c0ad054501b60a48efb17362d945d180c7173e01cc5b2806d01fa0962039cb9b16ca01b4316815d0196383c03940cb829218b40368af31732032c14c82e482bb052451f40c780da052413e8ba70c5a0b9414c80c715e62e6451f80cb80f639142308e010e79031e0038df300e72eb41e38baa80db09341278953173d001e00b8bab02ba2e6400383c5079a0f1c5d88bad08fe0e7a003c15d173201cc5cb8591015e05240038bb103d6031c5da83dd011602ac03680a717362e8c5b280fd1bcd031e5d580c7173e14940038bb103d6032c0398b970b2206840a68a25173507ae0638b9f175601cc5cb81eb04fe2ed4292827d174e091c5d08dad0d761c4459287c7175a32cc5d4427f818e2e7c039827f172d07ae0638b9f00e62e5c0f58bb504ff093c4a941eb82ba2e640038bb108fe2eb40638b9f00e62e5c13e8ba70aa2091c5d040c784fe2e6c0cc8b65018e14640398b9703d608fc5d1889b0b22092c5d381591b6e36d41b58baa84ff07ac0638591047e2e8c44d8073172e092c5d381591b6e365c057800f1ac61cf407a8b651262016a0f5c0071762032c0398b97029228941ea8b9b011605340538b6501fa01cc5cb8591015e358a065c149011a225a003c007173e01cc253815d1732032c00a86f103ad001e0398b9704fa2e9c0038b9b03d62e8c13f832b094e01cc5cb8591015e003c0a48ba505ee0b8c23b836d011a02540458b6507c601621b6c15b0dfa358a195c07305b62e5a003c1eb174601cc5cb800705b709044a9400783d62e8c0548bab04fe2ed42928073172e056c0ae8b990b22052413e8df9174e2e945d682f70e7e063c07a800684ff07ac5d18073172e056c2c880af0292090c33c8d6304fe03d413e8b9b174e0bf44ef427f83d62e8c121867900e62e5c0ad8591015e358c07e8e6904fa2d941958ba683d7226c0398b9702b62eac2c8885f0343) (ReplayFast.packedGroup 6 0x20d442e849308920f1434f8caf1c4a0a942cb878b036e21e45488db30d610d5615c82b700b61db430a832d06aa05a453880cf106a0adc437882304f20afc2e48d090dae30f42698af086ab05a443d432d82561db415c832d06aa20ca1e5c3cb10410d5630a8407056e1db424284a7104211841e5432d8c2a101c0958485094e016c15c8355065a1f1c34f878b1b4e15d426084bd0dd90cb6196874306aa0ae4357845310120c86190891f1049202602d8d088e870d5415c882c86ab185415b8743101212542498469102e205448f881308a60d52404c7430c2a101c0958485094e20246d2877d0f161b5c13c80cf083e2a2442a4809856e206a3a1c615080e04ac24284c1097a129c02d888282570adc02d812b0e86129c25e84c11c2a202441d885f11071a7c3c58da710d715d4376485f85720adc30a885f103620b46d28e3914d5217e42f8a890f8d217e2348a891e0520ee15b87431c2a0ae40b4883b10de124c544885c90770adc15c816910460adc15c8169107620d2358c5030d6120ee02d87790dce04ac69a4809856e1db415c816910f60adc3a18e1502561db415c805b15123c043bc86e7104229ac4194743880e0adc3a143f187e20f6a3ebc5c90bc61da437487d7104634d441a47d79c120d5440846ed8c12184c37641698c2a18240b447cb8f8e0b0478147c79052124c416474782f220ba376ca570b251bae3758a6a82d312fc0b48e3c8afb15f453343ad8b9a0b2430a85070bc6129c3b48a590dd234720bdcb5902b7205c069879480b7016c2af82b705720eb440888150c2a1d1c3e38d1307d2205c0bd815b04f105ee36e86810ee624d44188c9482b7208c40d8821058639ec5a389230a0e3b140ad896d0af215ec0bd8d94875b0adc15c86150e8e0b7402d855f075a1bb416488270f8e344c1f4828f0fb23192376c6150e8e20d21d6c6ed056e0ae430a874705ba016c2af84610c260afc1d684a709660f2c42883e91a2620c46a543cb857e0f2c69b43ad94b204ac5018d0b19860eb23e3c4b30ead1bb63e587c703e6157437684a71a6e1f3e3c5878d0f1e1b5c37186fb0a591bb630a82b714b21bb440e47cb8572157441746ed856e04ac30a82c91c121bb43c78d0f094e1d5a3e3c615056e1d1c2ae88748e8f101c25f87471c791a0616185cd0c12184c36a86d7193a1bdc3118e1905d914b616189931b060bbc67a8279052325b404c822b13d9016e02d8615056e3b442038a2d14e105a62ec863302d20baa02dc05b1dc108de2ea852d0d01016e30a8363068a016c57487c4846708dc1198c3a80b7182430a82b71a5a0d8c1a883570e62157c15c8a890e7e18940c980bb05221e6c02d80a88f8b1c8453847879456086a3c1c05b15851dfe501843c8efb0b0428346b19b4a21d233ac6750d611db630487308eaf296450184428e8f17643a1ca03087d1cfe56384b313e11cf62d685a50b6616e44f1436786ce121a392c2c91a1d1c8606b80d9003518a60a586288b0b127c2c24599893616621c0c14b07011c3e2e08ed28053024401445ef8bde19fa380c3c71b450a8e32482a28dfb023c735438d84d20e32379c5db12111bc607d8de48d1315b434446bd8bb2273a35dc3ff1d390136055804c81930b5c06446b5834a2b8a351c0b1199d1a2615c89a28cf30ad4392466f8a823b32336c1c7039606947524663813a28aa32dc3ff19fe050232cc09d00dd194e0208d108c5302440bf462581b6037c0218362859707dc6f7424b86e60b2a0ecc24b03b1187e2b68269073e268a30cc0d9069a10c22f3c5db07fe10ea2ccc36308e6296a2c8c57314a901361eb804c8b0b2d8c1ff84d6834317040d0457d9c5e263a29cc351077114b63a48440826b0ae432481348a5705440a787868a4b031413a4513844a086c15b8d808a0311cc4fc44f7945e38ea26bc80909cd133e22080bb12f103f660c8bf901fa2de2266c5c91c4d0c36168830d0e0112c634f8dbf1cce1bdc26882ee895f2e4426684cf1a65112e1608e6714ce141c3b984cf089511de30a842f019e250c2698d0888d30b042e283f10c4a141c3c784d308971bec4c743cb969a1e2c3c786d70dd21bec1e5827887e3129c2678a590256348a1edc5cd05861a7c2fc86631a121b8437b86ed095229cc1e5c98f1a7229aa1e2c4931d550e7e0e381cb0ada39821cac731051d0e3e082887c8703040c5c7436d81a620a21b5ccbb01d6294a1b4c3491d1d0c3e29d85c71ba10c3631f830f061a2c643184367827e05140b58482865702044ec43138c96346214cc20505310be61e684d106ca1c8422d42eb8efe18ca03bc7090cce0d9403b804a85370264174829b05d50b8e1e484d109590b6e059868885470ae42b68ea685433adc59e427f8076340a13ec09d04bb00ec03742598bb22562122c4a909ad08e62248a4883d70aa423e41d1806e016a0d6c56b0c8e0fc20d0c6471581066630486151c05057e00b8e0682bb034c4294149995605245e6810716dd052608080fb16d104d6134830c818f08c46e140a99b0e112a03cc3ff08e101ce2b8851480db026469f404d849e2c72005c0f501be2b0a003c0bd0281001628082c305921f12001c007173e000c002857d0729001e2c28003800e2eac0058b97000a000c1e783cd01562ed40368bb0800f001c0058b9700062d9402680f501fa))) (q (q (ReplayFast.packedGroup 6 0x185415c82c103e6033c5b18823058617340ad86230f161e343c786d70dc61bec177817509ce129c296415b8c12184c2ba815b094e0ec46c1415b856e1854304857507ca1bb4320815a8583176425b8633167e058c17540658756019214dc2ef1c5e386a11fc85d089a210a11bc1d5192208fc10d41818302143a10bc0df0d76036a107c0a707de1522103c0170026038a0d7c2b90fcd060e4128541105d060652e81c30a2d05ee19086aa82bb265c220411d86da187207cc15d056e016c0cc814301f2304415c860907290466573878081f3057430a860902f6139c07c82070226317c304815d0c2a05ec27382070226044407a821503e624e207cc15d0c1218540bd8641056e0ae43c0815d0c2a18240bd84e701ea132c02d82b903e604641cb820f042e060c0aa818101f208dc08e8c59035e2ff211bcc3917ee06be23683c906121dea08ec0f5033e1d143608ddf1b2e06bc3bd8b71023a301207ccc57186e302c0cf80f90ef50606089811118e608b40aa8b83012e31dc23683c90301060e6428c8318aa055c23683c9095a1cbc35c8d971d521dec5c38cc7181104660ae86090c2a05ec27381190886044c632411993720574304861502f6139c02d82b7057204640c1823718ee11b41b68818846f18240ae81830c2a05ec27380f500b607cc103811118e632cc5c18c691af631b2103c17b0885060e0ae86090c2a05ec27381130885046607a8bc70232044c08e8003176e2d9c3bd8cd10cd60f0a0bdc23703062f1c0ae817b09c2060c1aa8127025203b41784183846e138425a84b7097205ec0ae80f50996016c10382c103062eec5ea8397041e085c10a82f11dd630c460d8c17183e02bc616819f0046193c0d741838996057425c84b7096a138411b8207058203d40a5809505360f145db877b1b2e3344355866b03060ba45e182111bd62ef2174c2b705720ba416e8bca878b13840ae8207008e12dc11b84cb097212d4160829b02420fac13f43219b2e1dea14dc2b70572043c16e800317ca083c10b821517b62f5c14d8bdc858303d402d82b7057202cc01082dd0642025416086ab0d52377c6bc804b08de0db45e58c811dd60dd463f436d857e0b2441a4321985e30ac0aa8bbb072e083c10b82151dd6028404582271862306c60b8c1f185a0c6c1e3819f012e35b2160c14b1bb1081e11b84e102ba03d42658321040e33443bd82c08643132c0ae84e1046e0c8405984b701ea0adc15c86ab0d52365c6bc877b06da045416e8b67170e083c4938b7a86db2dc41aa8bb6840f132c0ae84e1046e0c8407a820705830db40a5817f01320b0408a8bb7042a2ffa1b6cb75022a2fd2103c6c3019e08dc27084b70972057407a84cb01ce054c090836d06aa0adc15c81f3177605fc04c8bc3040e2f043a28e4917950db60a980f509960db45dd817f01322f0c10382111782067c5de436d819e039c090835581360f9c019432181ea016c190877b1b2e3344355835506da046c5b3820f042e2dec0cf8b7686db000c107821717b6067c5eb435586aa0c840a980b701ea0db408d8bd5013205fa1b6cb67072e085c7758b9316ee37b45c543558582046c001821517b90b065b3821516f908de270817b02ba132c15c82c1046d0c86190810f02362dc2190cbcf022a2db2160c643051d0a966798336846f03d411b80f503e603b4613814b1226007401380e317c105ee0ae80f5056e0ae430a81f316c62ae4775817b0e92043449c417b8c1216142708b631c2a05ec08d8c1115722d8c304858509c205ec08d8eeb178e18245b1811b0b0a138407a84cb046f30143bd8d970d5618a461341cf811e2d520bdc1270c2a18241ff8237051d057615b805b0642129c304861505720b04152815d16c6033c13c86d50dba32743b98a671a6e190c419415d839e05740bd43218c121804307861505720adc02d82c1054a184c74384e702ea37f40b08163065a037c1908355039f20ac414836d039d0d562be817b8c8605ea190c81102b60b0c5f242c186420b04433432186aa12dc190885d16c6033c13c86dd0ee61cc464a887a875b210c2a0887486ab3a1c273818f02c2058c757832110ba0cb61ff843c86433a8c0e742a58f2a0a943d482c18bb212dc158c62f0c66013459f42a58c861e5c3d3857d0efa0a760ba8b0c82f721940b481cf10b505760ae8efd02f6205a0aec5c50bc61da437486d7058209e4375877d053a0574231846b0a96399a0e7c71f084d05a676d87a680b70adc02d8ac7140612cc221412b8e7e2d8a02dc2b9056e1db402d84070c2a04ac2ed82a5056205a40e78321065a207c16187891dea12bc40a853f123e204a196c47708950c860e7816905720adc02d876d054a0ac440884070c2a0eb43c484530641073e0b482b9054a20b454486811d7505a615c82b702d221bc15c82b702d220d430a82b9056e1184203805b0eda05a409585c3054a0ac40e782bf1045073e41a8789039e247c4218453187a1f5c7488d39168d0ac60b4887b10da1854419846107960fc441042a58256176c2e1876d05720adc02d87f102d20a9430a8355065a1f2c15843559e0220cc1ed8820865b0cb4249844911d90cb640b882908d212c2158c7d1056223b2152c86f10f60f1442e412b8eda0ae415b816900b6101c30a812b090a129c196835510f605a4309886f1046) (ReplayFast.packedGroup 6 0x16bc2d4843283332ba40cc851684a3094403341d583aa24ec2e543418ad2145c47c83408d831b0445e84570f611b0622486da8d5f0d2c35746bb8ad236c428846b990fe112447745678ffe159c41b46b195460882357cc5b0a1e16d427a83c48d53145c288835714b904962db81248a7f07446528516824b24dc28840a3824a028c0914135966633bc026813487db14fc3fa43df87da0f7c045469f8106021c0ca4691892e2132340ca8909ae0d8a32fc4990c2d0b1619982c51962227a32ec2c50fe51946328853b0ba2115c3dc46518f6e115c46744db8bc61dc439182c50f6e233c3a384da8c9f112445f46418a76174422488c08c7b14ec2b188b68c4b19241eb858d07e63a14188461f8c3e2362311cd6507b20a82199c3330a760d5445b461f8a762372234c66f08d219bc45645298a522242150c40109360a8230ec5810a5d18263248cfb1d86022a2d6ca031e11165e03f8083099115f615c861e8a8b15043f942458f6609143da453d8b8216ec2ff842e84a30944328452d87c63afa201c61314ed0d4e03982228687128c1a9842f085a0d0c39043538946100c202872106a610d21b6c21d06da0882294c5411129142e02f8a4c8a0b195c42944d58ab21a7a254c5c5091a12a426a44ff8c22181c2c944338ca610ca274c17101150ac625b82b089af0cfc39042b18c7a0ac2269c34d13a51026204870481bb02f406e44bd81ee1c2a258cca9151a0af40ba896681a7114406942858952366a063c2c90b8a0bac64a8ec70ed21d9c3b98ad102a21ba436f86fb07a23a5c1428e430132031a257c5d914950fe627683f8895b0ffc38244859d161892241c83d092a20da17ec4c501150a4631f82fd0521051e51e8eaf028d11f64c3835c86d71af41b544779b0a110223ac56d0bdd11c64dc875b05b20fd4529446f83e23604123863088d314ec4574327864e120a069c0d31879118e1df8616889713ac294430d856a0c32214c8b111ae14f446d42038b6e16b42d985b90a6a24fc1014427848e1cf220fc5bf0bea1a9474d440d8b82260c214865287e313d40d1851086d70dac65d825887cf00d402c43db9dfe21a21e5c321028d0f163908430867b1084017833c8787103c206801a8783030471d43b19c760cdc28a4397878228aa1b6c03d03950d5624a87f082b30d540a9814d02b230321aac355029605545f9435597de2fb2190c14105650c26115809719c2363a08ec11d06da208a177cb5d0bbd0bb62e0892885d7325464f872a85d31fdc162c53b0fe90b06226844911d50a7e16e873b04ad0a760b68161138a2932148c631163218ca12dc7011b8e367a0c0c57103022ba41a0423f88fa385423a842e846315742b0890a835f11c42da8a6c816f05ac0a1407380b61db43fb405b85721f9c039805b03e609e436e8773016e325207cc5c90db1016e07c82b71036016c15b80f91dee01cc0d782310892205a118c2b716b2205a0d7c3ff00b60adc07c8ef700e618546dd84531026247c6968815103a158c3c4416382c63aba051c0a30a9103fe2af884480e703e415b80ff035e01cc224881a80e706bc07f805b056e03e477b881b1032197c1fd842516120cc42828289036e20742748072835f185415b80ff019e29c440b40ff81f20ae407f80cf0c2a06bc538882d089220a20d7c0f900b60ae407f850b0b9206bc41583fb084a2c2414485e3036e13fc2748769105e1c6c55b8072835f185415c80ff019e29c441440ff8b920afc07f8c951d222d1c3b487670ee625b437486df0df61a64649828505da36441188099058a109207fc2bf0b92033c07c805b057218540f98a710b9e03fc374869f192606bc17786f50a96166c20a87ec835f172415f80ff0dd20a7c39c80b319261b5c2ee81050d9606bc14386e30df20bb404c822904b61b3c36686d10d1635e4356887d1b2605fc32f80d5005a09da0d7c175019e039c0adc28f024503fe15f85c90dc21bdc142828705de0a4417640f980b60adc15c80f9035e190c0ad82bf01fe033c5b182e90b9208fc14e86e919260bac429841f082a0b02175c2bf053a1ba414f80b30dae09dc649802d0b920bac184898f196a1bec231846b0a9617e2184c6150c1205d408284e701aa129c3438b4d1b1625b2175c2bf053a1ba464985c9083e0fec160c7610a961a7a11fc6090c2a0b040678b6305d20fbc11f42e9819e2d8c3048615058221ec0b480f5057e1734174898f1a4625bc65a86f70df62194231846b0a8a17e2174c2bf099605d427384a71b062d3404c814d113903fe0d7815b057e182430a82b9056e03e4160864305d209e436a86d7193a1b7c37386f719260a7c43d89430e5634dc4c98e4307a208d407f896485d306bc0ad80f903e602da14ec6150c121bdc3c582ef053a36920ccceeb0a2502de2e482bf0eb209e436a86d70dbe1b9c37b880f053e0bbc176822b0e7202dc07f809913da03a20adc2b70c12185415c82c10c8606bc0f9815b061206644118b6307fe135c16184a70f9e34520ccc6090c2a0bac0cc84a71d9e139a0ccc2b7035e182430a82b90582208c65a819902ea12d42734199835e0bac06f819903e621ac1744309926a197413c81750daa139c64e897485d70adc0d786090c2a0ae416086910c860adc0ad86090c2a0ae416082dd051e2f7a174c7cf0e55056e15b81af0c12)) (q (ReplayFast.packedGroup 6 0x56430a820b18a208a415e81cb0336068c66e8c40857b0d34020843482b32a8c62e856d03e61b441cf8e5f006e05620d5c13d066a11d416e800b0ada028c08e85dd051e31741f483f30a3207cc1b782bd0c2a100c1748d030a26086c5e2819b0356024c66f8c4085d300441a6851304fe10d215ecc5d03e61b441128e5f013605660ac8c4084e706144b3413d866a028c09d82b707e60fa42b686d103ca04f429642458c7a075e2af88b4836709cc057413b8bb604ea0cacd8106d905661848b7e827b1094222400b81460fcc00583e3014504e615c856d0d620e32057ca57040a0822005c3350ada028c02d800b0bde0fbc1b58259057a04dc05786c1027217e47878e908273060434e83e9002e0e6409c84a4826f18ec2b68a5714a6164a057c00b066a15b42f780a300b619741f785d903021a741f4840b01da341c252400b866a016c2b680a30bba0ba40c08ae9001e130c1da81d707de02bc06f829300aa1b0409a819302b209cc0668257148a04f4787800b0ff2173c12282fb18310336139840b01e204dc06641598bba0a4c09a81930ada016c0c0800f0d820154002800b01e20fa452b806f044207743f28d050fcd001616e8193000a14ba057c0a3066a0ba40c080ed00b60c4c2ee80af04e605640ca8257017a056a0acc27301da102c54d843c815f028c19a856d00b60ba40c0800f09860c4c2ee828f01da03d457481d7015e13f41b782dd0366295c0ca815b1cea056427c8c0101d21a6463086bf0a8513e616e888f114a15144c441b381460cd402d831305d215b40c0800f05ba02140d9801713360fa40378399044216fc29f84a50b1d130e57486eb0cc2397c7148aca85d30cd405185dd09f20a4c09a82e90bba0a4c09a805b09860fbc2998445888a080e2d28202888b176c54d820903ce3264222816d148a0ab2299c1930bba0a4c08e82dd0a5f3c3c61044f9866a016c05185dd06260a3c27c82e9876a187c1f785f90a82178c3b38c9d1dc61774174887089f3130c14080ef08163264221801102ca038c65644c38ada295c04585830985109614085b90849130e702853309f2397c1b6442581de2a6c22143138ada09a467783ef07d20c4c3248609084a0a0425285a30b62185a1a0c2590bb2022c4dd84c7087d0cd605183410ba20cd432e440d81d605021a0c0a3081a0d0429783f30c3904e620784c30272122230ec5690c76096457e859302661ddc22142598c763abc52982588a5f028c1a082d987e60daa075c2d901d5103605183ef066a10342ac852f1e22150458445bb88e60e1a1a0c0a307de0d0419a80a307d217442dd45f9913e14ec45045d19a2e0d2c53e84f50e6a174a2ddc3550b7614ec3f945bb91aa1c5c444434f8d020ffc53c83c5070e17dc0868db112fd0d062dd833501461b042a083e91caa0d3c1a080ed0d750d3e0db834e8b771fe42068e551cce16062af87ea8a8b234c22488c48a831904327852e8a7f101c260877f091114be2e888ce8a53176c1ff84cf14e104ee2c6813b0a5d0a062ed82808a0f20a424b8826884b176c26080ef19c90d561aa87ea8827215c24b884a869f09dc36e84250d7217e219ac0a3069e0cd21fcc6a90fd90cd620987e30fe6172424581bd07f20cd43f644338de63c4445e44138fc61c5c3f9440d87d2028a1f6c0ed1b610eb627783fb05110c4e34286d081471fa405183ec813b027411042ed9dd2253a0e9c2a11511028e05187e882571de464e8d37058613443ae406d85d60b0c0368506818f15cc17640a383a61774095856d0146127c0638ae918b610cc20285cb052604d418940c783a604ac05184750a321034063418389721612063c5410b82127c32386210cea0b742b683ad0a52060c0638377163e016c0d0440d8c8e074c24f856d0b820a8c6778cd70b020fd4209860900ce062448784e6814704ac2b681d30a8a13c45748c5b1d1a028c39d86e2814704ac2a285dd0db60a3c23a8ae903a613c4746856d18b6006c20282dd18b623ec1dc84f10b82176c30e8ea1081a16ec06280a30a7e3c3c0c98c211586001236dc54503a613c42b7812b0ada2ba41dc82b904d233bc2c085831dd61d34110896703660a9c37144ad8b8212b220fcc6d06f62e0a095c1d30a8a1b6c095831387720d5c2b48c5b11f614c427885db07fe2d8c30e840d083e0b74750412b83a61b6c24f85450ad223ec2e0831303de04aa37ac8bb119a2d6c446412b8b8215a424f83130c8e0ee41ab8c5b11f614c427885db16c6161409586f50c3a103470584b90b0616cc6a28ea08def04dc78c46db8dee1b6c2a246f788a61fc237ac8fb0ad213c471683f103891bb651781408dcf2184248884a8dc3114c43441d38d9a23ec0db86ed0dc21094453845303a622f2370c6cd0dda1b8422684491156074e57488fb077201142b4864707d6074c37346e38bea23ec1dc804509e216fc2ed86e28de7124c3f846ed8d9a23ec1dc8045038a068c36686eb8bb6326a373c6f306b5074e70e8ec303a51b8e1948e9a8dc31b3436dc8fb036e1092368c6b1043901b62bd806c87a3191c2c9406d992a1dcc37d82eb07a23b144b8815100d9034e2e480d28d9b1fcc2a087e8813f027c12e456f86a215ba361c4bf140d1aa624b87ea85f714743dc42f385e60bea2e5c72115d910ce00783570d52316c2df850f0b6a) (ReplayFast.packedGroup 6 0x200a0c1c48b0b9e01f636184bf00f903ae018800d0bea16fc3f3800500e606b4016818301d606765a180af036e11341b4883c8307001401887e7001a00b422480eb015f1fe45a185c90bc21dcc37d87670dbe3274161897105361cac67a80af0a5602642bd8579033a28e2075c5d901d61b241ef41198b9217843b986fb0ece1b7c64e87690dae217413c82c312e20a6c3958479132500b603c87ec801b1f9c0188093005a0fac2e4800501ea0464006835f1c4d00b601883eb005a001404980310fce15ac03985c90bc21dcc37d87690dd203d408c800d1c4e157440e806b836611ea016c03107d6001404980310fce07cc07a8119001a00b40c1855d00d621a443a844900d901ae039856b0bb21af407586c914ae022c0358225036706dc5a1418381ea046400684cc805b0014266855d10ad00361ed802d0019046625182da8063046404980310b9200140d981830bc21d9c3b58c9d03760b2c10c82711c560a844788b4284e3001415884cc8377172400285e10ed213540dd827085430ba44b58ee312d1046617185710b92060c00285e10ee61bec3b38c9d0062191c0d9811905f60a8410c88510e5638644b842fb8b9217843b588b305d3157c282411982322ae2171c183000a00c404982e305f609c607a8005082600b413842198c8e0862171c56d0b9200142f0876900622ae417481198c6a046210cc9b9096e11c44a88780836712644fc84b300fa1d5a0c1c183000a141c2e482e31c4d060e165803081f3033c00280f88233127c2e080730c8e06840d981830232019a018c00500620bf410c86b91caa133210cc5c9000a17843b486d707fe0c24229887f04321332184c3ff0b9200142f087690dae086426a84cd0ace2d0c0db815885fb00c400282fd1caa13342af88450892212217ec5c9000a17843b486d707fe0864266855f109200142e485e10ed21b5c01883ff043213342af809308a60bf441b8a7d01ae060217ec0050b9217843b486d707fe086417dcee109990ac62b082b08433122c10c40318bba0a3c01842e98dae3aec54442e38abe209a170c5c91a0a152c3b042a18abe125c266427184e20fac7704271800a00342e48a4307d6104a07fc2b701fe1c8209bc2b701ff09c40f38cdb0412001a05ac401130a3592049c137000a17742e480ff054202d43c985611c4e1e7404983eb0d950a8607f85c9026e001417082e90bc21dac1ff807905d6133424582e31a5a10b428082a085d715842af87bc85d30b8407f85c9000a17843b486d705d23aec6d542e98b9200142ac85e10ed61e8c2a6833106c60b8e3cf86570f350a863d084530f3103fe09b8005016a03fc16585c90bc21da436b8b4304f206dc0168d1b0ae21e746d984151bf61e92016c5c90bc21da436b8279005a2d0a07fc0b50bba04dc00286cb05b6122c25184cd0abe1e6a05ac137000a114405a82e105c60a8424584a101fe1332150c4510b9217843b386df0db203ec4c982a110b90b8e228882885c302d4165c5c9000a17843b481bb8dae3aec5b140b5826e115c2288855026e115c2e480050bc21da436b82cb0916128c266855f109100b601685e10ed213b42a681bb0ec202d418e82e110f90b6e2e485e10ed21b5c165cebb14e10a260f387fc83c713c438741378bba0a54018c00518f100362e485df0ed21b1c6dc8ce91a92157437486d7148623cc006855d192a1d9c2e481371485003601884ed04f206ec144831d016a003432a86c507fa11942338553147634d411a81e2858b131c17e42c1883237ea15ecbe9172a040c61942b18abe200202ac055108d0a9e047876485431764158427388d210a2129c08f059509161538426847317d474d4229892608e2064c0850191088e0a882e28427041c16d420b8356111a0d9c6470c4106ae47482c108a623da0cdc56d034106561508399010e0394311413d8bb60ffc4bc413b889a11643ed413789da153420b859a81e3127c29440af8aee0baa051c171155901c610980708127125c3cd4055891a2122005c69110b100160498335014617741f483f307c600141348cef026a04e41498685197609cc09b400581460f8c1f9800b066a001409b808500a9016e48c862e80ab0f8c1f983ff068100162ee828f01460f8c1f483ef0126002c19a856d00b602bc02a825314ae04ec0c086af03fa064c00280f1015104ee122819480ab028c1f483f30bba0a3c02d8aa30126391c1f7800b066a15b40f9836f0cba0d2c35781c303263c3c02a8c1d17722dcc60c8c23005604f2057c05b01460f8c0058335027602bc0d982710302072c1a6804114f104ee19a82b701460fa41f9809307c6002c2b686d10d0a079c27f8d2d00b6028c00584d30395016e05183e307d20fbc049800b066a016c1298a5702b2091409d8195823a0b1209dc09301460fbc1f4800b02b20ccc09d41598696174a09dc093076a028c1f983e907de002c19a856d0276194426d413b87fe0adc30c806f0446079c1a784d70275016e19a805b0126028c1f183f307d2002c19a856d0da208943428eeb04ba13fc21a413d8456363a09dc40508620cfc39d86f70035024e09e80a307e60fa400583350ada32f404982b904d233bc0ca801100de15f2049c13b027a0cd423a82dd001615b40518cbd023a177414783e907e614640f9836f18ba06ac5518bc50126)))) (q (q (q (ReplayFast.packedGroup 6 0x4b605e83b0820f007c1f34105803e04140838c43025a311c18d8191128e312c6228411011a31241b882f91d9e30620c8c107025a311c1b78c43063610444e988e1177e00ac1d183390dfe35bc6cf8c44825b041408383630bed041e2398107070a2de40828c451892010c623808d01ee340c5df4107820a007c6228c4900860234483894d1b32311c6818bbf01ee01645bc4105988a37041a38c4901fa1fa2080c77b181d03f61bb8c4c81ef0de4056c31f078e0a0c37e408d803e03d40468c19015a2de40808161032202b45bc81011892041c5ec80f50176085a061c58d187d02b60468c19015a13846258c4901ea1a0c6218c4d188a378c38486b30ea61e145ec8ccd186902b60468c19015a1d4c5ec40ad9892023460c80fb19822fe2046c0f5003e02345bc80ad17f203dc3a78bd8815b02345bc801f189204140f68bd8811b0424624401f8142029c5df8b7901fa007c0e740618706313200fc6670ce6030c62780a716f202845df801f015a30fc0468061025a094c0f98c35148e30ea1a4c4d1189503f605380ab00fe03f2117c2a91875030e0568c3f045e029c5bc80a1177e007c0558c19011a2aec55e8c45079e31241bc81e90cca199c6b787130ce605440a5814d1896303c5fc83490186029c05589f5018610e421b8365062e194a1a4c12d186903f607a8c1916f203f40818d5917b10a161f88c9684ab288c5108616843f16bc67585710a1e0d241de8601043e016478680810956088210fc3b304a1080e56a861684030b4467783d71329077e2e682c9050906e633b83a5074e0f24048821f0d1a05f40dc81df04aa0802031c67100c506162e3844b0835060e101818282e706140b9441785763c4c15944158ad23a7a209c1a70a49102e4b382b9013910262ed84ce880b10dc21c81a8880702044df43fd9b5628aa1fdc7ab0f5a1ebc5ad87b287f31f943f787e316b61faa0d7c1af00150f8e673860716590f3662283cd18950c1e45188df1132236c183888a87c315c427a81c10a29027604e86d087b706a41c943c5945e38ca1dfc5690d5d06f60de87aa862b1814309831486bb240c1ae8430875b13ac3ba4393836208621c6c085010e162a1c5c65306ab00647494009838e00221a7c44d08a621521a0c073018d068600285c9068213b42ae81a10bc10d063f685c90aba133436c84230a990cd67068b42802f005c0a04333800a06ce0d9831c865f01cc15d431d8012003202ac4fd0e3100c60188054816b126c05a41998ae2066209cc2690271077624d848515110026002800883af17043a040098012075c34480a106d5075e0eb800b0ab20c720ebc32f0013001400441a18a9a1da43b383310c7100263fc800903420d5474041a18342158c3f541a18342386c3b486e900160ccc1c681dd1d2e20720d0c333001217140d085c11c3e122c19a8333001206842e08e1f09161714713800b03ad0cd62ae8e26834339542e2800b1dc2389a004c7eb066a0ccc344809b0ada0ae41a081a1054617dc004838b0fdd0d062b183f91d010cd600587f2866700140058333111a142446c43339c361da436b83928653029c4a741d387fe0f120cac1d315120d8c1928194858321fc229856682b3198c4b3400b82b21fb42c0815900163954194400b8b9223ec0ac80050666002c16086d8866700341998e67065e1fe2199c44d1cdd0cbe4dc86bd07ea32ea189c4bf11e905660ac832f0fd2114c18983550b022c22197c3130fe10ca600284cc863b0d54266431391f600145b180cf18a60ed436c43098bb225f452042fd82d6022a102c647040904ee09d895b08a21f4a17dc64b04090ba6194807085c71a540fe822085c31f741c587d485b7026c32c8120859717c44a442098412050215fc93d0716252a038c1a913c100f601e8070856317c40d8846e854318fc1698588853715b40408263048e1b441df8220850f2194248884e84c309841f0413f810e04fa13cc9a904f1073665381cd0c6109e66fa863282f320cc0bc886c82db291412b816d055902260448eca84e316ac2d4832e8453255c4c0896284333bc410e42058be6197a0ddc79d091e1e7a0d6c979002e38820d5c733002e0e720cec4b91db902be4c68c89171202ba0c1cab30812006a0bbc7bb11fa113c3e1411d8c6a019c6ba8d311545024e0498c78820331240808bf88233046428e851f18e10466622851b189d03ae16987be8173081439340af99122e32049cda9170901f6053805c80f322e41c588ca80db02246eb406b98e2313c28f8c7c80631254463402d80660892006c7e7000a00c404980f5001a01e403e802d07d601b440188070b9217843b386df0ed21124114806b0ff501b62e485e10ed21ba42b08dcb1e061332035c6e9057e34d4763814b017100b604980310fce0014006807d005a02bc0f980f500da01cc2b583eb0b9217843b986fb0ed21ba4035881a80db172411484490bc21d9c36f8769023a29440bb80b900da208a05cc6e90b9234d4170828701720fec43140af80e615ac298869d093a17242f087730df61da4374806b103e3b6440c407d801a00c43f3809301d604641f58079000a0fa403e81830ac206ac05741838b9208a40ce407d80f2172429881831c4e15840d5807d10160eb4402407d893a01f208cc07907d6172400280f5023200140c18e270ac2) (ReplayFast.packedGroup 6 0xae624802b004f009c6278049188231240008bd9005e2de401081e90cd61ab4021402f804e313c0248c411892312c0ba8007188e00045ec801f009e00bc1168233187e395c14c816b02de30d4607812301661a0c6268c430a060c6c1c7833d0da61a3a027c099018500be0138c4f009231040a787130d4e00ba021c14f005f023402180c2804f0124620814f189200045ec823b005e310c0278bbf004e024403d805700c901ee62480fd1889015e54f81e8809f00bc7758c42807b0e8c486402f800e311c62480491882053c11d802516f200045ec802f007a2efc04883a31dde396201ec36f006500be62480491882013c0488099177e30fc626802f0dfe35bc1258c44805f001c623831b00022f64210802f067a0ce428183a1007a30d2027c007188e053c11d802516f20c6c0008bd9084200bc6db8703015a0ce2012c37f012a2a7c01240499896007c024890f189d01266258171003e0f5457d8c3b000e154462340299bba1a6c388891c800f001c5df801f07a60edc03780130731001e624800117b202340138029183202440248c4b07a6001c607847f1966310c2108d8517f202c425e890d09960e8470785d902b9001e0148c190092312c62480dd02de001c34580e8800f1aac0034029989200045ec808d00ae2de40478c4506f21bf40148c0f0426013c0718c428053015c5bc808d189231141bc86fd0cd61adc33386b30cca35bc1c48029189600045ec847f1966310c21083191aba289c22e833d079e14ec0c24057800204146228c490202015c5fc837100f6313202bcc4900022f64046801f0222015c01c8c4314f21f32080cc45189200045ec808d06de04046218c4d084201ec5fc8111020e312c6f187091aa635cc5228c0e820f1384660407b988a0c640008bd9084205d4013808d003e02c40258c4b02ca041c6ae8a2700f6046473688e31cae1a4c34d8c3b0d661bbc0cf833d061e1172083c421004e1c2438686b30d6e0ce422d849507561362025c6f119a6378a024c38900520004624808d01220544268817f02021aac6218db5020d00a65bc808f188e31240008bd916f20084046801f07a6012401483f706de012c3328d6f08e6312462181079bc63112014c00117b2008404683a1076e0ecc5df8c4306fe00a2024c4cb189200045ec8b7900420234024866b0d6e11cc57b8c42809f00045ec80b30cca199c0cb86730262007c0ab8155189631041ec8cc91642013a06ac14d00022f640588091004e023400f896d113a1a4c6cb8cd1099619cc6a986ab1baa03541d083a30822310c01c838506b6251c18b8c4b03721952074c00117b202cc0468c4901d221f45bc81058202310a003c00117b202cc0a586a10262118400f8d99020a313c6248cb3188600045ec80b3011a21f43438d6f000e3112082c08d0486093c61f8043188104061928039070a376a074c00117b202541098c43196631142308379070103760a5800117b202cc5fc80dd16f2025435182130d42310c09880e388c232ca06ec1750002048c5fc8bd9016602343418c4310fa239c34340438132249201dcde311fe21f2015c37d189900060008c44804b00940f44001800200ac0218ab8805700ac1f58000805700ec62383c7003e09745df804318860e8c015831918920dc400084cb011a2474384870d0d661adc19d81a108bd00ee00f825d177e0004265808d00762fe406e83cd09c230640718eb9181d038e0bd8628807731240218c4306e202347118b790dfa19946b78de31896361401d40dd9892010c62183710002132c046891d0e1a334435b877b08be303c18e80bd1c7503066228c4906f20192021cc45189234845bc83791a422de47758bbf0086023437e86650cd6362c35b80c10822038c05d80bd02022fe2060cc490002132c046845a80cb34845bc404f9876094c61f403b981e0004265808d06fe1bf433586ad0c52148460c40298dfa023c4d740018052041400083e9040e3842003c3cf1ab900066248001000e2efa000c01f000207b40328b791886311c04682a6800f00ec0828a850003311c0328c4300520dbc6268c49000200ec01a8041177e2de461a85031b3900065fc8c47009e0234014836f188a367c3868cd10ef6303c0328c43020a037408b8c19029a03a40008007015b0e841d1809b177d001e014836f1b3e1c3435b87090d660194621831b011a096c19d84610342001c22f816b0691013e5fc8065188600a41b78105011a2de4012804f0cca362c3bd80c0809f2de4046804e80cb00a41b7808d070a2de46228473188e3bac0568bbe805300a46218c49020e2de41bf8065020a17b4114812d834222c2032c0cf020a17b4624815300ca082c00f84f71a7630d40ff8bbe80cb156c0148c431892041c5bc837f020a17b422a808d03e604b43ec817d0a2a0fb41788065177d05f662481050bda11540678abb036e09ec36a86df1c760f0405f83ed148233d4418412d8052310c624810716f20dfc01281050bda11540468269166630fc085809717f236c4025812d0cca239c607415388663422014c029020a0cda060ce75181d00a66228105011a2aec06080bb017a33cc5fc8c0f0742054c3bd86931b2e334433986ab189236c422183090882129c2ea883103222de466a8c19077a2efc0148091128a05f20c8c66b011a0de437e83bd177d)) (q (ReplayFast.packedGroup 6 0x5600a800f19f208e2068ce4d1601030e1cc83668183243c18840b992ce15f4697806e816f0d0c04d40b188021b940ca40ab81521e42013c0ab004d02b62f9811c81330dbc0bb404d8bea13c42df857115d201340c14095800220fa047ccef07ae19244a689070e9a01dc4b3869704020b92046c293026901ee31d85f1068101de15c826905d901265a08375166100ee002887680730e8418e40298c7e35fa003c4a10b2100061f585bf0ad2000410289f900e60f9406840018c8600ec1f580790ad20fac74f803b007200a400080490c8e01dc00380df02d22daa03bc56907d63a7c01d8039000201243238077000e037c0b48bd280ef191c1f58001007200ec2b48e9f0f4e01240818109000e037c5f3403b8076012401c800d05262cca01dc3e5001a0fd401d8cbb137100ee1f5800b00720f141f78029000a0fac01c80010092191c01d807709ce0af424584590276159c74040778092191c003403b80ee0ed41f783eb001606dc01c80010c8e161400281bb00f600ec09d407b800a0bba03bc647000216142b484f1009a0ee41f5800b07de1dba01dc2eb1d0100e62b4803900760136530851080730fac1f785690c8e000402484e7093e0fd40148c150076143c32188a9038a0a94090812900720a3a01dc0011d6100e6677813312cd00a61f7800107d601242b485bf0c8e083c28885d30b5e16dc2d4803913ae001e24f84e6800312dc01483eb0076129c0008005009a067402484b51202001c03b899512f60fbc00584b90ad20fd4045824d0b7e137429b81ef016e208c48d87e905be113442e87490de900ee321804d0b7e15a41f58029000e137429b800110ee19ec277807b0aaa1d4467e8277036e00ea03dc82103c22032026c4b7000e12d42b485bf0c8e01342d78db109be3ab403d8593132a33dc197407b8ad216fc02685af09be36c475680290c8e13d424085b707ea2bf4159832e809b0fd41f58029096e0fbc25c8901000e12d42b485bf0c8e14442a4825109be01342c98afd011901362b48511132a0232012c00d0049001e25a84b90ad2191c27885db147e160c003859280530fd425a84b914ae0fac2b485bf0c8e137402640018aea01ec0478099015a190c2df83e507ea13742c78919016237145778a57051e15a404a800111f600a2058c4dd0b7e163c25d8a4d04220adc10a8ae911f608dc01740ad833a01ea04cc3eb12022464033408f87de0fac480800b011e19a4128408f811e12e425a8a56811f191c0478a4d07d6002c2b485bf09ba163c48c808c811f0fac005808f09e20ee402281c5034638b2047c26507d6002c00285690b7e2c9c26e889312320c040b78ebc80f715d403bc56907a10136039820315f61b42024c4e10ad20fac74f8077009201342b484e30b7e0fac74f80770c02012417a807b07ea191c2c9821115f901de2b485bf0c8e139403b804d1806164a046c07501290126024818d030e15a41f586150c8e0fbc046807b011e164c05c8211012b1bb420b408f8092190c2b483eb0c2a0fbc046818d030e023c20a807b1d1200342b4828500f20b1c7568073082d0126047856907d6185432383ef011a0f9420a83f500f616fc58a804903120c1409a85370b2607bc045824d145e03cc1fd8e330291012603982bb00f6191c30a83ef07ea2c5404783e50c8615a42df86210656063c03a8e8502c20acc33e800d0091023e3218303052e0c0c03d856907d6185432383ef011a061c0898073065e1f04661832d00ea28dc190408d8b323a7c193407b8ad21384758851080ef16fc2b482050c8e0fac1f284e3040501d60d2848080d700343fb40658e6e2362030c1bd0f6d015e30b85a50555013e2b28aa8809305243d34043800200a60148876807b176c729813c807719242b4800b152e1fda017c28f004b21dc20e80248053384c035402598c2319a00fc41d1841001e04082431d8100060148c45004a30640038c4700022f64046801f099613846248c4b005e04445bc80f706f22efc6cf8eeb0e1a310c35b8af4805f001c623808d148a27e4607846d0f3d007e0128c190052001c6238c45063e00045ec808d003e33045bc8021189203dc1bc8bbf1b3e01dc775870d0d66310c35b8d6b08420e8422e8aa3063900a65fc8007188e31140148d9f01fa3122015c3dd0c5a2652014c00117b202c400380251832023400f8abb0e1a33446ee877b1dbe312c6078c41121e328c0f58add146a0aa417f862b0561009e2708946804b00a40038c47005e310c01383c902a200045ec8c49004a2de401d8c0f007a11840218ead0055010e0038c47005e310c013800117b2108418d808d06de0be4622403d9892001c6238027005e310c1e48151005200945bc831b04461cb438a80ad072100ee059846d071e373c6c9402980522fe40008bd9007602cc6078167007a280a01dc02f1886009c0008bd9011a311401d8c488053001c623802f188600045ec802712da010c5bc80d5177e00cc0008bd90162001c62383c9011a0dbc0148c44808733443358075005e310c04689b5189900f600f822701160f5c627823b046a08bc620402f81823124013815100022f642688065004207a46f08522804f001c6238027078e3112015c00117b231242108175000e311c0468bf9024602c46a7803d177d009e624802700c22de40158d211885) (ReplayFast.packedGroup 6 0x267a03dc5d90be20ffc2e081b10562181c21689870f8901c603c85d90be2005403983ff0b820d4c11081a90cd201c453c8dab008a11f4286828f03ae3c1c13a40798ae601e2038c0d90bb217c41ff85c10352072c2e083ff01ae17642f881a901b201c2034c5d90be2005403983ff0b8218fc06382b100f2336403483531d4a06a403d80d901ae01c41c5407b8cd217042ec85f114f2011423e850d03ae104c148812080d317c4039863f018e01e40348267013e0ff453c40798bb217c400a83ff0b8218442b88e9908fa10b2034c5f100e618fc063809b0bb20ffc2e0809d0da2087403481a906da01c407680d7024101c62e0801b04ea2974482406780e615b41348ee906d5007e149801e802f1ff400b82ae803f17c4039801f0c7e031c2ec83ff0b82010e18682b10ada09a404e8b32803f314c2ec801500e60ffc14a8193003e2914038807b0ada18ec0338ea7017a06ac3c1804280e3003c033c0730ada18ec753840d028d0156039856d0d7a040200fc5c107fe165462985d900e6007c01ec4a30595007e07b8193052a06ac03c8c24802b005400f85290c2217bc00f801501e20ffc2048a890079007e00f8089002a0232012ce610449007e039806703360224012834b003e0034439401f923e02240d080a9075200941a580730ada005414a834d067e019c1ff85c1032603dc61380550c0e10ac5e88071003e17640d682b10086086407d81a905d22fc4062801a80e303dc0c983a90ada01cc39d80870bb201c45204087852a05b45f880fb0faa1f243ef87e10ac604aa02ac015052a068401280730ada0d3419f8067123e1704538861701b618ec05f80bd0146021c6a38c25003e1d5415f805512bd007e16e801e8153068401280730ada005414a834d067e126c5448ea70c7607740c980db01ee035426080bf01470a7c12b801e8113005432285d5051900f6082803c804b00540128a790082036c05d815f0112274c3038b05052a2ae40c98363123e0e74021875f015102263228089002a274c14983f307c502261348a7906c6005401281fd0082274c3038ab9123e064c582829502be036c1ce80bb0152010e14a8193001a0b8407b8c24804b274c303801500862c1400a891f14f2009455c804306c6057c1ce809f01f9010e134802580e6274c308891f14f2181c00a82250136097413e807f1ab202ac0128645052602aa012cb050529005648f807307fe186400a89d314f20d8c30885f7004a02240e983e10086238433640898c2201cc0748355008723841124025802a29e4012810d070d00961ff8619123e3b5400a89d30c2201cc0658a7906c617dc3038bfb088611042ea85d904e203fc0518269072a009200ac91f0086022400a81590d110056021833f07fe18640398015051202c448f8635002a022402183ff0c32019c03985c1015a06c42b68218815b0c742ea85d901b9005619f83ff0b960cfc3e28089067e0d2c1ff8619123e01cc2e086110856086408180ed17f602e400a80ad0baa1a7c0ad40b98c2238fc0f88081072d02b6076807307fe186448f80cd05b60402044c043067e0d2c1ff861900e6022473987fc8113019c1a583ff0c321704472808901da035c643823f088502262ed85d90baa170c48f80b10c6a010c0db833f06960cc41ff8619003605140d28089050e1c6443b80dd017202b425c817281bb1074147807918c502e62ed85d510ee247c14385d906960cc403980ad031a192c1308310815b0eb4056406d8ada01b2056c9a1133226940ef892e8113068400680050dce389c2ad806d84d2102a021c34b07fe186403385c10086176447280431c82176419f83ff0c3211040768ead00da006c39d8eb480db010c2ec83ff0876189c262844112a2186448f80730b820ac410c861114e21d2467180dd08062bfc3c34043923e2544021808900da02b2044c33f12a2010c04480d70856254419f83ff0c32019c48f80730e421cec0f38137095a086405c874919c6041c166831501ba099c6cc8a0a820f25dc4b9878681bb32fc18a40b99b6207640da408987fe186448f807314e2184410c8a35048a091c17281e7159e006a021c33f07fe186403385c10086176c5fd81a91d65010e4a8834b07fe186448f8073008629c454486110112110c75681cb139a06946978aad0da102265448b6312a20ffc30c8073099201b40e58e4d01b9010e04485ed12a20cfc1a583ff0c32247c039842b1a52072c0d280b9022e014c04d81ed08861c1c01581070482088418a800d0085041e172808b141603fa05cc0890b7602e42218127005633bc49640b986960ffc30c81cb01ae254419f8067123e01cc2e0810b080a166432d80ff01720a7a044c10712a20cfc1a583ff0c32247c0398b6314e22a240448443022a3ab47768109053d02262648597011228ac084c2f70cd9041e1a583ff0c3201cc08d874b1dda110c48c839e815b34bc5568a2b15f6086a033c91f00e60ffc2fa85fd0be2169c2d785b30be617fc29e89d30c6a019c0368d31015a09744a88f04815b17cc31a80670be217d405689511559041665b85e6820729e41a6801a80e313ec03880110725040652b822481fb0c740c9829701ee308c6128bb9074622e207bc1790f4d03ce25f85ad1a1903a6279897e81c7059466240dd834e06941048cf081ab27fc74c8ec9085d))) (q (q (ReplayFast.packedGroup 6 0x16fc2de8557002a0112024c24f09d1011e1478b0a808b25ec0324029808e01141f58028808f167402385a3004e01141bc84410aca17042de8455143e043c5884045808e01244d680450aca26ac08789c08093039c7794047808e2742014c0270b7e17041ac8028808f2cec013837b16ad011600f89bd0c1e16f42e0860b0aca26ac05d89411602269c11289b303f604bc04c8e6e803b007c00e89f313ce07d44f740438a3e21da020c045003e16fc30785c10c16071c1aa8a1d06c20ef40124029808e01240148b2b139500a61b9837b138d007e2df805f038e16f400f8b1b152a00142ab401f805209b413285a1003e328404585bd0b460a04149402f883a068433a402980be142c2de828f0b7e071c54a85570a4e00544b9806505862c2a00fc01f014a3944306859d0c1e167c30185bd0c1600a403380410086230c67d8dc50482015c006802e80870f546f84041803e02940f680290b3a16f42d1843b07aa33ec0ed40358aae284a014c05f1de6183c2de80ef05260a7200fc05f003e16f42df81c70b820a4c54a855700c2068406988be803f017c2df85bd0b8203d400f82e704ca09b41b581c70052009c13989d5155e008c2ab806503422c6c45f826f089a2a0c29585468053007c72885bf00be071c2de858d07d2002443b855715162abc28e8ab0803f017c306859d0c1e167c30185bd0b82182c2c6801f00520fbc2198035048208f402b800d060d00d62de85c1086616fc296898b01de0484067800d04623422014c5bf0b7a09cc30d40279a26210401381a10129009e096883f004e210400285c90bc21da436b843309063aec5404027804e210400285c91c4e15843ff4027825a004c41f40178866133200ac00d001f005c0078014802f005c00ac2d9002a0ae42b6826919de009c1eb8029006a259c16a8cbb07be0fd418e86b51dcd00d600a856d004e18fc0b18042805318fc1688e4b005200d47444015802a1fa43378334807f068446740158bde15ac33f82d10542175c18e80091ae20ae42b682691dd2005200dc49b08023494517801b027e02d201cc00f0019004e6898012803f18ec2c9805b0c61004e035800f803e33bc124801304d2192415c85710b7e066410684ab0c2e003c1dd83df07720e32007c571003e33bc0078ae90002012c047401f801e15c415c82690442192400085bf007e01da007c3f307d204e40098cef07ae060400783f3003e09a432482b90ae209241f480010b7e01bc2558617094a32f42c5401f84d2192415c85710b7e17cc00f861700720a6c026818107e614b45748cef081e1b4416789910081013632485710b7e0ae42f9801f000201dc677804d11f6101c020404d99de070c0e083c30082012e02689908083004c01c8a35005612241e989948073192415c85f30b7e007c0008039129a00e432482b90be616fc00f89670002241c02140398c920ae42f985bf003e01b44b383f3082a33bc124862501c63c22009c649002612bc16982d505a200e2009c36b00fe004c000804b0b7e357c1ef84a4807f087c2314017807e15a4092805d00aa18ec00085f10b7e176400b836b010201fc1f983df1d3e275c67980f3008a129400587f70bb203cc0e685f10bd20a2c179827907f100fe03185690b7e145c28785b50b52273c020803f015e01a201fc63b010a01fc757816306d626ec00683950bd600fa034c5690a1e16a403383f30fd1019e4e7863b0116294c2c982410c61018e2b485d91a4217c42df85170a1e16d473b405d8ad20fc431d853103a901662b48511000219a419440558bb201641a883570c760ffc39885bf00aa002c3fb40598ad217c42df85d907fe29e44f285168083010402ac5f10c6d012e16985871255010e38e8cee802f18fc2ec82b511ea19e416883130192131c0a083af002d00fe561811f0f4d00f615a8f13055500e61b58067014235c402a40358e5200a2013c63b0b0e098c2c9401d803a07e40fd8ada803b2a3c0fb8a928023029c02e80590afe00d46358be3002231ec6378c79063203d4210837100960be46038111185100466378059006a2f8c2bf8c6b003a003c008805d00662f2418c80271852024401c8c1302d605046f9846118ea0f1c1d18063072100e60198bc900ba0164008857f18d600d45f180271852152407a80b318f210841b885ed121a00e44204027804e31e41a18838803f12742fd401b9a4a28bc061401987aa0bf200bc1430282003c00b401585aa03aa009cd0107fe17642f880730026003431f80c7002a17041498042802b00fc0344013803e00f4720801304d6176403983ff002a01ec74c8607019201e200ac5d907fe10fc26384c514ad004e00f803d002a390400c85d900e60ffc009801b00f610fc2638071058901ee2ec807301de01c403cc2c5087501c616b81e5002d006e2b6801f003200f400a801300e20d0c72080830736006c0398e788037005400980ed00360d1407440718bb23622009c07307fe004c74c81d30c223a0a01fc5d900e618fc47a84bf098e13140648cbf058a062c0144019803e00f400a8019002600fc0e94019803e00f400a83431a0500562ec801507fe004400c86a506ba390407f403d803e17642f8807307fe170403c8071002200f41ed407180d201ec0388343010e09fc53c4087868602dc2ec85f10b82261c01f86630e42) (ReplayFast.packedGroup 5 0x140db83b50002009c2b7894f000e00f400d803105de114c1608e8111a5001e17b800718f1003e324826d12a9002601c8002800f000c01380110031000e0068009000603e454440038006001c366835f07d6005a004c027001e0684004801510ea0d3c01f84a90fdd00561f580068013001c1f580070946009c53881a10dc2033c6dd40078012000e199800f034223640138015000e000c00e82a30fdd007622984a8802b001c01f4003834221a41a7800f034221d453387710e461d9c64e85730572000c25887ee8007000c2f9849d14bd001e0d0800f10ea00140d08e1b0ed21d9c64e81b300061ba42e2864b057215cc00382fb103a1fbc5af872505923a5c2a7846a8023009c0028001069e06bc2a481d1002a004408a811b1512165c22140198126107c1bb83831701001e0038003809a0064305860f003a00842df81c7006e28742d1801f004a0c2c2ce843f00320074305860f004216fc0e38037143a0694171811b064600a400140218042007c2df860f0b7a182c0118aa90056155c72f821c80471594011402b959a2d5c2d0859d0b7a2cec29a80428047170401180df0c16007c307802b044a00842df85bd006900ae01186950031008e00e80190b3a168c08a84408007006400f860f0c16008c01680028047368400c4003803200cc00c801d0046046c010802b00063be40274003803e284c50b81fb000500ae2de880c80530064029801d022a007c30786030b7a03040ad4021800a00842b28b56804701f400c4021803a183430786030c1600840028254804300642e0811b01bd007600e80190b3a168c71a81be803b00642ce85c10b4606fc07080bb0881006600c80291dae007c301860b0b260f541f98048803300642de8047003e006457c804b157e08ac4e1809700520dbc2df85c105ce097c3678ddf1aaa27a40288021153203d40688a1a80330064014860d0b4600742dd8486803b007c30185a50032183c1568ed7003a32e4188802e803b00a41f9825880333b5c00c859d0b4611da00cc01d00523b5c00f86030c16164c1f982490031007676b816b0b42167402585350c1a16fc2d2860f0b7a168c026857500560aac00e89cb136e00ec02d8ed7094e007c307860b13660874022401d8c1e16942d0859d009614d476b804d00560aac02b8ed700520fcc00c822707d207241f7816b06de007c2df860f0b7a1704305804106da008c3b1801d1b1e2214440888b08922c0a011c02100460394509405b9c9a0d9c1e5403b8a3e00ea02bc3870051013600f86030c16164a025c02907e63b5c1ea801f0b3a180c30585a3088205bc646808a805f16fc2de802e808b)) (q (ReplayFast.packedGroup 2 0xefc00084490fd9001e0db83690015000600081a10fe5000600087f08007000c0138001000e004c1a78433000a38942b087e2800f000c0048569024a001c2788539001a001432480590c9a078a003c0030ad2002402a8027035e003400780070a9214340574007800615a40048055035e0034007864900ea) (ReplayFast.packedGroup 1 0xd130fee06843f98003000200142f287690dae001c13b40018002114c22b80270f22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28003 : (runProg 6 (evenMask 217) (s28003,get4 s28003 0) p28003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h69 h78 h84 h90 h91 h99 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84) u91 91)
  have u53 := (R (R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s28003 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4926 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u30 30),Z6078,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),(R Z7248 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z5063 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u27 Z1360 27),Z6340,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2339,(R (R Z7778 u99 99) u108 108),Z2339,Z2339⟩,Z3386⟩,⟨⟨Z555,Z5286,Z555,Z555⟩,⟨Z1643,Z6512,Z1643,Z1643⟩,Z2572,Z3633⟩,⟨⟨(R Z782 u14 14),Z5768,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1834,(R (R Z6841 u28 28) u99 99),Z1834,Z1834⟩,(R u120 Z2857 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4977 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z6162 u116 116),Z1126,Z1126⟩,⟨Z2151,(R Z7444 u28 28),Z2151,Z2151⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5122 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1475,(R Z6374 u99 99),Z1475,Z1475⟩,(R u126 Z2388 126),Z3445⟩,⟨⟨(R Z594 u108 108),Z5525,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1677 1),Z6580,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2626,Z3725⟩,⟨⟨(R u1 Z823 1),Z5841,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,(R u121 Z2951 121),(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5000 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z6228 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z7588 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5152 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,Z6416,Z1557,Z1557⟩,(R u107 Z2440 107),Z3521⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5610,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1741,(R (R Z6646 u99 99) u116 116),Z1741,Z1741⟩,Z2680,Z3776⟩,⟨⟨Z897,(R Z5990 u28 28),Z897,Z897⟩,⟨Z1968,(R Z6978 u108 108),Z1968,Z1968⟩,(R u126 (R u121 Z2997 121) 126),Z4777⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z5030 u14 14) u78 78),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1210,Z6292,Z1210,Z1210⟩,⟨Z2295,(R (R Z7734 u28 28) u99 99),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R Z490 u90 90),Z5222,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1603,(R Z6456 u28 28),Z1603,Z1603⟩,(R u104 Z2489 104),Z3574⟩,⟨⟨(R u71 Z736 71),Z5692,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R Z6710 u116 116),Z1763,Z1763⟩,(R u62 (R u53 Z2781 53) 62),Z3835⟩,⟨⟨(R u53 Z1032 53),Z6040,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2061 104),(R (R Z7133 u28 28) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4931 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z6094 u116 116),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7261 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5068 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z6348,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2347,(R (R Z7799 u99 99) u108 108),Z2347,Z2347⟩,Z3413⟩,⟨⟨Z564,Z5296,Z564,Z564⟩,⟨Z1650,Z6532,Z1650,Z1650⟩,(R Z2582 u58 58),Z3644⟩,⟨⟨Z794,Z5774,Z794,Z794⟩,⟨Z1871,(R Z6856 u99 99),Z1871,Z1871⟩,Z2869,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4981 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z6176,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R (R Z7451 u28 28) u116 116),Z2171,Z2171⟩,Z3254⟩,⟨⟨(R u71 Z368 71),(R (R Z5130 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1487,(R Z6386 u108 108),Z1487,Z1487⟩,Z2404,Z3470⟩,⟨⟨(R Z598 u108 108),Z5541,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1695 65),Z6600,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2635,Z3737⟩,⟨⟨(R u65 Z847 65),Z5956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1942,Z6893,Z1942,Z1942⟩,(R u121 Z2955 121),(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5005 u14 14) u78 78),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u71 Z1171 71),Z6244,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R (R Z7593 u28 28) u108 108),Z2254,Z2254⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5167 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1566 27),Z6426,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2451,Z3534⟩,⟨⟨Z705,Z5616,Z705,Z705⟩,⟨Z1750,(R Z6660 u108 108),Z1750,Z1750⟩,(R u53 Z2723 53),Z3799⟩,⟨⟨(R Z913 u84 84),Z6000,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 (R u27 Z3022 27) 57),Z4836⟩⟩,⟨⟨⟨Z285,(R (R Z5036 u14 14) u78 78),Z285,Z285⟩,⟨(R u120 Z1223 120),Z6302,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R (R Z7744 u28 28) u108 108),Z2304,Z2304⟩,Z3353⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5248,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1614,(R Z6468 u99 99),Z1614,Z1614⟩,Z2507,Z3591⟩,⟨⟨(R u71 Z745 71),Z5712,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6738 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u126 (R u120 Z2809 120) 126),Z3859⟩,⟨⟨(R Z1070 u69 69),Z6048,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z7168 u108 108) u116 116),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R Z3119 u116 116),(R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4966 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z6104,Z1113,Z1113⟩,⟨Z2136,(R (R Z7358 u28 28) u108 108),Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5103 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6356,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,(R u62 Z2356 62),Z3422⟩,⟨⟨Z577,Z5511,Z577,Z577⟩,⟨Z1656,(R (R Z6542 u28 28) u99 99),Z1656,Z1656⟩,(R Z2608 u116 116),Z3651⟩,⟨⟨(R Z806 u78 78),Z5788,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1893 u5 5),(R (R Z6867 u99 99) u116 116),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u120 (R u104 Z2924 104) 120),(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4986 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z6192,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u108 108),(R Z7475 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3259⟩,⟨⟨(R u1 Z389 1),(R (R Z5136 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z6398,Z1498,Z1498⟩,(R Z2427 u43 43),Z3489⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5576,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1712,(R Z6622 u116 116),Z1712,Z1712⟩,(R Z2661 u116 116),Z3754⟩,⟨⟨(R u65 Z854 65),Z5972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,Z6898,Z1949,Z1949⟩,(R u121 Z2959 121),(R (R Z4758 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5011 u14 14) u78 78),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1177,(R Z6256 u28 28),Z1177,Z1177⟩,⟨Z2258,(R Z7643 u28 28),Z2258,Z2258⟩,Z3321⟩,⟨⟨(R u26 Z450 26),(R (R Z5173 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1583,Z6440,Z1583,Z1583⟩,Z2461,Z3548⟩,⟨⟨(R u7 Z714 7),Z5642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z6668 u116 116),Z1755,Z1755⟩,(R u53 Z2735 53),Z3805⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6014 u108 108),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1997 7),(R Z7072 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121),Z4847⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5042 u14 14) u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1279 121),(R Z6312 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u61 61),(R (R Z7753 u28 28) u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3372⟩,⟨⟨(R u107 Z532 107),Z5261,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3610⟩,⟨⟨(R u71 Z751 71),Z5738,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z6760 u108 108),Z1820,Z1820⟩,(R u126 Z2816 126),Z3863⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6056,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2074 104),(R Z7192 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4971 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z6130 u28 28),Z1121,Z1121⟩,⟨Z2143,(R Z7413 u28 28),Z2143,Z2143⟩,Z3211⟩,⟨⟨(R u7 Z342 7),(R (R Z5113 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,Z6366,Z1447,Z1447⟩,(R u126 Z2377 126),Z3428⟩,⟨⟨Z584,Z5516,Z584,Z584⟩,⟨(R u1 Z1663 1),(R Z6560 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3703⟩,⟨⟨(R Z810 u78 78),Z5826,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6885,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z2945 57),(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4992 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z6204,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2234 107),(R Z7561 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z5146 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),Z6408,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u107 Z2434 107),Z3505⟩,⟨⟨Z638,Z5591,Z638,Z638⟩,⟨Z1734,(R Z6632 u99 99),Z1734,Z1734⟩,(R Z2665 u99 99),Z3759⟩,⟨⟨(R u26 Z869 26),Z5980,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1959,(R Z6936 u28 28),Z1959,Z1959⟩,(R u121 Z2963 121),(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5016 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1203 u20 20),Z6272,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2262,(R Z7682 u108 108),Z2262,Z2262⟩,Z3326⟩,⟨⟨Z481,(R (R Z5182 u20 20) u84 84),Z481,Z481⟩,⟨Z1595,Z6448,Z1595,Z1595⟩,(R (R Z2478 u40 40) u64 64),Z3566⟩,⟨⟨(R u7 Z722 7),Z5670,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,(R (R Z6696 u108 108) u116 116),Z1759,Z1759⟩,(R (R u53 Z2745 53) u61 61),Z3823⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6028,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2018 71),(R Z7097 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3056 107) 121),Z4866⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5050 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6324 u99 99),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2330,Z2330⟩,Z3378⟩,⟨⟨Z548,Z5271,Z548,Z548⟩,⟨Z1638,Z6498,Z1638,Z1638⟩,(R u121 Z2548 121),Z3616⟩,⟨⟨Z777,Z5762,Z777,Z777⟩,⟨Z1827,(R Z6808 u28 28),Z1827,Z1827⟩,(R u53 Z2839 53),Z3873⟩,⟨⟨Z1082,Z6068,Z1082,Z1082⟩,⟨Z2083,(R Z7217 u28 28),Z2083,Z2083⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4927 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),Z6080,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z7251 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5065 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u27 Z1361 27),(R Z6342 u116 116),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2342,(R Z7783 u108 108),Z2342,Z2342⟩,Z3388⟩,⟨⟨Z557,Z5287,Z557,Z557⟩,⟨Z1644,(R Z6518 u108 108),Z1644,Z1644⟩,Z2576,Z3635⟩,⟨⟨Z783,Z5769,Z783,Z783⟩,⟨Z1838,(R (R Z6844 u28 28) u108 108),Z1838,Z1838⟩,(R u120 Z2858 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4978 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z6164 u116 116),Z1127,Z1127⟩,⟨Z2154,(R Z7445 u28 28),Z2154,Z2154⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5125 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1476,(R Z6376 u99 99),Z1476,Z1476⟩,(R u126 Z2391 126),Z3446⟩,⟨⟨(R Z595 u108 108),Z5527,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u1 Z1678 1),(R Z6588 u108 108),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2631,Z3729⟩,⟨⟨(R u65 Z840 65),Z5852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,(R u121 Z2952 121),(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5001 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z6232,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z7589 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5155 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1560 27),Z6420,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2443,Z3522⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z5611,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1743,(R (R Z6648 u99 99) u116 116),Z1743,Z1743⟩,(R (R Z2689 u20 20) u56 56),Z3778⟩,⟨⟨Z909,Z5994,Z909,Z909⟩,⟨Z1975,(R Z6988 u108 108),Z1975,Z1975⟩,Z3018,Z4782⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5031 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u120 Z1212 120),Z6294,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2299,(R Z7735 u28 28),Z2299,Z2299⟩,Z3341⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5223,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1604 u91 91),Z6460,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u104 Z2495 104),Z3575⟩,⟨⟨(R u71 Z739 71),Z5696,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z6712 u116 116),Z1764,Z1764⟩,(R u62 Z2789 62),Z3837⟩,⟨⟨(R Z1044 u5 5),Z6042,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z7135 u28 28) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4932 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,(R Z6096 u116 116),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7279 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5071 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1439,Z6350,Z1439,Z1439⟩,⟨Z2348,(R (R Z7801 u99 99) u116 116),Z2348,Z2348⟩,Z3415⟩,⟨⟨Z573,Z5301,Z573,Z573⟩,⟨Z1653,(R Z6534 u28 28),Z1653,Z1653⟩,(R Z2585 u58 58),Z3645⟩,⟨⟨Z801,Z5777,Z801,Z801⟩,⟨(R u53 Z1879 53),(R Z6859 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2877 u117 117),Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4983 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z6180,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z7457 u108 108),Z2180,Z2180⟩,Z3256⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5131 u20 20) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1495,Z6390,Z1495,Z1495⟩,Z2415,Z3471⟩,⟨⟨Z599,Z5561,Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z6602 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3739⟩,⟨⟨(R u65 Z849 65),Z5958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1943,(R Z6894 u99 99),Z1943,Z1943⟩,(R u121 Z2956 121),(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5006 u14 14) u78 78),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u71 Z1172 71),Z6248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,(R Z7594 u28 28),Z2255,Z2255⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5170 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1577,Z6428,Z1577,Z1577⟩,Z2454,Z3545⟩,⟨⟨(R u7 Z707 7),Z5630,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,Z6662,Z1752,Z1752⟩,(R u53 Z2726 53),Z3800⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6002 u99 99),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z7005 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57),Z4837⟩⟩,⟨⟨⟨Z289,(R (R Z5037 u14 14) u78 78),Z289,Z289⟩,⟨(R u120 Z1224 120),Z6304,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2308,(R (R Z7746 u28 28) u116 116),Z2308,Z2308⟩,Z3355⟩,⟨⟨Z520,Z5251,Z520,Z520⟩,⟨(R (R Z1627 u28 28) u30 30),Z6470,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨(R u71 Z746 71),Z5716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6742,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u126 (R u120 Z2812 120) 126),Z3860⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6050,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z7172 u116 116),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R Z3120 u108 108),(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4967 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6114,Z1114,Z1114⟩,⟨Z2138,(R (R Z7360 u28 28) u116 116),Z2138,Z2138⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6358,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,(R u62 Z2360 62),Z3424⟩,⟨⟨Z578,Z5513,Z578,Z578⟩,⟨Z1657,(R Z6546 u28 28),Z1657,Z1657⟩,(R Z2610 u116 116),Z3661⟩,⟨⟨(R Z807 u78 78),Z5817,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1899,(R Z6870 u108 108),Z1899,Z1899⟩,(R u120 (R Z2926 u116 116) 120),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4989 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z6194 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R (R Z7484 u108 108) u116 116),Z2187,Z2187⟩,Z3260⟩,⟨⟨(R u1 Z392 1),(R (R Z5138 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,Z6400,Z1499,Z1499⟩,(R u107 Z2428 107),Z3498⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z5580,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1724,(R Z6624 u116 116),Z1724,Z1724⟩,(R (R Z2662 u99 99) u116 116),Z3756⟩,⟨⟨(R u65 Z856 65),Z5974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1951 104),(R Z6899 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2960 121),(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨Z185,(R (R Z5013 u14 14) u78 78),Z185,Z185⟩,⟨Z1182,Z6260,Z1182,Z1182⟩,⟨Z2259,Z7654,Z2259,Z2259⟩,Z3322⟩,⟨⟨(R u26 Z456 26),(R (R Z5177 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1588,(R Z6442 u116 116),Z1588,Z1588⟩,Z2467,Z3550⟩,⟨⟨(R u7 Z716 7),Z5652,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6670,Z1756,Z1756⟩,(R (R u53 Z2740 53) u61 61),Z3806⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6020,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7076,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z3046 121),Z4848⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5045 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z6316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u61 61),(R (R Z7755 u28 28) u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3373⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5262,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1633,(R Z6488 u116 116),Z1633,Z1633⟩,(R u121 Z2541 121),Z3613⟩,⟨⟨Z754,Z5741,Z754,Z754⟩,⟨Z1821,(R Z6783 u28 28),Z1821,Z1821⟩,(R u126 Z2818 126),Z3864⟩,⟨⟨Z1076,Z6058,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7193,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4972 u14 14) u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,Z6134,Z1123,Z1123⟩,⟨Z2145,(R Z7430 u108 108),Z2145,Z2145⟩,Z3228⟩,⟨⟨(R u71 Z361 71),(R (R Z5114 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z6368,Z1461,Z1461⟩,(R u126 Z2380 126),Z3430⟩,⟨⟨Z586,Z5519,Z586,Z586⟩,⟨(R u1 Z1666 1),(R (R Z6562 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2619,Z3708⟩,⟨⟨Z811,Z5827,Z811,Z811⟩,⟨(R (R Z1921 u69 69) u117 117),Z6886,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4994 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z6208 u99 99),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z7568 u28 28),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5147 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6410 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,Z2437,Z3506⟩,⟨⟨Z641,Z5596,Z641,Z641⟩,⟨Z1735,(R (R Z6638 u99 99) u108 108),Z1735,Z1735⟩,Z2668,Z3760⟩,⟨⟨(R u26 Z873 26),Z5984,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u104 Z1961 104),(R Z6942 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2964 121),Z4772⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5019 u14 14) u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6280 u108 108),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2264 u43 43),(R (R Z7683 u108 108) u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3328⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5185 u20 20) u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1600 u91 91),Z6450,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2480 u40 40) u64 64),Z3568⟩,⟨⟨(R u7 Z723 7),Z5671,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z6700 u108 108),Z1760,Z1760⟩,Z2772,Z3824⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6030,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2019 71),(R Z7114 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3058 107) 121),Z4867⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5056 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6326,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,(R (R Z7766 u28 28) u116 116),Z2332,Z2332⟩,Z3382⟩,⟨⟨Z550,Z5272,Z550,Z550⟩,⟨Z1639,Z6500,Z1639,Z1639⟩,(R Z2556 u117 117),Z3619⟩,⟨⟨Z778,Z5763,Z778,Z778⟩,⟨Z1828,(R Z6825 u108 108),Z1828,Z1828⟩,(R u53 Z2840 53),Z3874⟩,⟨⟨Z1088,Z6070,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126),(R (R Z4923 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4929 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6090,Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5066 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z6344 u116 116),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2344,(R Z7791 u108 108),Z2344,Z2344⟩,Z3390⟩,⟨⟨Z559,Z5291,Z559,Z559⟩,⟨Z1646,Z6524,Z1646,Z1646⟩,Z2579,Z3641⟩,⟨⟨Z790,Z5772,Z790,Z790⟩,⟨(R u104 Z1857 104),(R (R Z6846 u28 28) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u120 Z2859 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4979 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z6168,Z1128,Z1128⟩,⟨(R Z2157 u58 58),(R Z7447 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z5126 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1481,Z6378,Z1481,Z1481⟩,(R Z2396 u78 78),Z3447⟩,⟨⟨(R Z596 u108 108),Z5531,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),Z6592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3732⟩,⟨⟨(R u65 Z843 65),Z5862,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1933,(R Z6891 u28 28),Z1933,Z1933⟩,(R u121 Z2953 121),(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5002 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z6236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z7590 u28 28) u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5156 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1563,(R Z6422 u99 99),Z1563,Z1563⟩,(R u107 Z2444 107),Z3524⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5612,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1746,(R Z6650 u99 99),Z1746,Z1746⟩,(R u53 Z2720 53),Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5996,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R Z6992 u28 28),Z1977,Z1977⟩,(R u57 Z3019 57),Z4813⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5034 u14 14) u78 78),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u120 Z1217 120),Z6296,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2300,(R (R Z7737 u28 28) u108 108),Z2300,Z2300⟩,Z3351⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5227,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1605 u91 91),Z6462,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u104 Z2500 104),Z3579⟩,⟨⟨(R u71 Z740 71),Z5707,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6713,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u62 Z2790 62),Z3854⟩,⟨⟨Z1051,Z6044,Z1051,Z1051⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7141 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4935 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,Z6098,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z334,(R (R Z5072 u20 20) u84 84),Z334,Z334⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6352,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),(R (R Z7813 u108 108) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3417⟩,⟨⟨Z574,Z5509,Z574,Z574⟩,⟨Z1654,(R Z6536 u28 28),Z1654,Z1654⟩,Z2596,Z3647⟩,⟨⟨Z803,Z5778,Z803,Z803⟩,⟨(R u53 Z1885 53),(R Z6861 u116 116),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u104 Z2914 104) 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4984 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),Z6184,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u108 108),(R Z7464 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3257⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5132 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1496,Z6392,Z1496,Z1496⟩,(R Z2423 u43 43),Z3472⟩,⟨⟨Z615,Z5565,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z6604 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,Z3752⟩,⟨⟨(R u65 Z851 65),Z5962,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u40 40),Z6895,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2957 121),(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5007 u14 14) u78 78),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1174 71),Z6252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R (R Z7595 u28 28) u116 116),Z2256,Z2256⟩,Z3318⟩,⟨⟨Z436,(R (R Z5171 u20 20) u84 84),Z436,Z436⟩,⟨Z1581,(R Z6434 u108 108),Z1581,Z1581⟩,Z2455,Z3546⟩,⟨⟨(R u7 Z710 7),Z5631,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,Z6664,Z1753,Z1753⟩,(R u53 Z2731 53),Z3801⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6004 u99 99),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7043 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 (R u27 Z3031 27) 57),Z4839⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z5040 u14 14) u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u120 Z1228 120),Z6308,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2310,Z2310⟩,Z3357⟩,⟨⟨(R u107 Z523 107),Z5256,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6472,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 (R u53 Z2512 53) 57),Z3596⟩,⟨⟨(R u71 Z748 71),Z5730,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6744 u108 108),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u126 (R u120 Z2813 120) 126),Z3861⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6052,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7173,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R (R Z3121 u108 108) u116 116),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4968 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,Z6120,Z1116,Z1116⟩,⟨Z2140,(R (R Z7393 u108 108) u116 116),Z2140,Z2140⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5109 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z6362 u28 28),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,(R u62 Z2362 62),Z3425⟩,⟨⟨Z580,Z5514,Z580,Z580⟩,⟨Z1658,(R Z6548 u28 28),Z1658,Z1658⟩,Z2611,Z3663⟩,⟨⟨(R Z808 u78 78),Z5821,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1902,(R (R Z6879 u108 108) u116 116),Z1902,Z1902⟩,(R u57 Z2939 57),(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4990 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z6196 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u108 108),(R Z7491 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3261⟩,⟨⟨(R u1 Z396 1),(R (R Z5142 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1530 126),Z6402,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u107 Z2432 107),Z3500⟩,⟨⟨(R Z625 u5 5),Z5586,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1726,Z6626,Z1726,Z1726⟩,(R (R Z2663 u99 99) u116 116),Z3757⟩,⟨⟨Z859,Z5976,Z859,Z859⟩,⟨(R u104 Z1952 104),Z6900,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2961 121),(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5014 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1184,Z6264,Z1184,Z1184⟩,⟨Z2260,(R Z7656 u108 108),Z2260,Z2260⟩,Z3323⟩,⟨⟨(R Z462 u14 14),(R (R Z5178 u20 20) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1589,(R Z6444 u116 116),Z1589,Z1589⟩,(R (R Z2475 u40 40) u64 64),Z3563⟩,⟨⟨(R u7 Z719 7),Z5665,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6672,Z1757,Z1757⟩,(R (R u53 Z2741 53) u61 61),Z3809⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6022 u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7078 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 (R u107 Z3047 107) 121),Z4857⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5046 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6318,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2325,(R (R Z7757 u28 28) u116 116),Z2325,Z2325⟩,Z3375⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨Z1635,Z6492,Z1635,Z1635⟩,(R u121 Z2542 121),Z3614⟩,⟨⟨Z758,Z5742,Z758,Z758⟩,⟨Z1822,(R Z6789 u108 108),Z1822,Z1822⟩,Z2825,Z3866⟩,⟨⟨Z1077,Z6060,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7198 u108 108),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4973 u14 14) u78 78),Z35,Z35⟩,⟨Z1124,Z6136,Z1124,Z1124⟩,⟨Z2147,(R Z7434 u28 28),Z2147,Z2147⟩,Z3229⟩,⟨⟨(R u71 Z362 71),(R (R Z5119 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6370,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u126 Z2382 126),Z3441⟩,⟨⟨Z589,Z5520,Z589,Z589⟩,⟨(R u1 Z1668 1),Z6572,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2620,Z3713⟩,⟨⟨(R u1 Z814 1),Z5831,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6887,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2949 121),(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4995 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z6212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z7572,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5150 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z6412 u28 28),Z1553,Z1553⟩,(R u107 Z2438 107),Z3517⟩,⟨⟨Z644,Z5606,Z644,Z644⟩,⟨Z1736,(R (R Z6640 u99 99) u108 108),Z1736,Z1736⟩,Z2669,Z3762⟩,⟨⟨(R u26 Z882 26),Z5986,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 Z1963 104),(R Z6955 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z2992 121) 126),Z4773⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5020 u14 14) u78 78),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1206 u56 56),Z6284,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2266 u43 43),(R Z7688 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3333⟩,⟨⟨(R Z488 u78 78),(R (R Z5186 u20 20) u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1601 u91 91),Z6452,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u104 Z2482 104),Z3570⟩,⟨⟨(R u7 Z725 7),Z5687,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z6704 u116 116),Z1761,Z1761⟩,(R u62 (R u53 Z2777 53) 62),Z3830⟩,⟨⟨Z1023,Z6032,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z7124 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071,Z4881⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5059 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u27 Z1358 27),Z6328,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2334,(R (R Z7768 u28 28) u116 116),Z2334,Z2334⟩,Z3384⟩,⟨⟨Z551,Z5275,Z551,Z551⟩,⟨Z1640,Z6504,Z1640,Z1640⟩,Z2560,Z3620⟩,⟨⟨(R Z779 u14 14),Z5766,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1832,(R Z6835 u108 108),Z1832,Z1832⟩,(R Z2850 u56 56),Z3875⟩,⟨⟨Z1089,(R Z6074 u99 99),Z1089,Z1089⟩,⟨(R Z2105 u43 43),(R Z7234 u108 108),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3197 126),(R (R Z4924 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4930 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,Z6092,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7255 u28 28) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5067 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z6346,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2346,(R (R Z7792 u108 108) u116 116),Z2346,Z2346⟩,Z3412⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨Z1649,(R Z6528 u116 116),Z1649,Z1649⟩,(R Z2581 u58 58),Z3642⟩,⟨⟨Z791,Z5773,Z791,Z791⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z6852 u108 108),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u120 Z2860 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4980 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z6172,Z1129,Z1129⟩,⟨(R Z2159 u58 58),(R (R Z7449 u28 28) u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3247⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5128 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1484,Z6380,Z1484,Z1484⟩,Z2401,Z3469⟩,⟨⟨(R Z597 u108 108),Z5537,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1694 65),(R Z6596 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2633,Z3733⟩,⟨⟨(R u65 Z845 65),Z5954,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1934,Z6892,Z1934,Z1934⟩,(R u121 Z2954 121),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5004 u14 14) u78 78),Z141,Z141⟩,⟨(R u71 Z1169 71),Z6240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R Z7591 u28 28),Z2253,Z2253⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5165 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1564 27),(R Z6424 u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u107 Z2446 107),Z3531⟩,⟨⟨(R Z651 u69 69),Z5615,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1749,(R Z6652 u99 99),Z1749,Z1749⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5998,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z6997 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),Z4825⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z5035 u14 14) u78 78),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨Z1222,Z6300,Z1222,Z1222⟩,⟨Z2302,(R (R Z7739 u28 28) u116 116),Z2302,Z2302⟩,Z3352⟩,⟨⟨Z493,Z5234,Z493,Z493⟩,⟨Z1606,Z6464,Z1606,Z1606⟩,(R Z2503 u108 108),Z3589⟩,⟨⟨(R u71 Z742 71),Z5711,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u3 3),(R Z6727 u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u62 Z2792 62),Z3858⟩,⟨⟨Z1054,Z6046,Z1054,Z1054⟩,⟨(R u104 Z2067 104),(R Z7159 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R Z3118 u108 108) u116 116),(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z6100,Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R Z7322 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5102 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6354,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3420⟩,⟨⟨Z575,Z5510,Z575,Z575⟩,⟨Z1655,(R Z6538 u28 28),Z1655,Z1655⟩,(R Z2607 u116 116),Z3649⟩,⟨⟨(R Z805 u78 78),Z5782,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u53 Z1888 53),(R (R Z6865 u99 99) u108 108),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u120 (R u104 Z2920 104) 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4985 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),Z6188,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u108 108),(R (R Z7470 u99 99) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3258⟩,⟨⟨Z387,(R (R Z5133 u20 20) u84 84),Z387,Z387⟩,⟨Z1497,(R Z6394 u116 116),Z1497,Z1497⟩,(R Z2426 u43 43),Z3488⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5575,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨(R Z1706 u99 99),Z6620,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R Z2660 u99 99) u116 116),Z3753⟩,⟨⟨(R u65 Z853 65),Z5968,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u40 40),(R Z6897 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u121 Z2958 121),(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5010 u14 14) u78 78),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1175 71),(R Z6254 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R Z7596 u28 28),Z2257,Z2257⟩,Z3319⟩,⟨⟨Z440,(R (R Z5172 u20 20) u84 84),Z440,Z440⟩,⟨Z1582,(R Z6436 u108 108),Z1582,Z1582⟩,Z2458,Z3547⟩,⟨⟨(R u7 Z713 7),Z5636,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z6666 u116 116),Z1754,Z1754⟩,(R u53 Z2732 53),Z3803⟩,⟨⟨Z917,Z6008,Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z7049 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 (R u27 Z3033 27) 57),Z4842⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5041 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1229 u84 84),(R Z6310 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R (R (R Z7752 u28 28) u99 99) u116 116),Z2313,Z2313⟩,Z3359⟩,⟨⟨(R u107 Z526 107),Z5258,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6480 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 (R u53 Z2518 53) 57),Z3609⟩,⟨⟨(R u71 Z749 71),Z5736,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z6754 u28 28),Z1818,Z1818⟩,(R u126 Z2815 126),Z3862⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6054,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7179,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R (R Z3123 u108 108) u116 116),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4969 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z6126,Z1119,Z1119⟩,⟨Z2141,(R Z7407 u108 108),Z2141,Z2141⟩,(R u126 Z3210 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5110 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6364 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 Z2365 62),Z3427⟩,⟨⟨Z583,Z5515,Z583,Z583⟩,⟨Z1659,(R (R Z6554 u28 28) u108 108),Z1659,Z1659⟩,(R Z2612 u116 116),Z3677⟩,⟨⟨Z809,Z5822,Z809,Z809⟩,⟨(R Z1919 u69 69),Z6884,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2940 57),(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4991 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),Z6200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2228 107),(R Z7553 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3263⟩,⟨⟨(R u1 Z398 1),(R (R Z5143 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),Z6404,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u107 Z2433 107),Z3501⟩,⟨⟨Z637,Z5588,Z637,Z637⟩,⟨Z1729,Z6628,Z1729,Z1729⟩,(R (R Z2664 u99 99) u116 116),Z3758⟩,⟨⟨Z864,Z5978,Z864,Z864⟩,⟨(R u104 Z1954 104),(R Z6913 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2962 121),(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5015 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1196,(R Z6268 u99 99),Z1196,Z1196⟩,⟨Z2261,(R Z7674 u108 108),Z2261,Z2261⟩,Z3325⟩,⟨⟨Z470,(R (R Z5181 u20 20) u84 84),Z470,Z470⟩,⟨Z1594,Z6446,Z1594,Z1594⟩,(R Z2477 u64 64),Z3564⟩,⟨⟨(R u7 Z720 7),Z5666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z6694 u108 108) u116 116),Z1758,Z1758⟩,(R (R u53 Z2744 53) u61 61),Z3821⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6024 u116 116),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7091 u108 108),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z3055 121),Z4861⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5049 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6320,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2326,(R (R Z7763 u28 28) u108 108),Z2326,Z2326⟩,Z3376⟩,⟨⟨Z547,Z5270,Z547,Z547⟩,⟨Z1637,(R Z6496 u28 28),Z1637,Z1637⟩,(R u121 Z2547 121),Z3615⟩,⟨⟨Z768,Z5761,Z768,Z768⟩,⟨Z1826,(R Z6802 u108 108),Z1826,Z1826⟩,(R u53 Z2836 53),Z3868⟩,⟨⟨Z1079,(R Z6062 u28 28),Z1079,Z1079⟩,⟨(R u104 Z2078 104),(R Z7211 u108 108),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u62 Z3191 62),(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4974 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z6142 u99 99),Z1125,Z1125⟩,⟨Z2149,(R Z7440 u108 108),Z2149,Z2149⟩,Z3231⟩,⟨⟨(R u71 Z363 71),(R (R Z5121 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6372,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R u126 Z2386 126),Z3443⟩,⟨⟨Z593,Z5524,Z593,Z593⟩,⟨(R u1 Z1672 1),(R Z6576 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3715⟩,⟨⟨(R u1 Z817 1),Z5838,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6888,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2950 121),(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4996 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),Z6224,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7578 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5151 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1554 27),Z6414,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u107 Z2439 107),Z3519⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5609,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1740,(R Z6644 u99 99),Z1740,Z1740⟩,Z2674,Z3763⟩,⟨⟨(R Z887 u20 20),Z5988,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1965 104),(R Z6961 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4774⟩⟩,⟨⟨⟨Z247,(R (R Z5029 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6288 u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2267 u43 43),(R (R Z7693 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3337⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5192 u20 20) u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1602 u91 91),(R Z6454 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u104 Z2488 104),Z3572⟩,⟨⟨(R u71 Z733 71),Z5691,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z6708,Z1762,Z1762⟩,(R u62 (R u53 Z2780 53) 62),Z3833⟩,⟨⟨Z1024,Z6036,Z1024,Z1024⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7128 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R (R Z3092 u58 58) u64 64),Z4887⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5060 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u27 Z1359 27),(R Z6334 u108 108),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2336,(R Z7772 u108 108),Z2336,Z2336⟩,Z3385⟩,⟨⟨Z553,Z5276,Z553,Z553⟩,⟨Z1642,(R Z6508 u99 99),Z1642,Z1642⟩,Z2567,Z3632⟩,⟨⟨(R Z780 u14 14),Z5767,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,(R Z6839 u28 28),Z1833,Z1833⟩,(R u120 Z2856 120),Z3876⟩,⟨⟨Z1095,(R Z6076 u99 99),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7244 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3198 126),(R (R Z4925 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28003 ok28003)
