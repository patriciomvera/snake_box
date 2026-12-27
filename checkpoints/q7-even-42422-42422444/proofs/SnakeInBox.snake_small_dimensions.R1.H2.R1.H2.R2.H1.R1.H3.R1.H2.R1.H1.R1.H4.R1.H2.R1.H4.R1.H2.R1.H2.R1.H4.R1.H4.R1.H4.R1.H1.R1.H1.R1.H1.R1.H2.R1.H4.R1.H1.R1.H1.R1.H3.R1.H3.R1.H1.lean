import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33858 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 918828890439909420) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 119855224012890) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 82472499068936) (lf 974947) (lf 974947))) (node (node (lf 900799099506311300) (lf 14630469643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1026940568519524404) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 1130488178797658132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 893021) (lf 828750302298767380) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 136348770959466) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 123158724870216) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357895706) (lf 1130525562998865952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178785) (lf 855785095276511268) (lf 3178785) (lf 3178785))) (node (node (lf 990895282450497676) (lf 1026937269984591896) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 117111478853827) (lf 8043735289215570313288) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 138001998348358) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 1035922479409578028) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 138002266234954) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270329483274) (lf 954868683179196480) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702701) (lf 123157516910646) (lf 11879702701) (lf 11879702701)) (node (lf 14967054547) (lf 16845537300) (lf 14967054547) (lf 14967054547)) (node (lf 2105593) (lf 108861583835156) (lf 2105593) (lf 2105593))) (node (node (lf 30238247673875) (lf 426008) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565935550638) (lf 125358553464916) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832853197) (lf 16443015204) (lf 14832853197) (lf 14832853197)) (node (lf 3326251) (lf 118758396592166) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 126452293746712) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 1035937873914544200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134155788124324) (lf 16845881406) (lf 134155788124324) (lf 134155788124324)) (lf 3506533))) (node (node (node (lf 2483200005) (lf 116557292929076) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 14227767348) (lf 1417261) (lf 1417261)) (node (lf 15101190345) (lf 1103489669972656136) (lf 15101190345) (lf 15101190345)) (node (lf 2007253) (lf 111059801817096) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1008918476045942860) (lf 1695889) (lf 1695889)) (node (lf 11363716796102272647188) (lf 8265060179407863906358) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233365) (lf 100062672109592) (lf 48930482233365) (lf 48930482233365)) (node (lf 141300197744801) (lf 126459138850916) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 972885284000301124) (lf 3244351) (lf 3244351))) (node (node (lf 12953329823) (lf 7527091331768779194412) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964805) (lf 8412724216084984234060) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 16845979722) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 319495) (lf 981884783385329718) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 981894675969933364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 1130493675819008012) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 96766418878476) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 119856096428122) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150611981338590085174) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1130522264061280282) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))) (node (node (lf 12684894363) (lf 1008911876090232856) (lf 12684894363) (lf 12684894363)) (node (lf 13624713411) (lf 918839884214009920) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 1103486374122078256) (lf 17248821471) (lf 17248821471)) (node (lf 3490121) (lf 118760409858116) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 8043645201829859950636) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 8412724220483030745172) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 6124985639985762959368) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 119856096296984) (lf 286731) (lf 286731)) (node (lf 3691307043) (lf 8486457131592242069548) (lf 3691307043) (lf 3691307043)) (node (lf 12249124504285601103884) (lf 1035951068054077536) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007699) (lf 7305631303900850290696) (lf 1007699) (lf 1007699))) (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1026943867054456884) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 1130494775867523092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 87970862596116) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 94561490010136) (lf 10403111059) (lf 10403111059)) (node (lf 1581245) (lf 136352864600136) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293473) (lf 108862657576996) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 116556688949272) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 954873080621727816) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 138003206307928) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151))) (node (node (node (lf 1335443) (lf 981879286095626284) (lf 1335443) (lf 1335443)) (node (lf 162730271342600) (lf 1116987274044571692) (lf 162730271342600) (lf 162730271342600)) (node (lf 1695947) (lf 1103464381204840456) (lf 1695947) (lf 1695947)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 105562176995392) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 16577716441) (lf 1130493676490096662) (lf 16577716441) (lf 16577716441)) (node (lf 2105537) (lf 130851816718356) (lf 2105537) (lf 2105537))) (node (node (lf 10256632915856673923078) (lf 119852807651352) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015575691422) (lf 14228111444) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843421) (lf 1103478676869480486) (lf 1843421) (lf 1843421)) (node (lf 3211569) (lf 12349423658) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 819749693805723692) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8043735291414593568844) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1130525565414785092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 123154631229492) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 15435874356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843405) (lf 1130514566271811592) (lf 1843405) (lf 1843405)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 112158642372619) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 8265096208204882935862) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 1130491477735243802) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421438472) (lf 14227767320) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 141300197695649) (lf 15435907174) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 138001058709546) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 972888582535184458) (lf 3408193) (lf 3408193))) (node (node (lf 15101075617) (lf 109962706092076) (lf 15101075617) (lf 15101075617)) (node (lf 1477229061188648968) (lf 1026932872340865100) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030076801067) (lf 1130534362850115672) (lf 61030076801067) (lf 61030076801067)) (lf 3473785))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 981896874993221684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794259) (lf 1103478675124649996) (lf 1794259) (lf 1794259)) (node (lf 141303956054201) (lf 108861046964236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456909) (lf 119855223881739) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 1130493677161185312) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162391) (lf 8781505950983259668512) (lf 3162391) (lf 3162391))) (node (node (lf 14832328845) (lf 1008916274136809496) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 8486484164185122619456) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1103490772168654896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293515) (lf 118760544075846) (lf 3293515) (lf 3293515))) (node (node (lf 15235113123) (lf 7822320301741961707564) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1026937270387376212) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8412697176895033917484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1035953267077333092) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 1138794) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 125352782102580) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 134702523645972) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 7969741118750436147220) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 954857684640038936) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 123158993305676) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321755) (lf 1130500274499485732) (lf 6510321755) (lf 6510321755)) (node (lf 3408169) (lf 828759099599880230) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 1026943867054456856) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 981894678385999944) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426148) (lf 2056376) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408225))) (node (node (node (lf 1089541) (lf 94567329153068) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 954863182198259764) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 1130491476527284232) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 104462731952136) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 1026930675263766600) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 8265006136212335362102) (lf 3557187619) (lf 3557187619)) (node (lf 16577667223) (lf 134702523662358) (lf 16577667223) (lf 16577667223)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 8456142872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 14630600794) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 104465416306736) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 918828887084269612) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 954875278302806092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941383) (lf 1130534361507938372) (lf 135805726941383) (lf 135805726941383)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 8456142859) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 900825483422728244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101141137) (lf 16442785800) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 1103478676064174106) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 972878684917268506) (lf 3244301) (lf 3244301))) (node (node (lf 1270064574955216906) (lf 15435874328) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 9445602264933595480224) (lf 1032298) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332555800609) (lf 1130514568553513002) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178821) (lf 14899675230) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 1117004865827848268) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176132714901618730) (lf 16443621486) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847))) (node (node (node (lf 4899020805) (lf 12886007872) (lf 4899020805) (lf 4899020805)) (node (lf 4228259887) (lf 112158642372660) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130511268005314572) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 5903633724897170210836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187977) (lf 123154363039840) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189211) (lf 1130500274231050272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293463) (lf 122056528871456) (lf 3293463) (lf 3293463))) (node (node (lf 12684894349) (lf 109959619084312) (lf 12684894349) (lf 12684894349)) (node (lf 8338874188302428700867) (lf 1026926275271098432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441441) (lf 1130522265537675312) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375445) (lf 122060286967896) (lf 3375445) (lf 3375445))) (node (node (lf 6778363941) (lf 900814491930394668) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 116556689129556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023)) (lf 94567328481304)))) (node (node (node (node (lf 1335429) (lf 8455913483) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1008900882987483180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 136347898544234) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7305658325498614562824) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1106046) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 109963377180726) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 1103500665894404116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 855785094202769428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408787) (lf 1035922479140667416) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608588390430) (lf 136353133035596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321741) (lf 1103490771363348516) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 12349390886) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 123153758814232) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1008916276150272072) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 1130514569895690302) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))) (node (node (node (lf 4630585349) (lf 1138740) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 100064014286900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1130500272620437512) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7453376393276635529224) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 109960223506504) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 8486403093894271664182) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108007568621060246) (lf 1130511268676403222) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3285391) (lf 7231916392896497319958) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768329) (lf 954863182198259736) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 126458870415456) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 1130522264866586662) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 122057602613296) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808763408) (lf 94565113954348) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503777987) (lf 8412697194487219961932) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 16845946950) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 864791193341919286) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 1008911876090232884) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7305658327697637818380) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 116556688949259) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8412724203990356328502) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 1130507970409906202) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 90170691190816) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 900825483422728216) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401323098144) (lf 16443064362) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260743) (lf 118760007204926) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 8486484175180238897236) (lf 14564270217) (lf 14564270217)) (node (lf 7315693645) (lf 7305541231908302716936) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 1035944469373550644) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 16442818572) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7231799298206673846292) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 126453166194790) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1130511269347491872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 91270471270436) (lf 3244315) (lf 3244315))) (node (node (lf 846764701211852940) (lf 1035940071326973976) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1026940568922259546) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958065) (lf 7305586267904576503816) (lf 1958065) (lf 1958065)) (lf 1105944))))) (node (node (node (node (node (lf 548869) (lf 112159246352408) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 8043735273822407524396) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458688525) (lf 1026943867457142880) (lf 51132458688525) (lf 51132458688525)) (node (lf 974931) (lf 7305604282303086018568) (lf 974931) (lf 974931))) (node (node (lf 109960357789828) (lf 14630871130) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702695) (lf 1035947767908483124) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 1130491477332590612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711434936395595868) (lf 7231844334202947633172) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10134659219) (lf 8456585227) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 125357748158536) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 16442982432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 891813892295540772) (lf 3211553) (lf 3211553))) (node (node (lf 990895282853150860) (lf 1035944469373550616) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125907571876035) (lf 8486457146985404858440) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 134703731900490) (lf 15369789603) (lf 15369789603)) (lf 3473755))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 1035922480751755308) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7305703361494888349704) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 1026926277217255488) (lf 11611021453) (lf 11611021453)) (node (lf 12953460911) (lf 125356540198966) (lf 12953460911) (lf 12953460911)) (node (lf 14564352199) (lf 1130534358286712852) (lf 14564352199) (lf 14564352199)) (node (lf 17249018081) (lf 111060607123476) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238650343447) (lf 109955995041816) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565935550622) (lf 126458065109076) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810651) (lf 16845668388) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 122056931524646) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 136347495776280) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1117002666804592712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 119855827861556) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 14630469684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695945) (lf 1130511267736879112) (lf 1695945) (lf 1695945)) (node (lf 2023543) (lf 118756383326216) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1035940073541779532) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 8412634131997808754742) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 16442900502) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 12349259798) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 12885426200) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557171377) (lf 15301689444) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 1103478677137915946) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 13154844740) (lf 3277119) (lf 3277119))) (node (node (lf 15100813471) (lf 8043600165833586163756) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 1008918473831350348) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (lf 3408249))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 1035937872303685684) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 972878683977744396) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 1026920779055136822) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1130525562596212762) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 14832378011) (lf 1026926274868150296) (lf 14832378011) (lf 14832378011)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 1130507971886301232) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 122058944790596) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 1008922871877861460) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 828743704423596040) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 123154362794008) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 954857686116761644) (lf 3691372583) (lf 3691372583)) (node (lf 13758980293) (lf 1117015860944126048) (lf 13758980293) (lf 13758980293)) (node (lf 1007667) (lf 7969714090555602108424) (lf 1007667) (lf 1007667))) (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1117015860944044084) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 1130496974890811412) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105589) (lf 6125057704176870785044) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 11543085080) (lf 12013723795) (lf 12013723795)) (node (lf 1548461) (lf 13422805064) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 1103475378200330276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 118758262374436) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 1026940568519524376) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 8486484168583169130568) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 134705074077790) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 1597587) (lf 1597587)) (node (lf 162730942431240) (lf 12214255668) (lf 162730942431240) (lf 162730942431240)) (node (lf 1695943) (lf 1130485978969063432) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 972878683709308936) (lf 2056371) (lf 2056371))) (node (node (lf 13758734477) (lf 954873081225707592) (lf 13758734477) (lf 13758734477)) (node (lf 12953460881) (lf 12214845494) (lf 12953460881) (lf 12953460881)) (node (lf 14967054487) (lf 1130494776001740822) (lf 14967054487) (lf 14967054487)) (node (lf 17248821441) (lf 828750302432985110) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 123151745187864) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1130500274633703462) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 111062083518506) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 11543150636) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 8265096220299510841420) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 13154295876) (lf 131407143526599) (lf 131407143526599)) (lf 3441003))) (node (node (node (lf 11074084997) (lf 125351036878859) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 868404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101173905) (lf 1103500665089097736) (lf 15101173905) (lf 15101173905)) (node (lf 8523800679) (lf 7453160222693544607756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 981901276059746388) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 1130493676758532122) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 118757322850326) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 136354877866086) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051161) (lf 1130507971483648042) (lf 53332690051161) (lf 53332690051161)) (node (lf 3440961) (lf 13557497930) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512069) (lf 9150611993433217990732) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 16443490398) (lf 61030076604459) (lf 61030076604459)) (lf 3506553))) (node (node (node (lf 1630343) (lf 100064618856502) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1008918473160097844) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1130500272888872972) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284696) (lf 8191264172823892541452) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187981) (lf 119856096591962) (lf 1187981) (lf 1187981)) (node (lf 135802505322647) (lf 112163071557696) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554312) (lf 1130494776672829472) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 107762877497376) (lf 3211543) (lf 3211543))) (node (node (lf 10805747853) (lf 1026930672914726936) (lf 10805747853) (lf 10805747853)) (node (lf 15235342531) (lf 981890280339488832) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 1130512369932877872) (lf 15101304993) (lf 15101304993)) (node (lf 3457357) (lf 122059079008326) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 8412616112101741101100) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9150611997831264501844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538449985582) (lf 81372987424776) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 981879283881033772) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738501) (lf 1117018059967381604) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 7969732104954111623176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 126452293746740) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 138001058529300) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 91269397528596) (lf 2007229) (lf 2007229))) (node (node (lf 46732801155093) (lf 981879282806915096) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956063) (lf 125358016593996) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869909) (lf 134702523777060) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 7305703377987562766374) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 1035951066443415576) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 8412724213885960978504) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604253569890156580) (lf 138004682702958) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440993))) (node (node (node (lf 872488965) (lf 100064618266676) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1008906378532012084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 7305793433487435923464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 1035937874518523976) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 8412580088802280210486) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 138001058545686) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 90170020102166) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 12214255640) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 136354072559706) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 1130511269750145062) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 107763951239216) (lf 3473717) (lf 3473717))) (node (node (lf 35736342700049) (lf 954857684640104492) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106338197510) (lf 9150539935839179931724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 1130514570432561222) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 918839882200645684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646737) (lf 16845438984) (lf 1646737) (lf 1646737)) (node (lf 2040055) (lf 7453178237092054122508) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 1035944471588290644) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 8486484158687564480566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1130500273828397082) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 12349292570) (lf 3260685) (lf 3260685))) (node (node (lf 10404368998033136959498) (lf 868376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602263833815416992) (lf 16644030584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457348696) (lf 1103500667370799146) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 15973417070) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 112158642618444) (lf 14564270277) (lf 14564270277)) (node (lf 7315742821) (lf 16846274670) (lf 7315742821) (lf 7315742821)) (lf 3375485))) (node (node (node (lf 1677860873) (lf 12885426187) (lf 1677860873) (lf 1677860873)) (node (lf 7449485359) (lf 981901273039798324) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 6051207677487115059220) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 11879587985) (lf 1035953267681312868) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 125357211287616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398278219) (lf 134702523744288) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326231) (lf 130852622024736) (lf 3326231) (lf 3326231))) (node (node (lf 14832377997) (lf 954875276826345496) (lf 14832377997) (lf 14832377997)) (node (lf 1613893) (lf 9150611986836148224064) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 1130525564072607792) (lf 17248821409) (lf 17248821409)) (node (lf 3391829) (lf 130856380121176) (lf 3391829) (lf 3391829))) (node (node (lf 6778429477) (lf 7822338316140471222316) (lf 6778429477) (lf 6778429477)) (node (lf 120410282221763) (lf 1117009264277127252) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 6272568599774962565128) (lf 131407076245678) (lf 131407076245678)) (lf 9060122648)))) (node (node (node (node (lf 1597573) (lf 9329164312) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1026915280154820652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 137999045009434) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 91268592222216) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 1032203) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 112162400469046) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 1130522263658627092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 909828289731313684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14295408773) (lf 94565113888792) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719070564040734) (lf 13691240524) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241820749) (lf 1130514568150859812) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 104464745218086) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 125351439925272) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1026930673317609544) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370116) (lf 1130522266477199422) (lf 134155788370116) (lf 134155788370116)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 12885426228) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 134702523547656) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 7969885227341442498568) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 109959619084299) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 900819988146356278) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004269683425430) (lf 1130512368188047382) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293443) (lf 96767089967126) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233367) (lf 981884780365135896) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389089) (lf 15033253984) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913288357382577569822) (lf 1130525563401519142) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424567) (lf 909831590682116158) (lf 3424567) (lf 3424567))) (node (node (lf 10625756950164884619280) (lf 1116987273641361452) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503843527) (lf 981896876067078220) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091))) (node (node (node (lf 1105927) (lf 900819990092513334) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1026926274868150324) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1130488178260787212) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7453232280287582666764) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 8486511180285328752694) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885013) (lf 1130511268944838682) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 7969741125347505913888) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 918839882200645656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570601027) (lf 8486403099391829803072) (lf 5570601027) (lf 5570601027)) (node (lf 15101321437) (lf 16845717546) (lf 15101321437) (lf 15101321437)) (node (lf 3293511) (lf 122058542137406) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 981901274113589332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 76974940848136) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 110510650499205) (lf 14227767307) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 1117009263874179124) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 16845471756) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 12885934144) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 1130512368859136032) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083))) (node (node (lf 990879889287708812) (lf 112157300195352) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55531042086981) (lf 918844282260521032) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 134702926594110) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 94569074278532) (lf 8486421102795223040044) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 9150612001129799385178) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105521) (lf 7453160220494521352200) (lf 2105521) (lf 2105521)) (lf 196619))))) (node (node (node (node (node (lf 548871) (lf 116557292929048) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 9150612004428334268512) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 84671522357256) (lf 974899) (lf 974899))) (node (node (lf 109960827576454) (lf 15033491552) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819243183) (lf 119853881704500) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 1103472078591655956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105595) (lf 7969714097152671875092) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 136348502573176) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 126457259802696) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 16845635616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 12349374500) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 116555346771992) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 954873079279550536) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 138002266783818) (lf 15504007363) (lf 15504007363)) (lf 3490139))) (node (node (node (lf 1335435) (lf 900814492534374444) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 1116987273641803820) (lf 3288653833) (lf 3288653833)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 96766150443016) (lf 2023603) (lf 2023603))) (node (node (lf 11610988677) (lf 105562445267008) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 126456051843126) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352151) (lf 1130488178931875862) (lf 14564352151) (lf 14564352151)) (node (lf 17249018049) (lf 118757188632596) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 112155286732824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935485086) (lf 14227947604) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 130853024677926) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 8456585240) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 109959619362888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1103500669115629636) (lf 61029808136231) (lf 61029808136231)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 119856096297012) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 15033172020) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173961) (lf 1103490769484300296) (lf 15101173961) (lf 15101173961)) (node (lf 8523817079) (lf 122054918258696) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 112159515033676) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 918834386655871030) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 16845553686) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 104463671476246) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233353) (lf 13422362648) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 1130500274902138922) (lf 14967070879) (lf 14967070879)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887))) (node (node (lf 12953329809) (lf 8412535047308448284716) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084331) (lf 16443441240) (lf 61030211084331) (lf 61030211084331)) (lf 3424633))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 109959619084340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916739) (lf 1103475376589717516) (lf 14295916739) (lf 14295916739)) (node (lf 206716307144792) (lf 12349177868) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9731940489) (lf 119855223881735) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1035927976967716918) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 16845586458) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 12349341728) (lf 3227925) (lf 3227925))) (node (node (lf 10403094669) (lf 105561572507672) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 954868681233039424) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 1103489672657010736) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 130855037943876) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 8486367059599694495788) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 7305577260705321746440) (lf 69826438324303) (lf 69826438324303)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 125353386082328) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 954857687458938924) (lf 6912663591) (lf 6912663591)) (node (lf 14832738507) (lf 123153758896224) (lf 14832738507) (lf 14832738507)) (node (lf 811091) (lf 8191075019440519381000) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 1106026) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 123153758814260) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1103478675661520916) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 7010501419716539875348) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 864785690750451736) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130496975964553252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 122056797306916) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 981894677043822664) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162520133) (lf 138003608961118) (lf 59930162520133) (lf 59930162520133)) (lf 3342687))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 864791188308672564) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 1130488177992351752) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 12349145096) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 981894678989979720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 7822284278442500816950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577667271) (lf 1130496975025029142) (lf 16577667271) (lf 16577667271)) (node (lf 3187075) (lf 7969714098252183502870) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 125351036878872) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 134702523793446) (lf 1810645) (lf 1810645)) (node (lf 3375413) (lf 118758665027626) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 864785690750517292) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 8412670172889455689804) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 16443277380) (lf 131407143526567) (lf 131407143526567)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 136348502523956) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 16643981364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679505) (lf 1130522262853320712) (lf 1679505) (lf 1679505)) (node (lf 8523800631) (lf 82472767504396) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 981901273039798283) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 8486457137089800208438) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 1130494776270176282) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 122055857782806) (lf 3178765) (lf 3178765))) (node (node (lf 1270031589404983306) (lf 15033171992) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9445602264933595545776) (lf 15436071014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690051105) (lf 1130511270018580522) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522881) (lf 14497022040) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1026932873683042380) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261609034) (lf 16846143582) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321))) (node (node (node (lf 1122313) (lf 100064014286859) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1026932871938015284) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 138001058463756) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284664) (lf 8781559983183671934988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1130496975696117792) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 108862389141536) (lf 3227927) (lf 3227927))) (node (node (lf 12684894357) (lf 109958276907032) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 17248821465) (lf 1130514568956166192) (lf 17248821465) (lf 17248821465)) (node (lf 3490125) (lf 130855172161606) (lf 3490125) (lf 3490125))) (node (node (lf 55528894275619) (lf 8486403088396713525292) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1026937271729553492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538181550126) (lf 5682272789415183171592) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9059893259)))) (node (node (node (node (lf 1138821) (lf 136348770959384) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8412724198492798189612) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931085) (lf 125352782151780) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 90169080578056) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 8456585268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 1130507970007253012) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 93468420816916) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 1008900880973791256) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732417495893667069982) (lf 126457528238156) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869901) (lf 138001058660388) (lf 6241869901) (lf 6241869901)) (node (lf 3457321) (lf 96768163708966) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 123152416636952) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 8486511190180933402696) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 1130511271360757822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 1105972) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 1026920777309929524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7969876220142187741192) (lf 991349) (lf 991349))) (node (node (lf 647179) (lf 109960223342664) (lf 647179) (lf 647179)) (node (lf 12282388643) (lf 7822320307239519846454) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621060294) (lf 1130507970141470742) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 900819985864507416) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421881) (lf 14630764634) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451407) (lf 1130512369261789222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 108863462883376) (lf 3506485) (lf 3506485))) (node (node (lf 53328528744465) (lf 981879282806980652) (lf 53328528744465) (lf 53328528744465)) (node (lf 13893181639) (lf 954875279644983372) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 1130525565549002822) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 954868679756480564) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843345) (lf 1130534357481406472) (lf 1843345) (lf 1843345)) (node (lf 16712130743) (lf 8191048000041778364428) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 1117009264881107028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 981884781439172662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426767385) (lf 134702523695130) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 118757591285786) (lf 3293453) (lf 3293453))) (node (node (lf 10671579283) (lf 16643981336) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 1130522265135022122) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 107764890763326) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 126455380754476) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 8265123246295321624660) (lf 13490495625) (lf 13490495625)) (node (lf 7315742797) (lf 5534653800828964536328) (lf 7315742797) (lf 7315742797)) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 1130514566540247052) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 6124994653782087483412) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 1117018060974129252) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651826838) (lf 126456722931776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 138001058627616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 828753601907441700) (lf 3424537) (lf 3424537))) (node (node (lf 12684796045) (lf 981896874993221656) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 1026926276613275712) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 16443113520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424597) (lf 130856782774366) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 9150593986731289870426) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105583) (lf 828744803935240200) (lf 2105583) (lf 2105583)) (lf 9328558104)))) (node (node (node (node (lf 1204359) (lf 94561490010123) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 9150611975841031946284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 137999850315814) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 6494019600652427411464) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 900825487650652224) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477585) (lf 116560447045686) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 1130525562193559572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 972878684514615316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558232961156) (lf 94566456066072) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 119860995244116) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305051) (lf 1103500666968145956) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 107763280150566) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 1117018059967332376) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 9150611991234194735176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788370084) (lf 1130525565012131902) (lf 134155788370084) (lf 134155788370084)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 109960223064116) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 13422362676) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101190349) (lf 138001058430984) (lf 15101190349) (lf 15101190349)) (node (lf 2040053) (lf 8191246156226359771144) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 981896874993221643) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 900819989488533558) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568620961942) (lf 1130514567211335702) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 1008906378532012056) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744825) (lf 136354475212896) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 16443031590) (lf 15101321435) (lf 15101321435)) (node (lf 3522871) (lf 972881985465417790) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207516225552) (lf 94566456131628) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 9150566957436944203852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 1130522267282505802) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859))) (node (node (node (lf 73735) (lf 918834388602028086) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 918844280247222324) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1130491476795719692) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1008906379203444790) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1130512368456482842) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))) (node (node (lf 10805797013) (lf 954868679756480536) (lf 10805797013) (lf 10805797013)) (node (lf 5033746499) (lf 7822338327135587500096) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1130534359763107882) (lf 15101321433) (lf 15101321433)) (node (lf 3342663) (lf 108864805060676) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 7527136367765052981292) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 5903624711100845686792) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 14228217940) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 116556688949300) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 1130534357749841932) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 82473304375316) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 126452897923174) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 116561655005256) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 1130514567882424352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 7305703376888051138596) (lf 3293467) (lf 3293467))) (node (node (lf 990895282853200020) (lf 1117004865827602456) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97926090784102505085681668) (lf 9150503904843137646664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 125355869642914) (lf 918828889097732140) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17181819056) (lf 7969669054559328321544) (lf 17181819056) (lf 17181819056)) (lf 1138712))))) (node (node (node (node (node (lf 155659) (lf 119855827861528) (lf 155659) (lf 155659)) (node (lf 3154436131) (lf 8412670155297269645356) (lf 3154436131) (lf 3154436131)) (node (lf 12249124504285601153092) (lf 1026943868799320160) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007715) (lf 828750301493461000) (lf 1007715) (lf 1007715))) (node (node (lf 1138699) (lf 15033524320) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 119855223881780) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 1130493676355878932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 8191075026037589147668) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 136348771008632) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 13422641224) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 1130534359092019232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 107763145932836) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 1117009263874179096) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 134704671424600) (lf 15504007331) (lf 15504007331)) (lf 3244383))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 94566456573996) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 855785093397463048) (lf 2056419) (lf 2056419))) (node (node (lf 13758472325) (lf 1116998269764829248) (lf 13758472325) (lf 13758472325)) (node (lf 12953460909) (lf 12214681654) (lf 12953460909) (lf 12953460909)) (node (lf 14967054535) (lf 1130491477466808342) (lf 14967054535) (lf 14967054535)) (node (lf 2105569) (lf 122055723565076) (lf 2105569) (lf 2105569))) (node (node (lf 10256524826167014998022) (lf 116553870114840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144030826654) (lf 136353669906516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 1130496976098770982) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 972878685991010346) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 136347898544152) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1117002667207360584) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427854647335) (lf 1130522266879852612) (lf 65427854647335) (lf 65427854647335)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 123154362794036) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 15301640244) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679561) (lf 1130512367248523272) (lf 1679561) (lf 1679561)) (node (lf 8121147495) (lf 130851011411976) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1117004866834595916) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 918834387998048310) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332377) (lf 1130534358420930582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 107762206408726) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454868) (lf 13690830872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 141300197695665) (lf 15301853284) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 134702523826218) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 13289062470) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 105564659515436) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 1008918475173527628) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 16846094424) (lf 61030076801099) (lf 61030076801099)) (lf 3449251))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 954875276826345524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 1130496974353940492) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 7453340366678639755276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 119855828156506) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 1035927978309894198) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 1130534358689366042) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277077) (lf 104464342564896) (lf 3277077) (lf 3277077))) (node (node (lf 12684845205) (lf 954873077803057176) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 8412697187890150195264) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 1130511270421233712) (lf 15101305049) (lf 15101305049)) (node (lf 3260747) (lf 8191327255104513048646) (lf 3260747) (lf 3260747))) (node (node (lf 12013887651) (lf 864785693569187884) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1008922873220038740) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 7969660047360073564168) (lf 69826438291535) (lf 69826438291535)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 126452897726488) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 8265123224305089069100) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980237) (lf 1117015861346893920) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 87970057289736) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 868363) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1117018059967332404) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 1130500273425743892) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105533) (lf 828753600833699860) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 900814488306286616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 119860458373196) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 1103478676735262756) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 130852890460196) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 119855223881752) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 9150566955237920948296) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418382426180) (lf 2007224) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 94566456066059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 918834384642424884) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958095) (lf 1103469878763061256) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 1008916276754251848) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 14564253847) (lf 1130500273559961622) (lf 14564253847) (lf 14564253847)) (node (lf 3195139) (lf 87970996813846) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 126450682724376) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 126458467762266) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810637) (lf 138001058676774) (lf 1810637) (lf 1810637)) (node (lf 3391797) (lf 12349472816) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 900814488306352172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 8486457149184428113996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 16845930564) (lf 127008828350631) (lf 127008828350631)) (lf 3506539))) (node (node (node (lf 10000375941) (lf 9060728884) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1032244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843401) (lf 1130525561388253192) (lf 1843401) (lf 1843401)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 981901276328181844) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 954863183674900534) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769417) (lf 1130496975293464602) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 130851950936086) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 15301640216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602264933595545760) (lf 16643981418) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 1130512369530224682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1071975470918910040) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1035940071595622476) (lf 14564270279) (lf 14564270279)) (node (lf 109412288167125515646877738) (lf 1130534363252768862) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075))) (node (node (node (lf 1677795333) (lf 12885426183) (lf 1677795333) (lf 1677795333)) (node (lf 3288719399) (lf 112157300195380) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 118756651761676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189259) (lf 1103478676466827296) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 118757993938976) (lf 3277079) (lf 3277079))) (node (node (lf 14832378005) (lf 1117002666804314136) (lf 14832378005) (lf 14832378005)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 15101272225) (lf 1103500667773452336) (lf 15101272225) (lf 15101272225)) (node (lf 3277139) (lf 118760812511306) (lf 3277139) (lf 3277139))) (node (node (lf 3557138469) (lf 900814490588217388) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 1035944470984310868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 5903633718300100444168) (lf 16040911055) (lf 16040911055)) (lf 126452897726475)))) (node (node (node (node (lf 1204357) (lf 9060728856) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1008900881645305900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738445) (lf 1117018060370149476) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 828753600028393480) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1130514567077117972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058959936684220) (lf 96766955749396) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10182981044251920580612) (lf 1026915279751708696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732696719620923834398) (lf 13691076684) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321749) (lf 1130507971080994852) (lf 6510321749) (lf 6510321749)) (node (lf 3522857) (lf 972878685722574886) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 1117015860944044056) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 9150593976835685220424) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382180388) (lf 1130512370872401982) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 425995) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 1035927976698888244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 1130496974085505032) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 107761266884616) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1117002667811340360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 999917878626533526) (lf 1103489670912180246) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3260675) (lf 91269531746326) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 918834384642424856) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421857) (lf 125359358771296) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756454942) (lf 1130514568285077542) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 118759067680816) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 1008900880973856812) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503794375) (lf 8265123241897275113548) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846534) (lf 16443293766) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 981890277923356724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008919579920498832) (lf 1130484879725854732) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2023655) (lf 8781343810401557757964) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 116557293273172) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 981884782781349942) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 138001058578458) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 7969732118148251156512) (lf 3162383) (lf 3162383))) (node (node (lf 14698143899) (lf 1032216) (lf 14698143899) (lf 14698143899)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 1130525563669954602) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 108864402407486) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 11543593004) (lf 6644097059) (lf 6644097059)) (node (lf 119310502109321) (lf 8412697198885266473044) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 7231754255613330292744) (lf 7315742765) (lf 7315742765)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 13691347020) (lf 4899151881) (lf 4899151881)) (node (lf 4228243499) (lf 1026937269984591924) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 1130525561656688652) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 828744804740546580) (lf 1040507) (lf 1040507))) (node (node (lf 1450129) (lf 125352782102539) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 12885770304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130507970812559392) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 7305658340891777351716) (lf 3195163) (lf 3195163))) (node (node (lf 14832279693) (lf 1026932871938015256) (lf 14832279693) (lf 14832279693)) (node (lf 55530505183301) (lf 105561572851776) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 16845766704) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1008926171754922074) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248936113) (lf 7231799291609604079624) (lf 17248936113) (lf 17248936113)) (lf 100064618266648)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1026915281496997932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 138000521404464) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 7305676339897124077576) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 918839886160166976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 119858981978166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 16442884116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 107762072190996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 100059182432280) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 123159530176596) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 1130525563267301412) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 125352782102552) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 1035937872572366920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 16443228222) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 112159246352436) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 13690830900) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695949) (lf 1130507969201946632) (lf 1695949) (lf 1695949)) (node (lf 2007269) (lf 108860778528776) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 981896878281670732) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 7822338321638029361206) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1108007568218308758) (lf 1130522263792844822) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 1026920777309929496) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 15033417824) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 16845684774) (lf 15101321423) (lf 15101321423)) (node (lf 3211583) (lf 12752191550) (lf 3211583) (lf 3211583))) (node (node (lf 87046201075363972919787536) (lf 100067101294636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 981896877409255500) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1130525565817438282) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619))) (node (node (node (lf 188423) (lf 954863185621057590) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 954873077803057204) (lf 103915728511117) (lf 103915728511117)) (node (lf 12470404363979179180050) (lf 1103472078054785036) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1693419988264583256) (lf 7453250294686092181516) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 119853881704459) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 1026920777712959542) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1130514567479771162) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 96767761055776) (lf 3293455) (lf 3293455))) (node (node (lf 10805797005) (lf 981890277923356696) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 8412634137495366893632) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 138001058758704) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 8191327254005001420868) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 7822284272944942678060) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 981901275455766612) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 14630838362) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1008926169741606964) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 828747003763834900) (lf 1007725) (lf 1007725))) (node (node (lf 5570207763) (lf 126452293746699) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 119860189937736) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 1130522264463933472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 96768029491236) (lf 3326235) (lf 3326235))) (node (node (lf 990895282853200012) (lf 1008922871206674456) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 97926681079912863791333380) (lf 918844283602698312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 134703463465030) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1035947769519194202) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 8191029983444245594120) (lf 1007735) (lf 1007735)) (lf 105562176487448))))))
set_option maxRecDepth 524288 in
private def p33858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32cc0349095031e040402f80dd048a09e404690af01ea035420d909aa15f025c41685cb1b0942560348cd7201e005c01481c500fa07ec84a4d5f87de41b46af50a5809201f284fc42901a941b614786890d0e0b74832907b06510fbe147806907de076483683ef051e374c34486852042427c0c281ad035206940cf835306420b1485250ada14e02da850d0a1016d42ae3df86eca14b02448458d5f214a0144854c06900f9423e1398cb319ea335c02f810101c6049484790a78dda1efc36d50a5a12632cc851cc3d00be09cc0708cf519ae423c09c810121431b747e68124a13f0a3c81083ef03b2024403480d504324276313861f085616da84dc0b70db61ad4376812a8e5702dc36f829f0d7b1af43955099a132338c0cb8ca4a133063c0c98cc0a12f172c65e509381160234667509183b21ac602881fa87df0fbc147832905ba425c023909487df0fbc1478091211601a46e980bd030a06b40d481a5033e1ac404682792122085c16e9047212542460348d111952332c6748d1f01c6109c83181330272321c619804f00f9418e02f9062a11f32cc6c6805f084e02da846c28f00d241b616e82168d630a3c034821705ba35221f7c689051e024484582631ba619f400c8029005a415c84b80bd01a206140d6819f015a0ffc20083ef0352423a1f7c02920ae073400c8689051e422c1318069011a09e4848805f211a1ac46698d731ada040421384f90b960fbc836814e8d63089c12186b100fa3122358c279011a19f421085cb142608cc38d86b10db202dc0718cc909f23402846cd11199633a468f8d1b0202038c8465097851e01a419482dd204201f484acd152127357c1138c3ca1231a24147908b04c6424419482dd05d232ca848c02920ae00b433e80d1035a06a41ff8caf1952329465e8cc10486172c27c8a12a11f423c65650218d121a1405e80e72041423e6768d45199e355c6a880e304e6022c080908d884e13e4002508b83c208fa844c5a30765421e19581b8a10b0ce4841c2dd0641420619582c5064141fe14782f2a0fb08946bc507b834a05fa83cc7d10ded41de27c814ea0eb1a241328269012a0a2c838507384d241c60ed823e8ecf1b6c35a875707591ae63e886d8800b053c37b86fb0d621ae436c8767016e00141f5506f833e0a1419f8324a0db1bec3d987668d5b1ab438081baa0d7040402f905ea0471a243429022a07b0c9406a832b083606e405b903d0e0141a6315861f00ce01a41799032a0cf02f41565065833e0cec19250638202418605b905f8db6417635a905b8dda049a82cc2251a81415e0d2900ea0ab040c09850538dde1ecc38646e38e061f44371505180fe413e1e884b4a09b1f8c3dd4203812a080a825c40f07f53f0604b8fc0a0933f4c25f5047808e01f2822c7e50f531f5c3d4503f8cfa40fa101c28b047507f60fe80190405410e16f833b06414106049903f8212056a81ec7cf0dad40ee2a390398a9206f281bc67d0846107c81acdbb1fa6370a819c0c901960ca2818d0291a4940be05e80bf065140b6034902b851e40a60ec821681070194041502789260472812c069051e076410c5023817e03bc810c3530649407e0268080a03b191434e8f7d9efa197a80dc06b06be402280cc01b202f00b40fd5015809a3e62809c0e501011f4e3e98682a02303b403e500f8cfa4036049815aa0173e8425d4f7f8c8a3dfa804c6290c3e0ef421b84b8864718a430f84ba86430c8c0678320a00f0a4c2f9900581a20c9239ec641071614ac24b46c58d8a1cf2361c64109b619ba0f1c1e303ca18ca331c4830ef2198c36187caa007191c32f4ff38c8a3fca800c7c30e5f1f5c39746c18f8a1b043a5832e9fff195431e86a505f219ba7fec7910aa51b1e3f086c70f1e154a7fdc65b0cd718f4350866a9ff3077c017469f8c9a1a7a7fbc1b706611ce63f187389feb154c3b987d70f213fce33b869e8e631cc419886c10e953fc629686969fdf0afc7e2c6831f8a1cc27f6c3b906e13fae29086969fd31a947f247758f8e1dd27f3c7710efb1f8c3be4fe58c7a19aa7f1c7c70e613f8615582a301a93e3631386191f193f7e18486969fbb154c7edc7c50f8e1e4a2cdc63f0b353f66326830f05a13f5e00b802b073d3f5603280ef00f93ea61b38fa89fa7025c218836707fd3f4618386969f9f0194076807e9f9b1ecc3774fcb8342151a7e4c0c7019a00ba7e3c6830f3a3f163e387d883bf07740ef8632896f195c25b806b08620ef27e1c097189e3f0621983fe9f7f194c3354fbd80ca03d47ddc3d900fd3ee621d80d49f6f188431684b89f6b03b47d9c06500f93ec6076806507ae01fa7d7c4ed1f3e3e8a339c63d0ce53eb60328fab81de02027d4c09708620fda7d3c61f097112f625e8623096d15ce2b9856b0d2d3e962b0855b0d2d3e8e62484f9189d3e5e04b83611f2d3e86215806b07960d7c1de4f9f8342158c7cec42d0a8d3e6e032842b07a20ef27ccc06501e20f5403f4f97881610a41fb4f958c92134c3314f938c52186c7c8c52f06161a5a7c7c6290c363e361848f8b8a5e1a5a7c4c5150cf60f942ea84fd0d061df47c3c7e30fa53e1631a86610b223e0e3e1879b8fae1e6a7c0c44108a203527bfc6610d3a3df63e08f7b8fc61f827bcc635099e19927bbc6350c92198a233c46508ce00ba32fc6350cbd) (ReplayFast.packedGroup 6 0x456e38f80110f161aea8acd03f1989453e1418216a2771984873c6830f861f5c3ea508b837240ce82e87048e2b1ee438a502b808e060a80fc7b30db933fe67f8ca7028a30aa67fc13d027630c265fccbf19fe04e46264fa7817a03248524c818bf2339a446d02b226e2bdc1868b51111a32047d38ca52066040c098819d0356338c34c901f19cd40ce6408fa7194a40ac89b8af70cfa40cc67181ab1f3a1a2434381c902f940ce7d3867d16622d44815913715ee0c3434c853319ce2cec0e4901f8d121a142fc83509f4f40fc6408b51205644dc57b830d0d121a147d3810502ba403c1a881a719821a647edc5f9198d3e9e64086870c2e18a47d3849909b60c048a04fa7964a40fc6408c7f1f4e292a7d5c3b7097d3e9e08989528cc718d422d84cd0a26198a670c2832051326e7ed855499032a9c4a9902b0596223489b8af7061a407c64d8cd7190233341808ce1068a44ec669829121ce085c61681d9044e332a670c6890d0a33241a8813b0272338461684e101de021264dc953023e223433e8b3116a21a24342862919360414807815d017a069c1a78fa70602138426f8b07010a2cec03b8533189d326e80f8953111a1a243428c8919260c04819835119060a0c09d8139042e326c613801909c23eaa819c88d112219f45988b510336056c01481c9042e2cec06985330a8e327280fca4b12a6223434486870c2e1a143148111026a044c5928499093a136c26c8301069e0d3461e80f3203d40ae815914919b235f408f908b192a254c17d813320660d1467b508b8cfa2cc45a88629020a403c0d38d9d0a663e9c59d84df060140ce52586890d0a358c1a8914f02be345c13481ef13ad40ae5538a4b06422244446902b20660694194828505260a3c313861f21e608342dc8b48a0671a243438cd7067605f2815c6892226335c8ab8cd32056332c0f7822120663334131828f211540ae889915719a640bc8158055199a089403e8c2ca29b1a2434380cf017a066c8a682aca2af0ce419051558c8a19828a9d06f20ae057c014801720ea07ea8a8c0930cfa056c34486870052005c082914d03f5453e04986890cfa1a1414b83510336056c0af8029003a005c0e281fb00fa099461f823f044a0a24698514d84ba060a3bfc7d70efd452e2ef85fc8f8b1f1c3e2514999b240fc65a514789b60c128a2d06f20e9450e88a8182a28332cc89fd03f19ad1dce3eb8772a27b08fc6a55137a26e2d4289dcce70cfa2d4434c8f9f19c544e619c8cd6a26f0c3c55351359b3210846d15131812644c2899c1a5065144c611e823b0052033c807503f834640fa897c033006a31bc0b28c9498af04e409a8c8302be315a3f0c7e30fc23fca896cccf0b96337a895d0331b21408e05e80ed20453e8e7d18c2ca25312fc893c67d1f3d449621780d4a23b09b41378d26a1eb10ec2a34d5f80be355c6af8197025540ce87a903305ba34fa873c04921f540ce87a829721e644741499065223e437c10190930cfa40cc1908329065606b48928cab1a4e439c69d805f04da1cac874c423083e43a2892c2170032076487d8c532247089c69151218b6a12fa88fc1a905be0ca288ec29721e60a4c0d29057065200a400b82dd21f630d40fd8d09844e3422889c10520ad43d688990dd0526419487a50fb80ca43ea88cc0670352446288dccfd031232f288cc2df0261437e86f8ca5030e329a88bc18519da061c0c48ccf207e32b287ec0610dba1c3405b85e704211c663e78718a1bb0a5c86e50dba1fa436c633511581ca01f2809c4250842106c0328c73218231d41e880472025444e1128c52a22319f46a88fd31a9d443e7cf8dbea21b19f41fd8c73080200cc04e510b83a6169410851098f7e1c2a883c101213544166568c8b186e440e09a8124a203038406e8c22a1ff08841128c32a1fb09241228d0ca1eb019487a90fb81e201f287ac6890d0e005c023905702fd410e0d482df208643d287cc7050d971efc36550f5a07e019c344868721ea04c287bc67d18923f4c62350f5820605f2873c0d701c230d403290e6a1e70fbc69f50f1858a426a877c05f024d43b609c81b8a1d719f4210842521d334dc7e98d34a137017c84d50e781c2037461a904718c5439607a856f0395438e068832898e719f404b8fd307f6103c63950e181c6038461850df8312063c66450dd8d0a17f286dc24318c13f3e0248fcea1b318ac30f819f20ca0bcc19450d79a6e16946d950d58fa21b3a869d04b18c5434633e8ccd19be16947e98cdc9f0f184c3418f870f7541362c88613209a1e62864c3d12191433e0e48352a19b061c05b809d21971b5c3e786cca193019c863c07f218b1a2434390c3808e01240c0504b8852412a860c421084a36ca35fc75d016e1afc37046b58d6a42fe36d80b6a17b1efc3ab50bb80c2018c69a50b99ad642de2d290b4a097024433e904aa16b0d741d950b3805208fa858c28b047d42be0af8cf0a14719f42108425212b35b47e98d6aa0db172c1ae84f907e140fe049903e98db3f4c6da43ef87de41d4101906d18da3522847c67d084e3e7c6ab4d5f81f2040482b8cce98db374c1f7906d051e01a43448685011a357c636835306420c9416282e9017a06140d681a5196633d484790a3026601f40248c9298db357c6e983ef20da41d4147819f064a0ca416282e918da)) (q (ReplayFast.packedGroup 6 0x22c3448687036208140bf805d02720614844912ea2b304040a64d0d819e09548b48d1f1a1a06b48d58d16a25f08140678225044645ac6695121840a04e40c2805d199a022c844c10123511b2e37687bf0df20532102c6cb0409320e04d8c628d97069c81f80d1019e465c36590872382320a843c67d0c3e18a4046808f193b41246a84c83a32e066c0d381a5207e061402e8c831a9633b406f9087193a02da843d19701a2033c30f862904fe44846ae4c9da2b2066c8cb8ced02723272641d1590336069481f818500ba46bc843916f027233dc6418277006602dc36b87cf0d9a026c1208247239633a2843d1af211245640d2818500ba421c000912f024a09dc85651af833601b406f90e101b246bc6785087833601b484391b7034a421c8d9818500ba327405b51b384ee09b46b15087834e069481f818501a2033c02e861f0c52421c8d78c9d016e09dc13c91211b4532768449159030a017464e86da990731740b28c82a35f052c643819b01be317482591b319f9421e8cb814b190e066c0c2805d013203648438241045e091c05b86d70f9e1c048d791cb83b245fc0fd508781b242248ac818500ba026c3688c9d8f7e1bb409446cba32e42248ac819b034e06940c280bd019e01746ce8d011aae037c09c808d04ee1b2c05b86d70db61f3c3df86cd0e021bb4843812506560cb400080fb1ae6327415681650482026c63b46cba32e069c6ab808d22b2066c680813901a2030c33e91c91b7e3f4c1ff8db506c210946d48dcf00720f0c8258c770bf21b2c1228d72a3930344067841d084236d46e791c78b6a17ca844d089034e37328e2c5cb1b7d42268448205840a34fa8e1c033006a318c0b28c88a1d319f4874508981a2033c84491c1884e108c81b91b1a36217ca844c1a51b42465c8448d5aa37b09fc6ae5089a1121d5c3df86db0296321c0cd818500ba01b40468277016e037c8708cf1238246ce2e591bca11346cc8e0421f81a2033c06480c30cfa36647e983ff1b2e00b41aa9089043d470616280d1019e0324061867d042e00b41ff8dc0a367465c0a58c872366172c6ad5029819e032481451b3858a46ca818c2c5019e032481851b3819e032402e821d0b4642d46e991b18b6a36e2691c0d1019e0324061805d0cfa3f4c1ff8cbb005a0d541b0821f1972168c654c3c3075d31fe2d182188bc702ac13342058336069c0d2903f030a0344067805d0c56187c10282f718fe178c6538cb51982037c13d91b11a4646cc05b86db0f7e1c2c1118ca9232a32b40e982110b4617cc66386991555348e81f85e3044a32ba2f1c19b00da348c2f191b781be438467845e39a4631fc0a58c870336069c0c280d1019e0174112822319e246842f187b3236d46fe2139036a37b17e46834d23819e066c11190ed18fe052c64381a7030a034402e8d230bc61ecc0cd91b71a0946ee33e8a9ea37333f47e98cfaa36f1bbc0c2805d027204a2691cd23232a356a8dacced232a33a2876c0df1a09421e0c290ec9fb7178c3d98707037131fe0d28c7f0596368263fc1a5207e31fc112914c98ff40fc0d38cc12362069465a827b0336329c06f814b190e061406880cf0186017433e91b3016e1b5c3e786cd18fe3164019809d0136100412083fb226232f465685cb1fb531fe81f81a7198246c40d28cb504f6066c65380df030a017406791b3016e1b5c3e7870102ca31fc09f8223210d46ce0468089195a095462c51b18cfa107c2118cbd1fa632ea8a6cd63059632ba843c19b207e06146548ca7210e45328d7c185017a033c344826719d2421c15645e384ea074c04686dd0e1a02dc10885a30bc617cc81b8dcea35b0a1489951ab8202063c04682cb235305348c591a7a1561be28d2d13715ed1ae600880b70d721aba8d1c6df04621c7e3c5871ea34334446a29071812a41c28cac1db2329467e1ff8d6c8dfb064404586fca33b07f4100919b83b609923aec10322311d163a3875c84ab024412a823a8dfb0c540a687450f161bf2865d0cb016d4666028825703b607ea8cbc09522c5465604a8253047945be09a916ea3270b741a85191854e0992846c1d9211932fe67f8cbea31f04048c6c13922e91b2e02e80d90d95324e09a8c928d97026c03c86cb0da1462e0808124a30703cc8c14ce180d233828c4c1a5230f0a1419251838336403c00e8029207e024c315861f20de462417b516d811a08c2643cce5230e22348c18c8722da40fc04986890c56187c0cd900f02be00748a282f722c6099407991898506035484e8218a2ab18d48aa509d8bde42728c3cc8719ca024c8b6819b201e057c014917c990f321c8b651858d121a1c14182ad017a03a48bcd00f020a060a643cce5207e45e48c28ca902ba321c09a8952a30b3394446917f03f6460e81f862b0c3e00a40ec905705ed460614c8332a2ff024c34486870cfa005c02a805102b6066c0c15179a2f2292a8bec68904d2099c8bdc281047d45e60f981eb0c2e189c2ce8b42a2ef189c30b859ca24344842f9517580ba037c0c481b9024a45ce8558704a2e31ecc38e4c578d121a1c80781050306026481f8c5718fe45be09f8ca6a2db33944a9903f1a0a04e466246d58e3e1e2c36a516b999645a6074825d0559459e8378cd2a2cb1f143a5516383c20a2411f5161999a0894669515f80a206028aec3c319b5) (ReplayFast.packedGroup 6 0x33a4691c2630486276a167c0011a4632f2164c2cf05923e1a64ed093030a19f430f862919da333c847819d034202dc6ab86dd0f661e242e48c9c846b424c0c28ce5226e0b1411a8ced211e06748838cac846b061433e8b510d32430411a871b0fa21b6405b870b21fb10940d08c6ca1db3f4c6df4235853208d2860c421016e1b643e886f70e3641de11b800b02991b4e8cb9093030a087e8448cf719b236740ce86d3196a02dc08086d90fa21bdc83b81850da602dc36d87bf0eae43c410f50918272462a7edd0c11b7610746e14d5b9b3a06ac65a4ca98dae02da63dcca91ab6091412080012246424463d4da9a09636626adc001232e356a654c001232e356c0d88ca9035a09b434280010d12465c6d48265209606c41029093030a017433e83511b420cb43958aef15ee0f9c6e04da983621a24342912b06a23684665c32d138d33168d982711a9532a600082052246364481482e105ba06ba000c0011a7d1d0607085f919e1000600082250bf235da369c67d083e108c6cc8fd31b2d000636981a9000201c6038827d04fe34c2038cd4104f6368a000ccc50da606743a080711a0e373c1028ce70116061402e9037016e1b643e886f701a2030c33e814d02a2000427c8dc307f6100486684f1a09631f2038ccc50e8219f40388d3b09e210842128c6d98da36fa278c4f11aae074c1028ce30116061406880c300ba19f405b86d90db61f443df871b0eae08dc2e58dbf1fa60ffc6da835506c21694436cca91b5113c606780c3047e076c1118d1e80e33314369819d0352061402e86890cfa1a14213886d06a201c4665808b016e1b6c3df875709e243b46758d311a6e34ac34c8fdaa1db033c112822323413f6e19684f916d5332e102916080e321b4102807122c121b62138cc5040a061406880c300ba19f44368c87199a332c8498ccf225a02dc2e58fd307fe1b6c8688cdd06aa0d843df8cdb0eae32a2665c205184346541118cca90db109c662818500ba022c05b86db0f7e1d5c03884f10dba1ecc3c486d70f9e1b3436981a9019e030c610869910da13e46a8823b04aa09048b58c749843022c06780c31a9608ec12a824122d631ba436c1850a75172634c84f90a75171633e8d4b1aa21a6427c8bfe89e3034406780c300ba19f41ee83ff005a0d541b0823f1a9a349c27b911080e3109c662818500ba022c05b86dd0f661d0c36d87bf0eae1b643e887650dee1b5c3e786cd0da606740d480d1018619f42788fd307f60ffc200835506c2412c2e285c900e244322e4c08b1a66318c01c809c80e3022c02e85a5075e01c41e190cd18e1171602e8ceb19f633e427bc5a5195113c60458427030a13c46cc84f90b9621b2278c67d0cea1a6459a831b16a213e427b84f10b92171469b8c21059a0b1c7c34c818cfa3202686c5cb16613316369819d0e820814067867d01be038406c8cc91a02341c6788c5d04aa412c6768c8199fa172c27c8b308da71b4c662486d87e200340a747418da606ac662470b8cfa108421291b88da71b4c686886d1902047c315861f061a0bdc1028ce504460894165827b030a0344067805d01163f6c67890ed236a074c55583150e821d0c3df87b30e1643f410891211a0d3f6e165827b03423f6c6e65089834206b467b486d90da3206369811f019e368486c8d048f7b1f5c3de86128de31c3c3c586f1025521b668686d3023e18ac30f830d05ee21b46e681a11a0921b689b82cb237609ec186832b023e081430f86290a6206bc7ed886d0a662a842b784b890db21b4298811f040a061402e86870cfa187c31484bf1fa6337c20f83e5158e320405b909b0db6002c3df870b042244bc2d18fa10831320633e8fd3040a033c07080d919a6316c12a912d19013f6e8dd8101011614c408f81850c3e18a455585350a66426c55084b909ba24cc03a8a989a1b1b4c08f8205019e19f4315861f0c52333467590d903420bdc6988d3b1fb63434835c67d23760c3c59a50498cfa2bba7edc6d319d6068469d811f040a333433e861f0c523f6c6868aee9fb71b4c0e08cea9a1b13e48248d368da742246868d3f035a037c102818501a2030c02e867d1fb61b4c83587050e0e1efc3d986b30dda1b7489e8225041608246698d730116040405b8011083e0d548cf513d8272061402e8001024d41ae09c80df030a06e2369cfdb058a06b48ab8d8d0da6088c68a46d3840a335c045813901be061406880c300ba46546a481b920d609d438380b70f66107c21186d3221a36127edc1ad0272037c102818501a2033c02e8225231e321c1118cd3199646547ed8ccea11342246868139227a08146725175854e0d4289ec10122e9422668691af040a04e406f818500ba0b2c66c81012115343619590891a1a46ba819c0cf018607340e9913c9a1b0814162832105963364080813901be061402e8d0d206606ea686c6890d0e06c4102817f058a0c841658cd90202047c0d78139030a034405e805d0a92049c37487cf0d9234341df91c11b36129c6cb83c3236d47061df854901a202f41e391b788ae10546ca4d0d8d121a1c0d8820502fe0b1419082cb19b2047c0d785310272037c02e8079006e0894686914ca35f04e4102818500ba33348d4c08b020245be0a6905da0ba1be28b5c033013544862d185f2a1130cac0d882050d121a1c0bf9121225e))) (q (q (ReplayFast.packedGroup 6 0xf3c22b46d38dc202da18bc86d043e081400091972126061406880cf0192030c02e867d062e06740cf81a119ea368c81a80b70db21b743e887b30dee1d0c64e86d31fa6456484bccc109f232f268fcdcf09f23412369c67d1b7636d427c86991b660c6c1ff82c50da50c5e4368001030a0344067867d062e06b40d58da3212e41747e991c7220e31ec68f5107998e108465e4c7b80ba31ea82ec1ab10da081400091972126061402e8cfb1976455c080813920b9368e883827704f2365c8e38da2a20f465c6a58d4f238e31c284bc317035621b41028001232e424c0c280d1019e017433e80b70db21f4437b871b22ae3f4c8e39107029a002c0808237212e331a883c001232e441c6765157a2b232ea68fcd1f1a0d422688884211ab94206638918a862f21b410f82050002465c849818500ba32e481a8317035e42246e98279016e1b5c36d87cf0f7e1c0437691571982420468051578002465c4368cb9040a0c5c8448dd304f2087c81a9093030a19f427c918f1fa633f48ab8cbca31f21b41028001232e424c0c28cfb1976455e09c9062a113087c0008205035e421443680d1019e471c6c043178002087c4369035232e32e41029093030a017433e81a919ea09dc05b86d90fa21bdc38d8c9d029a002c118823704820c5c6da8dcf1fa6471218bc2050002465c849818500ba02dc36e87b30e8621b410f80bd019e13e4682869922ae0c5a81ac67d0bf246fc6da91c921d9341633e903499eb19f46cb8d9d1fa613e46cc4cb9a22213e46ab486d840a00048cb9093030a017464e8d0510da339c667918f04f202da436c86d193a00048cb867d19722cc467a81ad1a96368c8d4906d8b96366267ad06d206132e6836886d030a017465c81ad211231ec65a4cb9a33e41b46828c9d040a00048cb9093030a01746e98cb9016e09e467a8101195932e665c919fa0da467a8c5cd4b04f2368a67ac001232e061406880c300ba19f46e9827919da32b46ab84f9211e354437783ff0f660d541b08759075a0f0c6a64cb98db61efc37686d70f9e1c04836821f000208140c2805d035e421467a8cb9210304e40dc9081231532e68368d050002034406780c9018619f466084f9197a0ffc63f8361197141b64368d05193a081400091972126061402e811f0352356c6a58da304f202dc36c87d10eca46a48368d98a35308140009197212634140c2805d10da32746d18d4b04f202dc06880cf0192030c33e83ff18fe0d846ca51a18d3214ea8cfc1a12061463e6828c9d0002081406880cf0192030c33e913d07fe31fc1b08cdaa2bb10041fd50fd826a049a847c05d0272049a436c2050002465c8498d05030a017464e8c71016e1b743d9878910da44f48ae8d5d1aa243f46769107211d457664e82050002465c8498d05030a017463880b70db21f4438d918f046209048ae518f993a00041d480cf01920734313861f0b6e08628aecc9d040a00048cb90931a0a061402e8c71016e1b743d987430752087c05e80cf0192189c30f85b7043a0ab4162832b0629455e19582aca27b00048cb8205225f321c8968ce6a247172c1f85107840a00048cb8ccf030a01740d58c7b195943f60c281a1211f17246ab4c7184ee46f2436cd05193a081400091972126061406880cf0192030c02e867d07ba0fec1ff840b209610044368d5d1a9a09fc63f80b690db00b468282050002465c8498185019e032402e8277016e21b463f8cdb18e200cc81b90cd033a33e281bc53120630ea4814c61f0c5212fa63fc6db0f7e1d5c1aa802d00ba0f0c63f83ae90db08140009197212634140c2805d04ee02dc36d87bf0eae033c0649029034231fc4365029840a3e1e344868702fd36c616282169a0b32742128dd2993b17e410f43e9a10a3632007c277001a003c0a983e9046d087e10f8d7698f704e48d446d3805a085a11ac3a90c3e18a40ce81a1097d087e1028001232e424c0c280d1019e030c02e867d043e17cc2d185b5046a09c436981a118f602dc36d87bf0eae36e485a8dc107660d541ff4c7b9b72108c6e646d398f6341211acc7b1a0a067c6d0421f98f6081400091972126061402e83ef198a087c11a8001232e0fbc6628c7b040a424c0c2805d0d121a143698d1f016e327436d8ced06a21efc57d8af70eae172c8474d1f88423e1a64ec1a118f600041f79197198a08d436982052126061402e80b70dba1ecc3a18c9d0d320c541629029044e347a64ec2050002465c84983ef198a061402e80b70dba1ecc3a18235062d1b4e1028001232e424c0c2805d1a0e06846e79037016e1b743d98743062a089c81842358002465c1f78cc518f60814849818501a2030c02e867d046a339c683819d0342331c6e78101206e02dc36c86db0fa21efc37b875702a613e46e18fd307fe36ec1aa8361059f0eb41e18db0846b0174102800118f60fbc8cb8cc50da6424c0c280d1018619f411a8c9d0b963e1c05b86db0f7e1d5c84782cf19be3f4c1ff8cdd21830d541b0915d0759423e7c380d10186017433e86990bc221b40d08cfd1fa60ffc67d835506c20ebc1e18cf890db0344061805d0cfa36fc7e983ff1b6a0d541b0886c9f0f19f4385842721f90b3e63d82050002465c849818500ba02dc36c86db0dba1f443df87b30dee1d5c3a1831b058a3e1c0ce9159059d3e1e8cb86892052) (ReplayFast.packedGroup 6 0x33d48cb8291238e353c63f87870eae1efc36d80b3016d33d6000843b0bf22d248424c7f8bda02c46a745ed875210742f64c7b84e209ec6954b9187d232b25a4c28d18f51e1e33e80010876151c02e878706ba0ecc1d685a3078a17cc146886d8aba35523c3c3a90bdb02c46a843e982020b2c84d431b86360fa2050c0a11b9914ee69d8dcf0c4e187c6da85c109ef16945a44255850209521f4cd3b07d20fba18dc31b00020a146c68324863708946b942cf8b4a0eca050cb91000214ec05082cf063613dc06c886d051e1ad41f744f781422e4429d82cf0636374c13c8097237e064c045805d0cfa02dc36b87cf0d9a17b41f78d6309ee21b22f6c53b059e0004278c2830d690c6e0c9808b0f0e0a0c83e80970cfa1e1c06983ff005a0a0c13b91bf00ba02dc27886dd0dbe1a643d9878b0e861ed418d85ed058a01a42d1821a89e346fc13b805d016e1b5c3e786cd1af2025c33e84f109ef0914214915d22ad0b3e29d8b9118fe0b3c27b80d910da0a1483e44f7972214ec63f82cf1ba6025c33e80d307fe0d841aa826b1fa646fc0c9808b00ba02dc36d87bf0eae13dc1428d491a66169487944f79722374c02e8cf51a6213dc6ca42cf812e19f406983ff06c20d54135861f1fa6189c2e091bf0326022c02e82cf016e036463984f10d322d342d290d2859f09ac30f86270b82064c36e87b30e860b3c34c831b169a083469f42cf8db61efc3ab91bf00ba0b3c6dd4d499a6a332e1128d6a8d6b025c33e86b498ff14ec3c3c0010e8310a466546b5885203dc0ffc78707fd028633e853b1fa6000430f8629014207fc8cb8d4b051e0ca417484be83ff02840ff86b505160a0469882251ac51ad60ff853b0cfa025c8ad41ff814214ec5c891bf0326022c02e8d5d1a4e352c13e8741213e1ad40ff47418142352c142908483ff1bb40008329058a357c656911f1a91028629d8097172246fc0c9808b00ba1a2433e8c7f01a609ac1fd83ff080200b400d835506c202848cb8283197235346a28039078603843a080b701321b5c13287cf0d9a1d4404f837f21b6162c0ff40a18a76025c33e8c7f01a60ffc016826b20ba0a0411e80a120fb412c89e40a184822e4429d91bf032641f434c904b0116017405b86d70f9e1b3404b867d07f61004050910d18c616946dc507da0fa350282ed05d01b21d0263fc53b012e2e448df81930116017433e909f231601a48cb8cb918e202dc7cb84291a9a31fc1ff509f812e000406b80d90e8208fc00f909ea31719f429d809720ba456e11f802d22b310a41ff51578066027a82ecb91237e022c0c9830d00e2017405b86d70f9e1b3433e853b012e1d04214803322ba02726dcc0b70dbe1e2c3da85ec99f3037c0708cf919f936be6e186270c3e170486b8b4c843f025c21a867d043d36a61128d3a97232e446e64d8d867236325c8cb9101a6031427c867d20ba3f4c1fd840b0892111c6d48db9078636ba699c05d08461ad4699513d81c203646354d3380ba1d5c1d783c31a6608946b350859a8a41b61128d26a0bb0a44143905b9ada40d61128d36999719f46654da9961614cc5804da39fc20ce48344cf9a0de35b2665c097043f0ffc010821e98f7025411f801f18f5327663a8265048a332a10fc67d012e087c1fd4c7b8d12025411d823f01aa076c1024b91885e000433e853b012e0fec1ff844d0f0f008406a453b89f2370218bc243225508d621786270c3e0a4c19485f305d216f210fc44d01a908160758268830b0254146823f005a19f421a83fe816709c418b40b1885e189c30f809522c60a3403ac5bd0be50006102821f01c203640008cd318b6412c2fc913c8003087c06c80e100020344067867d0162068411a8c7318f6320405980751b7e34346e74075816631ec10f80d901a208d463980b1033e19f45988b3500ea1a648364075830a08140009197212631ec058819d019e034410f80e1046a320464e86f90f7e1bb466381011b76068402e867d0c3e18a425c8127079e01d457f40b3819e0344000821f01c208d464091971aba02c40cf8d4b0342355c34c819d195a04046a78c7b0166061402e867d0c3e18a425c853b079e1e1c5c887bf00ea416a640d1c70bf235aa63dc23501a2087c06c8c731b8202c427c81a11b9908d611a80b090db367463784f91b511d066ab8c6709f21ac68258d50862f17e46a240b1843e037c06c8c5d209633f4000919719da0c5c68385cb0cfa02c41ac8b3119f20f8c20a8b168163087c06f80d918ba412c67e8001232e33b418b8d070b96038467880b1040a424c6408d010356329c080874119d2076412e86b08e83017401b81d122b608da18bc21f01be1d0210fc001040a0344067867d10da087c66e8fd3238e44f210fc86d043e081400091972126061406880cf00ba0c5c63d819f0342368c81a80b70db21f4437b8150993b331c080815298f70c5c43682050002465c849818501a2033c02e867d193a06b40d58da3210a41747e981510dee1f4436c80b7220e2cd45988c7b0bca341a842c0cf01a2000464e91c720b93276000919722ae327406780d110da368c6e98279043e42146a451578002087c4369035062e08148cb9093030a017405b86d90fa21bdc849818502a11b8636e87b30f121b643e887651a96353c8888ced1aae35741f58699080214e42a4854f1aaa)) (q (ReplayFast.packedGroup 6 0xc2a4806d1b2e462c84f84b31f3e33fc0c38cb50202423c11ac6ad0dd101d603880030142003c045805d1b2e12cc2538cb51b3604040c7813d20c1000e050867d000235242a3800f011601742788075046a374c1f784251ac6462c84f8273078a061c0a280b70dae1b6c3e787bf0d921d5c03c8003075908d61d4867d014200042a3800f0c3e18a42ae84bb046a368203ac4f11a920284045805d0cfa01d46e98425076231cc3ab87bf0db602dc0c390891f3e0894675509f8cfa355203acd49075201d484f841d014219f4007814b0d121a1c3c3829310da36623c3c3a90f0d01d6313861f04d601d284fc3a9014219f40008d490a8e003c313861f213e0f148c5829300e9462e2ae8d9aa13f13c41d48d490116017484f80b70db61efc3ab83ad06aa0d748b7905aa13f003c050867d030e1e1c1498d559f3e33da3c3c6270c3e01d2278c3a90cfa02840008d490a8e003c045805d0c3e18a43c384f10506449c2fc8dd31fb6373413c90d3016e427c6aa8d98a1a7052c0c390df19ee0ba4194509f86ba0a0c034800100ba1b6c3df87570766168c10c802501ee42da6e6d1970cfa151c30f86291a9635562ae832905d212ea3c3c3a91a92003c050808b000201746a68dd3084a434c1d887570f7e1b6c05b81870f0e449c67e8cf719970a1435a4787875235246a68dd3084a022c00090d300ba02841d887570f7e1b6c05b818702961a24343867d07ba427c3c38dcc876310941d4867d0002151c02e8ccb06aa0d748b790d71aaa0ec28b7c67d22d7025c1ff50d384d609e413e8071064a349c19c809501ee34ce83480d49997109433e80010a8e01741d683b3078a16946994c7384e609f46954b158bc22c52007c0a1000219f4315861f061a003c06b80df01c203648448dcd18ba0244869842d216e31cc7cf8cfd19f633ac03584b319960bdc8aecca71a0e456e165910d8b962a9a869c0a1001e037c06c8c5d012203848448dcd01ae00046a490b72096427a85bc0690506035262ec67d1f3e317284fc3a90cfa189c30f8d4d0b823e7c67e8d0719d6172c27b50898cfa3e7c6784dcd8cfa3e7c676825518b93536313861f1a9933d637b871b19e91e1e04c8786801f3734007507d8522087a83bc0970cfa10cc000854708920fea6d3c3c50786369a6e6c0970cfa028421983fb02961a24343840f0f0d003e0c880a10116017400780371b9a36cc25984a7197a36f4080813d22dd417614891c69b9b0284007867d0002106c2a383df07ce112458b4d359f3e0d42665c6270c3e0a1c2f98c830b7900de20e8dc0801f00dc13b81910142022c02e80b70db21b6c3e887bf0dee1c6c376800f199633d46d984b3197a04042538127027a36f2665c00f006e09dc045819100ba02dc36d87bf0dda02846658d5f1a6a0a448d84d5f80ba36ec6c684a70202049c09e8dc89a6b028401b82770116064402e80b70db61efc3768d3507d236346af82251aed357e1438d5e9b1b36ec2598cc687d3064404583e89abf0c34000862b0c3e17e46dd806b0966320c17b8cc70596215a665c437087636ea007c03704ee022c0c8805d016e1b6c3df87570db21f4438d86f70142000433e800f19ea35242a38d5519960eb26aac3c50aba36f2665c6f71995352621680a09997022c6654cf584ee064404585cb20ed332e006814c801f35246e0803704ee022c0c8805d016e1b6c3df87570db21f4438d86f70142000433e800f1996034c1488cf50a8d35266a4905b006e09dc045819100ba02dc36d87bf0eae1b643e8871b0dee0284000867d001e10b42a383ad078a15746e34d499a920a0c6e08ccb806e09dc045819100ba02dc36d87bf0eae1b643e8871b0dee02840078cca9a930ea405086270c3e35246e1843b1a9b0a1c03a4d49806e09dc045819100ba02dc36d87bf0eae1b643e8871b0dee0284000867d001e10b46658547050e33d61d6855d078a3722665c00100ba19f42168547075a0ecc1e285a30be615746e44037814200dc5c8c67d02961a24343886da0961e1e7cf817e806f028400080b30f0e00dc2128fdb08424224035809522c643ac1128d6d0502320a01bc78704fe0644050808b00ba02dc36d87bf0eae1bb401b91971aa221b46a784b3195a04042538127027a3552436d19706ba10b4000805d0cfa151c1d683c510d900de3c3827f032202845c8803719ea02840c8827f0116017405b86db0f7e1bb46658d3580ba34d42598cab0202129c093813d1a71332e13f805d016e1b6c3df86ed061a332c25984a7044a01748a68d71195e04f40944cf584fe064482d808b00ba02dc36d87bf0eae000433e835d059e34ac67a80d30a8e0eb41e28d338aba34e267ac095047e076c68442cf86ba017405b86db0f7e1d5c1674037812a0a048ca82550476090401b4c83886e318607b80d4806f022c02e80b70dae1f3c3668c61006e088c6414c618dae1f3c366808b22d631825c8c27f0116064402e80b70db61efc3ab8d511a4e33d46a784b3172133d602e90b68f0f0284059830d0cfa18ac30f8d5d1b8602548b18d410f0e3f6c1f384b305ee331c7cf913702020b2c8c68d068f0f357404a91631a820c3403881910116017405b86db0f7e1d5c3c38dbb09660fa46634787800219f41ae8787078a3724216855d0a8d1e1e02e83ac81670644045805d0876) (q (ReplayFast.packedGroup 6 0x189c1d485c1000600046738ccd19c631cc07b86990b4a025414088fd01a92ffe34486870cfa2ffa639c003225d1b260018c870002034c63991971ad6357c3644d6b81a603342fc91970d6a19f4063800102b600a410c86270c3e0ea42db4c7d995a463467646b58006321c0008ce70d6a44b2639c003085a034c0638c87000219f463986c918fa056c014823f1abf0c6c2e586b5085636ca63ec42b19b931ce06980010d6a000c40a85f900e2034c0638c87000219f4315861f184240fc0ad82f7005203e4082823f00da037c06c8c7318fa172c67e815f18e931ce30f8627075217046ab8c8118e530860018c8719ce3334610912c80db106c0018c8700ba01b404680b70db61efc3768d5f0b9634dc65e8d0d192d357e02e8cc7194634346a0406d8836034c063805d00da23746938cad011e0b2c05b90a7220935260ca8cc7197a34ce2e58cac9a1b0b2c8814cfba07e40c263ecd0702be31f2640cd5d0b4a349a639cd5d1a4e32b434c82cb15cd31b681f84be98bb09ec6934bff8126056c00e810501aa03a4079818291d7000c000867d19b2352c436c09310d9237600180010cfa337c6a8886da166056a40ac1950332330481f8ce281430a4c21790651a6500de6988dd30cfa189c30f85c11b2e16945fe40038cfa000c050803687c319f4313861f075216942e088dd18ba2ffa050c073129500de0508815006e0f846e983ef0bda206e11290ea87c3206c01b40b39ada107c6b94037902a028400186890cfa1a1401b91bf0bda02cc5988b350bca373c7cf83511a0e087e1968aee8167205401b91bf0cfa44d46ce8fd310d900de40a803700d20a4420d8001043e000c33e8dc11662220c1f080d5089a2c3a01bc8eb1a9200dc47580a100061a2433e862b0c3e1a140598f9f06a22d2457782f7065a12cc67d40b3816636a447540b3902a23ac11290e8806f23ac059881508461074050800318da41dc01b4c6d845a1a2433e8dbf2096099463b8b91848a273a475c8150836028400088eb0522320410f841d1ad923ae0508d63102a000c344867d0c56187c34288eb1ad62b5420f8d731f3e12cc1a882f7169341ac82448eb902a028420e84231ada41dc6b940b3902a028400186890cfa1a1405991bf0bda2384212842111d63e7c43683510e163f4c6cc832d209123ae33e8c6c91c3357404a916320b117b68518d7881672054050800111c2352c2f6911107ba107c0598d568bdb108c2f68b911aad238620d8b48902b0284639881511d6205440dc00105260ca440d82dd1b21206e4708d3e902b3434045805d18e6028440d9197198a205240dcd0d0116017440d8071102923861128c729037343405088e12366206a6a4c2251a6123862178c73014223848364d0d8322061c84f80d698e702846bb4c6185962a7a56ac67d212923ae11290f291c300045a446e98d3216945ff46ad98e6374a0dfd11d04ea34aa050c003000219f414b80a100d20a0c0df841b0d5a32046e980f701aa23ac2f288e08d5b0a0c1d486b50bf23f6a0dfc0a1050600040df819121a641bc89380d6837f0284141919700d2052c00086890d0e06fc630906f06520b1417486e901ee1ab2374c08b00ba0c6c3648279016e1b6c3df86ed08562b5203ac67d00e91b26217842b1b750c6e2158d4e837f0284141808b00020ea4630830d06520b1417481bf0bf2374c3648101206e0c6c6e68279213506fe63080a100020a0c19482e9037e40dc216831a8d933184050800105060ca417491970006022c02e8cad0d6a09e465e80b70dd21b2436c41bf8752187c31481be98c302841418d0d00d2000c000867d11063182686c0a1232e10bc840881a99ff19f46da8d571b9e3f4c6868dbe95ab32ec8488cfa8dd30d7489141bf887612fa06bc19103263672050c00101420a1419283391b2102866d08003000219f4315861f0322035c20d80a10a8e17e42a48d4910da3f4c25984a705ee441c83581bf21d60b2c56b85e515a906fe036867d1abe37247cf86e919fe341c3e781be90db19f40a586890d0e21b47ed4d498cfa106c000854700060ea47ed809707f63e5c2ae84451b4e2bfa050c67d0bf246fc6e78425084243b40504c6f828a06ea06bc191011601742fc807101ae02da62ec69908aa355a40dc08b00ba205605b86d90fa21bdc00181508ecb1d54364c7d10ec913c604b83fa88ab0a0404a823b04e70aa406a40d78db21f4437b81910006022c0a840a18cfa36d46dd80758d322cd2007cc6f04aa352a001c0010142003c00180d701be038406c909f21123174142832501220ce42168d328007028400086890d0a000c03a8273051e0c9419482dd224e0d4a03ac003014200046a4814b0d121a1c89380f709e242da001c0030cfa02840008d490a8e052c22a85df00ea1b246398f9f0aba205425990df21e6206c11290a2837f1c040df481b8116017405b86db0f7e1bb41129089195e040484748158c3e18a425d90431b011b2603a80a1000235240a586890d0e449c14280f7064a0ce483486ad81aa13c6048817e80eb11542ef8003001e19f46cb80751fa644d222ac0a11a92003c6e985f904e60ec66e982930be6000419483250cfa151c03686890c4e187c33a86851f3e157422a83531ffe16f488f806b197e035440d88150c6a3dfa139c0a1001e352433e80010a8e) (ReplayFast.packedGroup 6 0x4502038c67d012600040ad80f9005201b4147832905d20b14192832b232e01a402e906f17fe315c63e80c10836023481e80b700e2329a22ec06d037e000422ac28f06520b740018cd6837f01b4315861f037e0df481f870f06ff46248d6833905e50df607080df00da000c8b38cc8837f01b4000867d0c56187c1be826b064a0ca419582c506fe024c81f815b21b20bcc01480f9067208fc0df8c7c86ff01b4000826b064a000c666826f2272334a1bec06d000219f4163809302b600a4858837d0166000c643837f1ba6206c167437f86fa106c33e82c7012600040ad801d00da444c149875a86fb000c64380b300da0b1c0dc828b05260b3c6e990850b9640d20dcc67d012600040ad80f9005240fc036805d064a0ca486c823f06560b1462b8c7d011a02dc36b86db0f9e1efc38086ed0372049465342c788aa02ce0368003000218ac30f8285064a0ca419c913f05e501b600180010cfa01b466c809302b600ac1bf800300da452466c867d012600040ad8105192a04d407c801d00520b1c3878c87011e23ac69891971a960fec2e58dd3052202cc1be8197031235546ce437d80ba01c405b40b38836107482e8d9680e3017436d87bf0dda36c4092406d858e000c000867d00da3f4c1be919707f641f4038818b102a10cc2a38751207e158c66440718cfa3f4c04b80030002187c314807101663372038c67d1fa6025c000861f0c521794038800300ba11722f2c00300ba40fc22eccd32126339c0708425016e1b6c3df8757085243048b7437d858e01b433e8fd3012e000430f862908aa02ce81f807182b600ac1ff8433097d01b60018c87016601c48cb8c73207e35240598071232e31cc33e80930002056c08280f9058e1c3c81f8003190e0b3c638806d00ba1a24342837d1a0a32f464b8d51026a023422e80b7237e17946df8f9f06a21c2c196896488bb017482f437d816601c48cb8c730cfa024c000815b020a03e4163870f207e000c64382cf18e201743448685011e1b241be80b7083e10841f38ca31b9e04d47cf83511a0e0cb44af437d8006321c8cb86c900ba1b6c3df86ed06fa172c3a9437d8db61efc376805d11fd01c616380030cfa115481f86ef058e01b4038903515a901c60598071058e11541be822d08ba17b421088e088bb44c4120808f0cfa024c000815b020a03e4387903f00ba02dc36b86db0f9e1efc36686ed08ba08948e1809b18c6095c684445d80ba32bc6478d0d1a550df61be8dd280db02cc1638003190e01b48cb8c73207e1c3c6a48c7118e619f4049800102b6041407c903f07523f6c0018c8700ba117404780b70db61efc37686c90f0e172c47fd0fd19451e1e02e8753a1fa322a364cd33198d117602e8d51197a325c046813520c10b3e6b68d450b9635e2036c3a901660b1c0018071059e40fc0368815085a1d42036c2c7016601c4167867d012600040ad810501f200a430f903f0e1e0ea4314806d08ba316c2a3445d81660b1c0388cfb059d01b6069823f00d90b3e1d48fdb000619f46738cdf199a1174047800319a6038416740b38006000433e842f0d9202cc034829120ba3374049815b01aa04143a940b3858e000c33e8455207e02cc377c195031620547cf8ca681670b1c2178455012640fc000870f0cfa056c00e81050f0e0a3407c8c7b00ba02cc4758d271956322469b808d026a049c37787b30dba23fc05b48eb844a23aa60dc2cb025523fe315861f05ee0b1c0018c870d1219f434283e71a6a2d22475c2c71aed02ce69f82c708aa024c81f80010e1e19f40ad80f918f608941638d6d229a32bc059808f21351e1e000875b81aa1d4e34486870ea51b2621780010d121a1c33e86b50126056c00e81050d920a4406a875381ea03ac0c146c9885e0ea435a903f0ea20b1c3878787051a1b2482d47518006000433e861f0c5206540c58815194e151c2af84ba8e1f037c07090af22791b261ae841d011e31ec33e80930002056c08280f9207e017405b86d90db61f443df86af0dda42143648cab21fa3222364c67d012600040ad810501f201740e98011006a089464746b58006339222ec18b102a3e7c6644455800645821fdd1b3198a3512166c439097d0b1e0018c87000219f42fc82c719b2374c049815b00560b342e5837fa2b23662166c2c711d60a046a542c78bf2000436482c7232e0a0c5ff86b4858f1b2400180010cfa0b1c16680971fa60ffc66e802b02b50b3616385f900e21b240018c8700020b345ff82811ba60dfc2e58dc086ff40fc6a88cad032a0df633e80930002056c08280f9207e000c643805d011e10842e58d27191632b409a82cb024a1bbc3d986dd016e037c06c8ced02be319a166c00300023374639806b08a90b1e2fc80710d92000c000805d0cfa23fc1ee809707f60ffc200802d00560d541b0900f19b6339c66690d100720f0c21283b30ea61d543ad87cf0fa21e2c3a886af0e1e0dfc1be917b0006321c2e9857b1836017433a9093199e074c885801104460b34163845d209923fe364867d000223fc2a383a90bf2187c3148c21207e316e2ae84ba91ff187c2fc86270752170403886c90006000402e867d102a31b41ee809707fe00ac1aa8361201e336c6738ce321a20f0c2128699075e23fc3ab87bf0db602dc06c904b18b531b630f85f907521b243148c6d0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc01683b10b723e6a1d8c0010cfa30d46158c551f46313c16583e0858f0ec437082c6876335746938cad05960fba0dcc5f9001e000c05e81ab219206e2163c67d154e2a7c2e58d1e8373000462a80379f4601d4627400f8116000c06890bb1a9a3f6c0dc8d991a62374c6cb903306ba16941638cb5020200dc2e58d4b001e465468b803d0d9500de0688d4d000230fc3448687006e13e46ce81a11f4e05f2163c0d11a9a374c3448687023e06746ad84f9006e172c2f28d4a8373187c00180d11a9a189c2e0862b037234dc6e190d70a7603446a68dc3035636fc34c8dae8373000c0688d4d0c3e1a24343862b03720bdc16381a11ba6179430f86270b820ec42e28d3e8bcb09540bf42c7a05206e600180d11a9a033c06181ab03720b1c35a80b28a770bdc2f28cbc876344341d8445d800214ec61b40b38166355a001c45d00051b2e00886af0fa21d5485a4003800230fc001809505021ad606b823e88bb000c04a8281047e007c22e85c981ee10ac06a445d80060254140823f003e117427bc0f7085a035222ec5f900060254140823f0372035e07780d68373187c31385c1000219f461a8c55188e3e8c3748c4e81af007c04fc01900f901c6865809e8007189c30f800300e233940c8818f01ae36646988d4b1ba632d425985cb0b8213dc6cb4071837233640ca881500e232920dcc191031e035c65a8071896606e2001d093000201c42fc8ce508ba17240018c3f01de049e0008c3f00d60f4486340038c56187c17b8003024e34dc65e8dc300c2074c08082cb15562a9c2f086f10421049e315861f05ee000c33e86b5024e2cc436485cb05963502093c53b0d6a1b2c25386e71a8232ac69c85cb19ea017c08091370fa234bc57b86eb068a049c09d8cea8dcf03bc03580610596331c3649107196633d489b87d115ee1b641a280b7194e0f4406d8081008e3162370c6cb19fe2d2403a83451b251b2e27c9097059634ea35ac853154e1b2408086cb0255172600085c9187e0194077831a8b93187c2fc86270b8218ac03882f70b9234dc65e8dc321ae17961658aa48b9311742fc862b0c3e01c417b90290a7610b407780650cfa187c31485470976137404245c5859632ec66386c909ed14ee0008c351856456c62a445d8bf23394315861f00e20bdc00180010cfa30dc6a58d511a4e32b46ae806501de0b2c21083b107520fbc1f48f9f07a233b406d8c6707ff011c04043ef8cfa355c65c83e18d322b5a1d8c6270c3e353c2e08c8115490df6315861f05ee000433e8c35185630fc7d18c6080e301c42fc822f01de019c18dd0c500f90b1e16385cb16a21a6429d42c79b9e13e403a8dd2845f000433e86270c3e30d46248c550b962cc47d184b30b8213dc62341518dee13e40a8407180e2000461b8067037f4314808406d9aa235742108d2700c21b6c36e87bf0f661d5c3c4806d037e355a036cd511aba10840368cce81673574313861f1a9e170464085c480e335442fc8d5d0842349c0308001186e03bc66780670006424c6768071016602dc06d904718cd02ce6ae84211a4e018436d87bf0eae02cc0dfc4b31a9e0d7464083b281671b643e886f71aba10840008c3701de349c6a58d5709f2053c1f0800d0dc101c66ae86270c3e0c6c216842b1902355c2e085c480db17246a54003800609dc13a8d30800731746a54001800201b40388003051e0c94194832b058a0ba4059822f20de437c0df843317fd08be059800300da00041be40b380da000c000828f06520b7419291970d121a1435a80b306a6057c83a822f2256454c86d422f800601b405983ef00021ad4049828f00d20c94342868906520b741a981c501aa10ec1748071195e065c6b940b38d6a01b40018001051e0ca417482c5064a0cac8cb906f17fe0ec40df843b1ba5000e03680010cfa000c04b82c7207e056c01583ff01a610cc192832921b20cac16281be800701b4000867d058e024c0ad8029216219f416380930002056c00b8029207e02cc0368003190e08bc6e982cf0762057c83a912b03f6436a22ac7b30dcd0ec60388003190e445c2e5911a845f01b4000903f01660c342ef8293064a0ca486c832b058a06fc21d83b0837f19f4049800102b603e481f8071037e46340cb8d00837f329c0c68cc0837310ec6a6407180da00040df822f037201c41bed07d07dd01c603681bf045e06e4000828f06520ba416283250656465c04b867d20de0df40ad807117fe03e421a8c7d04f2374a1bec001037e01b41178455037108be036800106fa332c38741b9837e025c000867d01660b1c0ad802b07fe034c20d84350d5a06e20dfc06d0006321c000867d037e465c147832506520cac16282e9045e33e41be809302b61c3c07c906f0bf231f42e58dd2845f01b40df8001051e0ca417482dd064a465c344868508ba1794049822f07de0d4c0e280a0845f19f42f280930002056c07c806d06520b14192832b0006321c8378c5718fa08bc153890a8bcb01b400083250006321c6398ccf04da08bc66985e51b460a9c41145e58c3e18a421d82cc88bb01b40df8001051e0ca416e832500d20174344867d0d0a1174049815b222603e40388353038a035420d85e5016e023404788dc8bcb01b4000828f06520b74162805d0db61efc37685e5192604922f2c06d00020a3c19482dd0006) (ReplayFast.packedGroup 6 0x313c0a9c0ed00ca02540dc821f00f902ce2108c7b032219f4315861f09f21a645a488e705ee06740df808b000202cc07381cb02d61524613853901fa1e340a787470dfd02ce33e88e506fa440405f80b703961b742a487b30f1214e203ac00302a206bc03f822f006e01d40a98d5680eb000c0a881af045e13e403a4037800200da03fc0b300fd08be0008c55052a35e2036c1af000600040368c491a6e35b40dc8230813f346c6b686891a463542036c003035e0544000867d00da0a6c14e8c351a76019427c869911ca08bc04f429d853602cc030809f0bca466487f409f884202cc04a8c7b0322022c344837d019602fc14e81b904d2027c11e429d80023e8c6279101016e1b743d9878923410a6e059800118aa0a560dc83e8816702540008c3901da06e4059821f8032011c8be823c816700047d98c3880db000c0d7800100fe02cc0368c351a4e054e0a983ee816707040d7406d800605440d7807f043e1084315861f00da02cc17b85e5076108be0239114816706bc210806d01ce02440a88003052a019c06a80b302a608ba059c42b016501b60308003035e01fc0a88c7b0322022c14e83ef18ce037403680b6843f0004344867d18aa35746e781b909f2098c6928243139d01fe03f8d44835f05440018c7b0d1218ac30f868506a20a6c10f8d371ada33f4030832d01c611746df81ab05ee06bc65e421f8536033c06186850d12000c1a88151043e14c40d582cf04760df412b82c919d633c41108ce885930904315861f05ee2d2427a84fb18f606440458675062a0cb40718af707ce0fa42e385c30a6a307465582c9152d14d6030872a87d335041108d24862b18ac30f82f7169213ec6958c1f229a2a5c89b8f8901562a6a167c62b0c3e0bdc342868906a231ec167831519d64574676431596920644045832d01c62bdc1f386c900be02dc36e87b30e860c542e583e91a4d0c560c88d4105960c52167c2cf23490a6e001815118f6064404580010cfa0a6c6248d371ada370c67e8061065a038c22e8dbf1f0e0264216854720721c1c3d986dd202602da22ec0011892019467e819101161a2434391bf016e1b5c3e78701218a05fc0de80e50a9e3eec6de429b8006054414d845d1f0e14d400083ff186114d663d8191011619f419680e30a6a3504875842d0a8e40e438387b30dba02dc02f90bb096632aa29ac0e3065a0644045867d00c214d421080b70dae1f3c380842d207514d603080e3065a0644045867d085a151c81c87050e0e1efc3d986ed0dba02dc20e8d8d0202306a22ec6850d12000c1a881511f0e0ffc000867d18aa30c47d18c4f065a1a645b5429b8d0a1a241a88c7b1a5633c42f68d7900c20a6c6b9845d00c206440458c6b01b602dc36d87bf0eae0fa465784b321710df604a868920e608ea14dcc7b0322022c33e84f90d322dac4c781b7036614e405b901f0f1108c61108d1a82a3000c0a88095051a08fc0ed801f0032189c30f8231017a03442f9837d003e006400086270c3e0a6c61c437d85360f82118c689012a0a3411d823f03b609a400f837d04620f8600090ff18690df60008c390463039489241519b82054430f8629046206740d0829d06fa011c007429d80060a741f7807e853b1a24132862b0c3e0bdc000867d186e35146938d57195a13e416583e1138508c60a880d1019e17cc05e80c900061a2431586270c3e1a141a8821f03560bdc7c38231008e0a6e2de83d1010108c60008c35187230c4615832d035f0b2c54b4151800631ec0c8808b000205446248d371aa201840e981af0bca35446b686890cfa099463a824501ba273c11889db0e361f4436c80b70a6a443a0d7c001189201946b686890cfa1a141a88cfd065a0a6c0728047035e10ec2a3844f010106be33e8aef15f6000462480650d0e1a146df853315e206bc2ba429b9aa235b43448c9c82a3000c33e853b1f3e171403f83ef0bca05420a9c0471f7a019407a867d1f3e187c314905082a319f47cf800318f606440458001186a0df47d18c4f00c2074c20f81510fa21b6439f80b702a60a74577415380ce0644045832b062a0b1409880f902a61bec3d9871d053608c21f7c00318f6064404586890cfa099435a83ef048a03744e7881f13ae13e41f38d3b016e074c8d146b5800219f47d18b91184501fe07a867d1f3e00043448629187235cc03284f9110606e41318d11139e091c6358047015a05ac03f8f991f7a1cf46478d671ae211fc58e45e5808e3ed22e2c001186e43147da453b885e000c63d819101161a2433e868506a214ec6958ceb065a038c4378af715de0f9c27c80b71a761b5c2a387cf0a921c040de453b8d0a1a240018351085e31ec33e821f0a8e3e1c29d83ff0aba000433e8c31189a43841968af715de0f941f38aeb07d210542228c2b18862ba425983c1188d14ee0018f8708bb00041ff8c38843f1a14344800306a2087c7c383ff808e019488a421f800219f461c8c311f46087a1f7c68904ca19f46358c7709f2273c1f0d0db0373012c7da41af89ba01fa093c0fd0299000e0018ce4801f3ef425c4003835e000c00780bd024d06be6e080030d121a1c0d781a10bca000c0d781a10c56187c0dc82f70bf2003c05e80c908ba0f441ff8f86858f01848d541af8c56187c0dc82f70bf2003c1d48003019e030c31381af058e)) (q (ReplayFast.packedGroup 6 0x1a7633b869c8b2f18dc2cb458f8c6e163a2c8c6370b21056e31e815a8e37019c85247178f8e1cea389c7c70e251bd63e386f48e1f1f1c3ce46b78fae1ada385c7d70e4519d63df86748dcb1efc37247078f9e32a237fc7cf0ec51bee3a7874c8def1d3c39b46f18e9e1c9a377c74f0e2d1bb63cb87948dd31e5c3c246e78f2e1de2370c7970ed91b7e3cb87608dbb1ee43d646db8f721e9236cc7b90ed51b5e3dc875e8d9f1ee43cf46138fc6184a365c7e30f4d1b263a387b68d871e2c3da445f8f66117a338c7d10ce11a0e3ef86828d771f7434146b78faa1a0a35ac7db0d051ace3ec86828c271eec309445f8ede117a008c6bb00211abe35b80108ceb1acc00846718d5e0042337c28b047d19b60c381268bdb31fc7ed45eb80d2453a2e2c6530d850fde04b83f6815b0244056459d8c7e167210bc069042d0fe604b83f887fb025c1fe421b80d2086a10cc06904310876034821c847f025411f4239812a08e211dc095047508f604a823c8933190424c45098cfa1422285c67d0a15143633e850c8a0f19f428343bd80d60ef2098c0670261021603280848b4318fc2d0459f8c7e167a24fc641093d126e320849a892f190424b449d8c821272040c065010114ee31e866c8a7318f433845378c7a19ba007c3dd001d14d60c8881489f7000487b44f58ca219aa22ec04b1f590fee0268fb087df000462a43e98002313a1f3c00118990ec60008c4886ff0004623437d8002310a18dc00118710c660008c36862b000461a42cf800230ca164c00118610a760008c2a8537000461342958002308a12ac001185908c60008c3e837f0a4c89241b3833a06be0339054824f022c093417b860e098a0bcc17b0d2a05e20adc4e11f7d00de0468191029a00dc11b41538a8e11a42864037a2e21bea007c0030c56187c007903f06fd003e01b800f01de000c834831a816f012c7ea4037843e003e001828506720c9405e80c90166411c001906f1f0d000e0a98d850006054c6be40038006187c81f8037035e02dc33e80930336056c00b86291f3e003a0d7c00302a606cc10f4153806e000c04980010cfa054c0cd815b003a005c8088c49187e02de047815d02be40fc000867d187230ac8808c23184e09c402f8195007606bc04d86cf0fa21b6405b841f1f3e313a0d7c001048209148988c3682a700dc001814b000206fc8cb83fb0462452461f8d9919ee358c02f8189035e023c0718c9501f604cc0a981a7052a41820a9c0030296452467b80371ac6038c6cc808f000230fc0a9818900be465c1fd806901261a24343818301ca02047cc83d1077e09546ca8d97016e0d643b34231806e06fc8cb86850d120d4400181b304610a5620f91c884ab01a420d80d505220f447ed4231a07e000461c90e1185630c40ca832d0462309c07d8133000240fc615805f211508c60008c3718721a240b28c2304ca09144e341bf800600dc81f862b0c3e0bdc342868906a20bea0d9c1af02a601943448687228506be0828fa7201d01f607d8133024900de01b80690006024c33e807d0336056c0149183229d01f601b807d000206fc61f407d806e01a4001814b036622348a780190052403c05e807d006e465c0d741b3806e06cc0dfc0ef02a642a20d9c2c5006e0a0c8cb8069000640fc0008c49186230ac61b808f0316017c13b85f918aa10842e58231189e1a640df918516ee09042f587b10f6a1edc3df878b0e8e1bb436f8721016e08cc0d9800b024906fe2e5842104ee000481f8c2b00be30c40c5808f037e269405b813301b6309c0b28c228463024c0d384f6837f1b743d987430db21f443578277000240fc615805f1862062c04782c5012619f419583190d32313c0d38c8302b6454462380f9020a30cc1ae8c2703a2010400840378006024c33e80370336056c014917b000600dc81f862b0c3e0bdc33e80930336056c00b801d029606fc446421f800230f20dfc0f300fa06be0008c49186e172c2fc8c54806f00dc00081af187d00de001903f0c56187c17b8037035f3f540a9c0490d121a1c815407183e63e1201ec05f00c232aa01bc14b111a40fc04980010cfa30d46248c311856018413d808f03160b2c2fc8c550842172c61b9131232a0954140823f048230cc611802901b600f4038900f07ca069c56b8699189d000e67280370006054c0008c3f01da06ba01bc153006e03b400181af80d20c6a01bc1bf035e054c001919700021a2433e8c39006e087c14a8aef0532273c61e826303b208c214ac0011f5d087e00186890d0a0d348cb821f01ce02440008c3900d21a2433e82910462076461982630486273c0e08fb91f4508c603f829100d2187c314821705c244a210fc00118721a2433e82651f3e1ad20dfc1530006465c0348001037e30da0d7c1530006465c034868901e617e401b821f035e411c13341af81e60a0c034862b0c3e0ab40d78345046100de000867d18aa3e7c01b4231803200548a7821905e24274117c19d01a9087e034804b202106be07990a882a7000c7c380b3218a01a488a4151876e12ea059c00118a5027e05b86dd0f661e2429b407f88724172001cce50006368203ac28d0be501b6032804b0101000e33e81af1f3e06bc0a88003000201b46248dc31b7e1a640a98001189206e404f406d80da06bc0a88003000208bc03f80750166) (q (ReplayFast.packedGroup 6 0x1f0c35b8d4f8cf2224243ec5170a2221f467e88829a9707c42cb4d498d4a1712404c8091a8b1a946a0c6530a7534fe27086729a771aec2aa4d398a5e115a69bc4df0ce534d637384809a6702440118015012604740c04d318dda1562414c5dd105134be28b85589a570afc37b87cd0cbd349e2ea882c9a4b024400a8095004a08041334d23812202541324d1f89c6125a68dc5911a2f1b3c3994cf1860e33c2688c2af057d2026404830090730c24048809310713126324866082a3195c0a846b98bae22421f1c52518910f7e1ef83e30d71233e2bd8590918b031406180970652000a41cc529039205fa414c5d71189202667580c5004a085c42b8839012e0c243f1833b000607241a286a50c7a3fc40488023002a02540128093023a0604287852304ca07ec68888cf101220a408981ef1ce63a2c1658e8c9a230abc3fe887d110e044c15f8cff1a1b131c684c45b090533f604b80930a3e33f2683c5190d6534162418d01857e33fe37b877a8fc70244011801501261f8c0bc4cfd88c6143267dc091012a099a67cc6b50d9e163a67bc57f0c6533d600a802504011b16362866099e3024404a919099c71bdc67146c58d8a1f32676c097012611a42864ceb8046030c0984ce9860e0a9c1a94c2398461aca672cc570901338e3e6866099b70a240f0821899b30a0c6694cd780a602b20f3c1e703d218ca669c1d90431332e1858c6087e310741ae83b30eca0fc2664c0f3068a0ab2663c42106ba16941d94cc587f245ac2908afa998309ec0cc90be997b192c34e4cbb833e03523f0c7e10f8132e67c18660995f019c6574cb58af61652659c3030ca6067c0e584df0d4614de17d8536995f01ac25e4cab80aa0472654c18f02020532653c28505591aee37686ba8f2b010c3ca4ca5812a0a2c06a4ca3851e085a0b8c17302e1327602f9060992f161432c8632825306248568128992b145c5ff85529927135c26e839e991f3f8c3a54c8b8a5e02ac0c14c89850a0ca2643cf7b0d35320e2bc859099031a9434b4c7f8a4a1a5a63ec525092d31ee32a8c778d4214ea639c463092d318e31e8c6298e31c3c3d54c6d815609a2635c2c1074f183c2ca439d873a006c1d34c638d421a5a630c0eb01593176029841118b70d841cf4c59855e1bdc15e4c578dce1aea62ac1b10ae9314e29985110aa9313e28f846309312a7e2e98a9e989b1dcc3cd858f0c1a1202624c46109ae1262623c65b097d310e32d82f0987f0e3c24dc461093530f61c7849e85a70abc18782d298731ad436e85ce86c718b42ce859b00b20d8c1cf4c3788c2126261ac3950b3d30ce35386969863160c0174c2d88c230ae29684968a0314cc2804c278dce1f2c32f4c238eea120a610c6450cbd307e1458324983b1f0c32f4c1b8d521a5a5ffc7910f261dcc3e284830c06197a5c8c11b09392dae2c18581005d2d2626284830222060c0d8855895f711a42844273854209ca4c7c513131d071e8b283308387071c0e180d495af0c341984ad58d0617fc32f44e789ce19aa54fc08f011a269254dd0e70cbd270e3c087c50cbd26962bd85ce931f116c2814965851644ca47fc01703f500160c3810109f20012475c0550401239e31f820091cb14a40c148e18a8611a428342eb81360bac0dd48dd832a0b2c092488d88d2147429e850682e305c434b45b187b202122d5c5ab0b6218ca437c5890c65214e3518696903f0dac1b4863290371dac1cf481588560ef23f1c11d0a5a05fa3efc461092d1f7618582ac8fb73f1416047d98ac6072a3ebc3430d2d1f560d581308fa317dc34b476381de1d8a3e7c5110d651f1e14382ac845f019c11747bf855a1eee06984568ae703cc2b984568f7314ac34b47b78bf61a5a3dac285035a13da3d3c1ad0f4d1cf626c84610e791ece1ab83ac8f630c2c13341bf8352019c0df47ad83760274175d0d50e050b9617582e50c651e9e1498fb88dcb1b9436846d58066036436a47a58856115a130c2610d2d0cf619e83048f3f0d7c1cf479d805a0e823cbc54f037645cc877479588fe045a22ac4550d5d1e3600f81fa8f1700a40fd4789835206ba3c3cfc70b291e161c687799f1a166a3a1d0ab0e851dbe075841501591b5604d86d504651db685590ee8ed70d941b186328ecf03b43b1c0491f651d8637685528ebf0c2c39b475b81ea115a386c6e10d7504ae3868fcd02551d5e32d82f685eb196c177403781fa00da176c2ed0c4a0bd23a9c1010255001604780048ea3036c86644b7896e12e201bc277006d1d3e29890868143067c050474d80d640223a3c6771efd01f60c4807c8b9301ac2e447438312423a39fc08922ad1cee0008fa28e6f01540fd47278cee407234fc6770d3d1c8e05f90208e3b19f47e1407980ba01e22e8c6790ba1173e33c85ce8b9b19e42e645018cf6140227ec67b09f9164e31b85928b2b18dc2ca414d81160532119c08d0465053e045814e875f018c1d7409b8112026a1f6c08f07d90eb603183ac8767018c1d9421180c20842095c05f025504a602f8128824b017c09243eb811e0faa04ec08901390b0631d82c0857f18ec15f42c38c760b0a242c6390909122631c8488890f18e424344838c72120a15ec63b057908de046823687e3023c1f846618c6a198234dc6770d35140e33d850289ff19ec27f46658c6a1992240c6390901) (ReplayFast.packedGroup 6 0x75c0ea8612825315240948149068523ee3ac90bd1f9a42fc00390ee868701946f54149868615247d684a902520efc0358065029231147148e3b09d6124435fcf8906090d0e2a484a902520334064806b00d2019c03284c1099e130c77788d511f612f474385470cb6313c4348149041a38620a4c12909520d0c0a484c1099e130c77788d511f63a1c426865b10d20b0c10687330e2a08a20a4c1291f7e404c35f85a50291404e1df84a900ca1f74808c4eb0922391c801cfad095219042fa83ed0d2d1afe03480651c35052613e84250bbe12a40948149077e01ac034806700ca016c7008e430b7606247da880f0fde38dc0da83570d7d3efe0948f6780ca38b23eec0651c851e4e2bd85d30b2105262ab87930f8a1bd40a48f7910250d0e09483428bf715fc2ce4343877e033405d845700ca3d9c2fd8e2d1f5a01941a1852f18a21a5a1a1c3430fb93ebe316862109751f7606580bb0fb93d9e03480650fd31fa470d43ed86120c121d5c307183504a61f684a90252179c64a83ab1ddf133c26188d51b57195c7434c95877e033405d83c3078a3d847b884570802102c3b28f6e8bcf01a403585bb077e12a47da85e707863c742fc82251e65179e034806b0b763c7c2fc85c7844a3cd21d5c06b1ece195c706412987da0eac09445c39b9a072c2098c1a82530efc2548129099e1344409412980d636dc0338ec900d23c7c7d684a900b63da4275849111a63bb406f8139101e204c3f690030c8e1f047bd88171fe61a6c2f3812887570fb41df8fad0952033405d806900ce016c1e183c50b86171c7b08dad1e3a36ac22b84eb0a56234c77580df0272203c40987ed0b4a0eac0948747102d234e7ed8dcd1835171e1e283ed077e3eb425480cd019202ec7da8dc508ae104c2e38eef1b9a306c0e545c7878a12a41df8fbf07da3ed406680bb08ae105473780d908163dbc20e808f082637140348f211ee2019c1e185c31f5a016c09c880f0b4a04a47b98f590bea1a5c706865b1f5d170e7658fb51d8d0fb61df84a9019a02ec03485bf07860f147498ea71d3e115c20584011d4610741ae876520223aa413e85a507da23ec2e185c7192a199446987c3072a1e6c2c788f2a02301a474990098bf2089474b4feb8e5e0b0a3b2c35d083a033406485a30a8e13b43b283b28b7f01ac75045bb8b7e18842dd4fe98a5630da7edc0c90176072a7e8cf4d078a3d1a7e1cf4307863d1a7dfcfbd07860efc7d680cd0176115c0348013003e3c647a18d8f044608942098f051e5e1edc12d81fa9f7b01ac7a34033811200cc04e86d10d9a42ac383820b02493eee31f86969f73191434d425f84be0ab2094c2cb04f604a235fc6bf07653ed624984ea8ecb1d941f54fb1819200748064faf8196032419ac335064d3eb606680c900ca19f42a383e89f471f0c7ccc72f05793e263548fde9f0f032405d81cb1ba51b9604e86e5022d3e0628b85549eff1a846a04d4b8bb6352a6e9c06700ca374a7bac65505f22022791c11309113c4e3298fe89e0713d44594edf9dbe32ba77bc06b00d2019470c8ef7044e3c4a77dcd1705793b7e3298e0c915f3b7c74388ae9dbf202c4008e8709862012706c0cd019201ac0338e0d0a8d12a62548e8d8ca619aa73ac6531d0d3786034806700ca37846f881431ce937860348065027a04dc6f04e8780d6019c23084ba915f3a1c26584c7115d3a1e46884d111553a0609c8db09ce71a940ad4db19b621fda706c469097537fe715813b1be9374e6e48dd31bc6019c0328de9826637d26e9c0671b9201947034dc99b9204e409f8e769b933a0409a8eaa89531fe42708dc90952373426d80671ba637a409f81351d5d37a63fc84e11b92136c2548dcd1b9e374c74480671b65374e6e780651bd637340328dd31c1d04ae09582109ba7019c03281331c01373e00e8013023912a606680c90a8e12a431e8c770cd219f406680bb1fd6115a6e4c4db1b91373606480bb0612072a6e4cdcd0ff1370e6e18dc9026a04e47434dc380ce01946ff8dc31c193736032801d002604747228dc9026a3a9a6e4c0671d99370e0998de89b833c8c7b585a51ee936fe643878e9b7b032c064806900ce0bb432a880906491fae37d87ea8fd3088471247618fd214643b04c8b8616322a6ddc72f057d36d64578801036e22726d9c139027e39f26d8c20d101d36be29186969b5308941118efa9b4f216c10688b29b4715fc2de4da180d6019471482231e051b262918182808f011c3644d9d88720ef23b4cedf044a3b72361c0c1017e17ca2f4c1e3042d0fb61f685e90d861da23a9c18f0ea5366e235836f0c651c8613a82108d930394040423384661c8436485e89b3313746578f809b2f1f0c3cd858e9b2b17742034d9388c2363632d86329ae317646b84d858d563f42635c049010512161bc8c6b090a183430885951a2e0afa635c7770ef61b3c37b8c6a9b03183c1604d7986f235de2bd858e9ae7180c3028d049ae30ddc2c744798c1a11e42ca4d6d82fe05f402780ac9ad715fc2cd46e18af217642c784070dc21e8262dc59d0b36016462d44098d6a1b642044d678cb612d26b1c5110a6613f26afc30b015609926aec383072600ba6adc30f066135561068f1890fb15fc42bc3b70b79208e32888098d4a14ea35cc809112e18d442b88230d7220e44438c4910fa)))) (q (q (ReplayFast.packedGroup 6 0x75c382809b027e01ac034806707da3ad407d876c87db01ac032837f04460fb422485290d4e312a1f6c06b0026007c4738d188137003408888e501ba003406f80350e064354035806506fe1a4c34a83ed013609047de87d70f1a375c3f7cef704463bf23c6c0130f191f5e06580bb068e0ab21f6c06b1cd1075e2a480dd001a04fc06f81ba81bb01ac032837f001a019c0098c451c5237e407d80dd1c76075c7048133031243bc85587050fae159c3f780db1bb20fb46d047ef8a92019403580671bf2062409981ba8faf019403580671bf2003471481d71c12062407d813321de1bac1df80cd0176115c20090d500ca01ac0338df91c1203ec0348e190222032c02d801f191617d46ec8415081e38cc71c804306b21b9411c8e1e8dcb02340e986708beb00ec2b2c0db0139075e0358065188a0dfc1df80cd0176075c1e0cfdb1b9a0d247c5845683af01ac03280dd0ade38ea06ec3bf0bea11cc010801300d6019423f8e33073e100426484c300ce37e409b80fb0222032c29786e51bb200ec0eb85651c0606040c7830b21de1bac86a809d01ba0f020ebc06500d637640888e090306036c0eb4565898201940358c4506fe058434b8f5d00d6019471e85651dbe23ba372c3bf0042004c20a839e8beb019403580671bf204dc2608111100a149e2968c3687833324711434391a2133c46a43358042004c292852683af019403580671bf2062407d80691c32032c064805b03761c14855807d11ba0b1419a8e2e836b004c00f826103f500fe01d80db0dc900360358065001a3d7c1a183c103ae39e4612803f1bca0194035837f1b9e12447c49146807f019471b83bf1afe108c61280cd0176115c200806900ce019402d83571bd638043eb81971c1e386c0da85f90bea38946e7826f09221a5c0ba8ddb02ce022401f87511c0906d6035806900ca16ec723805b04fa1694476880f0fde0ecc85e81b5217d3a562958e8388c2127273cc3c11ecd387603580690cae16f239fc26f0e7d075e1e081d71ebd36862b686969aff14c4035806720513096032801d0026190408e8c248e7f09d470e43ed8892332a0ebc06503ae37aa1e0c06b00d20f0478f83c100023d7c035873f0ace15b41f68d7f0d2e004c00f830b03f636821f6c56d0ace00040358db71d421a5c1f68dce998f14bc24e473f877e0f041a18f5f001a01ac7e1806b1d420004298873f09b6373a39fcfad00d6019c39f48d38f9219921e0c8d307820f0c1a18f5f00ce15bc6638e7902723a0a663cf5f03ae234e1e083c300020d0c0338e9f11a604e476348d39f5a3bac3ebc16f11a50f061a183c300d601a478e82251e6617e42dd83c11ec91cfe275848b092212fc7c4865b05fd0d0e7af8343077e008400980cd017616fe649845686873d7c00e8013204e00341a185be868f0d1c3eb434386861004211806900ce3a4c73e840b082a065c7518e490e7e331c754473f81b2023c0348e930196016c00f8755217a435485f873f04ea090411c8e948bcf01ac033862d0c4212fa1f6c4e507d916fe7af85e70b7d3da637b82c29ec318c431284be9ebf00347aec531195d31063308765a0020afa3afc0cd019600848b786bfa0ca000a2adcf5d078e3da2094c3c3078a3d82006c76502521afc006875f20120efc1e183c50ab6369435380010d2e01a400f8c411e1615861118f208ab715842ad8f5ea0131afc006875f078a01a479082251e6d3e962ed81f50586390668b85969b4b400c6d24c4184b61cda3afc00d02521d94620855b0d4e00040358db70d2e01ac0348f1f04461d7c7844dd7852e089477b4c4180d63daa3f0c7e122a915860108013092a149e293839e87831694407400d82521d9435f8caf20121f741df85610ab60c8c0358065001a39046208c4b1bb20f046eb4e4180ca400c6258dda801b01a40328e1b0fba01ac03288fb1c7e0c8c1df90031f4a02242b1806700ca016c7008e0f0276062406d8e410bf2391c13e84250b4a0032720c0651c4a01942b18e0f01b6019c700813b02ce390429e8f9691f701ac0328e3f078238da006cc9d11f600341d94c4b8026332c34b4c4180d601946258c4507823102808c46118f91d7e00f875e9c8301a403380651c02386c7078e411c0a09bc0c4808f083a418a191c06b00ce0c8a684c0651a120c6a804c4490251400e01080130c8218fc1d14317862e0c627d6c01d0026190408e4d09819a01a40328021190f45bc478c00f0761211e2898d088d7f04a40eb87648bcf124c6e741d789ae373a094c12903ae04a435f85e711da12a44238765077e01a40328e2d1c36169480845e7908e1d942f384a9077e01ac03480650b7638b427584912005211e4238fac8b4f12a447785a70b4a197c3e08c8711e13eb66e787648d7f04a425488ef00d61afc46884c91ed212a41df84ea8d7f1afc09481d68d7f1d9480484910c8212a47d6806b00ca1afc7145009a0120efc06680bb08ae404e29587dea01304a425488ef0eca0efc80488d109923ed40358f68a0131d94249884690c7181415f4847825212a44778e87108e23c432d915510c63efe3e1872f1a213bbe1df8ea7819a02ec22b47658b7e04a41df80cd017601a41a183c3078a3a9474f8e931d4e157422b840108163a8c3b288ed0b4a3aa68048ea883af01dc40541d58ca6137c3518fe48293) (ReplayFast.packedGroup 6 0xa3406a47438b4a170444547218cee1ad237fc6770cf623a2379c7c50cc11b460ec82168d77359c0d9467589c6118c63e466d83e2176c64145c78f361c422e1c029002e08022dfc1d90435169e31785bc8ae718c41794571867632ca2b6c43b0ad706b42a3456783a61c822b2cf4b1ea6172c794455d8a4a1262282c6590afe16da27fc51d09fb118c28443eb8c661dac1e2c587005d0ece32283b2821b0434282900c85d7042488c425b81e6072c15682358a520c2c61941d782060b6c09841498cae16da094c283043103762ec858e8137191c2bc8d970cc101f62ec8f84806b15e433087c30f361ef433f858e8067202c0358067098a204c25e853109510036033809b0066003412d83c51d950036033806500660a7403e809b077e003401a8c2903ae37ba01ac3bf078608d40338065053a075c757400d81ba00d4019809b001a04440d881491dde09f41df83c300ce019414e81291d8d09f6297818284b701940338e0081bb00cc04d806700ca03741e18e0081bb00d46e6806700ca00cc14e809b001a0efc06680cb017601a402d801f04b637c46f780dd1bee115c0948401081637546fd803b083a0d742b286cd0dfe0fac2768fb11bda1d4413a823f1be5096e03380691d6e088c1128eb304b63aea01ac03300fa026c00683bf02920f0c01a82350ace15b40338065053a1a5a11ac067200632da01ac55d0ade019c01a8235031a3b3211ac0671d5d00d62b780671d5e0f0c1df8067006a3b1c0338065053a04a47264035827e037c34980350ace15240338065053a01a43d682eb080209043eb878d046a08941138eb0846b0f0c03380210026324c75c414980ce01940198e0081bb032c0338065003e02340448df3046a3752019c149000200cc03e83bf01ba075c0cbc56f01f7190431e84ea81bb00340a481350fda026c1e184fd006603ec08883bf019a02ec03480dd08ae3a5427584a91dd63c740cb842301be089464e8f3304fa17e47b240dd801a052409a809b078613f401985490aba3bac06f80dc829313f4019800d00fa1fe409984ff0ade052227fc111077e13fc2abc3c109d513fe2ab83bf0c7a13fa2b4c52d0939156e289845b090113f61df9003006601f400684fd0ff204d427f855780ca1d7c16444ff80ca075c70744fd801a04cc3fc43ed8a26116c09243b39efa1a6a1a1c03b0f590cd6354830484bf04441f142598d76156211cc61b0c2a12fa11ac2590471083e0fd859e836b14bc20c414980ca383a06ec18901f608d406e8f628253400c0da41258ee61202019c033001a083c09a809b078600d41e280fb022201a402d81290fda3d7409283e30a7a201440b88070c72116c33b851309021dc43be84fd09fe10741ae818f21de1bac37990790ce21d141d9864b029219b476d412984be00ca092c09b078a3dc2019cf5d0066083c00681350952204a019c09b00663d7410783c500d23c8464a85a711d900ce1df80cd0176115c200809b041e0f141e18da5001a04d400080fb022201a402d86650f961bb40948f2107da06d47b78e6f083a0d7406c81250aae065c019432380ce01ac25e80cd0192313c2a3420f801a1f74088820f04be0efc06680bb08ae01ac03384bd1fd214c4254834309861324477420f826e0efc0358067097a14c419183350a7a23ec80181b51f62083a19ac80b0952133c409420f822205e2103c63105ed01f6006806500fa081c1078135026e38aa107c2070136019c0328df5078a3b02103c00d022201f46e98065043e026c1df8067041e37d465883c3040e3afa107c00d00fa04d47b34207819a032405d856f0b86115a03ec06500fa38b2092c03b011203ec0c4856501b61b4436690ab0cea1c1c1078124836b033405d8013082a115c66586a7066a1a5a03ec3bf019a02ec035807d01b2037c7e18fd11cca3b9420a856f08ad01f60358fc3077e400c06680bb00d600840098fd100fa3d2c20585be80fb026c00680691e32089479782231e0a019c76180fb00d63f4401a8065043e0efc02d808f083a0d740da86eb11ba3cfc1038ee500fa06242e3820b217d081e06680cb017615bc19f84570a5e0ab418587b6836b019c76180691e32032c05d805b0ce21b9410482071e5242841298189032a0ab4772833f1e7d03760cb90ee813701ac7a3809b01ba003403581b51e6a03740358069082f089478f43ed8042004c2058f97189e0e7a1e0c52d1d05097e2b18cae83af033405d856f078106d60da806b00ca0dfc08883bf019a02ec010801304be075c2ad84570ae60e7c1d0856b093218b42ce825b84b61e320ebc3451fb615a40eb425f8a5e01ac032837f0f6e0c2c0658cc883af0d14035806506fe032c7ed85710d2e0c2c66441b580d636da04dc09b00d63bb204dc09b0312019c0358ec88137037400683bf019a02ec04d8457036a075c1f684170a5e097a2e3d0ab01f601f41048674882f0444348818287db033405d83bf08ae01ac20b8db704bf01ac032837f0f6e01ac2e341d780d601a478f41b5836a0efc06680bb0136115c20080dd001a00d4035806900ce075c75a8e5901f615943a186d083af03740358fbd044a088c0eb8f3504b63c220ebc6950d2601ac032837f0f1a1f5c77e41b581ba1a54349868f00d601941bf80cb01763ef40da81d7068e097a0ebcdd700d61fba04dc0dd001a)) (q (ReplayFast.packedGroup 6 0x179c2ce4b6f8c8e2a4a558c299065d261e5588d5516dd25be4cb896f0986261a84fc00d10011206289848095cf1914324864715cd425e33d8679150942560cf817ca12718d462250918bba29ba847c5190a2229a2845c0b90186072c3f15089812602440c05087839605fa7f7c63b1fdd39367e984f11c9a12fa842c5190a2225d2073c17d0302039c0e54ad58f9a2b5273cce7908311b8e1b8802e822f045c37181baa1030e546cac36107f11c363868d94a0fb41f42ea85d7140141f651385dd17a541de26984cf12e11b1e363869aa0e718ec28c8c6e93ff41cc2ea85d713fd41ce51285dd17a141b60e28350a0d7284c2ee8bba9b9b11643088dcca0d307bc15e50658a5a411623090449c5f455466587c11ef613be27790089b9b38bc24e45038296140a392cdcd0e49300633b867b1801418e0f78f1ea0c3192475b50038cf6400a82fc57f0b3d417604d8a20a0b70d841fe5059a2aa41567c287c30c1e3e6277dc6051df541466d28664a09b044461b50498bb6026a823c4db09e9411626d849697ef0a0c2fe4bf597ea14542888bc497eb2fd428c8bbc978f0c041a74a7f8cb2161c3194a6b94d6145453f4bbf978e144428c8bbe978f2f1c28a8bf6a08718d454d4c9b9936197a81ec37319713ec67c1865e8de7015c1d0469f8de63bda2a8cfb10fb90fae32b83ea8a9b346c161454b861e15342a8854b06621fac34f454d861e3ddc66e87c10a9a3dec34f503b80b2015424e4a1b8c76286a5d7cbd90a2a2eba5efcbdf0a2a2ed281cc5d50ba62eb281bc42909e140d65018511140940ce31d86b68d831b0433050318be2070a815cfdd184132e62e98cb91aed3da614b8f68a0533bdc82290089a6b34d43d04fc79f8e35da813c5130a3629a2241c11309054086289851b177d407e387874a874701641d1501d8c8e3ada804c5e10c961a6a801c45b19c9400615787bd18393f9e1bd8c4c9fb7144c28b8a7e976f144c28d8517176d324e0898c929fa3131456c4fc38c4a18bc2db4fbf9a0212227dec5790c8e3e12618c5a10b3a0e646184fb19a2e0b0a7d1c65905e53e5637d91809f1718bc2cd4f7d88d2359a67bc65b19ed339631c8ce49ee315ec33c8639055e193478f87330e5a1b3c30984770fb93a8e7518f769ed306c41994f67841e3afa7afc4e90cd53d7632386609e6707d478fc2af05793c767b486829e131ad436e8ef69dfb07d4161436f8ba60dba107c02d0036083a77bc57d0bc2173262cc5d70baa26c25e4c0f70559286e62c868293fb286c2ed85d913f9286e50d85dd17910dbe2eb85d513f1083e1b78361041d3bbe3d087a30dee1b9c77782c09ae71314649cd7319253bbe30884869db717542e98bc09d9b17542e98bca9d930dbc2c44ec783e6320a75fc42907f13aee39a86f70dce1a0c30484869d73176404d4eb78c762a6a62bcc57091110c61b3843107f13ad62e986b69d6319e42bd85d31d533f1c2c84ea3855e3e8a750c57f0cae18ca35dc6bb09793a7e6d2865e97270464017496b92d62e4c26a899092d7133c269896a9cf310fc8b54b918a560e5c5c84e75860e3202737c6350c6e2a3a734c15d0ae9396600688b8916f003445b489d801a227266ec30f19b922d600688b49c9b03440984e3d805200ac11f80d322d537de06780d11bed38ee0d283249c7300ac00d811c969313145a486649c6732ac80681809c5f044415f4e25855e0b02711c113057d214e31e88529c3f12d431681488cc7044c33149a58ba6269270cc64d061e1a725a4c52f0f861f2c3b986ed1691382632b84b49c0b1b9c3d04e03886a0a346fb4dfba2d637e61b783610b3507a60f481db0b3937de11f802d22d5270e32284c51386358a667cccf0fcd37ce3168621096937c61c68d6a9927197c3e1872f0ee6324a6f6c611090537967d18664999719dc66546f38c8a1bcc3d54dd98f861992431c6b70d661f0c7f188630cc1375e2bf8dce9bab315c2434dcf8ca216da6e6cfe3058536967f587c29ac7116c6b14da188da18ca6cbc4eb0969120622d898f1fce12026c9c46d025a311a087c12d08da043a6bfc059040135e600d82009a6f185434b4d27803e032c11f4d1f854a09a2640c63d1901346606781ca8ba315f42f085d09a1b032c0174d09984e1202674c6f7057d339e7df8f7699bf1bdc6884cdd838e3dda667c7c522a929ee31a863914f533360cd80d499971adc660c7c322a932de006883c996b41c41344cb3891233fc1614c9d801a22aa61cc6371871325659c85e1167d30e633c85d31871324e2418611057d30e62bd8c3898df19dc625c64515353116873866498530bf46c34a958cee19e454a4c2586fe3e223cbc18d0f2d23ee06d83428dc30ddc37048ef80c23302476c0df18dd22be26088ae8dcb018437248dd8a263432468c5d31af1202e3208d928a031444280474f823e1d3a050c0f501411d1e31a87468fdf149468f432387c60c8a3f6c6a919d11f762e98cb48e470c3c34f40e981d21c8a38ec0010e391d0e045867d011e337c7e98cdd011a333c8cb8ccd030a339c313861f0e850dfe00f80cb047e0074064900f2126019c032829d04aa0404035837f004219f4066916b076210746848069062a09bc0c7800321b2438487883288faf18d47ca478d89b639d23b8c6a31a6d1db62ee8d268ebf13643ef47518876) (q (ReplayFast.packedGroup 6 0x46146cb51b782aa16828c6c523231946d60aa859aa31b11c40ac918d236342bc286518d8a46453c28483f902b23f228adc15503d316042cd415782ae14220e1d18d0bf9055602980910c7e07a42fd915b0a521a9c3b7830b014607dc12e8261014217f41bf909d071217c401780d5038604640aa40a198ba024431f830b015609741308fd70bfa000c82b80a1009d459e56a824120fa2efc35b42b98cae0fac25d85bd05ce0ae28adc76f22ce0e540f485fb014607dc8ad91b0a36719648c58632a363115c069842b0b76141410b515b8146456a8b3c76f03d2195c2bf80530156028c1cf835f0b6e456e2f784569deb456c57c4e21954a459a6d4ce211c2236a477a51af88c6453a4b4c969163e133c57e51ad817e02f419251ab801a21d28d4c2db097507a60f4876ea34b196c6d051a3a33e0eca8c5c2b52315451e03480cb228d1dbe029876ea3430b6c319519f93aa17844eb519189621294319518f88d2453a8b1c90f12dd38868b18e2083d307a462e9081885242028c6c42f08ad462e15b802ea30b10b422b41e983d209740fb80a301560c2c31f918523153cc67988e31044a3c6a8c5c305008e115c06982191ef146261488218a30b1a9c61985fd200f401c00151838b0616720f4c30b008e18fc0f491739866454e182821e83d345cc296830b0c7e07a48bb87b6a1a306dc28c855897cb454c07341e98156028c185826303d245f25cbc531229d25be5cb896f21a22f928bec7bb047d05560aa817ca2f706a41924553a2aa0ecc3e586ed162a325428c8552a2e7014c0559171873e16042ce51678766459657b85e115e92a968aa87e10f820c3c7bd8aa720122a9264acc9516752c5658a8b16a2c7089c1108e169eb707a411f4f398cb611b415b8632865b3ce47ad832d1de13de67168f2f044a3c625f3c52d08ce00bc08c8498974f2a347bc8a6497332e9c5cc8be68eaf15b42a381ab0ead45865938b1906ea2c22788ca41147e0dd451e4ba7974e2fcc2618c0e973313242628b989c433c446d48e20a2bb015c08e515b861e2aa28acc12f188d1f9e577851515d51c5e38b87e6a2af030406881caa2a706840be5151a01a05e28a7c5230a0d0dc6235837095573c7c555514da166318c29183f6a293019c79f8f191d860b2c42a4c338a5230ca8a3c06701920c941764fb9814605fa5b7c66122aa2dba667cccf1f711c6638c8700a043028c13242a58616028c152826497bf40845ef49e98c8a18dc65c847b199515360fa854c921f27a426484cd121d27a64f484d51221450e8a184c9099a25b28a1cb8509aa261289cc6570b711f5625d87d50969425e5288a858af635c2537d097150a44e4537505983ea4162543ca710a2a2a1a8a0c22d07ba173a89fc30505e544f62bd85cca273145454d5137850a0c9a89ac6770cf22fc2899c3730135112e1bd844aa25f0bec29d512d8a52318a894c6551ebd43ce879825097bb19447af4bbd977a144c28a8bb2977b2f7428d8bbc88970de45be443d889610f406a51278a5a1262891c5330aa9446e3548350a2230abc8889060a22f14cc5e34fed870a3fb237ec0fd0df939368648e4ca22b1aa47f08352a223130424c81111fdd3bee77d85909fe7195c31983c58b0a0f125e3c6a90f821f2c7bd86ed1fe6155418681b1178d443e4698590a1fb1c3c7f182c3057a044430790fd09393e0e2e98f82a21b130461b4f7189b230da50dcf711435442e3858748944b176c2e98a2491a71b3c46948cf919e1992800c6492001441e2ed85d314153e0e32f88cf9f06233a13ec6a121fd029e053827c83ff025c0ff4e23855e388a36fc0770dbe352a882c4db186d440e0f989bca1ff194c26d8fe49bdb131c08986b31fde1dd46f6453989c214e278ec51702263c7287ec3730b2936fe6df8554a1ef145c81a47258a221ada127c1f50e4a093a876c1f321d93f1e33c8fc6a1e71bc43d150f18a2e14445c050ef8a2e144453950ed9e3e345c46750eb81da060a647cff7191e0afa2d4c20d0b5143a600c802902391e8668b8594880f0f9420346df8f421b7c1e450e781da02124fec36f13f93ac631b8eb0a1b712e425d84370a8d013e0be817f009e047286cc1131965435e14885e8a1ab0abc46e4fbf82263efa869c59b00b207ea868c4d1170d43360688456922706dc4894f95836e3e5434150cb8d42056a864c43309e138be23586328d3f38bc34f4d3b836e34ea863c37509863fd42ad50c58f021dd42ad50c18c2241a2680c053030123760898d0111b942e62918c62a16f0dd467250b59aba166a80bc059202e0e7a859c52f18c51f9635b87e50d35306633b8679183142c62348632a15f10cc1fc50ad8a32332a855c57f19ed42a608988dc90af195c42b5091829241ae14882169fbb13346494cf7876e05225dbc1b7066527d65db89f4984f1924613855a98b33f7432f4bd597aa17742ea8a0a97ab2ec42eb89f29373316484889b893eb27d428c8511175127d65d5851517a90fb61f689f4980318fc67b49c387ca270a56ac6791801285e56a86f7057a182c3028a9a93eb41ac2ea85d713e927de50b85d50bae27da50bcbc30bba285a5cbcb9712dd25a626284c9099a25a2684c6110c0a3422853c58303f542967e984b4972f131c2658b9697cf2f9c2678b88a1472f9c269898885a30abc32482d0a143) (ReplayFast.packedGroup 6 0x46dc8cf47bf8172031415647bb8176032c156479787f2160462d474d860a0bba3a3ca4f13b607bc55547418bf244e2079c0f303951cee31f87b68e6f462c394c4691b19142e0a784eb060a3d3214fc69722f205fa0a9c1530a1505be069816e837b18d45cc81bd053d0b1e346852d0a5214bc16387051ad6405c2fd4709809a020a382c1c30d871b0c2fe470393fe2c9c8b09003166514d614c822a884b396444e88b7001a1d1c187885a87df033c83342c7829e14a429781fe846346b465341ff81ee1efa0c2c6c30f8d05be06082ac829f010c31f83090d52053c29481c9186605fc0c1816f222645d20a7c6a906120cac021863f029e14b434b867d03fe090415380e920ea09940fc81f70006465c11f81851c7a020c1ee8fd31bee10a485d826b07de403418d823109f6151c2128743220214d439541ff8d5218fc184852d0d2e19f40b781c50382021414a81ff063609b40018429041e45aa136c2032256091418c41ff854641bc3a0800282df18fc18486970c4e0b34136859e829f1aa418480430c7e053c0b786970cfa07fc153907504ca000c6fb8e3d1c6507fe13681c109d607fc0dc83e706360a548b182450632076c11e41ff8cfa187c31482ab054641bc0018fd303fe10cc25a426d861205fc0c18fc90e6d05be0a78309008614bc13681c502de0a9c0fb917d04c905be13681c50a5e1aa40e1826d029e06e40b1816f03820d1419f86bd06560b1a35ec96912dd0b1e1ac919509d60b1c16286bc83bb18bc0ee90d28d7b3b447938e9d237a3cf2163cce1026238ac7688f171e4e3a7479e8ec1026a0b1a136c14f0d520c2402186bd054e07dc13682648e03068c08481308dfb02fc3dd46e5834a403235ec14f06b232ac291852f029e010c0bc86ad86b21a7680685ed817a43321acc02911fd0c5e3228c210f823dec8a5869c847701642cd414f8d520c24021863f01d2053c34b86270b3e0b340e284eb010a0f9c14a82cf22c60924123831b06320a8c11d42cd86fe05fc0c180931f9204148898057000605de1b0802e829f05dc0e2852f0a4613ac2ce83630c423e7c0a7429f93ee332a116cb310bc22cba0dec4c517aa332a0bbc043037a17ec361852f0a461aa42ce85a1038616047eb82a3073e05dc2f941bd80861aa429785230b3a16842fe85811fae03dc22b839f02ef034402b915082ab02847428de7027239ea074c2a704d102c62628948814302846fe813f1d59028609981351c15010e0aa86a90612011c31f80430a5a1a5c313867d014217ec2cf8c3500a640dc00181bd039203a4167830906720c6c0bb826321ba3e8405841bd82aa1aa431f8309008614b434b867d0c4e028461a90370006011c0de833b043d06f60aa86a90c7e0c2429686970006189c2cf8053186a06f4074c7ed01d202b20dec1550d5218fc184852d0d2e011c1d8808f0006189c2cf8389186a0b3c2fd832b06720c6c87081770482028c131829b0f7608b466d8fc9223e0c5414f90df007a1d3413785ed0e5502860aa86a90c7e0c24021852d0d2e011c16681c901420c5c02381550d5218fc184852d0d2e0724164854923320c64046832b0672423418d8315223a438403081d307c605943ae830121be0b1418e90dd037a1c1438091090e0e084420d9120862f014435487ed06a607ec0ec904b11e10b360aa86a90c7e0c24021852d0d2e19f4023821f01420ce419d831b05924384166825502fa0a7c3ae83e721ba0a7465f856d02021e5c1f442cd80a218a429681651f9212740fd83950146070a14fc67d0c3e18a4296817d09261d7486e8d6b237215b416640a18d5218fc184852d0d2e412c001404382aa010c050852f0b42014c8b8429b8d520a9c131826d8cde0d420a7c7a5096903e68cf89cf0a66333a050c5fb0d520c241958047012218fc34b862706fe087c167859f18ba000c19c833b06360b2487080a102fa09543ae8187053a040407c8549037a1c0c38490790d7a053c39d81770482028c131829f0f4e336c356417784060c5a07cc61f0c523ed480d84ba8143317400190571f923f5c055823d062d010e0aa83090c7e010c2948c330142456a021c05102aa1aa402180a10a5e0e7c01680f903f5028635480a10edd010e0aa86a9061218fc6b5804302ee1a5c314861f09d632ac01581030e9a12ea021c1550d52011c021852f18c203e605182a70385010e8cc80510d520c24195863f0d2e19f41be821f06320a6c02186fd03f6090405582a7206e0c6c00183b104da423419d8359062a05f48709057053e03e437287288dfb0a6c184832b03b20c5413a8fc902fa095419d830104620b1437e4fc9805a00a433e900d20ae03446cbd16f00050db61b683f698c30144630415582aa011c31f8d9702ea45ca6cbc15507c6365a0aac1550b4245940fb80a3015601446cb852d02aa166c3168581093a04647e4516580a24592398c731057947062f088b294f718ec53d51bf8c6a2c542ee8c6f0a36145458e51bd84ee1bf2706ce0d195d46ee1478218a3730a4c2f951b7a2aa1f3437d8ab0a36b10dc1de4d97a36e01446cb916582aa07ec710c5830b350b4e32682d295ef3884298914f07ba45948aa87c30f52271c57a8af70afa175c2e64d9782aa18fc1858d971866456e313859a9f933f2422b4d97815646d48ad80a302aa35ac40a86210c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e4041821f18660904021825319b217dc3cb8312877b060c0bf810519550c4e275831312de15948a14343829e0c1429484eb0d7a3d32189cf271e923c5c7318e2b1e9e09d40e985cb0da90b1e3468704852b33b48c6802e84db0344133c4f1000509368c18116847b003421291c1116908de13286fd047d08b613382690b3e0a842c1823e837b196c71741bb9e161584721411784ce09a4150823e81f343146b1403b81f235ac01d85fb00b2053c31f835903f6077400f802503760a5201dc0f91ad617ec01d901708921af207cc0f9089206f45a9863f01f21a9c01d84c1058e08dc08b81bd807606f458584d512ad06f607c844901f200ec26082c7029e18fc0de826d045a118c6278c7302ce0e248d884fe845b053c163803b098203e4353823d049a18d48aa87cd0df646040d885750a62333c58a8af71996145411643118a623154198426d986606ec3148c7c847b09b46c686350fce332a0dec63f01f21a9c01d84c1058e06f411bc67d1866058629e816103fd06f60de80f900761304021859b06c6168431085810b060d640fd8055102a12d47cf854122a106f607c8237037905860b0857483ff14f457d41bda02e053c021824d060a16742c1823d1e0a39941238f2881f303e401d84c1058e06f4163803b01f225bc2608969037b0e543ef40f9807603e45a99077167d03e601d84c1058e03e40de8c730d7906f633b814f0e6e03e40a7803b12d233f41c4839b210246bc29881bd09820c4a0dec3050cfa18fc2ce81dd03f607643948aa5130e133c269895881f300ec26082c7037a1f7c07c41bd837a053c0ff41bd829e00ec163804301f20e6c1c484c10622024c0de83138c42160c4578be6862313040bf8181091a455c1de8fcb0d7506f6356859c83771c248a940f993ea06f438689d8807703e4224803b0bf635ac02c857f0c7e03e41638043202e0d640fd81dd003e00940ec81bb0d120a52158cdc91c0e37a46f1429588c20faa0ddcc330c3e427416690310b7100ee07c844901f200ec3dd907d1ece2d4c446863503762a1c62241bb96362d3459a85152039045e08b89d8807703e47b3803b13b2223408bcb33163214542a9403b829e03e47b381bb08e6152414a888d056230843e686fb0f921c543e1872f0e16191431a8af705322ac48c08c6f062600ec51f8515148500ee0f78e9f057a094411582b301b600ec09f8116856318d46c687e718dd0a568d18531235e093631a89d7139e272c12689d484db18d44f289e113ce2774126c5d50d3d06ee07c81bb046f3d9c446420f863609b414a41bb8376053c07c8549041e29ec11b824d0c8a197c3e686fb0f921c543e1870b237e3c4457b83b30e4e07bc14c918118de066474f822b04a204fc20288fa849b36341e48c6e846f27344e58375139106ee0dd820f977a1c0a0ddc0f9029e3d9c44685490c8a18d40dd89b918de29bc8138baf0d3e29ca0ddc6450cbe1f3437d87c90e2a1f0c3d4870b0c6a08dc107850b0d0246fc14c81ef23022ac4128822b03763a7c6f2818b01b604fc30783430806173211bc6450cbe1f0c3b989cd0ab6273a0ddc68122aa1f3437d87c90e2a1f0c397870b0c8a3a7c15e82b1053246045588251045609340c5831101b608dc09f87190375142e63785dd147e177461087c30e5e2c3465f8d090579083e10783c995da146c575420f98421f0c3978c6f0bba2d745298d0920d103e6285820f1ad603e472c85fb03d60e6c1ca863f06b207740fd802518962d4c3dd907d0e8e18d45df9167142e1f0c5d3420f81f2396428582c700860f2436b8419012e083c73c8463093a2e4408c87c68daf2d4c83e87bb0e8e1b5c231849d0b36168408d90a68e8f18d45008a190a3231121e4c0f90a163964163837307922d4c1ca907d07360e2431f86d70cfa33f423190810a1a056401785830b3a077c321865f0f861cbc32d87468f7719e45a846d78c6a2b545df8a9b0c8e2a4c0f78a16879328a44f886650f921b5c1e48077123903e6285863f01f235ac2fd8373072a0e6c1ac81dd03f6007c01287bb189719f423183ea8f7719dc3dd8c9513b11eee33b86450f7618d457b8a9b186b23fc595851516212bde2ee85d7162d23fe2888519161d1eee4eb89cb135627442ea907281f3142c163814f008603e41ca8419012e083c2268e7908c612745c8811901020c143e3801f00d21eec0fd8da88f8f388401740f98cee053c07c873793b227fc57c8b3d149a2c644aa863b0a323e52386cbf50aa719dc5a78a4d16322ccc31d83e5186903e628580f90aa63d9c8d78531076618d433b8c4a8aa70b1c2a9850b029e03e4231849d0236046467e91ab0c7e468c29891af041e00bc2c1873715ee23fc3e345538cee142c1b9855313b227fc6538b3d149a2c64386863b0a320f7435b8c5d235d329e33b8c95969e2cf458c8b3307ca1c322a9c50b19c203e48d785310aa5312e58a8c950bba146462540f9994e03e20ffc68f03fe1c12653c5530c6a329c4fb8b3b16561a7c59c4ca7994e14cc5874d8d8bba175c5b04ce1a102142a386ca4d163218ec2ee85190e1932fe0f78a3e994f18d42ee90ac98c3195c6d04c5d8a623ff261acb4f0bae1f4c3658ef716952e663478182965f02e4061908682ef025c0bb4aab8d1e17f239bc67d0e6d23fe18789be81f303e44e847c78e4e) (ReplayFast.packedGroup 6 0x13244bf4c4d989a30723cec0190f392cbe5978c3698970edc2db4c4583e62412613c1eb1f092f462958395092d25fe24b897e8aa7154c0174bc7899211844bf47e9978e1fa470a4bc7978e08941118efe978f3be41138f14867b19a419e4bbf83b223aa5dec6450bb641625d7c6410cfa147c34b4ba78d2a0992438c52d10e12e4e4e981f313552d766cb836100052d462628c26969b0f8c29284d7165f015c24b46ad812a0a343564b1b851a08fa24fc52b093d1fae3f58d5a962b1a8c2728fe495d7006c0404aa583de07c45474a9b953628d40f789c4953707cc0f889a8950f089472e4a6f9bfe051409c8ec085c7087410c82e303c50ebe184817e86bb0d7420e83ae94d710a46ca4a2987ba141a502c0171409285e046808b1c9d281601583a08b6303c42d849e58096166c1004289861644b210bc1e10512085a4eec6d1009602fc7d9498781ce06740be40498092047248ac0f707a20202488c361215d0b5602f806105a9241648286011df5241682a866091fb18ec80045398ca614e247ac585077216f2479c6470bc21a6a476c67d2171230e4618915098a2442461c4d3099a2812438c467092d219e18382a7223521967e090a490bb16947a348259d9a304c2ec8bd08a9f153c0c688ec866f0d0419b869689fb147c27e480d9e2e0b2c79e46438b3e203204dc653110a190c44984d301361ffc44286431126134c260865b195e14c440b87f7061e1f82321c6430ca6224a321c09b003a004c32e88250a62190c3ff889d0cb632bc26c82ff023a3e1a321c8850c8606dc3fc4643910a003432185170a32219432d885d10be1cf442d4865904a22143218517001a14c466e8caf1172136446b46438c86221432f883f9a621f2a41ac5190d6d209604d88710cb6190c32f87c11ef6215439188988ecb1d9478b47d79d7220323b2c5a507650c8e2968fde8137194c41a809b109a194c32d8869055e22144828677019a032445b84d90e7a32bc19188c70a8e044428c8719071e23d42ec8fee813720d432986570cb6188c44280cd01921f5c006809b11fa219c459867709b21cf465788c30a8e146438c851f071e23cc2ec91108137188c32d8653106a1f5c00686430eca216c157809b104a3a542958111092e13046954825906a194c32d87d70eca3a9a04dc7650ca6185404d802100260eae01d83a081370dcc006837f072a14ac458809b0bb60eac41247658cb6033406484d90e7a32bc191854702221c641b9838f107e0abc3b28f5c907f217475c88648faf221442788330fe6134c3eb8cb709b21cf4657883f0a6214641848bc690ff145c2628c9a906b03340648835195e261c2a348358ca6224c41a86430982221432f86530cb60c244c3887f0f861dcc4ee88d72152205a4eec511222d261e184861506fe148c60d496f89b23a1a38bce190e2e3f624b4c1350266383a470c06900ce22d6317862105e51f9e2708cae8fbf019c73e47c78d520a9c2fe47bb871e35aa3cbc1e7047d1d1e2da9188836b02ac0da473b8ba644f239bc5d31aed07fe28e81fe8e4f19dc3dd47198a3e31ca386c63b1cdd1c167e9800287bf023c1ef40358c6e00d2002c41f00091c0e31c8c568daf145435946d58092020235dcd870d2d1ab607a9124838f071c330469f9d3a38ac09a8ec08bef028c68f45cd8126024459745b38122025c20c4561825a0bca2a9d18b2349142e3188c4282930eec2f7814889ff423c535445d8b020e242cd414f8a46053a212d1710b4110160628d0c880741bc00143ed8c5e188417842958a460a521f5c5b30c65093618481c911c908de3e183ed17a908b60d68324829f453c28688e1034e0352084c42908ad010e32c85bc807700ec185814f008609340848395060a1134116806d043e0c2c1ca822d03ee07e40da80970a5a18fc2cd87b70c5a1604132849d1a4e2e4a084c24d021235ac1c4852d00760c2c021863f046e00ec08485fb03ee09346b5839b071215fc296830b029e010c84583eb092638745f343eb861608f60c181e9a2ae1d6a084c03b0616053c021863f021208b40fc830503d230cc041821e83d3010c0a7803b061609340848305045a07dc0fc852d211608f48a381e8873f307c0cf907a847b053c11e803b00860c2c084822d03ee053c126908b03f214b40f4c467093a04640f4802e82130934296803b0616010c31f8389021208de619867d059a45141fe80028213053c11b8109060a451a084c14f00760c2c126908b008614b41c48343073600bc08c818103060424182839f01a61d6a1cfce3b04320bb211bc14f00760c2c126908b06860bf4190821b229200ec021830b06861c2410f82370a5a18fc01d830b07120e6c0218343005e04640c081830336053c150825a8687160c0fb859c847b08f472c4253a32e0ae42dc424d80760c2c021824d0bf615fc0fb825304ca0ae48cb9138857317c411f4253849a094c2fd803b029e1174182821f0685094e01d824d0bf607dc0fc857f1ad6053c31f83630616020c182821f186613ac7eb839f06be008401382b8849b00ec185814f008618fc18282530a5e09340fc83bd0106087c61981f706160fac1a1c52f06161cea129c14f060a00ec18580430c7e0d0c12681f903ee0ef4041821f18661a5c8ab825307d7099411f83c9817e3462189c19b2019094e01d830b0c7e)) (q (ReplayFast.packedGroup 6 0x1f62347c0290d1d17de18485f682c314a40b04e618a4a3b4215dc6ab057538be3548e609897195c717420fa0ea083a0bdc2a702f523d632b88f4987f136461f4a178112285a5a6c4611699068e0d190409437189c30f8c4a93d3174c4f447578cee286a0a7c469029d14de3508536887710ec3ab4ebb8c723aea347c01723190b3634482cc82c31a3c0b0424f8bb6093a7a7c517218d00ce26080328e5319f439440e9860e03a27a4c54921ed29fe15a8a7e86d30d7c1b4849c87970f2c3d24f2780aa3fe2208c05306c210441d04ca5834a32922b9c6230ae536e60cc86991b713c9608d81190789313628c837b098a31326b8c79b0c6a14646b885d90c0e1ada78ec55b0a663fd278bc21919b2460a78ac65d00753c460ed8b1a9e1f0a9c8ce80e89baf14b43af46d18ca2375c6d185fb05221b425d7c3090d522eba77dc30b18c53be6336901f230131b61858c6c9deb06dc2638f809da3139424c4e1f8cae0edc70f4ecd8a363f9a756c51b216d3aae1db865708c212d2665c63519950aee29482ba9d4f10bc2584c7f8c8231fa1cac3951ad537f618386a91bf90bd617a81309b5f14ac24b4c238976040c3ea428f8cfa36ba117c2f105e60a3c11743658c72308a0ebc461186e125c02b83a100560d941b0835f096a12ec0d591190262075c001880a9d33192474bc635227508a638882288b2307cc31d86b50d061b3c37b85909d2b176c0fa879b0e5e164612685909d27056c4a24e7d8c763c726f6c5170c7637b273dcb990b7130967f086a907a1306e21d82931cf606b473e8e930612060c6128c1b012644547f08641020a0ca416e804919561fa260dc293035a39ec73e8e930612060c8898c1a8dc7046c24986e2984b39ec749830903063eb46124e93852608b2742c43b237139f61d783249cf7148c294856c9beb18bc15b82b521690e361c685a094bb10cc6fa454f94ba0dec52f4079878e153c87c80789ce301548af458f8d66181c2c74e6f8d421712731c5d90baa3052730c307175d36fe2998dbe9a2f07cc68b82c29cbb13148214e598096020a727d0f30b2136063cd872f1b02164263fc6a718fd390e2ec85d3177538ee7928f0f0446391a1cbc397198d38ce3038f849a2f345c2c94e2f8b0a0ee42db4df586c245aa207c429081e13c234fc1a72019050e34f8e2f1cee050c6fa4e2f827a04dc6f14dfd854e0d32537ca6f1bf938862318645189e1274260837312fd2f462308bd0893f0e2c24f4e0d9f8a418a65dc3850ad12e66317862105dd2bae04d8e0c89630a4c65d43f99f120ab21ebc06507ae2f9a1f5c93312ae0c3c4a143d186120d4213dc68d173108be0f18218801303c400442118262129425891a083c345ac1fc85210a1106562d683ea80f3037c0a28078800f09ec003412b83c208fa005c291045d00261e88aeb1f35001e0ca805f0596001c85f909b2212002c1084007800e00240954e0b8422414c3a94e0780ca03bc06a4277811a09dc85f423384f208ca535c40b14d532a63a991a7195128062ed85d91401193e230864e9bff13342698be0895b2bcc1878aa2894712b425186329bfb3b8c703813d1d5537a677a8b529bcf3ddc5714dc9827a050c0a28e7082af15140ab4c43a316310a6d2c12f1b43196c25c41578a46055a1d2c02d03ca16741d24d9d92ee044c5364c919922361a6ccc19d21c930a631e8c28992300d46484d95860a310a686c63d054e34326c6cf051e32088c7164a879cc22a1c6ed47698ed2383a6bbc5b10fd1358e2a3815301a9356e74b8deb044a3a4a698c21905ed34ae1878a989a4f03bc0424d1f8796166a68cc5d30bb620b261ec015004a080468448db8122024c29683ae918314ac1ca85b2912314942718c3c90ef220c43b83e5112122fe46d88c10a2222fa46dc5150a32236a684c091012a1ec2674c4e30ab9326e32e8c95889e00ea3f5c7eb0e4531f61c7875e82a719f406380c3012e024c0a94c778d1a1a3c2e64135826a3a622d3c6250b4d31ce06280c70be530be3288c76942b07cc6d291549313174c87649838e6e32e43d1860519d125fe7d8873692e71a0462244398cfa2cc2117c439045d1d1e0ec874692e31e6c7cc860f0b2525b63248ce31e3d259e54481f1136d11fe0f981ef142911d62c9824d8c1e0af201ac0350282340c01a847f099a134c0a18141022209344b384750c7e19045f081f314e9093601a847f099a134c0a18141022218f43208c3b060a093458f447f8286050423f8c9b1929259e0dc8d2088ff044423ac63d1a1a09360e4824d07fe30ba01ac0350c7a255201ac9211a1200d4260864103e61a4423a837308fe260c6398967099e0ddc4bf844912e511fe3208fbd0ba6261223ac6411312191465c8984806b132423f8d09006a25c43228cb912d900d6684844f08ea11fc260803518e631f2686c3051b1d342631f894e978f176c5e342bb839215d201ac5790c8e198401a87c305761e6c2c94ce1879636b265fc57919f1329e2e98fc6838f19240e34c9b8c7a131c0898a8a992b18f43208b268a7f14fc6cc4c7d898a13344c94c738c2a18641db85b70c3612d421d84bb035617c4229806702221a44349908901a931be32c82f68c9f12fc25c84d91b3916a632785a898bb3c6476182cb1e7d315e320830b1fe131560f88792978f07d4482497f978e) (q (ReplayFast.packedGroup 6 0x340108874806714c415d40218042113c04d80bb0a1e2214409896f00b620144038033102e14cc81540218042113c04d801d00260c044b7811d00b601bc4218885019a0324090884e80df113c04d80210602016c009801d12de047405d850f110a0334064806f1196235c090c5470a66081c6e1406f822635cc449405b8a4602ea010c44f013602ec2878885019a01a4033806500b6008400e80130c8625bc08e8dd302c614bc29183f70ae61504434884d11aa231c47181131bc63a3c73b8e9b00e601bc10582090242048c1ef4541802600744b7811d1ba606c42aa88410a8220ca2aac0cd00420fdc0338065002600744b7811d028613046e981b10b1a019c03281430982374c0d8885f10c2044c5ff8e9b1cfe13e42aa4643889e026c05d850f0d2a1a3444280cb12de1fcc4028813098a148c403867b08b6190c1a7830d0ae61fdc7bb88fd0f8215dc39c82d11c3a36c22b9c0cd0192151c2b94643910a033406481b10a821fdc2a382068a8313142c640bb8176113c2a042ad80d601a474487df0b7a3a0205dc7f910f2113c4428893017606c403580670c861d94322887f0a6214cc36b82ad10c1081e065806b00d2019c1034765910a145c26981b110d61b5c2aa8bff0226213a36bc0cb00d601a40338531040f15cc32d8c470676081a321c44f110a145c44984d3017606c42c6c83f1eed0ab6234809b097d02ee227801d0026047457580cb0612060c009837f017601a400f86a9088e3eec34b80ad040234346bb415580d23784748413d81960be4006806b00ce2214254809b0a621f9c25f8c9d10b632dc84f846921aa22b2065c01f002604f403480650176032c15681fb0fd104f63eb80cb0eca0dfc0648d0d04b61fac3ff88030dae12a4298813d22d209ec62b8c8b00ce1634032864302aa01ac009801f05f608042708363188d200e09e801d19561e3418247ff80d2019476c8e0f04463b723ebc30b0fad1fae18587ff0b1a06dc44287d78eca34341bf8c328ecb0dfc03480650026007c3f4876511ce08d23b2c58d0ffe032405d806900ca22140e581b70ed116363b2813d213e1634182476583aa1b5e182813c8c87019c0328dc91bde04dc6ee458d913a12a229cc67b0dad0cc615787ea864f1764626413d866214e409e8327102620142c6852509c61cf48088dab18fa200c1b987d7101d163609e8327100a0cc42a0c4d91d0d0c9e193813d0fe50c9e09e83310a720c9c04d8885102600cc2a085310b1a191440b458d8a2e31622a0c5170c7201ac0338573097e179c3fb845908d219241578ea31eee201c0f587c30cf62d4435b87bd06e61634321432789ba01ac0338813195e3ebc29888171c3a203c450806b00d21d947a2413d8662019c032801d002604f4239811d028613747c3413d8a72224c19887ff00ce019444c813d09b229ba09ec3310196032405d806900ce072c2718855058a0c9c09e880d1d8104f606580c910aa0b1419380650ffe01a42a0813d1c4e0b2c70b4855a28e215244cc06900ce019400e8013023a235c0a182b10c8a13040d8865f19ba1f3442f86fb15ae0bb22b9c06b00d2019c2b98c468a83019c75e830f11310cc62a088a3003a004c08e87ff196e150429c88b7001a229c04d8db5115e0cc444f885a914f427c033806509ae29ba198c06900ce0bb4470830d001a01ac03483310e961f14021865f0c8e22ca2a0d147036214e445b800d0ffe216c45384c10a81229e65b889f9eee1f3437d8ea3066607ac14b889e8a8332bc29885409147019c03282b1213d14e66de8538913f01a40328da88a7314e406580c9064e003444f885a914313142278884913f01a40338c5c8fff1ffc454489d8a621f9a3ffcfb9113a432c4538885113a111c44f85190c8a1ffc45084c50cbe31643e18531195e179c1e9859b1d4e228a3ffc645113a1ffc62c853109b232ba3ffc4d30ffd3ee6227889c9f6f07147dc4d0180ae340275dc62f0c4a18ac31885bd21ae3f0a6eacebb057e182c3088dd49ca71a046594ccd8b0607642ce496798e21cea23fc47f12cd2796185826293bb024c66645ad861609a22a9c089011e394a238c65b09763ebc31486310379119e233849c837b06f42a9446f8cfa18cc238846f005d14160258fb3017e334c80a81d90a0a16b44f245059f6e27740258fb3017e14146694fb780963ecc05f8cd3202a07642d789e48a0b076428282009de73bcc77685a51db93ec60288200826b04d47134751812a1d423dcc6410f713e6e7cd8fb69f5b07c48814c0f9ea6217478c4bf397e6131c60746c982f21b240d14f999f320d0c6ae4e4f8bb60a640f88e4e9e9f069c219900f005645ba73cc0ab1cf128965128a1d0bae304a6ddc5331e9d34ae31b8ca690c718d443146058c0a36ea624cd2b161522e631a8ca68fd70afc37b87cd18911506006885b0fd622e2192c5411b490a4e14983249f333e642cd4f9ba36a3eba7cccb6b03f216821b6cfa906da12ea621c0c52316310a04fc08b09f2107c04f4c438cb641fc6214f858842426a0ffc4d703fe0f8a65ecf7b19793abe74489691d5d3e06317822e9d0f026c7434e6987a63e847d744ad895a2d1a0ffc1ff0a7a39a27b3c6250c3a18ac31887969d9b18bc312862b0c62079c1294ea78bb23b3203cc0f51d4d00e601c80789da30c2483647d98342) (ReplayFast.packedGroup 6 0x460228a9f0af619e432482af1a2207b447e82d506b603fc00886af0e3e117c279873b134a09e48b64ced98d60f0c716497f8ba63e0c2bd897f19cf07ac1b98c5899bb2bdc4eb428785060a1a2d7c6210b5d033626280cc99770c1c7db4cb78c3a3b3233fc5ff0cfd0e960ec83a48fb303d43ec468f80561a3a166c687059922862c088a08aa7022c2a94caf88ca32ea653c689022d2d2628b8b488aab122c2aa458f8c6e163a3abc5d30ead32962888dbe993b145c72e43d7809a0f5a14dc3070535324e1418f168cff19fc71943a580320e9262ed16f229931662f1914103691dc633287c30e5e1e6c33c857b0ee21cda626c377176131267b28f6d0786391a621cf631ed60f0c7224c419eae38c41e18f5498632b544fa90928c272c6c2dd44778c6a15ec65c84770c25140e33e8ced0a0529760018fd314ba12fa421c843163a144458f406b86e601aa564cb9b127a28cc6498ac8984b14945bc4c1d90fa41ac8554b9b973613142698938981b0edc1a1857f212221f2601c38f0b412ffe8dc800297ef3b6c6014be98bb22ec25f3c61d1d750f3625c83cd097d2f3e590851b16252e762eb8bce973724f42668ac8970f19e489a84c518192dee5f784c518112b3656d84c5159922166ff888496f3195c1db84d908c2308c7b84b6b8c7e3e225a8cb511582146c5644b518a32145c55f4b2f817e02f406081c5065213da585c4271b712c262eb8c1495d717c42dd4ad7a20e281c2eb8be890fb195c43e4ab58bba17545104a6fa042070a514c46121f927be12f8ce693d7146483049dd966e1464589450388d2140a4c8c4d5099226024c3c5ef077616ea4b7c67913ad238e7a490350a26283a45bccdb116d0f6e1ed8da291c3014402a818291af14b463e48d585220bda467c2091ad5203e4468431101d232e77b85311451231e1a7813d0ae922de10c828304c522ce5cf85d713d90c9623084d7064922c61078002915f08648c48bf6915b0e4c455c44b025a39a22dcc6590be208542dc48a993ee13145ea4293834a0a4a453c27310150c5e354830d06720c5a44cc62f1131077631781dc914738ac74e813f1dc51c2672c87090b412266310889891430e1c2cd420b8b420e1c10541dd83ba167203cc7c700f237f244cc2f311320bc244fc28305c52276226843f01a9226666691ba912717541f28f0887b714141ed4885932213144c042ad87020ab243fc5d91069147628e8696815b005c056487988c212fa0abc46902ad21d6234854522b121c61838f0e90d7136475548698c8218cc343849890c3190433e84630c65083e478820e90bf2cbc017483d888620f242dc3ff0f6120f622980d481bb20f406e8b9a90ab14b4316858d0931213e2ec8b36909b098c7d882649087144c28b8b2a908334341f7483f98d6087a2d7c62d0b5e12fa41ec0dd0baa2de2419c52d165d205e26684c912451fce32285110fe5204e5a684d707424042238c12d08e1203e29e8f7c850f196414282871cf5010e1098042901b0464017400d82320032403c5171fb9201633b86791829200e18f80d4900311ac28147ff814a0e82191c323161107fe29281fe8ff30dcc3fbc4d720210c8e5858b03160e15ec2e9864506451fce2998c588577135c15d47eb861602ac297817e8fcf1aac0e483d08fc32ad42668934806700cc3f0406b8a5e01aa3efcc4915d11f5e31b8cf88f6b176c7ca432380e228f204dc641064501a6034809b13d51e9e58d8264803b00740c0478d8dca0f4224dc37309351d9678f8d1103d604443b2477186e6373447e476599163da46364751919e292a2f1c30b0bc51b8e0ef8d7e8daf1c044c34467834a4252006c00d08cd1ab600687508d2b00344ee4471801a11c2237c00d08dd06f600681bc8c8700347934603801a3e622f3c00d188516360068f2480f3003403c4573801a32922aac00d0dc515060068df4878b00341e24503801a3fca27bc00d184912c600684b0895300348d9444b801a2daa21ec00d1ac50f7e006887086ff00343564295801a0a520a7c00d029d05de0068176855b00345f34289801a10f2139c00d2315082e0068c30841300346ae4207801a09ca0aac00d0f4d04f600687b48247003427b4121801a3f8206ac00d01a900be006802e81bb17642e98b7a819b146c1bd83270c02180c69a80dc81973a9c60e4065899a0192050c3092165026e2eb8b9a80d70c2c05581b503020f7428140698bb6174c4f7406786f6146c65340659d4e3762010cb8708962e7200fc679160d0076189818280270e146d7400d803e008426f800d00263c0c0658e730041004e0098021003e1dc42d190cb00d1004e03580130196008400e878d023a007c26f806700ca05546f081c9014101ae01090cb213d01a600680cb00420be46d3401f804212a429887e7004212a4298801f019601a4032801d0026026c0358f751012003465b909f0f1a179c45888ab0fd204740f98113068a377c1568e8a80d7008425485312142007e010806b003e1e3409e406b8246048406681eb004201ac03387710f1a194c44284a90a6212fc22c8469001a2004455885b107a43c4089848302c733fc71241239b7a0082090c0cb00421a9469f40cd8042130476f801f80420dfc009801f051207ea064c2af0222310205dc5d90a7101be3558309219d016e3548c568043)))) (q (q (ReplayFast.packedGroup 6 0x24dc230852d186e31f424b891f022224d41c48863099e145449e84b7127503fe00680410022130449f84610a5a30dc24b80ff123d010600884d5001a01045cd844f0fc10106008800d09aa14b40208c7d1531010600884c10a5a003426a84d3008230dc08887f706e62a8c65c89830c8a28e207fc11106e6260a020cad9156e174c5bc875f22662b6a006c13701fe00343248011028219843e087cd1ef61bec02081c707d62ac20e3c90f123a38642ef85e121562462020c011001a04dc32486610f861e6c33c8041038e175c74c847b0e6e253a0e3c91713d22472020c01101fe04dc4c08041124d05064a1813781fe050400886490cc21f0439c87c30e5e133409b41418022133407f800d0c92277c33087c30e5e418c52a40ff828203fc00686490022130432e86350a5a071c33087c30f8a1cbc01d8891071e111408887191a2224a44dc85391249050607f80110c9219843e1872f098214b461b81110282344449641418082248207fc00d0022197426a84d306de325433c84c117a227dc5808c7d0a1e3a62020c6490cc21f0c3978d1112da1f0439c82af05aa0102006c6490022130417f86610f823dec0a0800d01fe249c40b89310e46386429885df0bc2387c49740ff80220bfc0a0800d0c9219843e686fb0f861cbc68887651292251c4ab847d0baa332a020c0410cc21f0c3d486790c6a15ec54f8cb903da1ef407f835b08aa1e520cec927098a24aa006c6490cc21f0c39784c10cba14b40e382d30fea0674006892c85a7190468881110aba18a411a41c78c9219843e1879b0982071c49584cf08c2248c24b838f06e61cdc49641c78c9219843e1872f0982117a0a0c64905fe19843e087390f861cbc00884cd028204de52084cd1a2204dc1698b288283004426a864905fe19843e1872f06de235c3ef81c70282344451e445fa09a34421b7c52d0022135432e836f089e0c8a1b7c4d30c9219843e1872f0f3613042308c37092e04441b98d110e6e2a2217fc65d05fe00441b7845f12ba13144b0832107d635ec6be823488bf197417f864908be190411a832107d635f222fc52d12c2133c4ac8c7d1bae40f44b1436f80221334576801109a6135432e852d08be32541b7445f8022135432e8323089e00442698af086df31f45ab419d8ff232e2008c011154e00444a9819d0c92197c3e1872f0022292c83189d6833b00440ce8a4a84f30c846be419d86de192432f87cd0df61f2c37687c30e5e004432e87651e3e388c0f58279060634240ce800d17c643445d8427986de0044324865f0f861cbc3e0873904f20c9c1878c1486df192432f87c30e5e00441b789e720c6292a1b7c011114a192432f87c30e5e19741b78b71001a292c7118b6486df0044324865f0f861cbc525832783e63c7a008c01112660dbc0088a97064e175c22f89a8864f2a5c33c9093064e117c51885170a3628cc2248a2e88bf19943e686fb0f921c544df8299230207bc115813f20a10c9e1938a97145619943e686fb0f921c5426e9051137e0a6422f918089bb19740f584dc864f0c9c33287c30f921f343cd872f0e2a1bec54d8793138a28d414c91810586117e09f822a864f28b41938ab286df117c1b786650f961bb418580110cba0c0c0ce908b001a152c56481b70ab1152e5a88477888e00ea22fc01114560c9c551436f8022216432e830308be2acc0068a2d155a199408987c30c0a3a7c0f5836e88bf28b4193c57b0ba607cc88742798c923c7c360822105a1050e042804718d643aa008c0111936050a0cec63f1b2208d20a1c0110cba0c0c23b827903d60d644b68921064e32ac22f84eb1cb2050c451819d0261117e22f8d6b1be221f41d28c1c864f1974181803b0f76117a13cc0110cba0c0c2a583270cba0c0c13c471f82360464225454b802213ce32e84dd980600ea23bc0110cba0c0c185908b001a0dbc13c81eb12da303422fc5bf1aaa29221b7c32700750036296803b1806180c1c7834303f20032193cf4d07a6168213cc4eb1e9901c605f82a91ece098a008c011148e09e400880710c92197c3e686fb0f861cbc78f832708be1124324867906de2f3c75b445f88fe253c4038b20864f19e43b28bcf20c2175481c8e2312ed0046324865f0f861e6c3c985d30cf209e400883272126117c0658517147e112423f432784f20044324865f0f861ea44bf8a41019628fa13cc27900e10046324865f0f861e6c3c987370f52174c3e087390e5e19e475b8f3308ee0042038c65d060601c42798b6309ba2d7c2ea832689bb11844b1873d17222d6404180771c590c9e32e830300e2192432f87c30f361cbc38f830b0a962db452d867913d501c6324865f0f861e6c397871f0f52174c2bd87930e6e07ac1b98c5900e20c9c26e873a864f30a46c4823480e31cdc1b9857b0ba6192439d8dd700e22964529832714a91cee2bd85d300e2425c529471f8e3e278c8318a5a8e3f1e4c357c1f303e226b225bc157111a14f40d784b68a9731fc26b8d8888ef174c7bb87c10cf2192415784771d6d13ce324865f0f861cbc4b18e2314b5117e33c8e990c92197c3e087390f861ea4397879b0e6e1e4c5208f33002109e6324865f0f9a1bec3e1872f04f2291c688811107c6253c59b84ad1fed09e629686490cbe1f0c3cd86790ba61cdc3b88e9906e61fdc522854b149d) (ReplayFast.packedGroup 6 0x2c7a130c26107790bae3ae82eb02f912c6354865d0b16032c3ca8cf5054e0d3436f858f0f8e12c418087ec904f2f1c4e6479583fa032a300c5db124517fe7ab85a51e35121e1bc893488cb320c65e879888ab332c413440386f6121a116c63508aa18042ff8cf8819b2a3453e80cd14e1053e013814e8023147c008401388ca004a00ac67d1fa6100c00184370ad61a1434384a70d120a141168339118e005448a80b28aab19e444941938232155204fc193013d09fe13f8b0a8e3f147c71043d787020f5a372c183020a1b9236fc309038a0c041a9445f88be424a33fc1f312d9126e260849a8bbb176462244b78a3612da065c0cb09e703a41ff817b054e465c3f444b78bb240ca1f0c3e10635062605f818906a1097e1f283b08197040c12f80cb096e224462244b78206097c065889114e23eb425b8a8d0a3219fc47e8e96896f032c53889bd04be24c425b844f14c912de1bb84d50dbd032e12f80cb096e040c4fe91550f861e6c0f98d810b2e04441b983c0896f097c2ee91550f8a19dc31a89b10bb212dc68389b6896f26c48aa87c30f36113c4d78a851495032e12f80cb177a12dc27940cb819617768aa87c30f36315452540cb8c8a26c44d980cb099a242212fc103168e040c33b864513a627f45238e9713ba040c2ee91550f861cbc0f7825f058517762ee8bcf199514961bd8377171113ce6228ccb1366146c4d8434d86120c041a644b7820627f2194c3290f29088e6908d3d04463142237c309051d08de1858524820717ec78a82371a12180c2ce810309e618fc32e86210e3d08de78a88d70b42326c78a839306e616748c1862f0c4211bc4fa84b7046d11be31f868f0a46054c23748a9a3060c2c08b80a5084908be096822e846f199411b8c30900f2a54849471f825a0c144b144dd964a175458644b7896e22a44038e9687ab034c80241038bf63c5446b8102879718b438f8568820725041848f1509e60f2c1ea8339067e1f8c18484530b42460c44c8cd70412040c36443cb87963c54279865b06121aa42ce84530b42460c26e88af0c5e335c1a282f70d9204b48ae43cb9e2a1f9c184863f0d52167422985a106a20a3c1e983cb1f3e37ca4b1c62d0c4e3e021eacf150d5216848c188af07aa1fa226ec6a90b3a460c4578b9887370e6c1c484dc8d8314b400b811b003918c6360802f0c620ee425f4899913216724a1c301043d13ce00684f3128317ec4a1817a89e713cc2fd8963128227d456a81ed117d258e291800d12c319f45b5495d963a044c4a5494192820c2400649438f8e10bc03a49418c7e45dc619493d81de09a249cc1ef12d91fe626287f8926f196c31984bb05be000a28ec6a70a3924d6264855a8bbb2c4c2ee89d283db337457b81ec83cb079422580c5043111be225846e925f2c641f28b3292570094013858892530ffc05b8264924f26341f2897c85970b2c718424ba216092a437c1df10dd02c626980b0917f424c45f8e96924b13344a6492383e2205a110cccd043506ee7908f0b037608843b18f36923f3b6475981391c2903de07b8456921f14bc73c48599e8e33b47a1402190b200823c3c6370f0d1e763ce876b0b112246500889091fb180440b48bf8c8e192456648a795e2145c57648a58a362c7a451c5d90d0522465e685dd143d223631b8cbe8e732e8c5be83e5171d184e8cb86128e0704e476246058e7218146f5445f9d32117a23cc6b50e063394367847890c7006c016809708de13c23f2c6770fc920a641485d90bb627ca42cc85910c62faa414ca070bba2eb2413ce9915c51db6414876d104d218e1ba8379179521661bb83791765206e1b384be8a3b19f428e48178c6e3aa2403c677170d20060a28ee48ff313344cc47f58f12163c2b584be87eb2fcc4d3414f82ae0fd40a747e19c5a3b9409c8ec28fbf18943188faa8fab2b9c33047bd903e12ea09ac1351d791e565f0837517810ca61bb83791755062605e8328830f061c0c48255207e0a723b8c4a7086246ba3b2cfd30faa00ac432473b9c9a00ac1fe45cb9ede172c79647399b663aba38cc4a30b791b066308801005d197e296852f073918164b48e00859738041658e1a80f301e43f643f587ea03522f5c17b16361f1a209c5eb19460d4203cccf100f11036209881a8213103408445cb8b963dca2d4c9670f2503c607880848b1f034c871455da3760bca2a5c7110455149633e85231f75137622588a68023118c00883610a1912de323864516f5126663685e305021e5a23ec6811dee40241ee8b9685ff14f4446846905fd11ee673873688bf3f4456544558cc21f0c3e2879b0b1d1116306848680d7211c2ad811100d50fae2eb89d286df15ec65c8ce70f250d6e2be85e10b510bfe2188e08840b3424103820501a90b56301803a85a7175458941ed8baa272a0e3ccfd117d05064d98517136d04de28c8b0c81ff290428b8a44819319e431a8eb480830c2c0558b488023118c8d884fc801b004400680411282135426684d315762b3c56e873d0a4a1fdc6128ac518fa0dcc5728eb915bd01060068011019201044c29143098a113c4ca40c98022134c26684d5001a01045c2844f17c50106008800d0c921304230852d09320324525400d8022003402080ff1272132449a844f173503fe00680410cf2004426080ff17a224dc2ea84c117a2)) (q (ReplayFast.packedGroup 6 0xfe631b887e87eb05540488c1a87e313dc0e280d487af23840fd43c5878a2a940f989ba878b2a9450e43c19612287a041c01b010602ca178c2af061e323a173c4a70da10a96397877305490b8e2f085d308c90afe0f580ca854b0afc3088482852b1aa423741f783f207dc017428785f61954182427b814e0fd212dcf35082e38fa0cacdf91d7d041614882e3032a0b645f34049830605fc082804884671abc52d81ef13c505de2708085010602f400b813082db281c0f78a7682b30e2c087c659021d053e02c8053022d043e087858b02b20c2c0bb814f01961aa41538059233a315c1ff80b2829f05640a7865d060a05b41858641046a1474314821f0d7233a4041416d829e05b40bb8373021e08cc33e810f02b205dc1b9814f02da08cc276838b0cca1f0c3cd87370cba0c14185852d0c82162c34b84611ee230dc53f877110ea0c2c2d186131e8e21341f8828704b63d2c208827a846719943e1879b0e6e1f2c37684ff045a17647218b61178625ec5e981b7224505de0a783c082db14b488641598b16043c4fe814f02b205dc0b68679040614543dc871f1f59080e116849b212505de62281f1136105b66228a4a82b31974087858b03fa032c1828f04829f053c185830902da05640bb41e1920a1d420bbc65d060a162c0fe8f051dca1abc3d681b70fee11fa0acc65d029e0c24182858b061607f40b6868907161904246849314fe07847828f4d1c5a20043d6414f8232046c087838b0c82162c32e814f091a05641828203052a29fc10081770716168c7828233196e12c2119cf531e961084794856503a2292c5e38232840719742c5838b021e053c2468159060a190408d852d1b2229fc3e8820103c23c1479782271c59078608d8fb3010602e41eb41598232046c32082030be217bc0ac414f985a043c1c5858b0cba122c0a78203060a0a9401380c5018e0782152c58b09160e2c0a7865d021e080c182811b052a04643208a7f189600ba14aca1b107d080e08c811b0c82032c67a81fd069a0ef410081db0b1a286c10985c1054a204c3d2414f8c820e2c08d81190916043c2c5865d0be217bc0ac83050bde17c429686410b1607840168585077a08fc0a780bd235a081410183b906e2218c17388f48407162c178862b0fa23ca47828f2f04862e4a0a7c5ef0be2046c2c2802d0772053c278837083c3122c29681e10b9a138c40941e18232046c320858d04e600bc25482131b2e45ec7d14159819633d40fe834d077a21c46cb80a31005043e32081e10cfa118c5d78cfd1722003408784a907e63fb2087c1e119fa2ebc006846317220f142c68159021d07861fc862d0aee080c14a88550b1a331c1b984c111a61cdc0f08592852b14b422485b321160dcc1858d1915aa0a543eb43f98a5a162c230844912860fe47f68499012a16cc1b98cf50bc624d224ccb910c8212a41c543f98c8211842c589430c66111c5c8844d010210fc296809714d63f4c8b5838b0ad200ac1a684990b72169c16c8e2d07f23c141138f2e9287111c5c8844d010202ca4a0c5ef0b8124d668c822d052b311414a44ff92e613fa2aac5150aa924c62308daf06e62f446028fe902222a2c0f98551181524961db8657184522760c1889d03010fde6cd83f692470ffc49e8084922b01740318e289213338c16148fd812e02542b289008a0b3ecc282902305dd236e60f918704c9179e66c826487070e4c1c185e7041110ce2358371097e10cc2a343cb871e0f2c2cd422f8c7e18b431385810cb609cc117802e8bcf04b42b085e70431231e2998ff5108d22760cd80f28ac3196c2b0453f8a7e0352087c2b7021d1fbe1c787ee91271aa43c247e58bc2175c3f248918c7218ec52f41bd8b36167402c81bc809f3f240274387870e0e64139487f8c7218ec53b48498c6e21fa422c1f51cf9205e18588ec8ff307cc758460d99ca18343eb44798c6e11e20a0c1f103e605023dcc1f303e226d23d6c1f103e624222b0c2b70ac1142e09781a10a16311a156c4d907220ab23aec52d023634042b4439182360e442b446df8cf2254a360c37914cd1aee2658f228c0f176c0fa881688f311e430386091a6a165214ac8490a2221120a7c14f05291ae605286c0896319bc8cb82ee88cf033c06885f2855b0ab41ef442986164674636438b800a0032058c0ab061614bc64580b102fd0d0606d87ac83533f6c8778a74814f1fe48514005800a12c42978309014e071435487b9175e06a47c78b9106820e2c040821f0676000c2148b5c868314bc663816b036610647cf8fd310f1029e00284b10cba1cf418480a711b61aa459787b90102250a053c11b014d02c6082915c800b12c42978309000a02ac058846706820cfc8a28d5f18da3e444b281db1ce2239a233c0050cba0d3e1808dfc869b0ef432140b189620014055852f075e0a9c43389651abd0016058800484071aa47c640b18dbe02c4258852f06121974354820306760d3a101c6a90cba0d341518202869f111c2758d890d75080e0e084b10d722272002c4b10d523e3c297865d080200120f0c1f3149506a630f8d36800b0c24180834f06a6080c2c78c8908ce06b40d281a91c723e9c0f0804f043e00a434b841319e6351c6c58cd5196230ec6c18d2d04ea037c002419d833a13342698a748dbf112425843bd805a35e2058c0b1124a) (q (ReplayFast.packedGroup 6 0x15fc1688df100fa11cc60e83a510ad088603e8aa10cfe2912101d0cb05a1040e03e8a4505a22ce4865822080fb0b4403e90cb167901f65228203166e127c3e1872f167e191408181eb057a183c03e42038952080c07f82d11be22c4459f83cb199512a610180ff1672191c25489d10aba3a5c33c8b3a89532ce432386610f861cbc10180ff148a2cfc665810303d60af4307807d166e0a3458883cb8baa2cea081c20301fe332c16884471622040c4274203948a0b442b08b3d04060f2c59b84a9093f455459f43cb85a2158459e8a450f76300c59c81eb0c8e2422101c2d1110e080c1e58b3684070b442b08b3d148a25cc1688561167a044426c82d1093e313c5888b2b0bb219ec10145618caa139a2aec5d7167501f6168807d088e2c42168c5610aee25341688565160201dc384855d1c2915de52281eb0aee0b442b2828d115115de0f789d08acb09f42b0c03b05a30b444a644a98f8607cc7f542d1967e0b445808b37148a12a459e84d50cca1f0c3b985650a561e6c0f98a151bca0444307859306e63a0a254c5610951159658f80ff06f21aea2b0cb371eea1592254c2d1148a2cdc5808af1129a07cc03b854b13a21a842b0871104560a5c25485fc8ac32cdc52281f30f361e4c59d454b83e60a6474a854a85a329141688aa116022cdc1a78b1085a30b4459e8b01166e2c441bb8a4503e615847ff82f9098225342108d49163d158658885d906ee2cfc0f985970d9e19dc31b8af10d6a30d433e81f30b2e1e8c37786f70586253403b811304562c7c14c852d0ac10d3e1bb85d903e6390419342d1962229142ee8b3684430b4459e8aa1041a168c17e896d1e3207cc1108b3685a32cf455082d112722742168cb3d1542083432486c505a20c341a74565948a2a844c48b3a8ac33bec4e8455d81fe2c7c0f590cb1d1a2c04260894d1cb229140898cb306ea2c444a68077129a2c7c52281131bd60154655828d0f15150618382a714dd145e397832689ff0c142ae44e39dda3bac1e18e0e895b18ec490449b8dbe21244a3449984fa00ea22dc217205a098a20ec46306c50fb649389a2847708ec2ce436b86d6406440a4393925e2d3a1c6c44f03aa00ea1b5c8151f420dac2cf43838cb61d321aec63f1d410bd67d68a1f03de2a42043c7ad010d0ba61e28f048027004c42f42759972292a035c45b00d508be72c8922843735ac2fd86d100b21e7a0f0c6a10ca244ba0c7ce310e063b9a04fc63b1c19021e48b81ef125901ee0a18049218601ec34a4061810e04bc10d81a91ef201842b0854105ea0a1441e40878436018432d854105e5018610d8f19058a06a40498095010e024404b8e651c5a3ca47a58ed301b209d47bc80610bf23b0c7a9818f02023e12030c1a9043621f41178f19012a3ca413a8e2d0122399406c80931da6025c7a5806121963de42fc81e111fa159425784b310223d347a884d3013d08be04b809511f23de42fc8564843707940d483bf03b2086c2d183b7183a0b1448a822f0126025404880971cca38b47948f4b1e8e3b4c06c835d083a1d6485e8fcd0ea63b0c1748f3f032209da117c63f043615fc0f281d9183a06a410f8f39119d086e0f285bf19a603140ec83830b3607942df8cd3018a07648128cd907da08bc0288055019e02fc8c4844f0bfa2aac35481cb0d9107960d485a10b3a17ec1c9821b071a363444c812d03c90e3610d859d0bf616840d4838d0fd20b84734438d8932432c1c681030bf62d2c2ce86270c5a06a431f889f0936031406389010be6178471d449b8bf6167410d88ad0b41086e0d4859d0b0617ec10d8d8d21960c0224cc1a90bf6432c2ce85830932086c1808d8c893316842fd859d07260e3408190cb120e22aa0d4c1a90b420e4c87d447f801a0bf4238cde91e7d0d36011802908e1078642e8f528353012c87d419d8ac646120b6ccf506990506666906a826f328464f869681ff04dc0ce8141114e03fc14c81ef02da253458f811305861ccc38a822b00ee111c580416d826e067407f81ef0282229c14c8517129206dc8c0874b0e2608ac03b844715f900fe14c81ef0d021f0c3e6870b0e5e00fc128414190860c240ce824103521aa414781fd1a420674120814108fe145c0b641a9908619f42878b6a833b04dc24d84e3093212b4185850f033a07840f58c6d1a1a06a433e87b683531a040d4419d8d0206a4185850f0cfa06740f58c6d1a1a1eda0cec681120a06720d4cc450351078634081e0895b0a3459b85170959138e5938517167912c66f8803a895b0a345904137826e229458841378a2e04da254cc6d1e22357a24dc63d0a1e1a8424d84a91df619f442144a9851e238a24dc30b0933273428b89d0891b143c34088cb11e50ace32a863d0cfa35ac2bf8387216100fe83482c305660a6437d86ef15624604115813f031600fc28b88fa841f000c107908d043d0b360c382c8851b18fc055828d091a3e4431382cd0b351236342848b8a5e0c2c6318476851b0a34055852f061611dc63188ed228a2284001916b0892455a242cdf7201d0a3614682a71abd0a367ad828d0f8d120e31c8dd484bf011c12f426784ce1a5a232c3cb00750b061608eef0e6a1654222c6e7088909860e48529061203a44708870809f170c4708261009e0802210c1131ca61212130c26103f9105e6f4838b0959) (ReplayFast.packedGroup 6 0x5b4185852d00aa0ad431781d7022e01c405f8b4b116e029460741d7856a094a073c0a900aa0c2c15a82b708c2025c2b486410c56196c0b6852d028630ac25784310ee2039c0eb825385360c120ebc7e107da3d2a073c0cb060a1f8407c40a9812e0adc15a80e70a5616cc054802f06ce06d2073c09700aa0adc15a862f08c214ac2d980a9005e0dc43f583f30b3d0296048865b08c2190401783710a5a0f7c2b482e5086a059417684ab01cd025e02a82b7056a18ac0528097012200bc1cd81d7056a0ef414d41d7814a0ad415b8097012200bc1af862b0616075c1a6849518c5075e05282b5056e025c048802f0c560e6c1de838106be011c317865b06161904182852d032702fc45b8d8c817f094c2d385b6812f0ad415b80bf032618ac0eb8e8d073633f4678809683af0ad41858117014a08020c9c30b08c214ac00988c119ea045a05fc30b091e01542498182812f0adc315839b060a025a052c2b50616053a02ac2b5017e064c26d84d9169a0c2c0a780a5022e01542ab40a986161184054839700aa045a0c9c461106502fe05f862b18ad02fe315830b18fe0c2c05f82731a460d2c84540bf8d5202fa073c46115f613c40c984b4817f0ad401381d7056e18bc315830b0c820d24073816b017e033c09781a1033e3d9c176855d0bcd039e34681d7061611841b480e707ae057c05fc1cb01e602fc2cc43498d1a0ad418584610b99075e15b82b506160d2484581d7005d173608b816b02be0da407341d786921a340eb91050609075e15a80270d1a040c15b862b0cb617341c2839b0926075a2e6c68d0692411418242e58cb60b941fa84be8b9706dc39845a78fa2098a073cbe522b2039a2cfc2b70d3e4564806434d8cb6118426d91a906991676023893d010113fe09682b70052196c27f8d948b333d9c13243db803e298c5c18b95116637b201bc4eb0d7a00da04bc09710ee3d2a104c6830dee0b0c0f789d8802f196c31f83b707b621f42bf90ab002e010c030820905b20b84061872921ea12f22cbc5790c01164e002888487a307041e84353a3260d4a2b3c3ff0ece0122210c4cb08410b060f981ef13f106be28d81f30bb20dec16040ad8e0206bc09880ad02f115562e18caa89cf143c24b80fe89373f3c07683970101120e0418d96872b2fdc76d85d917850b6e1bc8420849b1a0c3c381bb8dee09320c8c1130905053627386a10c3e315a07ec7931495024e3868bcb17f6304c2aa8c16806f3d341628093012a025c76a8f2d072a3b2c17082df1e423d640e9819103763a9407e8037029a172c37c910918e6168c2b341bb9e9a0e5476582db05c2008c0128dc7037632ac29684611016125c2cc88ea872b0b140498ca91da903e64a9839501f2253c24d807d021e24843fc8511102e252a1cac90b124203e44a785db0b26126c4ab8677021e167c2c840f9872a251c24d80f8872b165c2bf85930982126c4ab8677072a166c4a480ff0bf60dcc31c81eb051a242c4a985d70d06339437b8611057a24822cbc9510b3a169c4ab864b0b26130424d807d0b2e252c2e2c5330d8d165e2cb89470a5e25442d389570c96043c33e8efb1242242c31d846912a6175c3f287210a621b7428383dd1ded16fe2bc86068b4f164c24d810f0b3f136c07f459d92a216744ab459792a2255c2cb859d8bc2254a2cbc49b00fa255c4a8864b0b2613042cb85310ec21a6a2cbc593021e126c03e84e1128a146420089510b2e0f743708195129d165e2c9810f09b6252424d807d12ae13844a28dbb231e252a2c9ce8d021d12b67f282870ce5126e0ea810e81f301f44ab80f912a5043e1b7894f12ae25544a9810f071a01f21b7c36f0ba6254a1b7c955188a2482193c579064e07cc68d40f981f2252c256849a81f3043c4aa86a10baa14cc1f2902912a213d46b584c106e603e41b7449b821e255435082371216248428c85d50cee1acc7f1810f12aa1a847468e9321fe13044a490c11d590dbe87f8948821f0dbc2e98cc1021e126c2c9890a893717544a3436f99821ea42cb879b0c8a16741b7849a8b3b3304087890a8b2f3304087865d0c6a152433c85970fe2245c23280ff0d6d165e2c985970cba330431a85490cf200ec2ce90850d6d167611b868f0d5231dc30145978b26330431a8679106a25da2c9c28d129d043e31a87a90bae191432e86790b2e45543e08f7b0ffa164c64e86b71292118c23e846512a2043c4a745979266175c2a486791d3203fc320800d052a164e2eb86df0c6a1c944a5444583e60b0c68b84450e6915de1848c628acb07cc4904561836a1e92285c67d21061c12156c343071a0ab2242c5d90a321642203c4d109962c7a1a6d1050d1a171200bc0170699100e33e848487af067c285429f8a36100a136c515080d067607a819c8087161c02141c7838e03fa0d2c6170d121a1c3428fc907ae097414f81a50cfa45fc100828d04d9157632b86308a830efc42c40678c6e019a254c46b0f7908161858204880f175420343db87b6417a24fc0b9165d0f2e6938ed101090e962e9836e866f02ac13042ad851a0ab2168c2a7060e219c0b987a6855b1f1c21786a90eb61504337886684431fb46fe821f0a5e0cda035c7730efe01aa101c5d31495040e23082ac80fb0b440818203167a088459b807d0f762c7a03ec10304062cf41108b371ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x1641d584610ad20c2c00c814e80b301141538461172202ac1468428808b0094016830b008a14b41f1830b00be01640558c8b113a0f2465a8d5e80bf14b4882802d0075016629684610ad20f8c016830b0742015c81d889d0b5901162969105001a306418183e308c215a41b98701195e0e2441280450479011e4468092808b02640af8047056225f44ce89970a3218dc204402d808a00b402d4055a33609a2029c3130f190116185802d18fe05340228dd7071e13640128461224e04440068a8f16e626745708c0505e2305a022cdd7029a0094181873d008a014c82d83211bd20e4c79d405389b2313c0228dd7004a0c0c39e811902ae04c4008815d064237a47708ebd1e7a04ec1b74045804a0032016c4d9004a1cf433e86870ebe416c00183210b1e187c230862b0c4e21a449291b90f8d00962308055004a00b439e84d91bae0e04022867d07fa000c02f865b2016016432d805280bf016432d815100a704b407382df0a0901160128641015200b46eb865b08c21b8a016c64108c2196c02a80a9004a00b4022804d9cb202ca022c3bd10dd00b6296802d0c82196c012846103be02a481d8200805b0094054865b08c2189c3438045005a250402f8bbf093900b601284610d0e02a472c821f005a2efc16e8b5d093900b601284610d0e011402a80a9009a00ac72c802d0cfa189c32d830b0b82353458d88eb04ca0f8c24e84110876075c43c404d88c21a1c81d86270c82014c02f8d9722de013426b89370149017e33e86270cb60304036821f12820b741708a5c80a71a1c313865b08c21fdc24e804d177e2502026c67d0cb6365c8b7856b1b2621e472c81d6808b0004343867d004a0b1423083a907720eec7e98d97008a1fdc24e84970ad6444c25787431cb2426414e84fb043e0fa412a82dd083e0404458831511e2095c0b5873f0636438484d404588c20094343903b01520e846cb867d1fa6396410f82dd082a22c2012c0a900aa196c2308641009a011401280911256329c3194045809a01146eb838108c20e4402f811900a6025c32d8641005e02fc66d81e3060a216c10f40bf88c201141c88dd70702017c08c802f00a6136439e865b0c8203741e68d671b4a0ed421880bf03ce081c4f240dd80a6025c02a865b227e011439e8dd7122211841c8838100be0464017805309b2025c02a865b0c8204bc05f81e70cb61d348c389e4817f039c00191ad0e35017e26c852680a71904029865b008a0154230804d0152202c495810303ce05ea029c04509b21cf402a865b06161184313867d0d0e33ec434849720b6000c08c85f7063e0c7429f90db0e36039a026c04509b21cf402a865b08c219040a883b710d604b402686270cfa21a486489370006075c811871a809b0114230864114fe040c0548c3c808b1184022856900be013402982130bd5014e026805f0152011423088f500a60e5c20a887080a70e8402980e880bf011423085690a5a0c2c02680550152025c230864100be09a40238053017e1a1464b8c6d074102fe8a9869680bf0c2c054864100be011c20880bf0d2e087c47882dd000502fe02680a900a6015423086410d0a325c05583a080bf1184026865b0c821ec414087970f62189c8cb874080af1ffc2b4404d808a02a402a865b08c2190402b8caf009a202c0b68588809b01140264057808a11842b4804501520154026865b0c821e74405404d8616118434380b3093a01342ce404582360c2c67d865b08c21904022805f00ae078c406405780be0154022880b00ae02a404b84610c8222d406e80bf0b1216ac3e38304817f015c32d805505ee011440588b500be0c2c3208587017e3e6a06ec0570cb6015417b8045101622d418584610c8212ec05fc491067a1a5a02fc055008a202c02b830b0cb6190401685850952124434b805f116a196c02a830b017d017e185804500aa202c2c2802d116d011602b830b0b3a03743fb82c508c21a1c167837d053a125c022805f032600b41aa811702ca1d0c12a875302021bac33881cf03a20c548cb8318832719f42308193036a3f04001842d0ad506d610f867d0cb6118425f864f1fa6000c86e82dd11e20c6a0c9c29d043e19f432d82c50b46064c25f8fd300060b74889831511e209540e7831b04de382a0c9c67d0c4e196c2538fc100060b742b685c081bb0c2c67d80a900aa196c2308493097636841af8437236a0e8406e867d002a365c131828b0ad606b414440dd8b1a202a02bc30b19f602a402a865b08c2190409680dd0926015c2ce80e70ed60e84017816d83ce178a073c67d03ae0d8443240dd8fee04bc096830b0152025c32d84610c8214b4615811b095e12ac2ce80e70326075c62b816d036a059419a85411da63d2c7a880dd16061ce427c8c4514c1075e10f91190005064e185859d0fee103c296812f0cb60c2c230864102db1ec4134828103461e5c0bf821f068a03ca073c11b0a5a04b405480550cb61184320867d10c2140c28384fd1d9205940f387b0817f22dc19e82f68153235c04b803a814b087c8118080812f136c32d80710d0a3f92038c30b0a5a318a02ac055012e3e2a02ac09700e2375c02a4071812e419202ac0a9012e0adc15a862f0c56196c18584610c8214b42b4814302da039c02a80cb060a064a02ac0e70152118404b856902360adc320862b0cb6) (ReplayFast.packedGroup 6 0x5645ef817516fe2e940338b8882eb13245da8bf10a4a22e20a8c017071a19948aa8b0309aa267a09dc44f002d029e330864722aa005c1c68c11089e1984323866522aa2e845b784c9178e2fbc0128a22802f1984323866522aa005c60484d31341005e33284c1014e197400b803a814f029c012866509821984323915502a2133c0ba813b1446015c60841759606015c4f84151980e015c50c413b88c221ac1db8151027604bc41e80c719fa151a053c66522aa029a0b6c9c906f226ac2c58b93084203e20b4c8271481059e3408333065e09440c58340800f001c13f4165800e23ba0b0c0070da5055e003870682ab001c85f414d800e1caa09dc21515d504c62028218801f168c1d482c509f6142c6cb800f062a0b7c18d829d04de04c412a8e0b21ba07340e982b9063104c614990dc825b0dec0f985d9035e183c30885951c0a0a7a08dc46906b904362a7810986ee1b02081c9e11226283a080cd2b1495039e789853681cb3cd46938e3e81bb132c7df40bf8f720b6a05ac4cb05b502be0fa84788153131c0db80970f2234ba052c20d0a2e07cc114409782260a92049c093048e09246a140939a160914687408f99561904321408d8846109c7678f73095e3db2045ce1b1c7e169472340898d5208da029c31f00a501ae0358ffc800f223c0498007153e1eac3e2870f0cca1cdc2608373011230b40464089800e024c54f87ab0e1e1cdc1b98089065600343e28665098245543d786e9012e022c04787f7101e029204bc093000e223c54f87ab0f8a1c3c8aa86650e6e13041b9901311b2133440c408d811e023407f8c388127223c00380930f561f148aa86610cca23dc323888b015213040038df117a222ec26488d88127024c4458097111202a60038089065600342bf85fb0b72023c0469071032a3caa04bc09311162224003865d0961024e047808d0afa17442e788f70bae1754417828d1191022604b80070152024c0449155120502a6049800722aa025c0f98850812f001c049915511ee02a41c68093000e19747ae888b0f76025c13d866481533c5400340a591d2263c46c40998c7e11ba04bc00722aa024e43980930f861ea44448a9f111d024e31f87c30efe022c047889b0d520e3403e850108de2202044c79318e22a7a03ac6371145001e003889480e31a3c16a400780e2025c439800700fa2084044808d01f220dc0db829903de092c8c04007814a024c04c85530112023c0468e5f000e399c8d68572800f023c04c80890126001c73680a901ba39aa003c0bf014a205c04980990aa6068c054808f01120a4c7338653000e12f425f84e108da1a72003c08f0112154c0d18e4b011a397c03a80af016a023c04485a30b6a001c72d40bf811e0264044809318ea02fa052c817012602642a9808f0112023472f80d301a221b204cc099014902fe18590b2814b0224049808d0152285c6338817061642cc0524099902e380c05f8c1f013202a4049808b0112395472b8e5101bb1a6444d40bf902e37da054c81701260c2c32980a9017a03440d381a10356154c3f5817f06da138408440a9902e3e72049c89b061623b437f80930e861a8462b80ff015601f4054878f017e22f446686390fa6175446f40bf90e614cc43d8ef50ff502a6440877d0116023c280889a814b068c7d4863d0ca63d8425f83f701a20432049c1690125025e29480970127024c77d40999bee38f48064093811e0224046867d0e860264633809318e902663a18fc90cfa02ac04c866f047e000c06984f081331d0c81f808f011a32b46a8874f1e9e355a04bc08f0112023404b874322621ac4633409780e2137c04b883b103a02241c6884b09ea222c2bc8e4e812f137c89687fb013220841c68096813321ec0b08529220a1fdc0ba81671f2e154a04bc089011a044c1278888812738f4201407180e22254040c4df1e2501c6038807d112a22040408f1309b621ea040cf130982022c047808d131e12043c183730dba02045258a9f10a2212c2e88d6b11150206047808b131e1e043ba90a90ff501c644a83090d4a18f4147406d802203fa02fc4db1e25016e0db8c5280b3119407f4057978e293c32286610f823dec3e187a90bb619dc74b8bbd00ae01f4288815914862924231847d1495015e07f85db178e01f46658a7d098a201a029c6a907a20fc2015c31d100500561af86f2802300b4012830b08c214b4015801507c615a40c080ab0022195c02386d717ca12fc02f835f00ad011e0168053007600ac296830b002a05f40e0802d0022195c0c080a3015611842b483e3004a015c50283690262461443c401180a60094180852d002a1184016802b06160044893875d0ad201b410f805a8023118400a8569005614b418581810156004456a837307c6014c012800d16962fd402f8825008d005600a802500b2016c1904059802a016c0168053004a0c0c01d84171e7d0056029802b0a5a00b40128461002a135c2498059060600346f4827880b319f4313861f197601643fa80030e761fac48781c1036610ca02cc67d1fa6158200ac8c50cfa187c6118765000640bc3c486d5097200540aa90dd0635014e038868521fd00ae0158119004a014c17d8e6f008b003417d832108e100ae02280590056014e71786a9054e014a036c3fb010203940c14059805a11842b4852d220a)) (q (ReplayFast.packedGroup 6 0x2e604e80630d4a030c1848f1309b628f40f9858b0c7a036c343821f01720b3a06dd02f0b1e027403183091a723202061c085205e0f2a041c063013a3c4c51e84db0c7a1a94184858b03e6020c640852f018e2514061849f03860d1478684ab123d030e06180c780c630bc03340c380c6027478984db0b1607f42e18cab128a030c43380c5a2321812061c063013a0c24640852f0d4a0d140e281c281070c2434380830286087c38e82cf000602e619d804e813b018c0f08066813706dc31b825880d3018c003806880cf01b45d08ab9172a023c581806716b6026c008830f00da27b453182af03ea172c4a2409b80da2ae40478b0317422e0c531806d03e61d5c5cf406780da2ae4033806d1706298c15780630d4a2e5431e846f171623744a2406d80c6001c581806d147a1fe458340998612026c2968143059d023e003806280e7044c0bd406d813201cc0368b350a2600445c4406d8a1e018c33e806d0616214a039c073013227c453282c5011d01ce04c80731579026651e80990d02018c0038b0313923b1c3cc8f7b0d96018c28786811df619f45838aff09de3bda04cc073147a023e0318007160619b43d186f703e2090428782c303fa2a640478ae905f234542bb408f8a963be409f894480e7018c039808d800e2c0a039c681064e28f2033c05f00c700ec19140619dfe349c70a4051871603fc22f40458992019a021c8050d6d00c64b78057100900be0fe82e8804f2a8c5238b2d1642253c324866280470974065401b86121b941d7400f93220f8c4b5400780461a8400d8f750caa3f948658709001e001c06781750086119a003c00f000e006c7ba802303ba0e3431f80510a42054c15987290b0602e2007c01b1eea1a8432a8fe52196008c0ee838d02a200bc028816f0cfa1074600800e80371a840ad8653008a001c011801b03ba1a8431f8f131efe199c173805f004e014406881ad08ce365c00785fd00620d1c1cc806080a3001c1c68f9c80631a843bc40278d420262007c6a1071a115c07b86c2800f432c00380270d42003c19c8d40801f1a846a0800f087e001c00780230036365c050400f8046001c00d8f751e26003c40a84db0435003e00380271eea008c1518cc91e26199c155838d09b60d8c25f85ed0159001e0c086a1004619547f284e10036009c0b78c7b03ba1c243df808f001e20546c980c308960e3407b820b00a2136c6558401030a05d4135862d188e0b7c08f803109820fbc0798007128a0f6c6e0809d01160234031805d00e6055a04ec18d033217fc774406380e61b34779813f013a3922003c1810d42008c32a8fe509c2006c013816f18f6077438487bf011e003c40a8d930186112c1c680f7041601441cc81850c5a311c16f83ef01e60a5c620800700ee03e2003c4e3011603946248c431bb6018c06d80068187009c011816f0d42060432a8fe509c21c2400d87bf18f607740478c870c7e464411882f6801f18fc2bf85bd001e128a047c63f05c2324c66682dd0b5e365c0de40278d42009c78984ac804f1a840ad80230036077435085b10bfa10bc1c6863f1efe199c0618f75005e1004226804318e60dac06285a10b360d6431686272372119c2f9808f089604140e5826b00a23cc412d8a871ab6065403180db0bea062c36681570846009c621832d12b10316639842f0c7e102c1cc90071b2646e423385f30896084446a40438046077431f8d6b0bf615fc3b7840b073207ec10784a3008500be011802f1ad617ec26d90168187136c061821b005d030e7bf86a10bfa0504333802303ba16c431f80c31ad615fc2de876f081622c425140c38d423dfc17d85fd0046006c21780a1061231745ff40618d0e1032017c6a10bfa10bc1c686fd0be5006e00d901908ba228421240279de2356c09f8e44804700bc310802300f21a8429d82fb06160e348458026808b1a84897402f84fa0a342cd86a1202a01e411d863f02b6194c746836318b63f5c3cf8d4105f6008c25f915903ae0842013c0270afe1604350815b102a364a013c581068607dc017814f0b41008e1a1807900c2008c06180cf01a206ac0d685451bf6000c013847f0c7e06f41c1857f0431009e35086531d1a350425082fb06ba34c2011c061071a008c2bf81490a8e19f408d402380c20d0c03c80b900f20114012830b0686008c2d0814f022e079420a842480470c2c030834300f207e405c80c50046009c04888970262236c1c1800c818b0e3403c8061068602e406280710a8d031606983d519a60e0c23f40b98d42194c746853b115e12ac17d82f7230e3a142fe406186160e3403080b90186031406385470a4610f2030c079035e0c1401d860300c206a4083810b001a0c846f48135021d06be317823b0b3618943158079071a1a84631815b0a760bec139838705b223d416382a92309022600b87d480f301e404486a9060e33c431f83430f8e10bc1568453088e00ac0d74079855a0d0c03c87c7088e10bc0d991b90afe347c3688300836710bc04486a9060e18fc0d7c2d104cd068e137814c80e319f42458070832b16c43b441938cf61f3a0c0c6a105f635020bec30b045d05ee7f7861106c905d65e485fc82a302f41f781c28277005c3e186350d6e332c33d8b34814f1cf43ca4067899e2c7a00bc017089204ec0a89155014e005c33284c105fe) (q (ReplayFast.packedGroup 6 0x432c00f8407006901960348049002200641858b350cee03e4865801f045e134424283e7006a0192034c01909c2007c26080f9009a012400880ff06162cd433b87f9006a121421c8065a1662ea202cc4d1003d01260248a1101f2006402c84c109c2136c00f80bf14050166026832b0206283c02480f900322844865801f0f7207f426880771dae439c709404d83aa0062024c007003100e68658018806f00dc00ccb3500722ccc0068b33003201245de8a4280932cc400c85d7166604ec024888300b22cb200ccb311666273c0268049165a01f414688ff003101365988b330c8a005c3e187a90f36273c1d286770022290c58784b7163900e60048b3300d200e415386a900ca3e4463684470099019603480650af22ccc59a86450196390c613406580ca2ccc0348005002e1f0c3cd8b350cee01b406581eb0f262ff45dd8159096e2f6a036c06d166601a400280170f861ea43cd8b350c8a0e94598406580da2ccc0348005002e1f0c3d4879b166a1914541815914e624840328a69074a292a036cb3300d200e60028b35002e1f0c3cd858b0f721e4c01c80fc80d32ccc59a8b2d00f2191433b838d11062cc403e89cf08ca175c64e8b1c80cf176433b8787037601d2031c30f0e5a1cbc7bd874906221c8a02ec379003d012e0038ad080930e34596403994262ef45fc4037800e2cb201ac1f305b500a60f885348033332c2ea8b0e8017398c5e6879317a50026014800b0d26002431f81fd0096239c0ed8928801300dc00583d9001200d46e2400980161a4434986410ace0024349803904d2006431f863d00d100e61ff800a8033002c00c803707b2371201bc00b21ce00da00cc019001603c426080388033002c01b81b901da177c00486930a620684356826300920ecc2b1801880930024349800b006e06e407681a10d5a098c320804900ba1794036405d923a133450640498092002c01b805d0ece326202ec00b00c600da024c00b006e06e407681a10d5a14c402e804900c7157c1ec80fa80bb177c01a83b28093002434982630c8200d46b78d1d1aa6090c48e8a0d022626f201bc00b0d221a4c32080368073002c30a861b209d002e62880091aea002c043402980121a2c2fe400b80121a2c2fe82910256002c2ef853100121a4c03182631a4218fc31e83c5199e0bd2005c6150c3600e425a8c510016007c01c802900923712014c0290016314431f864106be0e8c02e403980161a4431f86930c7a19040cb8039073a10542248fb5030501761138d208073002c6288dad003e0f0c004868b005217f46db8225044e34f43a38d20805300246ba400b9b1e31440058dcb00121a2c2fe83d3079e114c1df8239007200a46b28d691ac20d5c2118199075a1d5485e907900ba037c0338cef02d6057c646812719a101760cc805d001209dc03d8d4305c2085a014c05d01c236dc2118dad1b3e1ecc0cc82710051002e30a861b096a185430d84b90016372a01cc2df19d606fa005cc510072002434585fd08a6314434886930c82340c6ba8d330016021e1128d3c8073338401c8dc48107113c00f407b801206640b2815504e234a2031c0090c7e1a4c0ec806280db00240498c6918be090c63240678012038406c8c6880c721340fe4049878e36b201bc3ff009100a63a28160801300a4033861d00da185403182ef068a01ec09780090d221864345863d0c82215c2de83bb095e12cc2ba80370241018e03d806d0052002430c86150672020c61d80ef00c616f2041c029067e0ce403d806d0012186430a8083095e16f2041ccf30c7a361c0a2810e80f701b403380290012185430e82f3067231ba036c067005218f46c7834505c2340c661810f0d221a4c3458139026631443b1813680cf363c31e8300805300a468688410c7a0bf431f81fd1a2608cc54d913705ea0c3c6bd40298c2a187431e8029050a0a0c3a640299a1a2f2200cc63f0c82221402b88c2801318fc6868009012a024467a8d211ab231e41238c73105a20c441585e11ba1002601480190c2a187431e8067001201b47038121050a0bdc23f406d81a610b42e48238801300a4077871b0b62019c01480190c2a187431e861b001212d4216813d02421d3417e8c9080d30f14642406781a2033c01486910d2619047ea83ff00f5018e38d84af192100a668680190c7e07f4111401980c633641418641043a086400c8029023a3434141863f1b1e34841708cc90c0a021a031c0d70251007e03181d500da2c1400f904700c5007e03e808f1606007c0338a6517122e944a285d31bd9019e046808f00d203fc033806301062e04299809d16062bb44488063003e13d45c289450982174c69d4083811a023c581806901fe019c031801f010602b45aa84f5171a251426085d3013502b604e806280d714cc03540838106023407f806309ea25142608113118d020e0478b0300d2224407f8a61015a007c10185330d6e020a056c067011a018c528809d85f2208a041c7911dea2512039c5db108901a604e808d00c6019c04182f9128a224407f8063003e13d403484c100fa01cc7ca89c880e7007c576807314a1027640b8062811b01b4582408380ce31ec031406780c60234031809d00ce1a9418480c3010614c405c80db190214bc063849f03860a9c1a2845701a2261c0a480ad0b5d036e033909d0905) (ReplayFast.packedGroup 6 0xfc32e803b001a005c3e1877300e2180c00c807d098a156c1b98d6b09fd00fe32e803b088e1db4185908a8067003432e800b000a00ec0198026806b422c2324027802e1f0c397865d0c6a04ec35b8ccb1a9e01c4013403381fe119439e81c6804f182c33c8a2720d22a52005c38d000b009c31a800b002e1f1401a8019000a00cc29c8b12800b11240024035800a112401380050cfa01b400580170f861a9c31a89fd008607fc5e7400b80de001603e800b000a005c3e1803f008a07ac01a8027000a005c3e1872f148e0af4308804100222c8201ac0270c6a00d2022c00b000a005c3e180270c6a00d40058005007e0c2c32e80ab0bc614bc0748117232e0e7c15a83828017111c00580270c6a032c00680170f8600d601a8b43162617540214035804e2772005c03f0016005c3e180270c6a00b407f8043088e009c019c2d31685002e00680470b26003402380ff03d6009c40280330f861e6c22a801b0d5201940058035072900fe0138635007e03fc022800d002e1f0c02b8042808b00fc07f80270d5201ec022805702750116013880500ae014201fc03f000a029c006403f804e18d400b87c500fa00fc5d7801900ae064a01fc0170f86009c0228401007e015e1f58b42807f1f0c01388050c6a1adc01389d3007e291a022c027100a18d44fe89dd0d6d00fe013803f15e5009e0228011004d01161c580170f861dcc043801f008a006424380570f8a18d405d8b0c808b021c00f8057008a04240f98080808b015c0228087002e1f0c3cd8737004e0c2c03a8b1f003e005c3e18d71176101160138057061601d4043801f008a005c3e1879b11a23a9c58b4087889e03fc02b80871996311406640878ba6176402b8b168103005c3e1879b00ae03f44b883790f361e4c626897080af015c4b98447003e015c1c580170f86009c040801103e62c941bc897081030e2c00b80c90f85015e1c580170f861ea43cd8027149603f42e9857b08f5015603d8018809b141c00c403189fa0062013c031010e00c40138727010218d435b80ff1356273425b8449139500c602b80811d2a112402a40278062009c2248056804f00c422481590716005c3e08f7b0f8a020431a8087009a009c00c40878ba6275a026c4630e4e1ea431a86b713b6275c24689d48063020401880810f360e2c0ac858b13fa02340438635002e1f1402689ca811b020402b8e9500a9021e39b905c8063162c02b803100fa21244e540818f86005c1c5406f889e001202ac05500de0564040863514e226f45498f5d20921f140264081947e113c322801f06ee09d2037c055147e01bc53e837b0a3608b2037cccb0a3605a202ac5d90bb611244d8404d86e60ddc29c801f0cea006201ec375003d006e00d8309054e09a41ff801b06120a9c131919707c1007634381171f9205fa00dc01d016e1a1c33e8685061206e41a883ff0035007610f867d00f200f4001840f009a0c2400186870cfa01541328e3d11d60072026c68706120d1412e81a502fd00f6343867d04820c24195833b00360ce484682eb059a028c0558257063600f488e90dd21c20fd41f49037029a107c1d8402b80f2013415380810fce01bc41c8451088200ac180408189d23c4a026c0810a520c240a18261010e028c41c81c90d5609041958301054e1f9c1a982eb0056106c02682c9030e0c6c18a803d01c6068a043c529043e0132041c6a9007100260048718809f0024027407b801211ba03ac0090a3901b6004823480d3002444f406580123e42031c00902e1017e0048a7e809b00246c2404b801217a2024c009103d00e60048696806f18dc3da4027832601f2011cf150009003e2908018800b00340078023000a009a011c0090529003e01b8005003e008c26a800f127e04441984023804600dc4f780051545008e0028023175e00644b580330f8a18d403e81930fe60f02019cc211bcd008e0028b470046001432e8033060225ac008865d003e0e742758f41006a0ca2019c0090cba0c040788220804700e419b81c9060e012408888e5004601bc3f3830d0066130418b4049807245543e1872f066e00dc0028aa3057e389201cc0050012305429481c9060e147411a88670032006c2c7844909e2097c5e64037800a291a01ac00906121aa43f9828f003300640038035006e2d9c01b803512be00e400f807700922abc00c8a5705f602946178b68806b00d401c801f009a006478984db01fe017c024800700c62f5c0258a8106ea0abc06e40638072006478984db006a1004003839d003e0ddc03181fd0f723c1a031c039006a0064200804d0d4a0124153849f0385017e02f80491275017e00c8007006a00e400f8921069e262a026c081003100d6026803500720064184852f0142050c0594035975200640038bb9007229a478984c1003e00d44ba404d80be0062024c0191eea2bbc01bca43006e03e402681b700922cd431d85db00c614b40fa85db230228a43a540638a9219dc07f8f94809b00dc03e804d009207d407c801900c62f7400f80b51639018e07c804903ea01340318065016a020a032c66d17b1018e3d186f712ba0b0a026c0190d4614a402481f50bb62cd4272804d00c6195458a40638032139427a80e715a6188c2bc8e61185604441b987a1058501360318f32809303e400c804d0092004401b8065163e)))) (q (q (ReplayFast.packedGroup 6 0x14003802305f20064563402f800a001c012800f0f8e02342ef809b006200bc0f98b128063001400680ff00460be478984c1163e2afc5da864d0b8900be002802305f2003c78984c10226211c3bd86f71c4a2b040448ac6805b001c002402b80ba1112011cd450009006633b800f001a2b0456189c100e62afa007c025000a001c4908e73003e3c4c01184ab094a137c03e800d1eea05dc3808e45005629dc54885330032003c1ce8a6d007a38da015c005000e2484739801f001a02841ce810d1c6d008e00289211ce6194c00f802d038a439c0128f75101200ac2b880d3085610bc01185bb01160b2c51b402d800a3c4c490802d06121f8c739801f09be01f432984c1001a1a947ba88090c0a0444017841300621fa419c85f9031e0b2c7238a3914621a640448e450146029427b4031800a00340038554805f0034874402d800a16c4789402b800a39cc78984df01421d6a013d0cb000900960028e73000a1a247ba80b3000a1a94693808521ce0622011c005043a012c3168dce8043007c11540178bb2005a002c00d0009005e023888c801701743064005802e00fc0028113021d00261848008800b001401f40098126026c0414005800a0024028800b01fe29ec011808080171124002838d001207f403a844f00420e747834005807e001407f80250046005c0c8810e800b005c01f838d000a0094011802b0e661b3c01a802d004e07d43ee800a8057010c1c68005004a008c01a802d004e07d401582bd0f460e9a016c38d0cee0014036800b012615ec28981f30f0d00ae37886fb071a19dc002854903ea3bf405d8113022a146c14c8166804b005c01f8023004a00ac002805d089e01f2015c38d00f500960288ded021d008e01180bf0065008e01180050ba6002a011c28d010d005600680fe80270c2404d8038802300f405b855a801b004400981fd04fa00341808015002609f4004802e802b003413e83030026015419080771e01004e24c827d001a118439e802d09b2004c3f7838f187e300c273811103d601140288023007d004e13e802d00ea09f400284d908c2375c89383730222004c005400d801a001c0068015071e00ea00ac00d1bae023a006c52d001a136c7fd400d81860094088800d1bae0dcc005800500ea004e2a8803e801b00340618025060a043c03a81fd18d60252006c00d1bae030c184802518d601d40fe82cf010500360618119013a0094037800508c20dcc006815d002a00ac0188381215e002c02880a70af6004a018c02b018600940378119013a00340ce80148057030c1848119013a0034249810f08c21cf4038809100b20f9c041401582ba06c40128493021e1c3400281110cb6118425c8031023e0144005857b002a1cf4038805903261bd40a3401586e60014009c0410055003601283090186124c08c8461001a36946b38013002a10c402680ad08a635b2009c02501310036184800d0186124c08c8013016a024c04140138612196c0128461017a034418f81a7035635b45ae84bb0e7a0e14009805f236902d60618119013a02b41d780b5004a030466b80998e7a026204ec309004a1fdc19282bb039202743b780ad02fd030e1f1807d220a001406185db08c23dc40878025013200fc0fa90fd0e96010c0db918081331aa403a81fd0131030e8828025004d02fe2ea800a804718ec01187da8173146c05c803d091101e62bc80790b7d025600f8e10809b025402640bb8c6e093203bc01100e9010628885150081007e03b801e8173132c00f40b78986007a05ac4ed0a8d02b6276900c8033142400c40a78a1a0062052c5430031028e2a28018813b14f400c409b8a46006204ac51f0031024e33e8018803b0c2c00e40918e7a126a047c0070075023673a80088113144c46340138a56004a03cc6810a99014e86580f0808f0ddc00f402b80ea1e1a011c2af0045002601586a9060e011c00486bd09d608bc1f38039021e007c03c80650cbe008403b8e3480131f1c00482a70d52110c8dc801b90ce0c1c00d803907a205cc1bf8ba680130c1c67882a70d52014c3e38453088617c406a801b07a207040df83f5076e195c3ef84bd097e18b422d800880a7114c3e385f119e2110c06a82a700a5021e0378477008900160028b44805f00140174081800a082203dc005167901d600283c480e300144984021800a0082037c005144901560028de880a3001460c4045800a27fa021c00515f101060028bc4807f00145264035800a2d4a019c0051631009e00289d8804700145544017800a2c9a006c005112d002e5a78005801a005c296800512c2008c0028017001601f4239800d0cba00642888079007600fc0134023800a005c46b8022802f0014019857f002e008c67b814110f900ce0198017001a001444980228067005c00580ff001a001403c86a9006600d402080ff0e4e2bdc45f404193ae02243e486db13b60d6c4df4035806a282451089fb1446270c02a40358e4e03fc45f8ab5173900ce3938ae713ee3a5a00bc00d0d52001400b87c50016197431a8033007601ec3c2807d00322bdc0c94033800a003400586a900f2197401d807b0f0a006403e89d7139a276c4e189ca801b001432e803b0066002c006803f06160a3401a84dc807f111c3b6846517a90036002865d007600cc006844703d90036002800b0066) (ReplayFast.packedGroup 5 0x2c9417185a9061a0f740014039805200d40058677006f003402589cd007203e201ac029001a2ca2014c00b011e002c013857900ba345a005c02d148e0034013800b006a248400f803700a226cc53c80290cd9014601b80271242007c01a805d1356352c014c5c7005100de0068027006e290402e8100806f003452085130009002e013800f006e01542608a95004600d403e800b124206dc00f817d1c1d002e00680ff1496174c00589b2806f162c01a8241053207c40fe803700c2007c4904037801a2a5401a805f01fe01f401b8920800b024c0024041808207d405d4045801a012c0be80b31c6e0194022404982f618243058d048073152c77c813f00f100960068a0a802f00b402685e10cee009c07880b3004a007c4cd800d001e03fc00b859712f6019448d40258bbe006c0298025004e168c07880b3009200e404540498166014c012804d0bbe014471886991c8a128403185fc8073129c72286991c6200e4024881480e3003400780fe80d301342fe401980f60062031c06900310166170801880a30b7400c403985ae0062011c00d0032008c02a8059033e15bc038808100ea01cc01c805100c601947c986bf1036365a031c01900aa15bc01180830072006c02c819b010201d42d8802d098233240fe808500c601fc3f4406387f203fc393852f00e201cc0d88c4708b218a42358063198a10641b9855904b21e440928ad6810701542b7807c8047006402a856f010600e401140138026015204ac0f501d605e2048cfa5011f044c07c400581360012046c5db015d021e006839c808b017401e80448013002457a4085801205d2041c00903d1020600483c880f7002414340059df6001203bd129000901d60048d9880e700243ec40718012455a037cf5f0009017e5ee800480b30024872405589ea0012029c655000901463288004809b1a84002404b80122bb2023c00916c101160048b5e808700244ad40418012243201fc00916e900ee0048b76807319a40024035801228ea019c00915e500c600489c68047056c0024007800a024c0038023140d00be26080258cd60012011c09b1df5006e00482fb00333dfc002401389be0012007c1d50009002600281d5000a0094050807d0032003c07c8113001204b4002800f0226001c7898023004a0be426086a5002642a4044877b19be2b8a00cc005001a03e400c8007105203fc01182f9001e1c9c4e6809f1539006600280070046003402984f30aaa170c00c833b0189006600282a70f8e1a9400d400981f200bc00480050032003c00382c11e26130433d80310226058c4234031800a001c00680ff001e20a404f89f28033)) (q (ReplayFast.packedGroup 4 0x44c0148513005500a60018b40801b00342aa4021801a2c7a00cc04d001a013a00bc04d00c9004600689cc801300345904007801a2c8a000c027001a00cc005804b00ba00040488030800300340268009000e008c03280b100020112004c0030011001e013800f00fa0034019804b00ba001c00680ff0096002c02385d30322010a003c033000e0034025805d000a003402580b701fe00443bb86d904da3c7401d4007801a00cc2ec804b01fe0174393800d0096002c0c880408007000c01a800d001600840018019005a03e401480ff000e2fb40548c06800f0034120864b002e00dc58f81b7005e32940034037805e003407f80970f2201f402d80048053006c010806d00ee05f40594021801a000c00580290036014c0168a1f133e2fb401f82f502260a6416187330e5e1c543a48bb7180e01bc0104029805a00dc0018aa3001600a407c81130072002c001802900a6017c3a4805105861cd437389d305322edc03e844900de02e4589405180a2002a02fc00b0e5e0b0c028c1ef172500e60168003006500de00b800300160abc1068717006b00b40194029800600340168b208007002c01480350cee00dc0068029000600e42e98be88073003401480350016000c33b8591161a14540024003809a00340148035002e002c0f9803900ca) (q (ReplayFast.packedGroup 3 0x16ba002c5ed000617c42f7800d03d6000400285130616349400380550982002c06a80950296002401e90d909020f944cd4009979a2f046ce8088800f002c000805d000601542608007000a156c3bb86cf0ef61bdc0f98474800f000402e800300aa1304005800700e20232003c16d0003002400080030046002c07c801f0a96001c012817d0166383c03681b70041001e000800b0a9607cc00180230ff2143c008830b02fa006470a4003801e000c003400f8016000c014805d005626842b2802f001e246400a8993000a019c05b806b12f100be048800a805700a402e800b022600ac002800300163e944ea402b8016) (ReplayFast.packedGroup 2 0x27005a002c001800100aa130400380050012005407c811300ae0122004c0130005001600380030002008c0048087000a01b40be837d007a2c4a004c30b0a5e005c0558019003900161858d250006006c00485ef0be200142f68204801301a415080f70bda048c0a4898700b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33858 : (runProg 6 (evenMask 217) (s33858,get4 s33858 0) p33858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h52 h64 h76 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33858 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5267 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5834 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4391 u29 29) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5391 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,Z6108,Z2157,Z2157⟩,⟨(R u62 Z3191 62),(R Z7072 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4716 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5525 u29 29) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2319,Z6340,Z2319,Z2319⟩,⟨Z3469,(R Z7522 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z703 78),(R Z4862 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1740,Z5664,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z6544 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4199 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R Z5303 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),Z5930,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4430,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 Z1212 120),(R (R Z5424 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2216 107),(R (R Z6164 u52 52) u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7156 u52 52) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z496,(R (R (R (R Z4785 u29 29) u76 76) u90 90) u93 93),Z496,Z496⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5545 u29 29) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),(R (R Z6394 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3525,(R (R Z7628 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4897 u76 76) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z5701 u127 127),Z1761,Z1761⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6596 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4274 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1076,Z1076⟩,⟨(R u104 Z2061 104),Z5998,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6872 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4528,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),Z5457,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z559,(R (R Z4809 u76 76) u117 117),Z559,Z559⟩,⟨Z1642,(R (R Z5572 u29 29) u93 93),Z1642,Z1642⟩,⟨(R u107 Z2434 107),Z6448,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,(R Z7744 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z787 78),Z5211,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨Z2665,(R (R Z6668 u52 52) u116 116),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4338,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5355 u90 90),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6048,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6990 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R u107 Z2276 107),Z6280,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z681 78),(R Z4831 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1692 65),(R Z5604 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2488 104),Z6498,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3658,(R (R Z7813 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),Z5239,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z5768,Z1874,Z1874⟩,⟨Z2836,Z6735,Z2836,Z2836⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),Z5272,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1950 u40 40),(R Z5846 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2943 57),Z6786,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4399 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5397 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z6120,Z2162,Z2162⟩,⟨(R u126 Z3199 126),(R (R Z7080 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4768 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5530 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3473,(R (R Z7550 u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4867 u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5671 u127 127),Z1746,Z1746⟩,⟨(R Z2556 u117 117),(R Z6556 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4224,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5312 u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5962,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z4466 u127 127),Z292,Z292⟩,⟨(R u120 Z1224 120),(R (R Z5429 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2221 107),Z6180,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7172 u52 52) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4791 u76 76) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6406,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3546,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R Z5193 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5709,Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6620,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4288 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6008,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3022 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4551 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,Z5466,Z1353,Z1353⟩,⟨Z2256,Z6236,Z2256,Z2256⟩,⟨Z3351,(R (R Z7276 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4816 u29 29) u76 76) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1651,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1651,Z1651⟩,⟨Z2454,(R Z6456 u28 28),Z2454,Z2454⟩,⟨Z3615,(R Z7755 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z5223 u29 29) u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5739 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2732,Z6700,Z2732,Z2732⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5365 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6058,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3116,(R (R Z7020 u52 52) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z363 71),(R Z4647 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5509 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2285,Z6296,Z2285,Z2285⟩,⟨Z3422,Z7460,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z687 78),(R Z4842 u76 76),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5627,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6506,Z2493,Z2493⟩,⟨Z3668,(R (R Z7828 u52 52) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z856 65),Z5248,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5775 u117 117),Z1888,Z1888⟩,⟨(R Z2848 u56 56),Z6745,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5286,Z943,Z943⟩,⟨Z1957,(R Z5856 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z6130 u28 28),Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z7103,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4774 u76 76),Z440,Z440⟩,⟨Z1562,(R (R Z5535 u29 29) u93 93),Z1562,Z1562⟩,⟨(R u62 Z2351 62),Z6360,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3509,(R Z7578 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),(R Z4883 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z5686 u127 127),Z1753,Z1753⟩,⟨(R Z2582 u52 52),(R (R (R Z6564 u28 28) u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4252 u127 127),Z35,Z35⟩,⟨(R Z1044 u29 29),(R Z5317 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),Z5972,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4490,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z5436,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2225 107),(R Z6194 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3320,Z7202,Z3320,Z3320⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5562 u29 29) u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3566,(R (R Z7703 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z5197 u90 90),Z758,Z758⟩,⟨(R Z1790 u43 43),(R Z5713 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2656,Z6628,Z2656,Z2656⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4311 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5340 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z2074 104),(R (R Z6022 u52 52) u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2260,Z6250,Z2260,Z2260⟩,⟨Z3375,(R Z7358 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4821 u29 29) u76 76) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1656,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1656,Z1656⟩,⟨Z2467,Z6472,Z2467,Z2467⟩,⟨Z3632,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5228 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),(R Z5748 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2745,(R (R Z6710 u52 52) u116 116),Z2745,Z2745⟩,Z3868⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4370 u29 29) u93 93),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1137 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6072,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3121 u116 116),Z7038,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4670 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1390,(R (R Z5514 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2299,Z6308,Z2299,Z2299⟩,⟨Z3428,(R (R Z7486 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4848 u76 76) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1706,(R Z5639 u117 117),Z1706,Z1706⟩,⟨Z2499,Z6520,Z2499,Z2499⟩,⟨Z3707,(R (R Z7849 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z877 20),(R Z5257 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,(R (R Z5785 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u120 Z2858 120),Z6751,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4047 u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5297 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5871 u117 117) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z6811,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R (R (R Z4418 u29 29) u93 93) u127 127),Z247,Z247⟩,⟨(R u20 Z1193 20),(R (R Z5419 u29 29) u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨Z3231,(R Z7128 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z473 78),(R Z4779 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1578,(R (R Z5540 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u62 Z2362 62),Z6374,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3517,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4888 u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5692 u127 127),Z1757,Z1757⟩,⟨Z2596,Z6580,Z2596,Z2596⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5326 u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z5988,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6863,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4510 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5449,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z6204,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3324,Z7240,Z3324,Z3324⟩⟩,⟨⟨Z551,(R Z4803 u76 76),Z551,Z551⟩,⟨Z1637,(R (R Z5567 u29 29) u93 93),Z1637,Z1637⟩,⟨Z2425,Z6436,Z2425,Z2425⟩,⟨Z3572,(R (R Z7730 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5204 u90 90) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1805 107),Z5726,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2661 u116 116),(R (R Z6648 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5345 u90 90),Z1110,Z1110⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6964,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4587 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨(R u107 Z2270 107),Z6260,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3384,(R (R Z7409 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z632 78),(R Z4826 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z6486 u52 52) u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3647,(R (R Z7792 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5233 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1862 104),Z5763,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2789 62),Z6724,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩⟩,⟨⟨⟨Z163,(R (R Z4382 u29 29) u93 93),Z163,Z163⟩,⟨(R u7 Z1145 7),(R Z5377 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R (R Z6094 u52 52) u116 116),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7045,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,(R Z4696 u117 117),Z387,Z387⟩,⟨Z1427,(R (R Z5519 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2310,Z6320,Z2310,Z2310⟩,⟨Z3445,(R (R Z7499 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z699 78),(R Z4854 u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5824 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6757,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4006 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5269,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1933,(R Z5839 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2940 57),Z6772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4392 u29 29) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5392 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,Z6112,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7074,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4719 u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5526 u29 29) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,(R (R Z6342 u52 52) u116 116),Z2320,Z2320⟩,⟨Z3470,(R Z7524 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z704 78),(R Z4863 u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1741,Z5667,Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6546 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4200 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R Z5306 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6832,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4446,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u120 Z1217 120),(R (R Z5425 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2217 107),Z6168,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3302 126),(R (R Z7161 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z499,(R (R Z4787 u76 76) u90 90),Z499,Z499⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5546 u29 29) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6396 u52 52) u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3528,(R (R Z7630 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4899 u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5703 u117 117),Z1762,Z1762⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4282 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6000,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3018,(R (R Z6879 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4534,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5458,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2253,(R (R Z6226 u52 52) u116 116),Z2253,Z2253⟩,⟨Z3337,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z561,(R (R (R Z4813 u29 29) u76 76) u93 93),Z561,Z561⟩,⟨Z1643,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6450,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3610,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z788 78),Z5214,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1822,(R Z5734 u117 117),Z1822,Z1822⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5358 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6997 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4642,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R Z5498 u127 127),Z1376,Z1376⟩,⟨Z2279,Z6284,Z2279,Z2279⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z682 78),(R Z4832 u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2489 104),Z6500,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3661,(R (R Z7815 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z5770 u117 117),Z1876,Z1876⟩,⟨Z2837,(R Z6738 u28 28),Z2837,Z2837⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4022 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z922 20),(R Z5273 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1951 104),(R Z5848 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2944 57),Z6789,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4403 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5401 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6124,Z2166,Z2166⟩,⟨(R u126 Z3200 126),Z7082,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2345,Z6354,Z2345,Z2345⟩,⟨Z3501,(R (R Z7562 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R Z4877 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,Z5682,Z1749,Z1749⟩,⟨Z2560,(R Z6558 u28 28),Z2560,Z2560⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5313 u29 29) u90 90) u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5964,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2960 121),(R Z6844 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4474,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1228 120),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2222 107),Z6184,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3306 126),(R Z7192 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4792 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,(R (R Z5559 u29 29) u93 93),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6408,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R Z7676 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z5710,Z1771,Z1771⟩,⟨Z2651,(R (R Z6621 u52 52) u116 116),Z2651,Z2651⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4291 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2071 104),Z6014,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3029 57),Z6911,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4558,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨Z2257,Z6240,Z2257,Z2257⟩,⟨Z3353,(R (R Z7288 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R (R Z4818 u29 29) u76 76) u93 93),Z599,Z599⟩,⟨Z1652,(R (R Z5579 u29 29) u93 93),Z1652,Z1652⟩,⟨Z2455,Z6460,Z2455,Z2455⟩,⟨Z3616,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5224 u29 29) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1845 104),Z5741,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,(R (R Z6702 u52 52) u116 116),Z2735,Z2735⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5366 u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6060,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3118 u116 116),Z7024,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4648 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1386,(R (R Z5510 u29 29) u93 93),Z1386,Z1386⟩,⟨(R Z2294 u76 76),Z6300,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3424,(R (R Z7466 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z689 78),(R Z4843 u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1701 65),(R Z5631 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2495 104),Z6508,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3675,(R (R Z7830 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z864,Z5252,Z864,Z864⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨(R Z2849 u56 56),(R (R Z6746 u52 52) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z5288 u117 117),Z958,Z958⟩,⟨(R u104 Z1961 104),(R Z5858 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2948 57),Z6802,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4414 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z6132 u28 28),Z2177,Z2177⟩,⟨(R u126 Z3206 126),(R (R Z7105 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z456,(R Z4776 u76 76),Z456,Z456⟩,⟨Z1563,(R (R Z5536 u29 29) u93 93),Z1563,Z1563⟩,⟨(R u62 Z2354 62),(R Z6362 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3510,Z7581,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R Z4884 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5687,Z1754,Z1754⟩,⟨(R Z2584 u52 52),(R Z6568 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4254 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5320 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6856,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4494,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),Z5437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),(R Z6196 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R (R Z7213 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z547,(R (R (R Z4799 u29 29) u76 76) u93 93),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5564 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6420,Z2404,Z2404⟩,⟨Z3568,(R (R Z7710 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z775,(R Z5198 u90 90),Z775,Z775⟩,⟨(R Z1791 u43 43),Z5715,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,Z6632,Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4313 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5341 u90 90),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z6024 u52 52) u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6926,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4570,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5483,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨Z3376,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1658,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1658,Z1658⟩,⟨(R (R Z2475 u40 40) u64 64),Z6478,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3642,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5229 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1855 104),(R (R Z5749 u117 117) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2777 62),(R (R Z6712 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4371 u29 29) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1139 7),(R Z5374 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨(R Z3123 u116 116),Z7039,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4674,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R (R Z5515 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2300,(R Z6310 u28 28),Z2300,Z2300⟩,⟨Z3430,(R (R Z7488 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z693 78),(R Z4849 u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u104 Z2500 104),Z6524,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3708,(R (R Z7851 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z879 20),Z5258,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1902,(R Z5788 u127 127),Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),Z6752,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4048 u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5299 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R (R Z6816 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1194 20),(R (R Z5420 u29 29) u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2186,Z6156,Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R Z7131 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4780 u76 76) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1579 u29 29),(R (R (R Z5541 u29 29) u93 93) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2365 62),Z6380,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R (R Z7603 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4890 u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z5694 u117 117),Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u118 118),Z6588,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5327 u29 29) u90 90) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5990 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6865,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4511 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1296,(R Z5450 u117 117),Z1296,Z1296⟩,⟨(R u107 Z2239 107),Z6208,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3325,(R (R Z7246 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z553,(R Z4805 u76 76),Z553,Z553⟩,⟨Z1638,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1638,Z1638⟩,⟨(R Z2427 u43 43),Z6440,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3575,(R Z7735 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z780 u14 14),(R Z5206 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1808 107),(R Z5728 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2662 u116 116),Z6652,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨Z1113,(R Z5346 u90 90),Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z6040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6965,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨(R u107 Z2271 107),Z6264,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3385,Z7419,Z3385,Z3385⟩⟩,⟨⟨(R Z651 u93 93),(R Z4827 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1668 1),Z5593,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u104 Z2482 104),(R (R Z6488 u52 52) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3649,(R (R Z7794 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),(R Z5764 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2790 62),(R (R Z6729 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨Z180,(R (R Z4383 u29 29) u93 93),Z180,Z180⟩,⟨(R u7 Z1146 7),(R Z5380 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,(R (R Z6096 u52 52) u116 116),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7049,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5520 u29 29) u93 93) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6324,Z2313,Z2313⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4855 u76 76) u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1729,(R Z5659 u117 117),Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z6534 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5263,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5826,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6758,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4010 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨Z1942,Z5841,Z1942,Z1942⟩,⟨(R u57 Z2941 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4394 u29 29) u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨(R u126 Z3195 126),Z7078,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5527 u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R (R Z6344 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3471,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z705,(R (R Z4864 u76 76) u117 117),Z705,Z705⟩,⟨Z1743,(R Z5668 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6548 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R Z5308 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4456 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1222,(R (R Z5426 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 Z2219 107),Z6172,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3303 126),(R (R Z7168 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,(R (R Z4788 u76 76) u90 90),Z514,Z514⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z6400,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,(R (R Z7632 u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R (R Z5704 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2632,Z6614,Z2632,Z2632⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1079,Z1079⟩,⟨(R u104 Z2067 104),Z6002,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3019 57),(R (R Z6881 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4540 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5460 u117 117),Z1341,Z1341⟩,⟨Z2254,(R (R Z6228 u52 52) u116 116),Z2254,Z2254⟩,⟨Z3339,(R (R Z7263 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z564,(R (R (R Z4814 u29 29) u76 76) u93 93),Z564,Z564⟩,⟨Z1649,(R (R Z5575 u29 29) u93 93),Z1649,Z1649⟩,⟨(R u107 Z2440 107),Z6452,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u78 Z798 78),Z5216,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨Z2723,(R (R Z6694 u52 52) u116 116),Z2723,Z2723⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5362 u90 90) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4645 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z5499 u117 117),Z1379,Z1379⟩,⟨Z2280,(R (R Z6288 u52 52) u116 116),Z2280,Z2280⟩,⟨Z3415,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4837 u76 76) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),(R Z5613 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z6502,Z2490,Z2490⟩,⟨Z3663,(R (R Z7817 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),Z5242,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨Z2839,Z6741,Z2839,Z2839⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z5276 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1952 104),(R (R Z5849 u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2945 57),Z6790,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨(R u126 Z3202 126),Z7086,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4771 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R (R Z5532 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2346,Z6356,Z2346,Z2346⟩,⟨Z3503,(R (R Z7564 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z5683 u117 117),Z1750,Z1750⟩,⟨Z2566,(R Z6560 u28 28),Z2566,Z2566⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5314 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5968,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2961 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4482,Z296,Z296⟩,⟨(R Z1229 u84 84),Z5433,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2223 107),Z6188,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3318,Z7198,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4793 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,(R (R Z5560 u29 29) u93 93),Z1614,Z1614⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6410 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3563,(R (R Z7683 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R Z5195 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),Z5711,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,(R (R Z6622 u52 52) u116 116),Z2652,Z2652⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6016,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3031 57),(R (R Z6915 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4559,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,Z5468,Z1359,Z1359⟩,⟨Z2258,Z6244,Z2258,Z2258⟩,⟨Z3372,(R (R Z7290 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4819 u29 29) u76 76) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1654,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1654,Z1654⟩,⟨Z2458,Z6464,Z2458,Z2458⟩,⟨Z3619,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z5225 u29 29) u93 93),Z811,Z811⟩,⟨Z1846,(R Z5742 u127 127),Z1846,Z1846⟩,⟨Z2740,(R (R Z6704 u52 52) u116 116),Z2740,Z2740⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R Z4367 u127 127),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5367 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6064 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3119 u116 116),Z7026,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,(R (R Z5511 u29 29) u93 93),Z1388,Z1388⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3425,(R (R Z7472 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4845 u76 76) u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2497 104),Z6512,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3677,(R (R Z7832 u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z873,Z5253,Z873,Z873⟩,⟨Z1894,(R Z5778 u127 127),Z1894,Z1894⟩,⟨(R Z2850 u56 56),Z6748,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5292,Z961,Z961⟩,⟨(R u104 Z1963 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2949 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4415 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1177,Z1177⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R (R Z7116 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,(R Z4777 u76 76),Z460,Z460⟩,⟨(R Z1574 u29 29),(R (R Z5537 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2356 62),(R Z6364 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3512,(R (R Z7586 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4885 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5688,Z1755,Z1755⟩,⟨Z2585,Z6572,Z2585,Z2585⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4258 u29 29) u90 90) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u29 29),(R Z5321 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6859,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4498 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),Z5444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2236 107),Z6200,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4801 u76 76),Z548,Z548⟩,⟨Z1633,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1633,Z1633⟩,⟨Z2415,Z6424,Z2415,Z2415⟩,⟨Z3569,(R (R Z7716 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z776,(R Z5200 u90 90),Z776,Z776⟩,⟨(R u107 Z1796 107),(R Z5716 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,Z6644,Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4314 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5342 u90 90),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6028,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z3048 121),Z6929,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4582,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z5484 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2262,(R Z6254 u28 28),Z2262,Z2262⟩,⟨Z3378,(R (R Z7393 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z6480,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,(R (R Z7774 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5230 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1857 104),Z5761,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2780 62),Z6714,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3874⟩⟩,⟨⟨⟨Z159,(R (R Z4374 u29 29) u93 93),Z159,Z159⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z6080,Z2140,Z2140⟩,⟨Z3124,Z7040,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4686,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1392,(R (R Z5516 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2304,(R Z6312 u28 28),Z2304,Z2304⟩,⟨Z3434,(R Z7491 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z695 78),(R Z4851 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1723,(R Z5642 u127 127),Z1723,Z1723⟩,⟨Z2503,(R (R Z6526 u52 52) u116 116),Z2503,Z2503⟩,⟨Z3710,(R (R Z7852 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z882,Z5260,Z882,Z882⟩,⟨Z1908,Z5821,Z1908,Z1908⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6754 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4191 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),Z5301,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z5902,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6818,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4422,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1199 20),(R (R Z5421 u29 29) u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2187,Z6160,Z2187,Z2187⟩,⟨(R Z3233 u64 64),(R Z7133 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4783 u76 76) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,(R (R Z5543 u29 29) u93 93),Z1584,Z1584⟩,⟨(R u126 Z2377 126),Z6386,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,(R (R Z7610 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z4892 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,⟨(R (R Z2608 u116 116) u118 118),Z6592,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4266 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5328 u29 29) u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2058 104),(R Z5992 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4523,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5453 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2240 107),Z6212,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z555,(R Z4806 u76 76),Z555,Z555⟩,⟨Z1639,(R (R Z5570 u29 29) u93 93),Z1639,Z1639⟩,⟨(R u107 Z2428 107),(R (R Z6442 u52 52) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3579,(R Z7737 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5207 u90 90) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1814,Z5730,Z1814,Z1814⟩,⟨(R Z2663 u116 116),Z6660,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4326,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5352 u90 90),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6044,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R (R Z6969 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4630,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5490 u117 117),Z1372,Z1372⟩,⟨(R u107 Z2273 107),Z6268,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,(R (R Z7421 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z679 78),(R Z4828 u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1672 1),Z5598,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),Z6492,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3651,(R (R Z7801 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),Z5236,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6733,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4384 u29 29) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z6100,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7051 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5522 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,Z6328,Z2316,Z2316⟩,⟨Z3447,Z7515,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z701 78),(R Z4857 u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1734,Z5661,Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5264 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6760,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z918 20),Z5271,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1945 u40 40),(R Z5842 u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2942 57),(R Z6783 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z194,(R (R Z4396 u29 29) u93 93),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5396 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z6116,Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z7079,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4732 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3472,(R (R Z7544 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4866 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z6554 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R (R Z5309 u117 117) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6839 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4462,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u120 Z1223 120),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2220 107),Z6176,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7170 u52 52) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4789 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1604 u127 127),(R (R Z5549 u29 29) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z6404,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,(R Z7648 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4903 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5707 u127 127),Z1764,Z1764⟩,⟨Z2633,Z6616,Z2633,Z2633⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4286 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6004,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3020 57),(R (R Z6883 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4546,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R Z5463 u127 127),Z1352,Z1352⟩,⟨Z2255,Z6232,Z2255,Z2255⟩,⟨Z3341,(R (R Z7270 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4815 u29 29) u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1650,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1650,Z1650⟩,⟨(R Z2451 u127 127),(R Z6454 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5222 u29 29) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1833,(R Z5737 u127 127),Z1833,Z1833⟩,⟨Z2731,(R (R Z6696 u52 52) u116 116),Z2731,Z2731⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5363 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2119 121),Z6056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,Z7003,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z362 71),(R Z4646 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,(R Z5502 u127 127),Z1381,Z1381⟩,⟨Z2282,Z6292,Z2282,Z2282⟩,⟨Z3417,(R (R Z7459 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z684 78),(R Z4839 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),Z5626,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2491 104),Z6504,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3666,Z7827,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z854 65),(R Z5243 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5773 u127 127),Z1885,Z1885⟩,⟨Z2842,Z6744,Z2842,Z2842⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z5285,Z928,Z928⟩,⟨(R u104 Z1954 104),(R Z5852 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2946 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5406 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,Z6128,Z2173,Z2173⟩,⟨(R u126 Z3203 126),(R Z7097 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R Z4772 u76 76),Z436,Z436⟩,⟨Z1560,(R (R Z5534 u29 29) u93 93),Z1560,Z1560⟩,⟨Z2348,Z6358,Z2348,Z2348⟩,⟨Z3505,(R (R Z7566 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4882 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5685,Z1752,Z1752⟩,⟨(R Z2581 u52 52),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4251 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R Z5316 u90 90),Z1027,Z1027⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5970,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4486,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2224 107),Z6192,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3319,(R (R Z7200 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4794 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5561 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6412 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3564,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z754,(R Z5196 u90 90),Z754,Z754⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨Z2655,(R (R Z6624 u52 52) u116 116),Z2655,Z2655⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4310 u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6020,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4560,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,(R Z5469 u117 117),Z1360,Z1360⟩,⟨Z2259,Z6248,Z2259,Z2259⟩,⟨Z3373,(R (R Z7292 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4820 u29 29) u76 76) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1655,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1655,Z1655⟩,⟨Z2461,Z6468,Z2461,Z2461⟩,⟨Z3620,(R Z7765 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5227 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R Z5743 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2744,Z6708,Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4369 u29 29) u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1135 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,(R (R Z7032 u52 52) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5513 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2297,Z6306,Z2297,Z2297⟩,⟨Z3427,(R (R Z7484 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z691 78),(R Z4847 u76 76),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2498 104),Z6518,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3703,(R (R Z7838 u52 52) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u20 Z875 20),(R Z5254 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,(R Z5782 u127 127),Z1895,Z1895⟩,⟨(R u120 Z2857 120),Z6749,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5294 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1965 104),(R Z5862 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2950 121),(R Z6808 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4416 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5418 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2183,Z6148,Z2183,Z2183⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7126 u52 52) u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4778 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1577 u29 29),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2360 62),Z6368,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3515,(R Z7593 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),(R Z4887 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R Z2586 u52 52),Z6576,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4259 u29 29) u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),(R Z5322 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),Z5984,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6861 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4506,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5447,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2237 107),Z6202,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3323,(R (R Z7225 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z550,(R Z4802 u76 76),Z550,Z550⟩,⟨Z1635,(R (R Z5566 u29 29) u93 93),Z1635,Z1635⟩,⟨(R Z2423 u43 43),Z6428,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R (R Z7728 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z777,(R Z5201 u90 90),Z777,Z777⟩,⟨(R u107 Z1799 107),Z5725,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u116 116),(R (R Z6646 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4316 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5344 u90 90),Z1108,Z1108⟩,⟨(R u104 Z2078 104),Z6032,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6931,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z334,(R Z4586 u127 127),Z334,Z334⟩,⟨Z1368,(R Z5487 u127 127),Z1368,Z1368⟩,⟨(R u107 Z2269 107),(R Z6256 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3382,Z7407,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6484,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3645,(R (R Z7780 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1859,Z5762,Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z6723,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4380 u29 29) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1143 7),(R Z5376 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4691 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1393,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1393,Z1393⟩,⟨Z2308,Z6316,Z2308,Z2308⟩,⟨Z3443,Z7494,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z696 78),(R Z4853 u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1724,(R (R Z5649 u117 117) u127 127),Z1724,Z1724⟩,⟨Z2507,(R (R Z6528 u52 52) u116 116),Z2507,Z2507⟩,Z3712⟩,⟨⟨Z897,Z5261,Z897,Z897⟩,⟨Z1919,(R Z5822 u127 127),Z1919,Z1919⟩,⟨(R u120 Z2913 120),Z6756,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4197 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5302 u127 127),Z969,Z969⟩,⟨(R u7 Z1992 7),Z5910,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6822,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,Z4426,Z270,Z270⟩,⟨(R Z1206 u56 56),(R (R Z5423 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,(R (R Z6162 u52 52) u116 116),Z2188,Z2188⟩,⟨(R Z3234 u64 64),(R (R Z7150 u52 52) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4784 u76 76) u90 90),Z493,Z493⟩,⟨Z1585,(R (R Z5544 u29 29) u93 93),Z1585,Z1585⟩,⟨(R u126 Z2380 126),Z6392,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R (R Z7616 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4893 u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R Z5698 u117 117),Z1760,Z1760⟩,⟨(R Z2611 u118 118),(R (R Z6594 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4270 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5329 u29 29) u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5996,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6867 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4524,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5454,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),Z6220,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,(R Z7249 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z557,(R Z4807 u76 76),Z557,Z557⟩,⟨Z1640,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1640,Z1640⟩,⟨(R u107 Z2432 107),(R (R Z6444 u52 52) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3608,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3608,Z3608⟩⟩,⟨⟨Z783,(R (R Z5208 u29 29) u93 93),Z783,Z783⟩,⟨Z1818,(R Z5731 u127 127),Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6664,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4330,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5353 u90 90),Z1116,Z1116⟩,⟨(R Z2105 u43 43),Z6046,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6976,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4635 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5495 u117 117),Z1373,Z1373⟩,⟨(R u107 Z2274 107),Z6272,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R (R Z7442 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z680 78),(R Z4830 u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),Z5602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6496 u28 28),Z2487,Z2487⟩,⟨Z3656,Z7812,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),Z5237,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R Z5767 u127 127),Z1873,Z1873⟩,⟨Z2825,Z6734,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4390 u29 29) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),(R Z5390 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u62 Z3181 62),(R Z7058 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4707 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5524 u29 29) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨Z3449,(R (R Z7520 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z702 78),(R Z4861 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1735,(R Z5662 u127 127),Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z6542 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R Z913 u84 84),Z5266,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5831 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z6761,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3998 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33858 ok33858)
