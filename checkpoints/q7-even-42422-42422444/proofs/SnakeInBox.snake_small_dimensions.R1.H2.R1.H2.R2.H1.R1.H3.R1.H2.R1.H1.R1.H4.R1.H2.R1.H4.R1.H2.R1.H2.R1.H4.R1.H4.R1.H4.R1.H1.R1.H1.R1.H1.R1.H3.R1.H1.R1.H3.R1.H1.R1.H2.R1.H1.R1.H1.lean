import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26791 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131948912148491) (lf 936856486981271620) (lf 548871)) (node (lf 7449485359) (lf 1035944472997576788) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224209946) (lf 126450683002934) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 131948912345184) (lf 3211559) (lf 3211559))) (node (node (lf 1433739) (lf 1117021358502264843) (lf 1433739) (lf 1433739)) (node (lf 140200686117023) (lf 116561118134312) (lf 140200686117023) (lf 140200686117023)) (node (lf 65427854647335) (lf 131954281152598) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277151) (lf 118757322850326) (lf 3277151) (lf 3277151))) (node (node (lf 1261056275853262868) (lf 116553870278680) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1053955576127045770) (lf 1117024657037197352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192058063) (lf 131948912312392) (lf 132507192058063) (lf 132507192058063)) (node (lf 12886007832) (lf 118761215164496) (lf 12886007832) (lf 12886007832))) (node (node (lf 11208532131) (lf 128653330300968) (lf 11208532131) (lf 11208532131)) (node (lf 1744981) (lf 119858310938714) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 116554944217172) (lf 7986798647) (lf 7986798647)) (node (lf 11543863382) (lf 999900282413105174) (lf 11543863382) (lf 11543863382)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861590) (lf 8191291225207982391364) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1117012564825276506) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 128649974808630) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 1117021358502264932) (lf 3473717) (lf 3473717))) (node (node (lf 10805715085) (lf 10469802008) (lf 10805715085) (lf 10805715085)) (node (lf 6644359235) (lf 116553870311464) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 126456722931812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 12349374500) (lf 3424615) (lf 3424615))) (node (node (lf 121506572230805) (lf 128649974611992) (lf 121506572230805) (lf 121506572230805)) (node (lf 6376005711) (lf 12886310988) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 1144050653250650184) (lf 1974385) (lf 1974385)) (node (lf 136348502523928) (lf 7453205258689818394636) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 11074289796) (lf 136350985846904) (lf 11074289796) (lf 11074289796)) (node (lf 9003002018649834406084) (lf 1053968768185483366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933496) (lf 9150666041026793046100) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 119852807667723) (lf 8191120065332397817882) (lf 119852807667723) (lf 119852807667723)))) (node (node (node (lf 188423) (lf 119856096378970) (lf 1071984268622544976) (lf 188423)) (node (lf 450611) (lf 1144042958682570858) (lf 450611) (lf 450611)) (node (lf 139652943691934) (lf 12885606472) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162439) (lf 1103466580496564236) (lf 3162439) (lf 3162439))) (node (node (lf 14161207443) (lf 139646432772120) (lf 14161207443) (lf 14161207443)) (node (lf 55531042086981) (lf 1117009263874179112) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407546245347) (lf 126450682921032) (lf 131407546245347) (lf 131407546245347)) (node (lf 3359091) (lf 15570649130) (lf 3359091) (lf 3359091))) (node (node (lf 4228112411) (lf 139646433148952) (lf 4228112411) (lf 4228112411)) (node (lf 1712209) (lf 11543543880) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 119853210615884) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 10470088790) (lf 8191264172823892541452) (lf 10470088790) (lf 10470088790))) (node (node (lf 1035923583015338118) (lf 116561118724180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53332287348821) (lf 139650862661686) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243140798) (lf 139646433263702) (lf 140204243140798) (lf 140204243140798)) (node (lf 116561118134283) (lf 127555698196516) (lf 116561118134283) (lf 116561118134283)))) (node (node (node (lf 1206973497100812292) (lf 136347495694347) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819259547) (lf 136350985551912) (lf 12819259547) (lf 12819259547)) (node (lf 7181492323) (lf 136352327729228) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 91269397528596) (lf 3375445) (lf 3375445))) (node (node (lf 47830433718291) (lf 6442893336) (lf 47830433718291) (lf 47830433718291)) (node (lf 126457193447558) (lf 128649974775848) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 6711590984) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 118760007204926) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793625) (lf 1053968763756265496) (lf 53328528793625) (lf 53328528793625)) (node (lf 131955422773392) (lf 981901278542774356) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023603) (lf 1080992560946430028) (lf 2023603) (lf 2023603)) (node (lf 116557292929064) (lf 7969849205141493235732) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 95119232770189) (lf 128653330301000) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 6711509046) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 1035947767908565082) (lf 3326221) (lf 3326221)) (node (lf 9060483144) (lf 127555698212902) (lf 9060483144) (lf 9060483144))))) (node (node (node (node (lf 1204357) (lf 116557292945492) (lf 127556637884486) (lf 1204357)) (node (lf 4228243495) (lf 1144030864054665300) (lf 4228243495) (lf 4228243495)) (node (lf 121510733373595) (lf 119853479051318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375401) (lf 1080990361923141728) (lf 3375401) (lf 3375401))) (node (node (lf 1695879) (lf 1117024657037197323) (lf 1695879) (lf 1695879)) (node (lf 106115691389105) (lf 131954281152552) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 119859653148762) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 114359544709146) (lf 3440993) (lf 3440993))) (node (node (lf 10671595675) (lf 6711476248) (lf 10671595675) (lf 10671595675)) (node (lf 44535388921925) (lf 11543347254) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 131948912345160) (lf 131407411994831) (lf 131407411994831)) (node (lf 5100470283) (lf 122060286967896) (lf 5100470283) (lf 5100470283))) (node (node (lf 11476983971) (lf 11544002614) (lf 11476983971) (lf 11476983971)) (node (lf 1531272257522515988) (lf 1080983768879988826) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783975) (lf 1117009263874277460) (lf 17114783975) (lf 17114783975)) (node (lf 126455380754443) (lf 7969876227838769135638) (lf 126455380754443) (lf 126455380754443)))) (node (node (node (lf 4630618117) (lf 9060515926) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 1369155862660497424) (lf 128653330301024) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 69825498701911) (lf 1053968763756265526) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 1144050653250650212) (lf 3408183) (lf 3408183))) (node (node (lf 14027071633) (lf 139648446742552) (lf 14027071633) (lf 14027071633)) (node (lf 14161584323) (lf 6711509032) (lf 14161584323) (lf 14161584323)) (node (lf 16108036326) (lf 1053968769527660646) (lf 16108036326) (lf 16108036326)) (node (lf 3441003) (lf 118758262374436) (lf 3441003) (lf 3441003))) (node (node (lf 121506840682637) (lf 116554675683352) (lf 121506840682637) (lf 121506840682637)) (node (lf 7449731143) (lf 12886311008) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 116554944118860) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 10469310471) (lf 8191102043237306908684) (lf 10469310471) (lf 10469310471))) (node (node (lf 30239321546787) (lf 10469605430) (lf 30239321546787) (lf 30239321546787)) (node (lf 9003002018649834291348) (lf 1144042959756312682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 1080983764853276758) (lf 1941725) (lf 1941725)) (node (lf 9060515894) (lf 1044925284241145888) (lf 9060515894) (lf 9060515894)))) (node (node (node (lf 1368199) (lf 1117012562409111563) (lf 1368199) (lf 1368199)) (node (lf 303125) (lf 11543167016) (lf 303125) (lf 303125)) (node (lf 53332689952801) (lf 126456722931784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 16443572408) (lf 3408201) (lf 3408201))) (node (node (lf 1677893651) (lf 11543429144) (lf 1677893651) (lf 1677893651)) (node (lf 116561454579844) (lf 6711590952) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 139646433067080) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506547) (lf 118759067680816) (lf 3506547) (lf 3506547))) (node (node (lf 6375858207) (lf 1117012562409111576) (lf 6375858207) (lf 6375858207)) (node (lf 62127843418185) (lf 136350985551944) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 1117012562409111628) (lf 974931) (lf 974931)) (node (lf 10469801995) (lf 8191029990041315360788) (lf 10469801995) (lf 10469801995))) (node (node (lf 1400875) (lf 12886179940) (lf 1400875) (lf 1400875)) (node (lf 53332287348809) (lf 119852807815222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1144040757645852758) (lf 3227907) (lf 3227907)) (node (lf 12885688331) (lf 8191237164420267802660) (lf 12885688331) (lf 12885688331)))) (node (node (node (lf 702640716170477700) (lf 126450683117579) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12752142490) (lf 5100716072) (lf 12752142490) (lf 12752142490)) (node (lf 15504007331) (lf 116561118232660) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 108861583835156) (lf 3490133) (lf 3490133))) (node (node (lf 84022336846697872777953286) (lf 136347495350296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933166964805) (lf 126450683117608) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929839) (lf 136347495612488) (lf 62129856929839) (lf 62129856929839)) (node (lf 3441023) (lf 111063828348996) (lf 3441023) (lf 3441023))) (node (node (lf 1297089471455674384) (lf 1117024657037197336) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6107603027) (lf 1053958872580833364) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 1144050653250650188) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 6442778635) (lf 8191048005539336503318) (lf 6442778635) (lf 6442778635))) (node (node (lf 130304007577765) (lf 116558702215244) (lf 130304007577765) (lf 130304007577765)) (node (lf 16644776148) (lf 136347495530550) (lf 16644776148) (lf 16644776148)) (node (lf 3260687) (lf 1144034160576069722) (lf 3260687) (lf 3260687)) (node (lf 131948912115723) (lf 8191264187117543702566) (lf 131948912115723) (lf 131948912115723))))) (node (node (node (node (lf 1335431) (lf 116557293027412) (lf 127557308973136) (lf 1335431)) (node (lf 12819243183) (lf 126454307012694) (lf 12819243183) (lf 12819243183)) (node (lf 999920078253867162) (lf 1144034160575987766) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195179) (lf 1117021358502264928) (lf 3195179) (lf 3195179))) (node (node (lf 7600842271574581133446) (lf 10469310488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115624272048) (lf 116553870278696) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407277777063) (lf 1117012567241195610) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 96767761055776) (lf 3375461) (lf 3375461))) (node (node (lf 14698127515) (lf 136347495497752) (lf 14698127515) (lf 14698127515)) (node (lf 1495239061920104516) (lf 11543511094) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773452495) (lf 1080990361923141704) (lf 140203773452495) (lf 140203773452495)) (node (lf 119855827861528) (lf 15973810286) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 15235113123) (lf 116559776546900) (lf 15235113123) (lf 15235113123)) (node (lf 119311307530437) (lf 126455380754528) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924214) (lf 1080980466318475348) (lf 25233924214) (lf 25233924214)) (node (lf 139649520484363) (lf 8191291199919214952470) (lf 139649520484363) (lf 139649520484363)))) (node (node (node (lf 10000375941) (lf 128651921014870) (lf 1044949476047454278) (lf 10000375941)) (node (lf 106114751766673) (lf 128653330301028) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451415) (lf 1080992560946430006) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 9372063008604333998182) (lf 3211583) (lf 3211583))) (node (node (lf 1812127763) (lf 5100601368) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 136347495530536) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 1144042961098489962) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 107763280150566) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084556) (lf 1117009263874179096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14966989007) (lf 131954281644144) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074449) (lf 1144030862041055308) (lf 132507192074449) (lf 132507192074449)) (node (lf 10469425163) (lf 8191120057635816423436) (lf 10469425163) (lf 10469425163))) (node (node (lf 56628540153895) (lf 10469802038) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641470535) (lf 116561118134326) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 126450683084886) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 131950455947318) (lf 8191264183819008819232) (lf 131950455947318) (lf 131950455947318)))) (node (node (node (lf 221195) (lf 9060515936) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 116559775957032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 139650862661704) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375437) (lf 111060070252556) (lf 3375437) (lf 3375437))) (node (node (lf 117108525670547) (lf 128654404042776) (lf 117108525670547) (lf 117108525670547)) (node (lf 47833655337027) (lf 136347495612456) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071986469458690218) (lf 116554944118856) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408249) (lf 13289062470) (lf 3408249) (lf 3408249))) (node (node (lf 14966595743) (lf 131948912312344) (lf 14966595743) (lf 14966595743)) (node (lf 53331750363153) (lf 119858310889548) (lf 53331750363153) (lf 53331750363153)) (node (lf 679987) (lf 139646433230924) (lf 679987) (lf 679987)) (node (lf 139648446816382) (lf 7305649324896429572116) (lf 139648446816382) (lf 139648446816382))) (node (node (lf 11611234467) (lf 139650862907518) (lf 11611234467) (lf 11611234467)) (node (lf 48934106505241) (lf 128649974579254) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 1144046255204073558) (lf 3449251) (lf 3449251)) (node (lf 128655746220043) (lf 7969930278730879074340) (lf 128655746220043) (lf 128655746220043)))) (node (node (node (lf 647179) (lf 139646433263623) (lf 647179) (lf 647179)) (node (lf 69823216672815) (lf 6442893352) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848542276) (lf 1080980471687282772) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424599) (lf 87970996813846) (lf 3424599) (lf 3424599))) (node (node (lf 86871553228934) (lf 12885606424) (lf 86871553228934) (lf 86871553228934)) (node (lf 1477229061658452036) (lf 139646433263656) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 69826438324271) (lf 1035947767908483144) (lf 69826438324271) (lf 69826438324271)) (node (lf 9060401163) (lf 15570862148) (lf 9060401163) (lf 9060401163))) (node (node (lf 105563922088092) (lf 12886179880) (lf 105563922088092) (lf 105563922088092)) (node (lf 5839151171) (lf 119858310889558) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 1035944469373567060) (lf 8523817079) (lf 8523817079)) (node (lf 139646432772103) (lf 8191093041535610290198) (lf 139646432772103) (lf 139646432772103))) (node (node (lf 1062946280693907620) (lf 10469802060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2031833) (lf 116554944118838) (lf 2031833) (lf 2031833)) (node (lf 3227927) (lf 8855491117547673960538) (lf 3227927) (lf 3227927)) (node (lf 136348770959432) (lf 1071984265803972646) (lf 136348770959432) (lf 136348770959432))))) (node (node (node (node (lf 1597579) (lf 1053958868151468039) (lf 130857454469230) (lf 1597579)) (node (lf 16040452267) (lf 119857237229658) (lf 16040452267) (lf 16040452267)) (node (lf 14832853205) (lf 131948912312374) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 1144050653250650208) (lf 3211569) (lf 3211569))) (node (node (lf 5435957261) (lf 10469572632) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 128649974579240) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 128655746220128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 118757993938976) (lf 3506533) (lf 3506533))) (node (node (lf 88521223397525) (lf 119852807847960) (lf 88521223397525) (lf 88521223397525)) (node (lf 1495239061920055308) (lf 131952938975286) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8855513644349823500462) (lf 1117021358502264904) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 126452897726488) (lf 7305604284502109274124) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 6778331173) (lf 11544002660) (lf 6778331173) (lf 6778331173)) (node (lf 121510599237829) (lf 126455380754532) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775456441) (lf 9371981933915436531796) (lf 136905775456441) (lf 136905775456441)) (node (lf 9060319286) (lf 1044957169407737878) (lf 9060319286) (lf 9060319286)))) (node (node (node (lf 13221666949) (lf 139647037456470) (lf 8191327260602071187536) (lf 13221666949)) (node (lf 864788446912544912) (lf 1053968767111741542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 139652943790286) (lf 1144046255204073526) (lf 139652943790286) (lf 139652943790286)) (node (lf 3547567) (lf 9372063014101892137072) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 6711214104) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 116554675683368) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 5771984968) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441009) (lf 122056931524646) (lf 3441009) (lf 3441009))) (node (node (lf 2214846487) (lf 126450683002904) (lf 2214846487) (lf 2214846487)) (node (lf 16040714443) (lf 116559775957064) (lf 16040714443) (lf 16040714443)) (node (lf 132507057856689) (lf 128649974693964) (lf 132507057856689) (lf 132507057856689)) (node (lf 10470088780) (lf 936849886958714892) (lf 10470088780) (lf 10470088780))) (node (node (lf 95668720124038) (lf 136349911810102) (lf 95668720124038) (lf 95668720124038)) (node (lf 103367511432038939215151174) (lf 12885721142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 139646433230934) (lf 140204310257855) (lf 140204310257855)) (node (lf 12885491719) (lf 891813892295540772) (lf 12885491719) (lf 12885491719)))) (node (node (node (lf 1269899) (lf 126453166162016) (lf 1269899) (lf 1269899)) (node (lf 2031801) (lf 11543543848) (lf 2031801) (lf 2031801)) (node (lf 6913040483) (lf 12885688396) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 15570403340) (lf 3490125) (lf 3490125))) (node (node (lf 116558232961156) (lf 4832280600) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217785703672605851654) (lf 1080983764853276712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 1117009263874179144) (lf 16175177963) (lf 16175177963)) (node (lf 3506553) (lf 14899675230) (lf 3506553) (lf 3506553))) (node (node (lf 12819095703) (lf 128649974808600) (lf 12819095703) (lf 12819095703)) (node (lf 16107839694) (lf 128654404042828) (lf 16107839694) (lf 16107839694)) (node (lf 2007251) (lf 136347495727180) (lf 2007251) (lf 2007251)) (node (lf 12886007848) (lf 7969741118750436147220) (lf 12886007848) (lf 12886007848))) (node (node (lf 8633859947400709554314) (lf 119857237147720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287332377) (lf 116553870311478) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 1053962166686449754) (lf 3383707) (lf 3383707)) (node (lf 116557292929096) (lf 8781623046772594769956) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 1302673) (lf 1117019159478976523) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 131948911968296) (lf 12953575599) (lf 12953575599)) (node (lf 195719848296484) (lf 12885688406) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391835) (lf 12349259798) (lf 3391835) (lf 3391835))) (node (node (lf 48929945346069) (lf 128655746220056) (lf 48929945346069) (lf 48929945346069)) (node (lf 120410416439491) (lf 1144040757645852712) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735787) (lf 1144034160575987784) (lf 140203907735787) (lf 140203907735787)) (node (lf 9328459800) (lf 15570878534) (lf 9328459800) (lf 9328459800))) (node (node (lf 2617548835) (lf 10469687336) (lf 2617548835) (lf 2617548835)) (node (lf 14295916691) (lf 128654404042838) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 8634058127770183745620) (lf 8523800679) (lf 8523800679)) (node (lf 12886310923) (lf 7969786155846221561878) (lf 12886310923) (lf 12886310923))) (node (node (lf 1433647) (lf 136349911810124) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 1144030862041055286) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 9372026973210245202010) (lf 3293467) (lf 3293467)) (node (lf 9060483148) (lf 8191327243009885143088) (lf 9060483148) (lf 9060483148)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530507) (lf 972885284000301124) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1053958871507091540) (lf 3154468903) (lf 3154468903)) (node (lf 1558295504352788506) (lf 131948912230454) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 136347495727200) (lf 3227943) (lf 3227943))) (node (node (lf 1695883) (lf 1117021359777448042) (lf 1695883) (lf 1695883)) (node (lf 17114325167) (lf 12885606440) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219142) (lf 136352327729238) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 122055857782806) (lf 3318163) (lf 3318163))) (node (node (lf 1261056276323049492) (lf 5771952152) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1053962173398212746) (lf 1144046255204073512) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735759) (lf 136347495694408) (lf 140203907735759) (lf 140203907735759)) (node (lf 9060286488) (lf 122059750096976) (lf 9060286488) (lf 9060286488))) (node (node (lf 11476967587) (lf 131951865233448) (lf 11476967587) (lf 11476967587)) (node (lf 46734814781461) (lf 119858310971482) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1035944469373648980) (lf 7986667575) (lf 7986667575)) (node (lf 119858310889483) (lf 127555698081814) (lf 119858310889483) (lf 119858310889483)))) (node (node (node (lf 1089541) (lf 119852807929867) (lf 1044949475913236548) (lf 1089541)) (node (lf 62125695688745) (lf 1144034162589548634) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690034775) (lf 131948912345142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 1144042956669141092) (lf 3506485) (lf 3506485))) (node (node (lf 11879456909) (lf 126454307012632) (lf 11879456909) (lf 11879456909)) (node (lf 6644392003) (lf 5771984936) (lf 6644392003) (lf 6644392003)) (node (lf 136905372803303) (lf 128655746220132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457383) (lf 107763145932836) (lf 3457383) (lf 3457383))) (node (node (lf 121506572230797) (lf 131948912148504) (lf 121506572230797) (lf 121506572230797)) (node (lf 7449747535) (lf 116561118855252) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 116554004594764) (lf 62129856716849) (lf 62129856716849)) (node (lf 136347495104523) (lf 7453223273088327909388) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 94569074278532) (lf 139649520730238) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406036) (lf 1117019162968784998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 9372062998708729348180) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 9060483126) (lf 936849887898239002) (lf 9060483126) (lf 9060483126)))) (node (node (node (lf 319495) (lf 1035947770123173978) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 1117024659453182064) (lf 1466531) (lf 1466531)) (node (lf 1144036915530023070) (lf 119859653066824) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211591) (lf 1103475377529241626) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 12886310936) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150469) (lf 1144030862041055272) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407546245323) (lf 128649974612040) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391859) (lf 12349472816) (lf 3391859) (lf 3391859))) (node (node (lf 6375596059) (lf 119853210615832) (lf 6375596059) (lf 6375596059)) (node (lf 53331750412365) (lf 126455380754504) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 119853479051340) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 10469687307) (lf 8781559983183671934988) (lf 10469687307) (lf 10469687307))) (node (node (lf 26940786663461) (lf 12886179926) (lf 26940786663461) (lf 26940786663461)) (node (lf 48934106603593) (lf 5100863542) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203706269886) (lf 1053968763756265558) (lf 140203706269886) (lf 140203706269886)) (node (lf 12886007894) (lf 7969849213937586257956) (lf 12886007894) (lf 12886007894)))) (node (node (node (lf 9887797105876965343236) (lf 136348770959456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819194011) (lf 139649520484392) (lf 12819194011) (lf 12819194011)) (node (lf 7181459523) (lf 139650862661708) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 96766955749396) (lf 3391829) (lf 3391829))) (node (node (lf 30238650343447) (lf 6711328792) (lf 30238650343447) (lf 30238650343447)) (node (lf 126457663250566) (lf 131948912312360) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856929895) (lf 126450683002952) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359103) (lf 122058542137406) (lf 3359103) (lf 3359103))) (node (node (lf 53328528744465) (lf 1144040757645852696) (lf 53328528744465) (lf 53328528744465)) (node (lf 16107839632) (lf 116559776055380) (lf 16107839632) (lf 16107839632)) (node (lf 1859795) (lf 1117021358502264908) (lf 1859795) (lf 1859795)) (node (lf 9060401192) (lf 7969930269934786052116) (lf 9060401192) (lf 9060401192))) (node (node (lf 130303739125925) (lf 131951865233480) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287234073) (lf 126450682921014) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 1053962166686482522) (lf 3162383) (lf 3162383)) (node (lf 9060515912) (lf 7969849215037097885734) (lf 9060515912) (lf 9060515912))))) (node (node (node (node (lf 1335429) (lf 116554004594699) (lf 936859785516154954) (lf 1335429)) (node (lf 7449600047) (lf 119857237147734) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066907) (lf 1053962166686400566) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 1117019159478976608) (lf 3408169) (lf 3408169))) (node (node (lf 1433759) (lf 1144046255204073483) (lf 1433759) (lf 1433759)) (node (lf 106115691389089) (lf 136352327729192) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643239) (lf 1035947773948379226) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473761) (lf 15570518042) (lf 3473761) (lf 3473761))) (node (node (lf 120407194837147) (lf 126450682888216) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535388921869) (lf 116559775957046) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 136347495727176) (lf 131407411994799) (lf 131407411994799)) (node (lf 116553869885451) (lf 15571026008) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 12013854883) (lf 12886311068) (lf 12013854883) (lf 12013854883)) (node (lf 1531270608053633044) (lf 1117012565899018330) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139654621749478) (lf 1144030862041153620) (lf 139654621749478) (lf 139654621749478)) (node (lf 128654404042763) (lf 1044942875756363798) (lf 128654404042763) (lf 128654404042763)))) (node (node (node (lf 2483200005) (lf 126452897726550) (lf 7674755370644922777670) (lf 2483200005)) (node (lf 106114751783085) (lf 136349911810144) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690001951) (lf 1080990361923141686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424567) (lf 9150639029324633423974) (lf 3424567) (lf 3424567))) (node (node (lf 14027202705) (lf 11543052312) (lf 14027202705) (lf 14027202705)) (node (lf 15235326147) (lf 126450682921000) (lf 15235326147) (lf 15235326147)) (node (lf 16644907238) (lf 1117019164310962278) (lf 16644907238) (lf 16644907238)) (node (lf 3457387) (lf 122056797306916) (lf 3457387) (lf 3457387))) (node (node (lf 121506572181645) (lf 116554944118808) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449862223) (lf 12886311012) (lf 7449862223) (lf 7449862223)) (node (lf 202317723467824) (lf 1035944469373550668) (lf 202317723467824) (lf 202317723467824)) (node (lf 10469310475) (lf 7010528436916257636364) (lf 10469310475) (lf 10469310475))) (node (node (lf 56627600613411) (lf 10469687350) (lf 56627600613411) (lf 56627600613411)) (node (lf 52232775721031) (lf 1117024660526923888) (lf 52232775721031) (lf 52232775721031)) (node (lf 16376496348) (lf 1117012562409111638) (lf 16376496348) (lf 16376496348)) (node (lf 126452897726518) (lf 7674701306558673305632) (lf 126452897726518) (lf 126452897726518)))) (node (node (node (lf 1630343) (lf 1144034161180262490) (lf 1630343) (lf 1630343)) (node (lf 169328146415636) (lf 12886310952) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287299617) (lf 128655746220104) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457353) (lf 81373255860236) (lf 3457353) (lf 3457353))) (node (node (lf 5704425491) (lf 119858310889496) (lf 5704425491) (lf 5704425491)) (node (lf 13222035588) (lf 126450683002920) (lf 13222035588) (lf 13222035588)) (node (lf 131407411962027) (lf 116554004594760) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539315) (lf 15570698288) (lf 3539315) (lf 3539315))) (node (node (lf 10805829787) (lf 1144034160575987736) (lf 10805829787) (lf 10805829787)) (node (lf 62128917192781) (lf 139649520484424) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 6711672908) (lf 974899) (lf 974899)) (node (lf 126454307012619) (lf 7969687075554907602964) (lf 126454307012619) (lf 126454307012619))) (node (node (lf 1342097980609806346) (lf 126456723374182) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 66526963769431) (lf 6443040822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 1080992560946430038) (lf 3293443) (lf 3293443)) (node (lf 12885721099) (lf 8191246171619522560036) (lf 12885721099) (lf 12885721099)))) (node (node (node (lf 774698310208405636) (lf 128649974808587) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12752076954) (lf 116553870131240) (lf 12752076954) (lf 12752076954)) (node (lf 15772442819) (lf 116561118265428) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 114359142055956) (lf 3539285) (lf 3539285))) (node (node (lf 84023517438318590189256710) (lf 139646432886808) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 48933703852103) (lf 128649974808616) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574823) (lf 139646433149000) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473791) (lf 114362363281476) (lf 3473791) (lf 3473791))) (node (node (lf 106113677910173) (lf 1144050653250650136) (lf 106113677910173) (lf 106113677910173)) (node (lf 5704933443) (lf 1080980470345105492) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 981901273039814740) (lf 2040053) (lf 2040053)) (node (lf 126453166161960) (lf 7305631311597431685142) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 130304007577741) (lf 10469687372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777876) (lf 139646433067062) (lf 1777876) (lf 1777876)) (node (lf 3293455) (lf 8634112174264247173210) (lf 3293455) (lf 3293455)) (node (lf 131950724382792) (lf 1044949473899970598) (lf 131950724382792) (lf 131950724382792))))) (node (node (node (node (lf 1597575) (lf 116554944118795) (lf 999917876880851032) (lf 1597575)) (node (lf 16040468655) (lf 128653330301014) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253801626) (lf 6711672886) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244331) (lf 1144042956669141088) (lf 3244331) (lf 3244331))) (node (node (lf 1187857) (lf 11544002584) (lf 1187857) (lf 1187857)) (node (lf 106115624272032) (lf 5771952168) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805324288199) (lf 1144034165005467738) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 12349341728) (lf 3391845) (lf 3391845))) (node (node (lf 14698143899) (lf 139646433034264) (lf 14698143899) (lf 14698143899)) (node (lf 12248998395249496195084) (lf 11543543862) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452463) (lf 1117019159478976584) (lf 140203773452463) (lf 140203773452463)) (node (lf 119852807421963) (lf 7969669056758351577100) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 8338730055520019054755) (lf 11544002646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311307530389) (lf 128654404042848) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 1117009263874310228) (lf 206716307161176) (lf 206716307161176)) (node (lf 12886007862) (lf 1044949472826228758) (lf 12886007862) (lf 12886007862)))) (node (node (node (lf 11074117765) (lf 128649974693899) (lf 8781650087062056714310) (lf 11074117765)) (node (lf 132504104607917) (lf 131951865233508) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 1117021358502264886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 9150666053121420951658) (lf 3277119) (lf 3277119))) (node (node (lf 3422740499) (lf 116553870016536) (lf 3422740499) (lf 3422740499)) (node (lf 14161633475) (lf 139646433067048) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 1117024661869101168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 108862791794726) (lf 3342703) (lf 3342703))) (node (node (lf 990878240020267148) (lf 119852807929880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040730831) (lf 136352328155256) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074417) (lf 119852807929932) (lf 132507192074417) (lf 132507192074417)) (node (lf 12886179975) (lf 8781415867995595816972) (lf 12886179975) (lf 12886179975))) (node (node (lf 88858040197222780681601030) (lf 126454307012662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232641470487) (lf 12885606454) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 128649974775894) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 131950724382774) (lf 1044926384021225508) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 352267) (lf 6711672843) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 11543429160) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12986944728738332016672) (lf 116561118134348) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391821) (lf 114358605185036) (lf 3391821) (lf 3391821))) (node (node (lf 117108525670533) (lf 131952938975256) (lf 117108525670533) (lf 117108525670533)) (node (lf 56630151028807) (lf 139646433148968) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458493610) (lf 1035944469373550664) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424633) (lf 13557497930) (lf 3424633) (lf 3424633))) (node (node (lf 10671579287) (lf 136347495694360) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192721) (lf 11543511116) (lf 62128917192721) (lf 62128917192721)) (node (lf 1666396739890462770) (lf 126450683117644) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3624206343) (lf 7674584206371291693076) (lf 3624206343) (lf 3624206343))) (node (node (lf 129204227498147) (lf 10469605448) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882073) (lf 131948912115766) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 1144050653250650198) (lf 3482023) (lf 3482023)) (node (lf 131954281152523) (lf 8191291207615796346916) (lf 131954281152523) (lf 131954281152523)))) (node (node (node (lf 81605370723245044590002182) (lf 139646433263627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1432179319744348190) (lf 6711328808) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 195719848542244) (lf 1117009268706312276) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490135) (lf 90170020102166) (lf 3490135) (lf 3490135))) (node (node (lf 10134634630) (lf 119859653066776) (lf 10134634630) (lf 10134634630)) (node (lf 1663051) (lf 1053968763756265512) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 1053962166686400584) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 10470088728) (lf 114362497499206) (lf 10470088728) (lf 10470088728))) (node (node (lf 864779649745649808) (lf 10469572648) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5839151123) (lf 11543511126) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 1117009263874195540) (lf 8121147495) (lf 8121147495)) (node (lf 139646432772107) (lf 1044925283570057238) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 1062946280693907596) (lf 126454307012684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644776148) (lf 1035944469373550646) (lf 16644776148) (lf 16644776148)) (node (lf 3408153) (lf 9150639022727563657306) (lf 3408153) (lf 3408153)) (node (lf 139647037456456) (lf 7969876242132420296752) (lf 139647037456456) (lf 139647037456456))))) (node (node (node (node (lf 1335443) (lf 1053958868151468043) (lf 8781587032269226901566) (lf 1335443)) (node (lf 12819226791) (lf 1035947771532460122) (lf 12819226791) (lf 12819226791)) (node (lf 14832853149) (lf 136347495694390) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 1117019159478976612) (lf 3375413) (lf 3375413))) (node (node (lf 3288604689) (lf 10469605400) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 131948912115752) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 131954281152608) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 122056528871456) (lf 3539301) (lf 3539301))) (node (node (lf 88521223397517) (lf 6443073560) (lf 88521223397517) (lf 88521223397517)) (node (lf 1695823) (lf 136350985551926) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 1144042956669141064) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 126450682494987) (lf 7453178237092054122508) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 6778298373) (lf 126455381196902) (lf 6778298373) (lf 6778298373)) (node (lf 121510599237781) (lf 128654404042852) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 8855491114249139077204) (lf 136905775325369) (lf 136905775325369)) (node (lf 116557292929078) (lf 6272613645666841002010) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 13221798021) (lf 139646433148939) (lf 1044953874765119568) (lf 13221798021)) (node (lf 1080961229026328720) (lf 1117019161895043174) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610177917086) (lf 1144050653250650166) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178821) (lf 2007224) (lf 3178821) (lf 3178821))) (node (node (lf 14161191059) (lf 128649974317080) (lf 14161191059) (lf 14161191059)) (node (lf 46734412161093) (lf 116554944118824) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545428901930) (lf 119852807848008) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457393) (lf 15570616358) (lf 3457393) (lf 3457393))) (node (node (lf 4228128799) (lf 128649974693912) (lf 4228128799) (lf 4228128799)) (node (lf 14966972615) (lf 11543429192) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 131948912230476) (lf 132507057660081) (lf 132507057660081)) (node (lf 10469605387) (lf 7453340366678639755276) (lf 10469605387) (lf 10469605387))) (node (node (lf 1035923583015338118) (lf 139648446742582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 128655746220086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773386943) (lf 126450683117654) (lf 140203773386943) (lf 140203773386943)) (node (lf 12886007880) (lf 936849888569327652) (lf 12886007880) (lf 12886007880)))) (node (node (node (lf 1400971) (lf 128649974775819) (lf 1400971) (lf 1400971)) (node (lf 16644571321) (lf 126455380754472) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 12885721164) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 82473304375316) (lf 3211601) (lf 3211601))) (node (node (lf 116558702747780) (lf 5100716056) (lf 116558702747780) (lf 116558702747780)) (node (lf 98531217821735768159698950) (lf 1117012562409111592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 1144030862041055304) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 1900728) (lf 3539321) (lf 3539321))) (node (node (lf 14966579351) (lf 131948912345112) (lf 14966579351) (lf 14966579351)) (node (lf 14027440272) (lf 136350985551948) (lf 14027440272) (lf 14027440272)) (node (lf 2007219) (lf 139646433263692) (lf 2007219) (lf 2007219)) (node (lf 9060286504) (lf 7969786154746709934100) (lf 9060286504) (lf 9060286504))) (node (node (lf 97318390292645) (lf 10469769288) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865737) (lf 5771984950) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 1080983764853325914) (lf 3178765) (lf 3178765)) (node (lf 9060401224) (lf 1044957170347261988) (lf 9060401224) (lf 9060401224)))) (node (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 12953575583) (lf 139646432886824) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 12885721174) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 107762206408726) (lf 3440987) (lf 3440987))) (node (node (lf 48930482233367) (lf 131954281152536) (lf 48930482233367) (lf 48930482233367)) (node (lf 129206509461699) (lf 1080992560946429992) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 6711672904) (lf 132507192090831) (lf 132507192090831)) (node (lf 11542921227) (lf 114362765934666) (lf 11542921227) (lf 11542921227))) (node (node (lf 2885984291) (lf 119857237147688) (lf 2885984291) (lf 2885984291)) (node (lf 14698569923) (lf 131952938975318) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 8855419056655101018196) (lf 8523800663) (lf 8523800663)) (node (lf 11543314443) (lf 882806692101259286) (lf 11543314443) (lf 11543314443))) (node (node (lf 3288719403) (lf 139648446742604) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 119852807929910) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 9372063002007264231514) (lf 3178785) (lf 3178785)) (node (lf 6711509003) (lf 972881985465417790) (lf 6711509003) (lf 6711509003)))))) (node (node (node (node (node (lf 1106053) (lf 136348770959436) (lf 972886383511928902) (lf 1106053)) (node (lf 4228243499) (lf 1080980469271363668) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350227) (lf 136347495612470) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260711) (lf 139646433263712) (lf 3260711) (lf 3260711))) (node (node (lf 1302663) (lf 1144042956669140999) (lf 1302663) (lf 1302663)) (node (lf 17114325151) (lf 119859653066792) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219110) (lf 139650862661718) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375457) (lf 15570485270) (lf 3375457) (lf 3375457))) (node (node (lf 1269787) (lf 119852807815192) (lf 1269787) (lf 1269787)) (node (lf 1053962173196812426) (lf 12886310966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735727) (lf 139646433230920) (lf 140203907735727) (lf 140203907735727)) (node (lf 4832034827) (lf 15570960464) (lf 4832034827) (lf 4832034827))) (node (node (lf 12013838499) (lf 136349911810088) (lf 12013838499) (lf 12013838499)) (node (lf 48933972254741) (lf 1035947772606201946) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 1053958868151566420) (lf 17114800375) (lf 17114800375)) (node (lf 11543511051) (lf 7969849206241004863510) (lf 11543511051) (lf 11543511051)))) (node (node (node (lf 1409392645) (lf 9060483158) (lf 8781587035567761784900) (lf 1409392645)) (node (lf 62125695639569) (lf 10469802080) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701915) (lf 136347495727158) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 1117024657037197412) (lf 3522869) (lf 3522869))) (node (node (lf 14026940557) (lf 128653330300952) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 119852807847976) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880550) (lf 136352327729252) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359083) (lf 108862657576996) (lf 3359083) (lf 3359083))) (node (node (lf 88521223348365) (lf 136347495530520) (lf 88521223348365) (lf 88521223348365)) (node (lf 5302214727) (lf 12886310998) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713616) (lf 981901273039798348) (lf 202317723713616) (lf 202317723713616)) (node (lf 136348770959384) (lf 8191093036038052151308) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 11544076420) (lf 12886179894) (lf 11544076420) (lf 11544076420)) (node (lf 9002984002601856041108) (lf 1144040760733057126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121530463204868280) (lf 119853479051350) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 6442893323) (lf 8191210137324945391642) (lf 6442893323) (lf 6442893323)))) (node (node (node (lf 581639) (lf 1035947767908483083) (lf 581639) (lf 581639)) (node (lf 1466515) (lf 1144046257217454192) (lf 1466515) (lf 1466515)) (node (lf 53332690018385) (lf 12885688392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 1103492969715548186) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 11543314456) (lf 14161240211) (lf 14161240211)) (node (lf 97926090784102505085681668) (lf 119852807929896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407546245291) (lf 131948912148552) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424627) (lf 108863462883376) (lf 3424627) (lf 3424627))) (node (node (lf 4228112407) (lf 119853479051288) (lf 4228112407) (lf 4228112407)) (node (lf 62127843434573) (lf 128654404042824) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085497268139327664) (lf 1053962166686400588) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 119857237147659) (lf 8781650055176219508748) (lf 119857237147659) (lf 119857237147659))) (node (node (lf 162730472685604) (lf 119859653607514) (lf 162730472685604) (lf 162730472685604)) (node (lf 66526426882133) (lf 116553870278710) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148553160883421374) (lf 1080990361923141718) (lf 1148553160883421374) (lf 1148553160883421374)) (node (lf 12885606411) (lf 1044939578160955428) (lf 12885606411) (lf 12885606411)))) (node (node (node (lf 95118293082253) (lf 139647037456480) (lf 95118293082253) (lf 95118293082253)) (node (lf 12013887643) (lf 12885344296) (lf 12013887643) (lf 12013887643)) (node (lf 15772475619) (lf 116561118150740) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 12349243412) (lf 3424597) (lf 3424597))) (node (node (lf 47830836387863) (lf 126450682740760) (lf 47830836387863) (lf 47830836387863)) (node (lf 1035941177349128326) (lf 136347495694376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574827) (lf 128649974693960) (lf 69826572574827) (lf 69826572574827)) (node (lf 3383707) (lf 15570812990) (lf 3383707) (lf 3383707))) (node (node (lf 1297054836638023696) (lf 1117021358502264856) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1728595) (lf 116559776088148) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1144042956669141068) (lf 1859763) (lf 1859763)) (node (lf 119855827861544) (lf 8191327227616722354196) (lf 119855827861544) (lf 119855827861544))) (node (node (lf 130303739125901) (lf 136349911810120) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 128649974612022) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 1080983764853358682) (lf 3211535) (lf 3211535)) (node (lf 9328951368) (lf 7674728331454972461094) (lf 9328951368) (lf 9328951368))))) (node (node (node (node (lf 1597573) (lf 981901276059746388) (lf 972891881070067792) (lf 1597573)) (node (lf 11879702699) (lf 10469769302) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 1080983764853276726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 1144040757645852768) (lf 3457321) (lf 3457321))) (node (node (lf 1695903) (lf 1144050653250650123) (lf 1695903) (lf 1695903)) (node (lf 106115691323553) (lf 139650862661672) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726957799) (lf 1053962172457893978) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 90170691190816) (lf 3490145) (lf 3490145))) (node (node (lf 10537361555) (lf 128649974579224) (lf 10537361555) (lf 10537361555)) (node (lf 42336231399437) (lf 11543429174) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 139646433263688) (lf 140203773485263) (lf 140203773485263)) (node (lf 9060401176) (lf 130856380121176) (lf 9060401176) (lf 9060401176))) (node (node (lf 15235080355) (lf 11544002632) (lf 15235080355) (lf 15235080355)) (node (lf 1531272257522401300) (lf 1144034163663290458) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 1035944469373681748) (lf 2039929) (lf 2039929)) (node (lf 131952938975243) (lf 7969903249436533407766) (lf 131952938975243) (lf 131952938975243)))) (node (node (node (lf 4630683653) (lf 126450683002891) (lf 8191264204709729747014) (lf 4630683653)) (node (lf 132503030849709) (lf 139648446742624) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701903) (lf 1117019159478976566) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 9371999958209550696550) (lf 3522871) (lf 3522871))) (node (node (lf 936845490254913676) (lf 12885229592) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 13624729795) (lf 128649974612008) (lf 13624729795) (lf 13624729795)) (node (lf 16644964585) (lf 1144040762075234406) (lf 16644964585) (lf 16644964585)) (node (lf 3506539) (lf 15570599972) (lf 3506539) (lf 3506539))) (node (node (lf 720662262378037388) (lf 1035944469373550616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14027448523) (lf 126456723505254) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107241) (lf 1053958868151468108) (lf 132507192107241) (lf 132507192107241)) (node (lf 11544002571) (lf 7453250294686092181516) (lf 11544002571) (lf 11544002571))) (node (node (lf 30239724216359) (lf 119857237147702) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232775720983) (lf 1144050656337707128) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 1144034160575987798) (lf 2089087) (lf 2089087)) (node (lf 126450682740747) (lf 7969885240535582031904) (lf 126450682740747) (lf 126450682740747)))) (node (node (node (lf 1138699) (lf 1144034160575987723) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 11543314472) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315920) (lf 131954281152584) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490121) (lf 12349177868) (lf 3490121) (lf 3490121))) (node (node (lf 1677893637) (lf 11543511064) (lf 1677893637) (lf 1677893637)) (node (lf 116561454579844) (lf 128649974693928) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411765419) (lf 981901273039798344) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 12752191550) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 6711672856) (lf 10805829783) (lf 10805829783)) (node (lf 62127843418129) (lf 116559775957068) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 128649974775884) (lf 811091) (lf 811091)) (node (lf 128653330300939) (lf 6125057704176870785044) (lf 128653330300939) (lf 128653330300939))) (node (node (lf 96218878664867) (lf 128655746629738) (lf 96218878664867) (lf 96218878664867)) (node (lf 53332287348761) (lf 6711476278) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 1117021358502264918) (lf 3318163) (lf 3318163)) (node (lf 126456722931723) (lf 8191264186018032074788) (lf 126456722931723) (lf 126456722931723)))) (node (node (node (lf 774704907479523466) (lf 131948912345099) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11946770586) (lf 5771804712) (lf 11946770586) (lf 11946770586)) (node (lf 15772442787) (lf 1035944475413495892) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 118757188632596) (lf 3359063) (lf 3359063))) (node (node (lf 84023517546408279781031942) (lf 12885491736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933703852101) (lf 131948912345128) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574799) (lf 119853210615880) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506559) (lf 118760409858116) (lf 3506559) (lf 3506559))) (node (node (lf 106113677893777) (lf 11544002600) (lf 106113677893777) (lf 106113677893777)) (node (lf 5704933395) (lf 1117009267364134996) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 116554675699796) (lf 2007253) (lf 2007253)) (node (lf 131948911853575) (lf 7969714098252183502870) (lf 131948911853575) (lf 131948911853575))) (node (node (lf 130303739076749) (lf 119857237147724) (lf 130303739076749) (lf 130303739076749)) (node (lf 16644776148) (lf 116554004594742) (lf 16644776148) (lf 16644776148)) (node (lf 3326223) (lf 9150621008329054142554) (lf 3326223) (lf 3326223)) (node (lf 136347495497735) (lf 8781587019075087368230) (lf 136347495497735) (lf 136347495497735))))) (node (node (node (node (lf 1204363) (lf 1035944471588290644) (lf 127557845844056) (lf 1204363)) (node (lf 11745452199) (lf 136349911810134) (lf 11745452199) (lf 11745452199)) (node (lf 990912328639266970) (lf 126450683084854) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 1117024657037197408) (lf 3309867) (lf 3309867))) (node (node (lf 2214731789) (lf 10469425176) (lf 2214731789) (lf 2214731789)) (node (lf 106115624206496) (lf 6443040808) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608413863) (lf 12885721184) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 108862389141536) (lf 3424613) (lf 3424613))) (node (node (lf 14698111123) (lf 116553870311448) (lf 14698111123) (lf 14698111123)) (node (lf 1495239061920104460) (lf 126455380754486) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762366017742) (lf 1144040757645852744) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 9060483096) (lf 6272586616372495335436) (lf 9060483096) (lf 9060483096))) (node (node (lf 1351717) (lf 119858311430234) (lf 1351717) (lf 1351717)) (node (lf 121510330785989) (lf 136350985551968) (lf 121510330785989) (lf 121510330785989)) (node (lf 25233924184) (lf 1144030862041186388) (lf 25233924184) (lf 25233924184)) (node (lf 12885344267) (lf 8781587010278994346006) (lf 12885344267) (lf 12885344267)))) (node (node (node (lf 13221601413) (lf 131950455947350) (lf 8191291228506517274698) (lf 13221601413)) (node (lf 132503030833297) (lf 136349911810148) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202699612367) (lf 1144042956669141046) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 9372026982006338224234) (lf 3309887) (lf 3309887))) (node (node (lf 5570224147) (lf 119852807553048) (lf 5570224147) (lf 5570224147)) (node (lf 15235375299) (lf 116554004594728) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 1144050657679884408) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375473) (lf 114360350015526) (lf 3375473) (lf 3375473))) (node (node (lf 990879889489035404) (lf 6443155480) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893198023) (lf 139650863038590) (lf 13893198023) (lf 13893198023)) (node (lf 132507191877809) (lf 6443155532) (lf 132507191877809) (lf 132507191877809)) (node (lf 12886179851) (lf 882806691430170636) (lf 12886179851) (lf 12886179851))) (node (node (lf 88859811084653856798556166) (lf 128653330300982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232641372183) (lf 119859653066806) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 131948912312406) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 136348502523958) (lf 7305703376888051138596) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 614411) (lf 126452897726560) (lf 614411) (lf 614411)) (node (lf 1573049) (lf 119858310889512) (lf 1573049) (lf 1573049)) (node (lf 1585320401054597152) (lf 12885606476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440973) (lf 118756651761676) (lf 3440973) (lf 3440973))) (node (node (lf 85771907383428) (lf 136350985551896) (lf 85771907383428) (lf 85771907383428)) (node (lf 56630687899719) (lf 119853210615848) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062978719843958954) (lf 1053958868151468104) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3449251) (lf 13960151120) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 139646433230872) (lf 12819095707) (lf 12819095707)) (node (lf 101553310987325458780586000) (lf 11543543884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 128649974808652) (lf 2023669) (lf 2023669)) (node (lf 9060139048) (lf 7969732111551181389844) (lf 9060139048) (lf 9060139048))) (node (node (lf 15772000427) (lf 116558702215240) (lf 15772000427) (lf 15772000427)) (node (lf 53332287332425) (lf 136347495497782) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 119853479100506) (lf 3514795) (lf 3514795)) (node (lf 136352327729163) (lf 1044949473765752868) (lf 136352327729163) (lf 136352327729163)))) (node (node (node (lf 1187979) (lf 1053968763756265483) (lf 1187979) (lf 1187979)) (node (lf 1432213954964602910) (lf 126450682740776) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1603336999258325028) (lf 1144030866470584404) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539287) (lf 91269531746326) (lf 3539287) (lf 3539287))) (node (node (lf 10604437638) (lf 12885688344) (lf 10604437638) (lf 10604437638)) (node (lf 58829979623499) (lf 1080990361923141672) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361574202983892762670) (lf 1080983764853276744) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 10469179403) (lf 118760544075846) (lf 10469179403) (lf 10469179403))) (node (node (lf 105563922088080) (lf 10469605416) (lf 105563922088080) (lf 105563922088080)) (node (lf 14698586323) (lf 11543543894) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 981901273442500692) (lf 8121147479) (lf 8121147479)) (node (lf 11543830582) (lf 7305658333195195957270) (lf 11543830582) (lf 11543830582))) (node (node (lf 1062944631225090188) (lf 128653330301004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 1053958868151468086) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 9371999951612480929882) (lf 3424537) (lf 3424537)) (node (lf 9060401228) (lf 8191264192615101841456) (lf 9060401228) (lf 9060401228))))) (node (node (node (node (lf 1597587) (lf 1117009263874179083) (lf 7674755369545411149892) (lf 1597587)) (node (lf 16040452263) (lf 1053962170041974874) (lf 16040452263) (lf 16040452263)) (node (lf 14832803997) (lf 139646433230902) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 1144040757645852772) (lf 3391797) (lf 3391797))) (node (node (lf 5436088337) (lf 10469687320) (lf 5436088337) (lf 5436088337)) (node (lf 5033730115) (lf 136347495497768) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 136352327729248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 15570567200) (lf 3359079) (lf 3359079))) (node (node (lf 121506840682651) (lf 6711509016) (lf 121506840682651) (lf 121506840682651)) (node (lf 5436465227) (lf 139649520484406) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762097385646) (lf 1117024657037197384) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 131950455947288) (lf 7674539165976971395084) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 94569074278532) (lf 128654404452458) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307415701) (lf 136350985551972) (lf 119311307415701) (lf 119311307415701)) (node (lf 136904835801273) (lf 9150639019429028773972) (lf 136904835801273) (lf 136904835801273)) (node (lf 9060401206) (lf 7453250302382673575962) (lf 9060401206) (lf 9060401206)))) (node (node (node (lf 882795696851353733) (lf 119853210615819) (lf 1044957173300052048) (lf 882795696851353733)) (node (lf 1080969475564880016) (lf 1080992563899269226) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 139652943790238) (lf 12885524552) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195205) (lf 16443375696) (lf 3195205) (lf 3195205))) (node (node (lf 10403111059) (lf 131948911853592) (lf 10403111059) (lf 10403111059)) (node (lf 55530505183301) (lf 1053958868151468072) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 6443073608) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 12349423658) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 131948912230424) (lf 6375612447) (lf 6375612447)) (node (lf 16040714439) (lf 119858310889544) (lf 16040714439) (lf 16040714439)) (node (lf 132506789224625) (lf 136347495612492) (lf 132506789224625) (lf 132506789224625)) (node (lf 116558702633044) (lf 8191246158425383026700) (lf 116558702633044) (lf 116558702633044))) (node (node (lf 126455045701766) (lf 12886179912) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511405016791359471638) (lf 131954281152566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243271902) (lf 131948912345174) (lf 140204243271902) (lf 140204243271902)) (node (lf 12885491723) (lf 972878685588357156) (lf 12885491723) (lf 12885491723)))) (node (node (node (lf 1663115) (lf 131950455947360) (lf 1663115) (lf 1663115)) (node (lf 16644571321) (lf 128654404042792) (lf 16644571321) (lf 16644571321)) (node (lf 6778806339) (lf 126456722931788) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 87970862596116) (lf 3244369) (lf 3244369))) (node (node (lf 1237015) (lf 116553870131224) (lf 1237015) (lf 1237015)) (node (lf 113263053914246) (lf 1144034160575987752) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177901) (lf 119852807929928) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 15973417070) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 136347495727128) (lf 14966841503) (lf 14966841503)) (node (lf 131955422773392) (lf 139649520484428) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023651) (lf 1117019159478976588) (lf 2023651) (lf 2023651)) (node (lf 5100601351) (lf 936849887495585812) (lf 5100601351) (lf 5100601351))) (node (node (lf 97318390292621) (lf 10469802056) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972287513) (lf 119852807847990) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 1117012562409160794) (lf 3195149) (lf 3195149)) (node (lf 9328836680) (lf 972878685722574886) (lf 9328836680) (lf 9328836680)))) (node (node (node (lf 1695889) (lf 1144040757645852683) (lf 1695889) (lf 1695889)) (node (lf 17114341567) (lf 12885491752) (lf 17114341567) (lf 17114341567)) (node (lf 56631493189671) (lf 126456722931798) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 108861718052886) (lf 3473755) (lf 3473755))) (node (node (lf 48930482233365) (lf 136352327729176) (lf 48930482233365) (lf 48930482233365)) (node (lf 129207314768067) (lf 1117021358502264872) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 126450683084872) (lf 132507192090799) (lf 132507192090799)) (node (lf 9060139032) (lf 118760812511306) (lf 9060139032) (lf 9060139032))) (node (node (lf 2886000675) (lf 10469769256) (lf 2886000675) (lf 2886000675)) (node (lf 14698569875) (lf 136350985551958) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 9150566961834990714964) (lf 8523800631) (lf 8523800631)) (node (lf 11543347211) (lf 936849887629803542) (lf 11543347211) (lf 11543347211))) (node (node (lf 3288719399) (lf 116558702231636) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275530) (lf 6443155510) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 126450683117664) (lf 3211553) (lf 3211553)) (node (lf 126450682920971) (lf 127556101013566) (lf 126450682920971) (lf 126450682920971)))))) (node (node (node (node (node (lf 1138821) (lf 139646433067019) (lf 999907981276201030) (lf 1138821)) (node (lf 7449468971) (lf 1117009266290393172) (lf 7449468971) (lf 7449468971)) (node (lf 122610379350171) (lf 119853210615862) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 1053968763756265568) (lf 3309863) (lf 3309863))) (node (node (lf 1433735) (lf 1144042956669141003) (lf 1433735) (lf 1433735)) (node (lf 1144019871287591070) (lf 128655746220072) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407277777123) (lf 119859653115994) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408225) (lf 12349292570) (lf 3408225) (lf 3408225))) (node (node (lf 1270031589404983306) (lf 6443040792) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8634058124478159274122) (lf 11543314486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485287) (lf 128649974808648) (lf 140203773485287) (lf 140203773485287)) (node (lf 9060319256) (lf 130855843250256) (lf 9060319256) (lf 9060319256))) (node (node (lf 15235063971) (lf 139648446742568) (lf 15235063971) (lf 15235063971)) (node (lf 1531272257522516036) (lf 1053962171115716698) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 1080980466318442580) (lf 16712130791) (lf 16712130791)) (node (lf 11543543819) (lf 8191210135125922136086) (lf 11543543819) (lf 11543543819)))) (node (node (node (lf 2483134469) (lf 6443155467) (lf 1044953873959813188) (lf 2483134469)) (node (lf 1369121227842846736) (lf 126454307012704) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332690001999) (lf 139646433263670) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359031) (lf 1144046255204073572) (lf 3359031) (lf 3359031))) (node (node (lf 11879587985) (lf 136349911810072) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 6443073576) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880550) (lf 139650862661732) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391851) (lf 114360215797796) (lf 3391851) (lf 3391851))) (node (node (lf 121506840682645) (lf 116554004594712) (lf 121506840682645) (lf 121506840682645)) (node (lf 6375989319) (lf 119859653738586) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 116554675683404) (lf 202317723713584) (lf 202317723713584)) (node (lf 139647037456408) (lf 1044925282898968588) (lf 139647037456408) (lf 139647037456408))) (node (node (lf 1368103) (lf 10469572662) (lf 1368103) (lf 1368103)) (node (lf 9003002017000365523092) (lf 1117021361992040554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 1035947767908483158) (lf 2007277) (lf 2007277)) (node (lf 9328918582) (lf 7969732118148251156512) (lf 9328918582) (lf 9328918582)))) (node (node (node (lf 1237127) (lf 1053962166686400523) (lf 1237127) (lf 1237127)) (node (lf 417829) (lf 1144050655263965304) (lf 417829) (lf 417829)) (node (lf 53332690018337) (lf 12885721160) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 134704671424600) (lf 3260743) (lf 3260743))) (node (node (lf 1220629) (lf 11543347224) (lf 1220629) (lf 1220629)) (node (lf 14228693186) (lf 6443155496) (lf 14228693186) (lf 14228693186)) (node (lf 130307900137643) (lf 136347495530568) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473779) (lf 114361021104176) (lf 3473779) (lf 3473779))) (node (node (lf 6375596055) (lf 1080983764853276696) (lf 6375596055) (lf 6375596055)) (node (lf 53331750395977) (lf 131952938975304) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 1080983764853276748) (lf 974947) (lf 974947)) (node (lf 10469769227) (lf 7969669061156398088212) (lf 10469769227) (lf 10469769227))) (node (node (lf 162730942472228) (lf 12886179936) (lf 162730942472228) (lf 162730942472228)) (node (lf 48934106603545) (lf 5771952182) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 1117019159478976598) (lf 3195139) (lf 3195139)) (node (lf 119859653066763) (lf 7969876235535350530084) (lf 119859653066763) (lf 119859653066763)))) (node (node (node (lf 95118293049477) (lf 139646433230859) (lf 95118293049477) (lf 95118293049477)) (node (lf 12752142506) (lf 4832280616) (lf 12752142506) (lf 12752142506)) (node (lf 15504007363) (lf 981901279884951636) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 107762072190996) (lf 3473749) (lf 3473749))) (node (node (lf 47832447000599) (lf 131948911968280) (lf 47832447000599) (lf 47832447000599)) (node (lf 44535120453701) (lf 139646433230888) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 131948912230472) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408255) (lf 108864805060676) (lf 3408255) (lf 3408255))) (node (node (lf 10625756950164884619280) (lf 1144042956669141016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5839167571) (lf 1035944474071318612) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1117024657037197388) (lf 1728691) (lf 1728691)) (node (lf 9060483112) (lf 7010456384819777716246) (lf 9060483112) (lf 9060483112))) (node (node (lf 97318390243469) (lf 139648446742600) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 131948912148534) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 1117012562409193562) (lf 3244303) (lf 3244303)) (node (lf 126450682888203) (lf 8191246172719034187814) (lf 126450682888203) (lf 126450682888203))))) (node (node (node (node (lf 1204359) (lf 981901273039798283) (lf 999913478834339920) (lf 1204359)) (node (lf 11879702695) (lf 10469802070) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253867210) (lf 1117012562409111606) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522857) (lf 1080992560946430048) (lf 3522857) (lf 3522857))) (node (node (lf 1695919) (lf 1144050654123114616) (lf 1695919) (lf 1695919)) (node (lf 106115288670369) (lf 5100863528) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 1080983770222166106) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 91270202834976) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 131948912115736) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388872717) (lf 119858310889526) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 1053968763756265544) (lf 140203773485231) (lf 140203773485231)) (node (lf 9328836632) (lf 15571075166) (lf 9328836632) (lf 9328836632))) (node (node (lf 12013887651) (lf 11544002636) (lf 12013887651) (lf 12013887651)) (node (lf 121510599237843) (lf 11543543904) (lf 121510599237843) (lf 121510599237843)) (node (lf 206716307161176) (lf 1053958868151599188) (lf 206716307161176) (lf 206716307161176)) (node (lf 136350985551883) (lf 7969930271034297679894) (lf 136350985551883) (lf 136350985551883)))) (node (node (node (lf 4630814725) (lf 126453166162006) (lf 8191291226307494019142) (lf 4630814725)) (node (lf 132504104607919) (lf 126454307012708) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 1144040757645852726) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162431) (lf 9150666050922397696102) (lf 3162431) (lf 3162431))) (node (node (lf 1543675923) (lf 4832165912) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 131948912148520) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 1117021363334217834) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 12349390886) (lf 3244399) (lf 3244399))) (node (node (lf 990879889489084564) (lf 1053958868151468056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027448519) (lf 128655746760810) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107185) (lf 1117009263874179148) (lf 132507192107185) (lf 132507192107185)) (node (lf 10470088758) (lf 7674611223571009454092) (lf 10470088758) (lf 10470088758))) (node (node (lf 56628003282983) (lf 10469769270) (lf 56628003282983) (lf 56628003282983)) (node (lf 48934106488855) (lf 12885491766) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 6711672918) (lf 69826438225983) (lf 69826438225983)) (node (lf 126453166161974) (lf 7969903254934091546656) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 106507) (lf 6711672839) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 11543347240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 136352327729224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195211) (lf 107761535320076) (lf 3195211) (lf 3195211))) (node (node (lf 5704458261) (lf 11543543832) (lf 5704458261) (lf 5704458261)) (node (lf 14228693124) (lf 131948912230440) (lf 14228693124) (lf 14228693124)) (node (lf 1071986469458690250) (lf 116554675683400) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375481) (lf 13154844740) (lf 3375481) (lf 3375481))) (node (node (lf 12819112095) (lf 126450683084824) (lf 12819112095) (lf 12819112095)) (node (lf 62128917192777) (lf 11543429196) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 136347495694412) (lf 811059) (lf 811059)) (node (lf 136349911810059) (lf 7231862348601457147924) (lf 136349911810059) (lf 136349911810059))) (node (node (lf 11745468587) (lf 136352328024184) (lf 11745468587) (lf 11745468587)) (node (lf 66526426882121) (lf 126450682888246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 1117024657037197398) (lf 3326211) (lf 3326211)) (node (lf 128655746220039) (lf 1044946175230820388) (lf 128655746220039) (lf 128655746220039)))) (node (node (node (lf 774704907278172292) (lf 136348770959460) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564735) (lf 119852807667752) (lf 1564735) (lf 1564735)) (node (lf 1053968771877191842) (lf 1053958873923010644) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408215) (lf 15570468884) (lf 3408215) (lf 3408215))) (node (node (lf 86871553228934) (lf 116561118134296) (lf 86871553228934) (lf 86871553228934)) (node (lf 12101460473106039095364) (lf 136347495727144) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324327) (lf 119853479051336) (lf 69826438324327) (lf 69826438324327)) (node (lf 10470088715) (lf 122058944790596) (lf 10470088715) (lf 10470088715))) (node (node (lf 88521290514576) (lf 10469425192) (lf 88521290514576) (lf 88521290514576)) (node (lf 6107619411) (lf 1144030865128407124) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 116554944135252) (lf 2023543) (lf 2023543)) (node (lf 131950724382760) (lf 7969732112650693017622) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 792728653582860428) (lf 10469769292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16644776148) (lf 116554675683382) (lf 16644776148) (lf 16644776148)) (node (lf 3162391) (lf 9371981937213971415130) (lf 3162391) (lf 3162391)) (node (lf 136348502523976) (lf 8191327237512327004198) (lf 136348502523976) (lf 136348502523976))))) (node (node (node (node (lf 1335435) (lf 1035944469373550603) (lf 127558248497246) (lf 1335435)) (node (lf 12819226795) (lf 119857237196890) (lf 12819226795) (lf 12819226795)) (node (lf 999919527894007962) (lf 128649974775862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 1144046255204073568) (lf 3178801) (lf 3178801))) (node (node (lf 3288473613) (lf 12886179864) (lf 3288473613) (lf 3288473613)) (node (lf 106115221553312) (lf 6711476264) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394310) (lf 126456722931808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 114359947362336) (lf 3457381) (lf 3457381))) (node (node (lf 8043492070650799079562) (lf 5771984920) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1495237412451287052) (lf 128654404042806) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762366017710) (lf 1080992560946430024) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 6442647563) (lf 7231817308207136849932) (lf 6442647563) (lf 6442647563))) (node (node (lf 6778298403) (lf 11544002656) (lf 6778298403) (lf 6778298403)) (node (lf 117112149942421) (lf 139649520484448) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 9150621005030519259220) (lf 136905775456473) (lf 136905775456473)) (node (lf 9060286518) (lf 8191327228716233981974) (lf 9060286518) (lf 9060286518)))) (node (node (node (lf 11074183301) (lf 136348502523990) (lf 8191327257303536304202) (lf 11074183301)) (node (lf 132504104607889) (lf 139648446742628) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202699612319) (lf 1117024657037197366) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 9372063010803357253738) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 6442778648) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 981901273039798312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 116553870311496) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408241) (lf 118758396592166) (lf 3408241) (lf 3408241))) (node (node (lf 2214846491) (lf 6711590936) (lf 2214846491) (lf 2214846491)) (node (lf 14966972619) (lf 11543347272) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856721) (lf 126450683002956) (lf 132507057856721) (lf 132507057856721)) (node (lf 10469572619) (lf 909828289194442764) (lf 10469572619) (lf 10469572619))) (node (node (lf 88859811120685952352403462) (lf 131951865233462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426780905495) (lf 12885688374) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388959) (lf 136347495694422) (lf 140204310388959) (lf 140204310388959)) (node (lf 139647037456438) (lf 855785095276511268) (lf 139647037456438) (lf 139647037456438)))) (node (node (node (lf 1155211) (lf 126450683084811) (lf 1155211) (lf 1155211)) (node (lf 16644571321) (lf 11543511080) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 119859653066828) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 122055186694156) (lf 3457357) (lf 3457357))) (node (node (lf 116558702747794) (lf 139649520484376) (lf 116558702747794) (lf 116558702747794)) (node (lf 98530627489893313900199942) (lf 1035947767908483112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 1080980466318344264) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3473785) (lf 14497022040) (lf 3473785) (lf 3473785))) (node (node (lf 14966579355) (lf 126450683117592) (lf 14966579355) (lf 14966579355)) (node (lf 101553901283135817486237712) (lf 126455380754508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 131948912345164) (lf 2007267) (lf 2007267)) (node (lf 3624206347) (lf 1044925283435839508) (lf 3624206347) (lf 3624206347))) (node (node (lf 15771984035) (lf 10469687368) (lf 15771984035) (lf 15771984035)) (node (lf 66526963769429) (lf 139646433034294) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 1035947767908532314) (lf 3547567) (lf 3547567)) (node (lf 139650862661643) (lf 8191327236412815376420) (lf 139650862661643) (lf 139650862661643)))) (node (node (node (lf 1187975) (lf 1080990361923141643) (lf 1187975) (lf 1187975)) (node (lf 11732696719070564040734) (lf 128649974431784) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1603336999258325028) (lf 119859653066838) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 96767089967126) (lf 3359067) (lf 3359067))) (node (node (lf 18143619768341) (lf 12885721112) (lf 18143619768341) (lf 18143619768341)) (node (lf 99740291233317385788735498) (lf 1117019159478976552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 1117012562409111624) (lf 132507192090855) (lf 132507192090855)) (node (lf 9060024344) (lf 122059079008326) (lf 9060024344) (lf 9060024344))) (node (node (lf 105563922071696) (lf 116558702215208) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295916739) (lf 126455380754518) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 981901273710936148) (lf 8121147447) (lf 8121147447)) (node (lf 11543166987) (lf 7969759134248457289750) (lf 11543166987) (lf 11543166987))) (node (node (lf 1062946280693858444) (lf 131951865233484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909905995) (lf 1117009263874179126) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 9150666044325327929434) (lf 3522841) (lf 3522841)) (node (lf 119852807847947) (lf 1044949474571059248) (lf 119852807847947) (lf 119852807847947))))) (node (node (node (node (lf 1597603) (lf 1144030862645379156) (lf 7969930296323065118788) (lf 1597603)) (node (lf 16040583343) (lf 1080983767806247002) (lf 16040583343) (lf 16040583343)) (node (lf 121510666338460) (lf 126450683117622) (lf 121510666338460) (lf 121510666338460)) (node (lf 3424565) (lf 1080992560946430052) (lf 3424565) (lf 3424565))) (node (node (lf 5436219409) (lf 119857237147672) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 139646433034280) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 139650862661728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 91270471270436) (lf 3408231) (lf 3408231))) (node (node (lf 86322065875085) (lf 126450682920984) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436465223) (lf 12886310984) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 1144046255204073544) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 136347495104519) (lf 6272613637970259607564) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 11544076450) (lf 131952939335792) (lf 11544076450) (lf 11544076450)) (node (lf 121510330671253) (lf 139649520484452) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933528) (lf 9371999948313946046548) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 119855827861558) (lf 7674611231267590848538) (lf 119855827861558) (lf 119855827861558)))) (node (node (node (lf 1105927) (lf 119853479051275) (lf 8781650092559614853200) (lf 1105927)) (node (lf 1466419) (lf 1117021360918298730) (lf 1466419) (lf 1466419)) (node (lf 1144036915530023070) (lf 116561118134344) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342661) (lf 16443441240) (lf 3342661) (lf 3342661))) (node (node (lf 12013723795) (lf 136347495235608) (lf 12013723795) (lf 12013723795)) (node (lf 55531042054213) (lf 1080980466318344232) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164155175485482) (lf 6711509064) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506545) (lf 118758665027626) (lf 3506545) (lf 3506545))) (node (node (lf 2080595991) (lf 136347495612440) (lf 2080595991) (lf 2080595991)) (node (lf 16040845519) (lf 11543511112) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919587536) (lf 139646433149004) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 116558702215179) (lf 7674755338759085572108) (lf 116558702215179) (lf 116558702215179))) (node (node (lf 126455515504774) (lf 12886179916) (lf 126455515504774) (lf 126455515504774)) (node (lf 1777753) (lf 136352327729206) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 136347495727190) (lf 140204243271870) (lf 140204243271870)) (node (lf 12885524491) (lf 999900283352629284) (lf 12885524491) (lf 12885524491)))) (node (node (node (lf 1155085) (lf 136348502524000) (lf 1155085) (lf 1155085)) (node (lf 12819259563) (lf 131952938975272) (lf 12819259563) (lf 12819259563)) (node (lf 6778806307) (lf 128655746220108) (lf 6778806307) (lf 6778806307)) (node (lf 3342673) (lf 90169885884436) (lf 3342673) (lf 3342673))) (node (node (lf 30238247673875) (lf 5771804696) (lf 30238247673875) (lf 30238247673875)) (node (lf 1035941177349128326) (lf 126450683084840) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957302050988) (lf 6443155528) (lf 131957302050988) (lf 131957302050988)) (node (lf 3219847) (lf 114361960628286) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 139646433263640) (lf 1318945) (lf 1318945)) (node (lf 131955422773392) (lf 116559775973460) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023635) (lf 1144040757645852748) (lf 2023635) (lf 2023635)) (node (lf 5100601355) (lf 972878684514615316) (lf 5100601355) (lf 5100601355))) (node (node (lf 130304007577771) (lf 126454307012680) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426865689) (lf 6443073590) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 1144034160576036954) (lf 3260685) (lf 3260685)) (node (lf 119855827861576) (lf 999900283486847014) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 1302667) (lf 1080992560946429963) (lf 1302667) (lf 1302667)) (node (lf 140200686117039) (lf 12885524520) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 128655746220118) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 114359276273686) (lf 3490139) (lf 3490139))) (node (node (lf 10330573015638421454868) (lf 5100863512) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 981897982089117834) (lf 1144042956669141032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735783) (lf 128649974775880) (lf 140203907735783) (lf 140203907735783)) (node (lf 12885098503) (lf 15570911306) (lf 12885098503) (lf 12885098503))) (node (node (lf 6644097059) (lf 10469802024) (lf 6644097059) (lf 6644097059)) (node (lf 981901281160872082) (lf 139649520484438) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 9371927890719907987540) (lf 7986798679) (lf 7986798679)) (node (lf 116559775957003) (lf 972878684648833046) (lf 116559775957003) (lf 116559775957003))) (node (node (lf 4228259887) (lf 116558702346324) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275482) (lf 6711590966) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 128649974808672) (lf 3277089) (lf 3277089)) (node (lf 128649974611979) (lf 909834889216999492) (lf 128649974611979) (lf 128649974611979)))))))
set_option maxRecDepth 524288 in
private def p26791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a890c01f0341447e29b85aaa23b007c16550dd8ad616aa86dc21f0a3943560f685aa834741cc0d142df867a0b7a83fc5bb043e0a1a83dc6730d8d1b9633b83fc8dc302a40b742ab825216aa154c2ab055215a236fc68d08991b7606c86d5883a04c2366c097004e1b12365c0a906b5186601881250c311b2686e86308d8b013c86a46bd809e436a0d2c043034904de04a81368d67107483f46b1806e41ea074c13901d1067601b819c8367010c0d942d9808a0b62030c04f00c10b5e02282d685b7011416d41b7808606da0dac043036903ae02080ea80c7013c03146a186960c4217bc05505ed1a5636a86c48d1f1b5435046718daa19c22fac6d50be9194e36a86948c731b8432945c98d9a17222f1c6dd0bc5189631c86248c1f18e430745f78c7217da346c68f0d1919fe347867e8ce71a3c33946698d1e19a232cc68f0cb11936347864c8d571af435546a38d7a1a8a32bc6bd0cad192e35e864a8d2f1af434b45cf8dca173a352c6e50d491a76372869c8c6f18dc359463f8c6e18fa340c6b10d0117fe35885fe8b8f1b7c2e3463d8dbe18f22a9c6cb0aa51b1e36485528d831b1c2a945cf8d82154a001c5cf0005172e2e580028b93172400145c78b8e000a0dcc0490371424e02d9092a0bf012c82f42ff80ba0bfa037c05700dd01ae02b806a86030174180430580ba0c120dec049037906ee02481ba837f01240df41d980b607622cfc56b0b3d0e8e2b683a281eb011c07a406d80ae01b2079c04701e503c602380f0875315b41d443a58ada0e921d0c56d07410e9e2b683a68b4315ac2d045a38ad6168a825c0592095045e02c811685c3012c17042e380960b8a315c5870c5541c61569070838301240e0511b88d6008230cc0a100d3015c03440ef808e053407746118c32184288cc53106c10b9602582e4a22f136c0f9511589f2170a889c0a906b944462148b7081d302bc07b80e8a21f066482c510d8432147a2f4c33b094101ce2f48072a21702ac884c3310121193e32186df0c9d0c0e02e8302a20f08d40485105814e05ba183c05d060d2bd657a8afb09de2c0a881c07d0479436686c8060a20314c424e45ed8bda01ca87fc39d07d543f61ce83f28bc7178c03941a5834a06d2361c6e10d86154a865c53d047918ce35886328d07000c03990cb0b8d18563418614820f050402881068c6b060c0f945f9816e180a083c273020e18d434185f8a1b3436403950fb806607840c1819c8bcb179403950f9842614fa87bc36f08460ffa87ac4231c0943ce1b483868397014c0e5465f8cbe18dc2f041b9841e06e2306c6bd0c1942fe1b483df217d17562ea8668a1e30d8c22750ef8ae21642876c6e70cf31b8433c46d38daa1b4a2f5c5eb00e543ae339868f0dd9198e3708662a1d315ec21485b48dc71b9437190bca1cf0ccc04850e5867e10fa301c04702b203ba2f3c6cd0c0503b602080730bce03b2871c0a902e9177636f85dca1c3413c34850df88e6181e2a986070d21437636f8610a1af010c86b4137826e436e039806321b3178c36e85da8c8b1b3432250d782fa06d286ac061044e177430cc6df0c31434e02e832d012117c636685f0a1a322f427288c08bcf17c436685e68bdf1b742f750cf8436433602481b88c8306646d745fb8bf61b7432050cb8dbe1792861c09b02ca01cc86185faa19301e411c46078dca1b022e6c5cd0c0d431e37386a78dc21a9a0d2c60700e617342f5419f833e002c0d250c5844e01cc30b90c38dba178a860c049043606040dc46bb8dd6149c2e9c5d30d75414e2b890528c5b13fc2df45d78bae18b20c6c18b031a15a285fc3890cd2164c2eac5d50db117662ec86e2a17b15c42da50bb8da21876370861c8bb317643678592a17315fc16a83b8a16f023c220462b8ad618aa85ac5710b2542ce8398020a16319941c450af8afa16d2313c6e50c4d42b622690ab8cc61b8434350a986d20e22853c0e704a1429612081b1049d1b1636285528ccb1b5433250a38b0a16fa850c3d11d01427e33086778dca19da84ec6770dca1b3a315c4a30b3d17462e8862b04a1426e2a9867b0daa1b1284cc6610cdb1b94336509784d209ac12181d88c3f1b5430f422f846e08bc0485095803600742375093832208640ec50918b060f34847c0e7077542362d885250dc61b9435a508b8b1e11341b1c6d30daa1a221acc35900fa0d8a844c3c3210f0d9c1c35085801200741645083830a060c136508184fa09a283fc17102de053c1485061855a418283ec05d066a0ab4183507b81aa006c0d0422983fe08a413a86170c5f1b74317507980fa02340b7507785d63be216ec04b05b9124e24484930ad141d60418089004141ce0c281870ad141c6025833505b941be2c28438a0db16741f9506b8a7e15141099069867e02420bbc151087505c60bb807902e116962b585a4a0cf15ac2c285a2a0cb12b425485870b4512962c285890949418e109851ca0c3017419a82fe887b05440b742df80960a9416f4439887a023421c505f865e0b7282ec57707ca164a82dc2f5097541662c8847320af1b44349c6e10d25415617a8402a0a716442d990518d9e413e37286e2a09b15d41e98592a097031408b504987c216521bcc37706f200820e0c189042a0702823c42306de0ff2821c3c9068e410a822c349069e353a821c2d505dd) (q (ReplayFast.packedGroup 6 0x19ac34b862508ee48f62a7824aa4770afc91cc45b08e148de15e8470a17748dc34b84730a8e153c2c890bb049548de31086d70496152c2c851b5829e46d2919c425246615342a49235896e431c2d85233884a45dc91352318332092c31086230d2e19a4239854d071148be1ea922d857e467a1c1c54d070611da915c45908e20c44914c6590d3146a622d91a9096d489e21283fca44b116c34886a5096d488e2718461096d44c602e805b226148861108526a43f194c35c462d8b1218b290ec41b0261486e1a48524a433017402c841b0825485e2c385a0a42b039c7c05213868e0aec8105211a09e16ca89fc4d9227d483e16086c7241b19a41c3520b81b204ca904c6690d8d481e27085b2a40b13842df520380ae001c02d801723cd48062bb9058a3ff1a5c31051fd80ae016c11991e4a3f716a40f951f988b611ca8fbc2f5096d47d617a83fca3e70f6485451f180ba016420c91eaa14f160c85351ef86ce0f1c1c451ed85ea12f236ec057002a001c02c86dd025947ae1ba8414a3d316a40984487890e15a28f3c1a103e9479626e81f2a3c7001c00b81a08db71b6c2c8513f80ba016c89f51e18aee47822e8c5d10dd1478612885930db7175c36d51df884a0ffa8eec6950dd1476e1108528a3b3020403a823a957700d4035419195762a8415e8a90831f063c0c885688c9f15a40c8826c85ef411c1e584230cf21a1c22742db80a607ec2f5429f864a0a7c16d864f05ed40de055835e8897111c2258f029f6300c48ec4faf9f6240dc2248fae9f6311142258fb0a3b3028c0ee806aa3af15e42d951d5814e474e0a78090a3a3029c8e7c1510121473619e82e2a39708340ec823b09b2133a371c6e30d9d47261b483fea38f415c2c851c588b611da8e1d1b501220164136501d857a0bd480e516da2da12e28e0c527237f174c36b51bda1da0ffa8ddc2550b4546e619e85bca36f00dc06c51b580b6085c04851b380d613741af4173825205ca308c03b0341054e0fd82270c22072a05ec153017a03c28d5c335235546c613781c904cd45de33f86ed0cfa1aac27284b722d7151c2d850df83d6028c035487d90ae10a43308879a09e16c243bc0db078210a442b826f0cc60a4c343815f089d21d622c847290af0d9c1e08388908b121434e869081b70d9c06d482d88b2437a3f3c3c1085243a43e6c44f0e971a3437640db878243a41c486650dd1035e06d800901ad1c6e38d874a8f5b13942d9478984de43a238dc789108a1f3443e805100aa215c212918d0cf619c4416871b06de42443d647898fce21e420d856b0f1216aa3fec217050d1e268b588770f9a21f402a80530f12136c43a87fd22fa1ab432c9176a35f0dd41d0516b88361f9c43c856b22d546b626c85aaa3570ab417251a988e2194c35451a789b616aa167c03905950b1e163800d059d469632b8316a347109422751a188320dd41d1519f8cc61a4c238854d070d46761ba83a6a3370444099519989c216c28cbc6390d0d464e8c9917ca32b075413647e78fce215a8bec4e50975205e2ad85aa8fcf1f9c02a804f102e1b4431c83150ff9205e3e6887d22fa205c1eb90b4a3271a94328518f8cc610a48c8517d8fce1f3443e918f06ea45f4422882d0cf210941e591918d0e11328c7c74b0fce1f3443e8571083a1c6c1f285930db21a342268421084a461442247e78fce0d1c3fe518d884a10028bec05100aa0d941ba917ca317014402a8fa506d242c6858867a8cb718f432d51898da2164a8c3c41b230b0444208518386ea103a8c0c05500a612ea883c22d220d45fe2aa85aaa2fb100c42251798a0a02428b5d16b0b551f363e68856a2ef0154027831506921f9a8afc233052921a60ea84d08f9b1f34356865900aa013c8bb87fc8f9b21a443a915f00aa014c25d84e10f9a16fa434d17910d21f342d5855b0f1245ee0ea8266a2f3014402a804f0e96107420d8817108a1ff47d2867d0cae45de18a83470fcd45d632b867ca2e708cc2a1486990d221dc8b5c4dd0f1121a68b58868a2e30154027916890d345c443447cd84fa1f328b8d16f10ea136c3c4516f80aa014c8ad516b80aa013c356865922d545b636986a8a2d71ff48b4c34b0629459e0af8294a2cb16e4134515f8f9a20b42c28879079615bc2b0805122be21148b1d0f722c3457433d515fa10204443a5515d8da6164a8adc45b09793e961b484029f0f015c05080909ed30a9416e45dd82ca17740304f67806a01a20a1c037034105060a0813f028505060a08f67028e3e920a0c145028205247b44143828605047c3510982a202a488445ef8bde176a8acc465099d455e1098535066614628aac40b2095448e232851aa2370a948935035813200a4891502d88da446a815d02d06420c9c815502da06a0c7c816446f88de15a28a9c0570265454620e85aaa29f0ac41578568a29b0cbc172514b8d2a452633d83fca28f140c2de514586d20ff28a1d0830341079e05181e6a19702ac86541e783ce00cc035514189b244fe27c84d2a27b084c299823a8a7714ec2d5513b811e0d6a89cc4dd03e944de13d8090a26b08440ae910aa0d3057483451338a3a146c898c46509a944be27d80908bfb00ec164416782ce018c2eec5dd0bf941a610f9068a25b0cec171512b88ca1272894c4d909a9449e19d82dca24b14842545123861e) (ReplayFast.packedGroup 6 0x3bd473e844510a10b4e044807705a638fc24f8f0b05a7217c169871d0c090b4e3ad82d3223d217e0258e691cda0ba438e8e6681bf012c06f8e688ff3012c3fc8ed11dae0ba442ac71d1d9d1fe601f87f924ea2154934885d808e3a647808e8108920ed44124855a4ea112e210804b008e3a5477a844b1cfa21461d688248ff3021403b828f02e91ea629e835c8407080c86b475b811201dc1ae4759a0a242ba38ac6e321dd1bbe025860d9da23b5c1758ed48c0b012c2facef905d23bc22f2c4dd0b5512062c2859e876f141c2df42d3801e00142b680d881673bec1868e52807f1d6c169803f059a217c0448085008e12047848e81013617d442a882508820edc3ac858f0572012c02486d10dae1a4c32580b305e2128427f85e510b917d616a88248137022403b8eed05ce026a169c2d3007e012c7738851057a1fe22f2c3490ff10b4e01f82cd10be17941694481807e0b3424045e58bca0f3c41245e580260014164839d00963bd224fd11f06b9120638a83e710bd0b4e166926907e239b20d2c58f0b9e1b3a08fc3af0e19037e73682eb1cd502ce15c845708e2214201fc7a9007e49d4735403f8f52012c01f92751de502c6310860d0389026e1ad8f00807f1ea401f8005002249d40d08ea6807f1ea4166803f2196114c34486d30bea040c824872080e349fc75d403fa4ea1ea4166803f21963c0201fc7a91e0638f416683bf21fa3bac1f9829b005e0e6c78280b1007e3b1c2d58539095900fe0238e7f0272012475a81790386026c038803e8163013c0288e531d12047c377403f83fa00fc2f285eb034a171c2e6848108fa02cc05a81b30b9e037c367858f0e4101c60248eb503fa011c73f81390112021401f807106520b4c1928f07036a3bec30086050b8e18cc0588e89081a3b7c21f413780a204da24dc49f0aba126a939c5950baa4222891c5710b611ea616687a921970f841f187208f53012c3d4875b1de91f0e14581748f530b9c175871d1dda1d6e16683f08def022400986f68eb3012475b80471d0216dc2c485b90eb21d6c77047a3883216aa38ec013000a0b2a38cc0f7089d1c1e346844e8def136418042cd810a01dc37b87a90e0e1e8c2ce87c3059a05d486582e71d9e0e74944871d09461c62865c59d24e50b360258ed10026001417382cd1d9d1f0e38387ba8f471c1c3d187c32196039c3c950cb808e3a123d1c6f70f461c0a3aac5850b411c1e3aa87030eaa1c5438386f6906b116423847e384660a5a3d1c7150e0f0d1c38347558f521d542ce80491d5e1d543d187970fc61f6a3d1c7a90eaa167437b804b0f460d3c41a87e30f62128c3d582d51da11f8e07387e2906b20d4251882a8fc71ea42ce80471cf11e8e3d18825008e1d860738e7881c7448c3b040df81c6037c341475b849a1eaa3aac7a90dee011c3ad87e31d0a1d540238fdf1d0a0b9c77880491d76004c002801103420b34756839d038639bc76580f7051e3a727efc04b1df11f8e2d08fdf1e1d1d6e3cb90cb008e0014008875b0fc606840cc8f72a197039c3ed4ee3819e0e323d4cee324d23c2494787bb008e3a043aa80491d6e011c74080050022068475481c31d920a24770824d03321ea2771d2690dee012c00980051dea0b9c1658eec8e3b1c541a7871c905309044144e9b9d363ae61e083d50fb53a6e3f083c3104920b60cc882c8ec7070c764475980963c3423f8ef48def3b8c74d92770eb249a437b8fdf1e02167c0248eb7010e001400890cb1d711d667719277010e001400881a10ec649a47548f010eb2070c78590cb1d911d9e73b80f91cc51d8e002801103424a449468763079a1d9c0cc8850a523012475b4ee3a4ee012477192691d6d4a360248e9e9053116443a85810c0d1d8e0028011034201243b1882903323a7a771cee324d349a4946882507c61f6a946c3cd07a21f82934c7150e060f243865123902a06c43cd4fdf811202149464ee39d3649dc0448085008e00140088e811e0211043aa92691d733b240e181a11d513a6e93b8e9b1d07012c0238f091d060ebc77b4e9ba4ee3f7c75c8f090f86011c741870d0f3a03ec771828b1d35401e24e9123093d3ae60248eb89fbf49dc94780470096012480990071f023f7c1d785a30b0e20ae415879d03621d8a947c089010a168c946c58508814a2e76b80fb1cf14a267498e65008e4a1e07b8e78a50b39fc07b8e6aa507003c00280d89dc7011c741824d1dc521e643c8684a50316d436fc6df0dd949fe0e18ecaa4fb106c088812ea4db49b48485277a4ee167493a8f04a4f709f414a5279883616aa38cc7190e060b5438647558dee1d8c0738754a4ef3b5493ac08900ee0d6a939c04b1da149c69179190a4df15fc83d90b8a4db19b43425119811201dc88c509986ce49ac84c9090a4d3022481b85350a7a49a2935c0cf10ad49a6851858505121682933c40905fd499600590cc834b07f40d252638ac6159c0c942d785360ba416b526181b2035492fc41d0741497600680130032007c1bc83a4a4b70cf41725259811a01f40ba5257854e0bfa92ac18d2199494e02081470bd549461458266a49f0ad42b441b7840606da76fc5ad0b7609d476f44c98672132415a8300a49b416c925c6ab0cf9492645080cf13fd491e368869308e1491627f92438b1216f2920c4a90b3d48fe15f838d0cce))) (q (q (ReplayFast.packedGroup 6 0x4c295fd299084a4af633f86ed0b6148ce230857924654aee3348698a2c3458494c51d5a3aa1ba284dd0470482118484d52b98aa20e2284fd047213e215a0dbc27d036d4ade19c851aa56b1b442c852b39dbe1aa2958c6d10b294abe137810504d14ab635392ab8d6e1492819c43120654aa62bc84eb0b614a9e22d8e94a54b21d429381c309094a8e866849aa54302ac11e529f8b0e125a819c2d52065344627284ef1a21428607390a0a53b10942148d6aa537033c454507f87b241fa94cc369244d42761b492270ae2427294bc38707720b9c22652958b0a451a949c3691f4a427c1c3517fa2fe451a948c4ef20a54a3e2188db0a51b09a41378714a513467c368527f9c2210946f942f79912329417b8c7aa4ef116c88752758cee1a12934c00d0341427684e8590a4a70ce42a15247846207da1b1c3630b2948ce8d984be8dc71b8c2c944bf88c213bc25f510d8d2a1aa425e5101a202443242ec85d1a2d48ae20885590b5517662ec90e8a3b71aac37585b2a3ab1b4c87751b38d2a1aa28c2c4eb23ad45f68bf85c0a2e315c482c51558cc61a9c1c3854d097943f61ea83c1188106de2e185c10b1206da86bc2590525432e2c285c0a1270f541eb83c119d141fe1ea83c1120541de10c851a9c8f095c723505180760b2a362c0970d89197619c865c9fbf0af4915487d8af621f2321c4db0c853c1e272923282e705440b9487f84224752423c15108811dee20d877a90671064783418b831606f232dc1570cb518560ab86148ddf009437747e982ba41fa074c04101d11e460ab91548f1b132c84944c7898e079432a478b89ba136432a878b00fa01b40358769001a0c123c5c4dd09b2195418183010ed2003403746558df61dfc03544bb8976195426c84db0f191e1e181830106ea0a9c1d3478586060c0415991848eff002c006877d83b2023c180477b8222104a3b4c5a90e5b0444208856704d91bee03d807d03b2007c180465589761952345c33f0432024232ac6550efa0154027868b0f0e45bc3568659062e0af43bd468b8efa015402784dd10da45bc3568659062e0af43f4465590fe13743c544bb8efa16a4028805500a612ec32a84210df61dfc20088471fbe195c345872d0f1604443b4834b08a2057c09881e500ca019c7ce8f9f066e46ca3c1c34b08991dfe25d877d0cfa195c41946fb8df619523bbc26305291bee26d8785084212ec2d4805100aa1cb47ef86510cae413c33b868b08021e0c08886fb0efe0dd420a84c704d61ddc137827d215e1e4237dc4bb0efa1da41a5844d07b21bea7efc77d097620ce8b887688cab19543c2c78509b61de23c2c4bb0fa11d3602a8833208e211a32ac4bb0efa1da48b886550ca21b4c332904f0cee41443a68785219641dc13e8fdf0b81432e2d481110822104c2b3908104d209b413784c7106643a444347858b52014402a84db0f0a206c1608fa5108e0444208883306ca0f041c3474d89761df48b8865720a2196435f868b0ca219dc1a585a900a201543a68f0720ee136c443918d108d41de02880550f2246343c1474d8b5209f43a685c102be157c2b0845521020efc08c83a2a0a312ec39650498ac2099a3a6c27d0b860a5427091da8e5b1d3426d872c90b73a6c2ea904c8f0b136c435476990b6136c3c244bb89761da402a805322de45f443947698efa1aa435686530cb245c4429845b0ed13f7e2b785850b221e3a76fc6d30b2112ee3be805500a612ec25e86a90d5a194c32c91711dbd3c1e08888449dbf214c3b4ce950ed112ee02a805308c2116c38d87cb0b1209f42df84e109761ab432c917110a53b1e0c090cc8efb1fec3be84db0ffe45bc22d86a90ca63a543af4e9b819e47ba74ac19908e53a268b090469cf7157c2cf420f841e06fa735c01b00120682734c009003a0b2a733c181037938f629591bf0b29114e0af8452836f0ce410c84cd0a3105f60be81b69a1f0b048e2485f90ba34542718d1a90bb13ac2728d0e90ab3c1483b8f0a90a30b0415f8a8e908b0dd420848258ad20aa4408c46900411c762b888508de3123c92d465d899a0c0232dc337081a10fa322c96d0332266228bc0a702e9145628a808f0a2d190e0ea81f08c7b116443a84eb10890b5e176830f0052026418f829b0cb60b5c32186450c7a197416283d906a9196e176830f005202641e383cd058a196c1aa4605878e0f341e98d88864f15cc22c92470b2106ce0d98811079620220d9c3d7078a209201fc03f0c0a49d438e8326807f1814378803f0e3a0fc42ce9275036521462ec85b08ff30fd421d4615881a045a16dc1cb0c2a0b6a2eec0950bb9047e04380770475026e1668720807f00fc04d860501f2047a04dc6050e3a026a3adc24d0f391bc693a8ed50c0a0b9c42a46ef812a018a302c04b1da2012c9348ef507e216747ef403fa4ea1c74025803f093f3b4476782e71da900fe38e803f0096112e77c81b39de20b9c782403f836600fa193c0471cf60b9c73f42d3a37e14920d9c59d07e1049e36b859481bf15d42c9403fa4ea06cc01f80df024e112c093885d1d360bac1d582e910120e7c7754127810a01dc093816e836700fc024804700221fe416986ef01be127c19392691d923c047408eb7013e07f41da86f10286494c75485cd02f2070c0d9824d1dc2021403b87c310b9127e02580471de6) (ReplayFast.packedGroup 6 0x1da483e82f306060c14047832d0672007c15a82a725e607640dd8c9708b6327c25fc4bf058211c434886990d4a19643bf831116860d1c5c844bf96a212fc5ab4c9f972e2d2c5d289eb16b9325e64b8c6398c6327c5cc84bf86d2118427785790efe12fc35486e70d2a3f7c2d94c979c0a34346ad8af11c3a309c15d834703623f923b4cc87002641f41798303060a0cb419c82b5054e45cc97987691942116c65382c108e21a4434c86a50cb21dfc1888c97068e3122653cc57194e4a6462c4ca78cf6194c91d8c3c9943318c64f8c95253219f4355877f1941327e6ea8cef204a3782631cd431a96354c2128579097e1b9c982476998c6327c6538c5113d632b225fc46106d219e435386c31f4a1da425f530589de15e42d8502589de0aec1a39024a2c30f6c1e28cde990f004c1798c8722c24c145ce930997160da44c8845b0cfe2c6c120857d0d8d4c16179857125ee48ce98292332611069612081a4a613116c983d10f14ad4c165c083d70ae2164c368869324762cf2981c2c1233d4bde5c1909d171d48ce1b4845b0ae24a64212867b0cfa19fc34a86ab0dda08fc8ad91b1217945865c68bad06d22e7c5cb8b5d07ae440616092330cce0e1a643c013190e08cc4ff8302990f004c64392f69fbf09bc11f8266990f0bcc6438c9d194a324494c867b0ca631847ef8d0e990f15c48808c87217e23d2880c57107ae4584644845b2202315a97bc01305e632d464f8ca707ae324c631836905820e1c33386970cae1aac687831722b6065402f81c903e9269600f81d88ed307243b4499197164a645ca4769820a169e11f826c8027004c26e87690b4e13744c845a7802626942d492f50df609f42d3930109ba2ccc92284dd26062c8497b8b2ca607137459546fb8dee137402e85c320920ce428286fb01214c062c290cb252a16f418084c9056610441308568a5ff09f482449a5802613743b489a513394bf61ee923e934b004c26e876925fa4bfc4d289a29427284c34c49a5802613744c4857d0482116c4d286910b9e0d9c4c949a5802613744d252ff802613743b4898ea5fb004c26e876913314be60cc8a628efb10a42d847698b521df43b452f582260a14208855f0b814a5e34e86cea52311642b99058a2fb09042c085cea1f343e42a246738d1a19cc334857b06ce10a494b5121819e22623c2c5850b79004e009912122fa262c20d917f0f0948ce34b9238a2434484396801324662642929c34109c2150a919d1210e5a004c919899ca49f268c948899aa467004c890872d249e0cd44c789991342268c86e8409246609b413589890dce1594137857d0b66138427792f31335493e396898f1332268c2b892330da2164c1e28992a4671a4c4d2472d88361cb2905c2b3249d479e1e283d71b5d1dfe23084ef096d1df63be877f0caa479a890c013224248ac4c851e78222482a890c01303920bcc915899d245626648ad86a90ca6263c4d2c6451a1d1df600d801d0ef91ab601980688027017491586ad134a4374204826b04da090c8f39121252a0c04009800d220e06840f85121a466448414351e780f20234180800d00d2479a4d2c9a524561ab489089c09fbf066454549a5a4563f7c8be89cd24563f7c8be9245139e271c4e589a507ae11842b982410b261b44361836713853f7e7ef922b0d5a44844e64fdfa4561ab489089d1139e26fc4e4845b05823f7c1e289c2a46701ec047822d060207cc0068068a24308cc4ff81f103e60c040199120a2030b047efc47120ae42d2509c669071927fe196925293f30df408a841093d3066443a46ada4561ab44ff8a03039248ac179845b22b61aa44f48653246e2752356c9ff25ea45f411981d1039e072491582f313f2440435689f5145228e44f089eb868e3f7a356d15b0d521ab4329865925f227ec4d489f3048248cc1b389ea93f327fc97a917d0466072491582f313f227d41608a3f148215c450991558b261b44331838d04924552509c3c5142545562c986d10d26198c1c1838693f3456c35486ad0ca6196497c86d313f227ec2b8859307be226a4ffd22b146248ac4ff92f522fa08cc0e881cf039248ac1799155220228dc4d88a2f048248cc1b38a0ea2030cd48805155a5ea45f40e4922b05e627c451a8a370ae24bf42c986d122aa0aec4ee52fd87b627728bec27d22fa170420492a38ac24202880c4a30b0e440495152fb865a0c0297cc2c11a1e0c5c0ca805f03ed44062a28339099243348804ca9864e32a297bc2c1064d4bd691589c1039248ac17989cd139226fc8ad86a90ca6343c0cc8970a5e7128c94f52f19c060f046df52ef8582421a19ac2ad066a0c02976c56704d148ae20d81112455412682485c0a5d7052c0a7826aa5d30da41b38da4a5cf099c0aa81168fc300fc3f052e58b0e1282971c05d06f20e841d182a701a20082819c4ef20654b8621883fca5bf4b7467d83e712994b761f083e512114b6e0468286a5b332348238c7ea5af10a46d252d5801a0a9c96a515d8ae2457296ac3a725a702e406a52d1807e1fca3f7c03f0fdd1eee01f87baa13732446558c9d19062efc1b4909aa32319e48c852cf8482092a961c01325854b1e1b492c6a17f033c85f52cd8aee1642965c01d2593003406c52c78b261b44331867907123e94063810502654b162a3858ea587022418352c18152)) (q (ReplayFast.packedGroup 6 0x2a3463289bd1396120c4e14a8d85e6309c4cd49f9993e31944e849c7938e27e44c984bf145d271e6e08d0d1c0a0f244e3477f8406004c05a8303060a0acc15383a1065a0ce42b685ab09ba0efc15a907d25e64a541798a8d193e1dfc6138b85084a2d5c5a182bd1bb1309e25f8bc1884a44423bfc77f17212a364e389f9132612fc5cc49f999f636bc6fe90331ba9271e6f48dc11c3a34346138e0508460dbc230824124dd264e21292d6840702d4009856d08324c040098419106602d41ba841125aa0cd4180808f0672080c25192f3093611a4866420380260dd420c841110664b54180832d0ada16ac26e82f304051dfe59f848316e5080e419899906ea1064208811313f203c44198c9f0df6080c3bf89f31422277c4518429068e039c7c8477f897e10a44c946fb941a289c24189da8533066452b4203936626ac21484be816b1bec182800d003e4b0c00982990df60c0c19c832d016a31943bf40b58df6004c05a8305083a007c961800d0405269684b811921ad02d605a89a08eff02d44e745e783322982278c431084a36da14cc41d04070fc4971419784da09a410b81d8816b1bec00989a506060cb419c8c65060e0c1400f8303011e0cb419c82a7056a0acc14c800d258641f42b682f3138e107497183a70b560efc06384bb18ca1dfc22d8c65151a15c476f8593221e1b4436786d30c3a1a9c313915b096e13c45e082410d86092c0cb819b0396184c2f3820304a6010405a85c897832c545878b11195a15842a94a8d98ca426a3bfcb9f0ae2164c36886d317062e3c35385530efe15846568b98938f0c0c196833918ca0c1400f808f03b20ad400e808d20fa017408b909704da09bc2b08cad065a0ce4632924e934b1bec961801306060c1400f800d151a451c2b782f3134a1074971917f077e13742c986d10cf22ca459390471649269617989c7138a26944e14a8d8df60c1415a800d003e0c0c19c808d011e4b0c83e801305e648cc22d9021083a4b8c1df8a8d0ae23b7c8c4845b003e1a9c8ad81c91bd61a4c62e923718912a36546857717812a368878a8ca467004c2b689c9083a17945955213868e1132810c45b20422742906c26f04d53f7e2188dae9347159413346fb8df6004c20c856d0b56137441989a0890715ec22d84ef0efe0b54354868f09051bee7ef80130ada10642d584dd10661bec2b8899908b6443c4b646fb86ea106420881130ada16ac37d84dd1066268a8b9d0570b1d427e8878a48a1372c742bb910f14c5409620c83750742468415382ce8df709f437d4fdf9fbe004c419898aa04315c488789709fcb413c8574fdf802632a62b684dd0f4527ae20c83750f1700ec01b83a68aa7109433d86e9231a0bde95790bc80270bdc2a98b6900260bdc2a9830306720cb426e917318dd154e2a982f7002627ac83e8303060a0ce415a92f3065a319494a82f316de2d9c3bf86a90ca61e2a63ac4ef0efe431c8eb49eb80260c0c2a98305056a41f417b833925e60bcc6298c6d18d630fc4f58c688f172d949538a508aa7154c3c582f7002641f41818305011e0cb419c801f056a31940ec8c7518ca2db263ac32d067231945858577065a0ce4632808f05e631d4656856104da041495a867916c2100c1b78b5e98eb31945b78edf16cd319626e91728aa70bdc63a8c7305ee2ec4120924518da1184009857718ce0bcc18183390b8609bc632836f0d8e154c2e7867f0bae1b3c1fe8251075a163a63ac2f7195231d4639857108b6443c5404edf8ae24acc3bf4e89a38e48e2654c2f718d526961e58e88897f1dfc863930485ef12fc00989a505ed317e120920e85ef0bdc25f92450f1632bc6518c5f058232a2716d20d0d31325e1b38daa934b4a54181478b802609f42e1833906051da60cc8a4a860f09f42e19049067214144d2830685ef12fc922801305e60c0c182808f011a0ce48a39295003e00742e185610ade09f417b85a909ba1e2c0ec826d020a045c3b4909b192e329e1eb83c516e5325e64b86d10b1e2d6c5c582c12525325e33c8fa5164d1da63b491e725e11da65ce92c717050bde00984bf06060ce42e1827d060a007c00682f313fe1da417b4c87824607d23b4d1470ade15542b0929500fa023c92282390b56107c0d0876903ea07248ad86a91dbe426a17bd14704fa15542b0929500fa023c11c85ab083e068417b87698246077413642f785ee057c0fa8263025a031c64a8c7b213e322217bc2f7192912fe3b484dd00260c0c18282b5067241f41798c8725e612fc5cd8b591726318e5d089eb168912fe0098769060a0ad4181833920fa321c97984dd011e007c0ec82a7065a0bcc64b8c6308b612fa64bc4dd060a0ad4181833920fa4bcc1798c9f173d321e009876909ba0bcc64b82f300261da426e878b0b52321c65393090ae248ca6f5c28704ce36ce2b08cada19a1282653d2f71739321e1798b8d172e2eb44d183d7163a15dc963476980261da4643907d05e60c0c182832d06720ad415392f3194e32b46f58e2d1dde10c42128db29c5b0b0415f8cc29bd737fc6aa8d07084a484a6ecc347204132b66f18dd91a8a37ac4f58cf2994f388c7098d651c5a27ac68d4ca1819e0e22643c7690026321c1798c9797522e1c5c9909d174d321e009876906060cb419c917305e6323464c8cb1213a32ba3b4cc870026) (ReplayFast.packedGroup 6 0x91c52984250af60dbc36188ab149219bc84848c7884a231c5a782f5033e3f32463c425033e3dc47e682f51612039c46348d38ad6137c8a888d28f9b1f342da4b6b817a03cc00d8245032d235e5d4845b17822dfc58e88d706de09042c1907b2121234e21288d3033222ac5298a4921322942469c425270a2dec58c88d321322daa9c2d385161a15f47ed53858af63f6e27285b1184f43848fc4c0b84d2065c145801b26c52f062118b7e971331749988439171a2f045c3845b18162e245a88b711fb62e1461393050dce1bb4349868d11960f34226830908e13f6e251819f14aa06647ed538387824bba605cb8d1782116c60586e70d264e0a605d32d18154cc662e92d98222106c9bc856706ea4cc40cb51b3a3664dea8b5d16b09712cc662e938525b22cd42128b21164a2cc459782f5097e411c59686790c561a1c1df844d068e2c7a96cd2d9164d4e1662e92d9166a2c9c5908dd9165d4e0e74a8a5498172fec2bd85b109ca302a43cc57b09ca21e42275381884a10a46d4537f8af615f45ff537d884a10a449951dba3b64dee22d84b8a5b3317496c464f8c9e065a96cd2d926f3106c0889187082a271c97152d986ea4b629bbd21f0a5549c61a79270a6eb48bc955537388c216042719371836212129b7d0a3067e432a964c203077532c619b843a86ff007c1bf4c5d98ba4444088919698bb2cac59792c91962317458f51eb883a04448f54c5d964610745938b2102220dd44198347057a2c9420a842105e60f2462e4cb199622c7a9b6c2f5062132c659088c3068e0bd41f18cb116494b261c092c9164e2cbc5909321163d4dae34c864d05e14b26088841b25b24cc48c38415032e10d421b824506024b2491d430786de108c18390f6a6d319dc3485367858243cc95d8478a663002c00d9330a6cb0d2418851a5a34a19f29b1c12f02624d8601880d8a6bf087492a5345a68a332c1e68900a68f4d1c66f83c7120d036e5d680db16f94d762ba9162a6b702341ad431588920c529acc4e108421e129abc67b0cfa1b4c35585910a8e12e29aac109067e10ea9a9c43b0b854d4606080f2a4db49b4226534f815205d49a6c08d06bd47be10190468e3347bc38c83baa6970cdc181534989ca2d5a9a3c3c307ba24d29a2c3c907c6249a8c7c3d5231e42229a1c3eb0b49318e1a58c62a6830aec1a383d5267f42b4879533d8cf61994879533b87d6120296cc11108364b6299cc34b068e313299bc34b068e335a99ad31b006a04ca999c36f08464242998c0d926351ff613687fd04d14b662b3837d032e002c96c532f80fa1102996c4e50afa16c2888c27d22214cae19b8300a6530aec844532788421132992c4e10b7947ce06791f28c2705ec2e486130395169e0e485a6a64715842df532186d20bd41ea82bb068e4c82963c2f5258e4152990c38706224c7e32b8666a63b45d4188531b825e04cc050806aa6330da482a531786961394292509d85ea42728efc36923bd45861eb9160a2db45b42c8531587b20f7468153138486099a127c2410aee093a988d31118d14b6606c92d8a6230f8461f530fa1d242bc60249c780fe271a985c03f0e054c269518266a1274c2484989030c0b24c43028d72a6134c2c8b09308a61b10a484c530b9ada36241e78ccea613340c1e18db6a60315c42bb8573185d4bfe19b8edea32f161413e8f9121460cfc21d807f232d464687b842323214bde18192f3866e0ce43c252c787fa04149635275889a49d420052e3866e1102970c4e50afa42324cec2f513394b6691d8269029e04ba96bc20d014608ea96ac26904d6016c95152c7884249ba961c05900b609aa481c3e507960f8448152b5a56a0f4c1f38cdea56b241c1e78934a56701f421d52af971643dc5be52a384860914010515380b2454a84bd09704d601ec32a817502614446135826900b615848885295811e01f411d526fa5463e42927c27d052548ee0978133014205d2919c20d03b1465e0ab89c6a2ff16147c8511184fa425c1358219843216fa84dc5750aee2ff283ec43b20670cfc2df5021811e10ea3c6c2670f1a15a27c8c27d0b813b7e15383009bd713948914dd985ea3c1a658c4232322411a64fc34b068e33d264cc34b068e345a169c2d32169318e1a38b4698bb0c448cb844c986b0f941f0890c96b305b414a4b57a38243ba546c49d093227e619e82dc938f022c0ae9096934b0d3c16990ee933b0dbc218917707f91dfe1b792e08eb3106c32a81328df7057c09744838042090c41243078cf619c484842b3854e0c12101c6710cf506de0db92fe816b15c42bb8c348027080c1818339065a02d400982b309ba319418386fb0906437237dc30306720cb46328cae860f080c1818339065a0acc63284dd016a004c64c830722fe120e20e89cc860f02d4101830306720cb46328cb104060c0c19c832d18ca0c14006801f258602d400982f30ae2273420e92e3077e164c368867925b10ace1018305056a0c0c19c907d016a0bcc1598b93174e4bcc5cd8c6316b10ace05a82030026120c1838b93133a0c14181808f0b1a0a9c159805d083a0e9c4d2826f17522e1c4688b17084a1d6482e4483816a2cba101c013016a15b420c85ab09ba20cc4ce40b5816a004c101907d06060c1419c82b525e61dfc20e832d06724a5417989c713f20cb419c82f30df6)))) (q (q (ReplayFast.packedGroup 6 0x2e4e22d84b6969f10c45a74b0b961616aa5c3c211050d2dfe1b4836718ed2dc627291c121692d3e1b7908e8bb30b042ec4b2f82224d8a585c27d052a14bc2df4b09800e03648a94a55819e48fa4e3c6932555264608489c6897b15ec25e85b0919b15ec2be8c048dcb0dbc37246958af610c41b791bd0b61193e142810904d1176615f8cc68a0b116c7c044b59ef616747c544b1850614142df436386ce483a10cc36906de35ca0cbc2830432099a06dc41d074502d605a8b8f016a2e6c0cb83630ac208fc2b380db016a2dfc7cc92dd17062e7c5ba85711326164c1b786d10d9e19e435386c3209e411c25a84b122d5154e8b3844e86c70d8c0cb864f01b602d42a98b8316ea15d45b4842306de2d3c5cf4363816a176406d8b0b06c62e7c4c98b830ae2164c5b28b7506ce0bda337c7192099176605a80db06c62c2c088826904de2e7c2b885d916e9154e1f288ce86c7479c1e58d6e832f02d459540db9f9a02d605a8b93016a036c0cb88cd07ce2cfa0cbc0db08b602d458885770b261b443498b53246e2cfa06dc197172a02d60cb8553016a30d44b283e31a3102d606d85530cde1a540cb8363016a2cbc5c38b7117510d8e06d85530cde15840cb8b2f04fa3e4421090d702be0d8c22746958ace04449bc9111165d19be2a98197174d154e33780db0ac208fc2b38d6b16fe3e6452a855308b626442b8910f20ba2c341b78b090d2a0bd433d9046a0bb06941b78a5294ab29545c64d6ba0ba19bc22d8b270aa635aa82ec0db2292159c0889379230e106c20a843723e219bc11f8b25160a230c1e580e7212e09bc8f04c0b896e492c200466f88b6036c11f8567032e302c5bf8b1b16fa2e2c2c1842306de1b0c337909111a93e6613e91111f224d542df4b7f822244449bc40db81b62e4c5bf80db08b6426c9834b7f81b63e62408c46710212de6088826894bb10c417b44bda1d60eea06dc0db0aa612f237dd1d51bd5154e1f283cb119112f637d80db097a154c21285710b260bdc2a6910f14b9154e25e86fb01b62cbc5d48b6916f112f637d80db08b612f42b8910f0ae2164c369855305ea293a5b8c593084a2dc25a7c2f70b2512f622d86fb01b6427c25e899196fe0dbc4c844bd84fa2da413388c9161a072482e86d10d4e12f417a8b4ea13f116c6b5cb2506de06945824bfb86d20bde36886cf0cf2413c17b83fe8e331b4436786d90cc619b4346871896d315d45b4908096e31b3c36c904f0d1a42f4227826f02be435a5b4c10522c51b8e2b886e296c309bc134810518bd049e0938472961f07fc04f90c494ab2e1c2b88a548df7036c37d864f17f6465a37dc0db0df62e1c6b5845b16c22c3c5b8836703491bee06d86fb022209a45b48b0b26f209bc1b2909f16f243a48ae86e8a13f15c422d81a5213d465e5c38a5588b629526b5c3cb07ae35aa5b4c3cb07ae2d7a52ad10f14a9036e06d8197232e2da4212826904de4c3c3748ba716362df422d836f0fcd465e60580db032e465c5b4c10516fa0fd41b78b68a32f42045d640db81b6065c5c5864f822209a42b6837510664de42dc864e98bf0f2c9ae4bfb8aea15dc5fd46fb81b62c2c37d8ba907ae4be416d4991834a2c7237dcb0b16dd036e7e68197172a065c62f8b0b175a2e9c22d80db0ace2c6c9bc8b8b06d21f9c33d899105ea2d6a06dc197175a036c5c58369084a1bec08291df0cf619948f988d48fcf09042be86948df709a458d826f048215f48ee90ae81b7065c088841b04d209bc5d680db16fa031c37d87e6a2932c2c2b39378a1db10948ef90ed215d3f962128fe50cc1431e272932d218e12e282bc365230d2c2e5858b8f20ae2c2c8a49111020a04448cb83d717062c4c2bb916316e9465e5858b64a2932c2c595505796163f360cb8b9c86ab197c1aa4c5d85ea1a825c4c4ff248a150489a853e824f1a5c0934b7388b6480216dcb890b2907ee0fd82da96172c2c5b98b0b18ba3e641e283671622069422d8b929f33065c5ca4c5d96c62c2e62e911102222c2c7cc83d71f9a2de422d8b7106d22c340d2c57703493f361eb9111022204142ba9163170e0d9c2ba845b034a2c3a7cccb0b18ba44440888105032e2df41b38b6996d2116c5d34b69a55e3e0458d4b0b98ba4444088810516be2da422d8b6116160dbc87b8f818ef619ea62fc19716d931765948b2318160f5c5928b2f160a2c842ba836708b6317a605c19716652f062c78b89a0ae47e2372c5830dc92e062c384a30b412dee9b491c48dcb039c3724b6b8a0a08bc598cb590121234e0e484bc8d6b0b0435a46e5a5920ffa35ac2bf197910ce3728690832f065c2198b8e8d03484435a4433832e234c5c9407380e61a0421948d7819e4bf2469c8d7032e234c8cb8b9717022dcc22d843106de2d4c58882f50ef6452258bd0cb26de10ea46bc11111a6444496c48d3832e2ca2468c2550ea9231e0cc8a548ef709042c18694848f090406782468eb30f54938464d8c9a1a62123c3d92461065e62e8247173e065c21c899316d62dd458988cf079a039c7cb8f810b3a3e620cbcb3126fe31749bc855f0ace0dd41be8111032e002c134826f04da106c9b18c0b01b2057c2d18759077e1dec21087cc848f317499884391712235c123842516d62de458b88d101ce067c52e81991ee1091e46b845b16d6234c00988c70332) (q (ReplayFast.packedGroup 6 0x3c00280d90112021422087e101c2219416680e3106e041c3ce8427023d041e21386e281c703844328089010a110474140e1811202142208375001e00148c380d4813b0f3439040878ac2157c0889165230d00463dd87e10fde038c0088087013a20e4425872706de4134367866d21221eda04ec165010e022404280110882038c3f087ef0b1a02741f881b2813b16342b781d9209a1b8c38e86cf041619b404e8b4f01c10276023809d0f3d038682686cf0cda0dbc62f83bb01c2041a0ecc56103b21c4214dc2f3099d07665b086e283671e7408f86e282cb0ec43f740878fc21fbc2158086823f01240238fef049a3e5a04ec2592429021e0448085002211042af808708321fbc2c6800f000a461c06a83f10745021e04480850022110407187e10fde021c2af809d230e1cf204ec55f054216342c5847b0ade164c1b386d10d9e1b6438c8663209e19b43468673210e42f489183b9089a113c14d813b06520272043c56f1072021c40f409d813a05942fd82d8810f0d9c3378726802315542b08089010a06cc21d80112102101c2d54011836616e43f0856f0fde0ec42c986d90d1a038c227815f052a004426d84d9023d00463f08561010e004413381d903be154a1dec77509ba1e643c187b0876310ac3f041b38b12038c3f7856f0aaa15843f08085001e49bc13e9049020a170c1d88117077a191c20e81b3101a2da440446478112021c2d584c50a3210262f280b4877b0f5c2c986d10d9e19e433691c91042210c1b390b90fbd0ec693780e30fc21fbc2b7855f0c8e461c20c84090366164c36886d90cc61a34226873d0e82001403b8069210e1ce418783091e81038e3f087ef01c60ef41d846478aaa157c37b4633807e1f6a1dec3bd08570f2c213c3e50e190ef61de87410e5e039c37943bd88420ef4213879d08461e7a213c4210ade164c36883bd0d4e1554213870d104242fc404827d209210742d585c303921314270883120b61fd2213c42301ce1c421dec55f230d0ec61d887e108522194210855f084d038e21087e10abe038c43283bd0852109e8c38750877b038c1d8c8650842157c150d1870e81038e3f7856f0b12038c3ce824110561b6c12940e38b1216b421087e10fde15bc1e5842b0846109c07187ab1086090406f91e10d9e189c12982a106ce4e9c40a42a1841219b401f83bd0b9e0a8416c86470c6609d2071c7e10fde0f2c2b780e30b261b3c313866d077a0ec4120825308fa06921d8c56f0796164c367866d077a0b543cb40e38fc2108c2c4842100960124023836707623dd43b293a701c51d96025804700923dd43cf81b10ec94e9e2aa855f08321bde20785ab0dee06da9d2c0e7019e3d1a432c7e110ca10a421288208fe700fc3f953a38e4e10a438647ef8fc200fc3f782cd0b0a1fce3ed84290fe54e8629391bfa37e16429cfc0f71d394e76757847f1da14e6e34986a710ea4dec0ca81c903e14e6626e82330a814a9622c86e70dd21bac349868f0ba64a929cbc86903aa268a434c4db10d118f62bc863ca6d313649b44d6b883635aa0b9c0a102e5043e20d810ea35f10648d75395846208ac048539384fa0a541189110a723119c16e538fa10a46f29c6c69308f14e2e2c485130b7d2e265c4862c859300e416453898152439a8bcc50322f14dfe9bf85bf0b820a4c9c3c291270b084c8e8537f850209fc048537d884a42ba923c065248d4d6e02c805d08293f661b4838a9f873f0c9ad8fd89b5713c46d58ddca6f3053c09652d58042043496a42f7884a0bda3fec14f0ff94cf699e9298a50f3a4c9438e64a6d313dc2684fb78b5e3eda990c05d26414d760ae8268a6b716bc7eb53558662110211cc075010208e284fd0710935043e087909ea68b11042095331811e4cc29a0c07926b5432604590c8a66301f411c527180f6023c9385321854e008297ecda325fa3862987d30f1cd94c5655c81b11b0503ae05780eaa62308cc0fb530f9d024c1e07b8e98a5fb38dc6908d69264237ea5d4c5670aca2ea2908c5b5215e48425bfcb7f15014b7697184148a3f087c28f52b588364ad296cd25b0a854ad61be810f256a4b269958414a56b106c8b384110602043c83a4c978432325c6be410b8216104294ed29d0a89492e9258ea09207240c95a40c1818215a25afc07b00fa147a302cb5f0c09492e9258ec2a55f0cc41ad52aba55624041f28ccea5570f7c1eb8906a53b0d6c19985409b5710a46d54d75a53a35d2938c35b0a85492e0e18eaea47f0d1c178486590ca212c2118838a2c7458c64e4ca79f32329a908c5791859458e8cb91629aeb35b42188d74a41f4df44a184311269480683f9344a3cf252c8eac423128147062148425158946f601c80d8a32f32442128c9ca2d7136c86e48cd8ae223328b3c41b081d458e6308c9118e64d04627515d8b3a40028a4c425268144de57281b11c1543ae0328130a13f0df4208509b869e327c65d5097a3aa448a847c279226d4176084826a9f9b019411881f2994f329c6394f99a6220f1498883df11e13e2e272908c9f03443c55f46058c0a4c547c04ca799060f1c47e4b5f994e2d7c1e78b389f0324441e1893e8407160c1b782f508622d3c10183fc9ef731045d780e711d935ce5dd88f901ce31fa6b7c45b246d35ae088841496f72dec82a4ba9856e4a8a5cdc2a505c1) (ReplayFast.packedGroup 6 0x42e613e936ea16b13e42df50b189ee026a84fc4dd0466151227ec4fd225d42361608470a0ef007400680d4a0b72eac5ca834b16b5402602e8337239d3ff60b780a705213fee2118dd09fdf369c2148dd69fbb376c9c08df89963055c6584e659dae39e407c8e649f8b245448d83d712493ece11982909f5b3c2478685af1dc13e5e5878ef488030bd48bb8400854311641504f8385ea4c7437e4f75a5163a4a52ec36f14b93dae0c4909e9eb3136c3dd81f109c2488275cd1871ad61c749714e8382ba110273ec4db03aa1352190c3210292178a723c21f23a538ee06b928682ab05549bc45bb8a2a147419c84d4841b08342dd4c27831a06ea5a7c0ab169d302e198843a9753023c0dd4b69817e09a25b0c5bd0aba133a5a7c21321cd16ee0ed823a818302fc060448d82ba16ec2204487891a121a598c09122f2451c1988542961f3bb41738f008f634aac8b083e707c224a21efc3df07ca3602085c41b0215197e2b58e4686af197c1ab425d846615ac12e44fb84da055413342cd859a1ec427d4b09814a4aba513cf731f6609347e249ff832a190a1fec36921620ff203fc43f00fe02423d8c33126821102221c71d088513ee26c87b10b3e158429f84fb059a219638e84408f63136416684390e220faa166d13f09f21ec43c284210599212e26e9202908b017402d9128877b158c2af83bc88ab0d2c22a438986ce0f141c446d580ae016436a415380ae016c89c409f813e054a00ac01523e22c2203fc08300fe017402c93449087136c89844978ac2159424b483980ae016c8f24837a266134a058c0b1049520c626e90dc8ef70dbc17a877b0d5212da415c57522e648e23bbc77703e520860ea864303ea01a60518068903f0b0491c48158a3e150a406ca370332261a14cc299171d19063208ac686330c64914847884bb097471d480998ca02d23fad39516611fce15e891486bb0294196835c8fdf181c23847e1819e281a3efc4590ae6443a3edd20f23ce25523ecc2f518151f0e61387ac8f77136c3dbc46509a11ed62c093708f63136427c853f0e1a15023d5cfe11f0609347fe47a388c2138c8b6479f829644123cec151029649ba3cdc27d26de432c3cd90a28f1b09943c8878c8f374e1c927479980ca07da3cbc56d22a11e4e13e82908eeb408c3b2d15d203d1d6e39984a08ea3074413647419faa16747dd473d8016447239cc0a523f51cce10d92548e5f0cfc9c24727a6ee11e2390c33f066e456238ec15726b901c60388eac8e3301040228e7c830306040a147118ada1e8a386c785226a428a381c4252245082e20e820a88670da422d82c108e20bd4219470180720e8237ec36f23e91bde27284b88187136c0ea826b04ce1594061861509a91bce2329368817702e405d84108ddf10741d346e389d615e484646c989ee4562351c5150a320cfc2e0432f865e0b8a339c51b22561472337d1bf0a55191e0cc8b128c7f39dc07d8ec88c673aa407d8e728c53006c06a45fb80320b2a2f7c3f5022d178603c934c8ba3056c07a45b980a6014478a415382f6054a2c5c63f0bc1154e5d48266842b26bc4be81b1144d06260c48215219913d60a6812e86470cac191844c89db0cac27a40438082010c129444789ba07c2216c4ed085a16c205bc0b701e5087610e81be82b3056407a442b8cc63a6a213c5d501bd0ef627f84968773158c2088415056a4caa1d8d1dd0b690eb620d90dc87570cdc17f432989ca271c8fc42d986920af4150c525243e11c2105c379074107664ff84fb099d072e1908149161d06ce35186ea82cb46148708874828f1b240e5411f813e0c848624107a55a12da075c03b264103a61e086a1263e421a071c47f20110276349866308f209241c54089831a06f2042c147075a03aa03bc6ef0bde03a2025c4cd20ed012627c8540808f13e4268403f88322112008c34f26e9003e3318648800b18cc00280110fc2012c0238089020e0124166848120ce10842e085bd00ee038c03b82cd007e1f840078449010a039c3814085808e44647c74077810a01dc3e140498fc2027408f80490112039c38040498fc2022404e811f020e0014024827d04b23f741268ffa813b0f2c04e411f820e011c12c8f7e820f022400283f12616039c00882cd0842170413787e10846160c01f824104a218a4331926b0fb21f7c7c888330e6502260838421059a0214044843b0fc21bf43da83cd209a1b4436c86630d1a49ac3cd856d08320ef42d54107800a00447c88792801f012c0238f6d076a3eb2002c005001e16341f8409b88ca21a2007c6330fc21fcc0078089010a11041668259013503662bd85d121d1026e02392150f69003e08387e0800b00443f08005001e026c06c81078e424e8c16640d9879a3b5a04dc5a3106d003e007870d07ca3b5a007c3cb1dad0016044808508821f84968800f01364b4406c90b50da2198c0028089010a110478488652342202438680cf07120d9415040d98762026e3f092d101b2041c21483cd0135041e06c87e1000a20dc166886523423ae440440d9a5a2001404480850882011c06c8837059a21948d088090e1a033c7a3930f010a01dc024870d02ea033c1458f610eb63d6206cc7e1001f10a47414005801e001406c928301aa20e40448085088220cc4328e8281c70eb41d584471ed5038608892ec81b3))) (q (q (ReplayFast.packedGroup 6 0x2d3e0028b4e9c8f00147234b31800a2cc23fac0050fe901fe002807e8e1b0014386420b800a082a984c0052611154e0028552a72b00149ca5389800a4e228bcc00522f14b5600292d4a11f00148474b6b800a2daa951c0052545120e0028482904b001441251b5800a46d28e8c00523a1470e00291c290ff001443f5107800a441a7c3c0051f0d44260029108a0d30014834510b800a442a117c005045d41ae002906a812300140484021800a00821bcc00506f143f627c81d521f9450627c886903aa15942ae914104da10342de53bb8612422a34fc69f0f694ee6353869ea1fb0eac2de4e2d987e31142138c3d189a311c87e8e2ca76f24349d78904a76b0b0447f53b3997233949d78cdca76340b443440df8846037a9acc359058e347466385d92762340a977cce9256232e2213cc41188e424c61e8c4f084e4bba8cfd07109410f1616083c4a2ab487c882508d8a9a4232716c2c1233e1a1c35b878326b244122a4c2c122aa151c2a48e2d08e14ec61a5901ea3134c0c8c44829833220a28d4c2f30d910eae8a083ab008d44d617a91a896c3001426c84f90a7e012489f8b61099e44d42ae90b4a66f4cdc66753af85820bd4219935923510dfe00d837ea5634c0c95853ad994224221dbc589076d268e0ea89a31cf903860708d6aa757159c6b553a9822209aa9d3d0a3098a09aa2ecccd90bb2342a816c0052059141e283809aa5eb0b0461f5243881a133a1d5c46b075545868b092f480931364024472d800a1cb48c381d106f9393e2839242890312a424040c1818203c2428c8511c9d1ba63f386e8a7471e0c882932588424c929c3ce931db2112476a5385a35a02d28cec419233918fe73a81c31ce512f625e863f01f618cc0e18e74a6f30fd417f537780d604b29bac3cb01bd46f61ce91bca6e3161c2d150eb82da43aa40bc4db102e4652825c37520953ba613e92c31dd14d7e21a803e892f15942b08567093a4d7c24b536b8ba205648655369883a0ea225bc4b70a494d7650b8a0d086228b27d5c139028a3eaa78dc04f00aa3c6a9a6ce1f1bca364498c8d56a68f014c02780551e594d167018e291c4a38847838de6978315d45e053218ad20df61be837b00414c761eb8abea5434a840479036905b15fc41647a38ae61e8a988ce7d067221a2985c033034127fe11089fea60f21a49568e7c9b7b38046de84291c4d354e0ea91168f03015c0f787808d17016c3454cc1998234ac15f8d52a0332f2c60a82d517f93f7e7ef8e049fc310942118cea896f0c2425b4a2784fa099a03bca2700ed038e80c80e31fc11cbe2df872f0b8145864818d03079a24428aed16122b9284e1608a1321194bd6481893f19d20f8c6db52ed8ac2159424c5089a0ee1e1a007c3c32112003c17752e388b248da96bca9709414b462bc84250b694b161ec83d511314ad61a5852a8bf7001c2fd52ad86720bfa72dc0fb1cb54a6e94d8a088fc31f8445352aba09e475a301c0bf0c054a2e466858318753e0e21183471f054a262ba85711b594a0e6d58dfaa47b0d3c1a48d40a453375415e8d40890b15e4242477d8af61df20ecc4d903b1480e00d9202a443077496b52158676211a908c233088d012e19c804a810b03e4042404789b2011a907c4dd2621460e20c91829a8f04646a346c989b21b222dcc04f0b71481e85e9210a407002495a50b381f24c1a83fd07f268d3e5e21b92f49de70a9415783a69963337467c842919d910362068cb081ab00dc859403981aa035c01c91ae9dd700d415382ca9dcf3b9c587cb0f05d60ba47754ee79f2e3b9c1768ef2a403034c0688810a10f086c0df43c588b20f14843515585820f5c8aa46d387c2484c34386890d261b4c9629236a3f74a242ca5043884220ca326c64d208547c69c192bb2119102620d8408a3cf10a494050f189ba1e5a205c5670abe3e44205908081bf43c406f5147886a451a8b2d237057a4daa843d165210d478676a859d1e09114e632915f0682114a8eecf7d0b3a3e4a8e9c4eb254a4aa28e7c4eb20a5472601c91bfa0ee0b2a8bbc4590f6945ce29e8296a2db0b049779165a57611c20d1c37513d6068a8b0d1611c5e13bc719516189ca13ac715515d9c6238e42718e36890b11842778484938f13944e392388d031a042924d6da4024d1c667892907a235b27e7cfcf149945460c49139837e086c1334fcf963e3f3c30d866d0c421a5c5839139168a4a9c5a051399682066474a88750a9a2d0c462912916962cfc59d8429212144c60eb8192a25309f428390a29f9f2c1c12080c7049606645a04ee984fa1ae67748f908d1f1ae434787b48b1700a4162858b00c53ea622b8547240e13425e0c3cb17813dce1e580de9eaf067c0d084dd0c693c9e816912880ef3d5c7d48f271ee63f3c7ea830b00ed14be29785aaa25f124410e4ee985260a4439785be90a33bac1858ee8832321440c88aa8804f009c0148ea2952f453c16e41918322214415d8a9690a321440c8406d814201b2895c4e526f5448e2c485c08f53023403c87a8a13704c4018812e9d2300dc01981329a8f02e40a58116993f453c1704b89a136327c6a3487d9b563862383c4a3171112f67468e9103863a3a07bc57b0efa12f443e86ed01ee1c1a88ec15d0c59446626d81d503e944161a58524a1cf1a4c30e923d08e5438674e84491e1d) (ReplayFast.packedGroup 6 0x1cb22a4c3d70a911e0602d8780a3a715d4945519b8af2474a814c41b23353c6e00e92029a1b03bc686482b80a23c6a3c6c2630f19154e96185529043136c41043cf879e20aa691d2c3261104fe2af813e922b0afc15e8bd9122a039c6914ff3a03e3fcc2919028a02b424c80a47f3857e1fca1cbc51126fd0b262b482a9072e0b221b9c2bf17b10dc61b98370a3870a1414191c295af0414088931915ad490e13e89908c0342a46d2446389ca1df21b8c62701ce429c1298179041206d430085c708c60dc42e7523b81f2094a918c0f502b2053414951f59ba20dbc6fc51dd84fa448a7efc5670ac24954976499393263f7a8cfc03702590c061808416a323004c20944978ab6125a884c5732211456606788ea9fdf3fbc212928ea2530da48fa4d999b320f5c706502587be409288acc1d07ae2fe2884c5750aee30020ecc23303b1413682681f0a20302840f9502181164082844c0b5133541fe2c986d10cc6187495c824aa0fb4c74571505d811601e411d504d8d5a07ca81dc4231c1940964a683d712553f7e7ef8dd4a00301e49974fff84423dfa7c7c44102ae10527c6c41d0ac648041d144998936126419d93909eff07c498581f28e031c041d14f7b8ae210948454f7385e635aa7b0c33f0fe9144e289851101212cf6212883316793d6e99b8cb69e73240c25682591ca30fc480a450ba12612b41f982592029142604d85090a16423c82e809099bf03bc62845d58ba23dfa297ccb1084a10c466f40d981ce0362296c5090a1602420d1d19f22b10586844932a81df03bc0b08e510baa16142b68f3904fa12c4851862d037e3d6c20c8ca903461c44297852d00e225ca7adc585217209f485a8f911c5a05dc0ab915f22213d2e1b7914a9e73058466580ee9e6f107487893849d1b0dbc4144e519ca23a345a44f3589f2136485a91150ac2157492182689d1b39440b080ef21e22792728c16101de3944665898c9ca305840778e5101de05842ea827d22be43c40af89db01be275a728cca921e22762665d0f10ada10749c240df8796037a404c4f90a7d17564de80ef02c243c458f416182c2278c2ea880902c227744ed858504fa3e4485184e112e6263406189e1254e1a4c35b910513a5264635185be9013058440489e50baa26444ef858916d709647744b598d221a949bd499188b215cc8878972901305844ee47df8b5207da05dc0bb007117560b089bc8903053407a416181de15b420e81610b561f7c40485d5217212043de91290169175607781610fbe20242ea4851826a00d486f48098bda09f420e816d02d6202408c926f210209ac2b080050b7d20261d1855f1c591f7e0b0827d01de10742b685ab07e242e485190cb0f2649ec3de821309be08ec9d3807902222c5a3ded27b04fa4b0c35f81310f7304249ca479382da05ac0bb800527511afe13e81eb03ca49ec08d826a8d1705b40b5828b26de4e2c04846338c663a32252c28d0e5d10367c78f8906123e32185c40d094a0c2c1848f34894b3ffc1878f36816721440598309061e3942206cf3920160c34800416182c20d646228c3d26722c7c0778c4518821e5c476840d1ef60f3405b8f8f1ef602dc8ee440d988a23b41e6841d081a12946218105232117b681291ea894b04cc91d812f03ca4baa206c41d022247ac9af88170f0d05862d68c470f7a1ee46268c4f11da311461e83e50b2a1b6434686d70ba61b443499339220a11543c1852b064608040b08163218a17b40cc92a70c6e4a4427643aba04a460a114c035059504fe2b1856725ad03be1d5827d081a161485c90a32196129485a868b13aa0eac13e840d2146432c25290b90b0a42d43459121131a09f496190a321961e6c85c8585216a1a2c06b84b10a4215ac2d685e50466457c21e815122123e1c049909f241e167473580ef083e101c83f8f611eb63d2c7a3813f04511a2e13e92c316d605ac8af8990894b12946688cd70756103413e8a91033224048658421214613846678cb70696441435b86bf21ce1a343c180fd08a1129625289dd2242276c962868b0482269a345d23112e512961d5840d04fa4b0c16390cb084242e483f83eb0ba21204894938b016a1fd421b84a5276e1a2c9d9909906ce4402252ccfb19c2242484c8bcc881b0eac13e840d19a23364252862d19a61f7c54844a5881a332c66c890107de424c82686d90d1a333c66b83ab196e0d641a58783207610842528f90881b0eac206879d0bab0964927440d87561754206827d258609643c9924f20f208ba206c27d0c5a076411980b5095642d45b091150ac2103484041d984fa4b0c14a8b5903b205ac04391790b7d076613e92c3052a2d640b591791c5a4d4c2e1855d0662076440445d5a1261752716c27d20fa3e422eac3f326b2175471692b1197938b62a492ef10b623fa2eaccfb19c22424213d26b0baa3dca1d5cc3f084e311c71689bd0ad64ef461e8c43275e312c1d58b1ea77f02d44c553b7a76e23fa1d5c4f903aa0eac3c253bd875a13642045101978644045e8468b99be1ad44838bcb01ce3e22002c0050d154dfe002937ea6430014990437d800a0df2774c0051dd1035600280d48e5f0014397479b800a1e6a900c00524011ae600286b89e4f00147935009800a4022408c00510211c1e002870689fb001427e50d3800a434a075c00501d5)) (q (ReplayFast.packedGroup 6 0x1b44349858d03324a448fc8fc1174246b425351c7883a471a589d0ef0d9e189c4678b13173209040d8825301ce2dd25d2cb9f03324a445d251c783324a444cd4d9987c2484a1c2d3012612471c9458385053206641eb8a50870b11e443a8d9921de1b44873838516cd488e52f8a5b09d6488a985c25905214a36088922b24f210842ad928ca613163412c83f31dad3dae7868f6aa5eb06fc10d8290a5e3006c08b421f843e0a52945d28b171d4bbe3228478a4e70f6c939429ba4364d94270829aa5b735346618d6125b6351208ac419022a0a9a976d2ff235d4bae2209355067e150a96ecae106962ab2963cabf15f62abc56c8369258d4b6e1a78f7aa5af0bd455b52c984fa3cd2962cd050692354201ac821006a4462960c43701214ae60ab8090a46748cc1448266a567019496052b1889603ba94bcdbf1bce388437e8d58a51f17d42988ee6a5170f5c5b241938ad2064c1bc4bb9977203ba941c079256549c64a482f512493c8e19983310b853b1618783091e452cae5958ee49d673acc0e18ec4834711940d152259ab2379c17a8e20a447293c52f910514ad43f656c8acf18be2b8a5accb5923f1011e0ea804721f911be839846e9d233a4498d450d8a1e1434048516f841e0a5283ac58320e943d634386b72745184e26e8612a19f36141a58d2ca1872ad455e8aa10dfa2ada846c27f271530864bf897d12ee15244ba4c1785ea42325fad20522092f966108bf5182e15245f24aeb88b6118457443c5957a2bac5568af3078a2b32846d22327724dca83dd2cd252e4dca34fc45b27361a7a0a6c15901ea05348af4d93a5e2364a83ad07b266515fe83a8c050afe30b283ac5810b06371a822c0ab06b53ac61a4928a8bb33ac42ec4da19b42359a300c60100412dee1608b7a808f157402350399b260f64701410b886e042a491c8210062446247fc92311fd18061be903887130e24300409f813e149a27dc26709f60a1a013c0271ca935ce6b98e6ea00b4734197853e9c1b24049da890886f711b41bd451d87a24012235c0f31cc90dee816846b00b6328a17ec11108360dec17e84148997023c96d42b78abe157415b44c180f601f428e446b8a2a40b426584c1010211aa6d5ce0d1b55408e1a49022a0730bf415b4eb19d62364c15d82bf1ab13ac615e82bf1a5d21168228eb089fb211427e8ca2a02b16bc76e4ffb879223827f0d0f51bd111ae2358ca320ea14727eec46b09ad230e21c88c29f334b7420848c39186404a6d0c2c11b4138367f78def084637226d5cfef1c1921f66d5887d2506108c6e94be7869e2f9a16fc2df10a91ad635a8cce9ed7360415d8d4a969b0af415f8b4c9e1b0af415f8d269e170fcc80a4cb199623ada29dc53b06b13bf61fc8efe8beb17d47854ebf8362228a72fce5f0386398275ecf0b1de20bb47824eb59d6a0d1c1a78aae9d6b2b8c1a48aa69d633474663834b1a05385e20e82c69ae74e7c74246c989ee1b247b586f291ff243c47f834b120d2cae742824d1d75254621c89230fb640e2491c92312a20d2448d4211842208ea42fcb2b22c1217642f885c92470d1c1a789229657240c5954d1b9dda39541878f009a233acc1748eb099633ad41768eb08b7716ec268437386e62f82651c4d109a601748164c8d8372433c14a47639d6e1d8c7544c6f858e3b9a5ddc07b011605ba5dcc2dd1dcd2dfe8a79075152d14be2978cb11fc2341247cd22523f112ce75f8f0d09663bf242fc85f11f12cbe6df8de7086238a2340c4e50d012cae59583e3079224fa595c95307a236da478c3591dcd230e46188f0950f44b48e6878494ff05642e885c094cb29ac0738ab491f3344468f48f5868e359a478cdb51c2e10c47ee48c3a7023fec7ee4897842614623acc4292335004600893250eb1217642e8d1a801f0aec007468f8d1e441242dc45914250a9e1ba83d3054e10523e7cc59058231a23dac54d071514ae20d811107710276846809c86470d2c88284550f0614ac1918201027a430a3ccc05b00ae07d23b4c46109de1ed2336c2bd25e9184e0a991070f320242103d16f1726456c10386128c633b4c76e84b31d79171e272921a87cf116c3f743d386ea4b2401f43bb8572031c9b4402f805e0eec461402f805e0f9c1e98b3b0777171c1dd88968b8f00bc1f389bd077700bc7cc856d083a179479c402f805e2eec01788f9077600bc4e643bb805e328c01787d10f9e2a1c2bb858f0d9e19b431386d10cc6187434982411d2a06649c6854d08ba117c96782b91942031c06680c918de171c377919d0c62159c6468d7318fe094c12883bb14ba08240a48274805f00bc5dc8a6508b60664093465f9e362cba1f6cd2906963602017c02f1e710dc60799286834b083c0df821d24e100be01785770b1e1b443498371139100be2bb858f0da21a4c01781a486e3116c8878a7f1ade29f20d2cb2b0ed247e2017c02f11e223dc47a928f115900be2c690f107da197c2bb858f0da21a4c42d91f9247200bc353916f08b6137436785ab08360dc40d2485b90b631ea1b8c57722fa443c5bf41a588b6189c2bb8241034a443c021837115054a3e0cc8bc08397072c292528b869e352a0b1c16321892da607980bd02b22da290cc0ef19b513d607a80bd016e13d2901c0f5017a02dc03c814d26ed216e42d8c6a9e73163479c472da432) (ReplayFast.packedGroup 6 0x26bc4da89b313524a9c2c4869305dd0bde2bb92cd221e1b5c22d85d3145228e417b89f4864728f45b989b6839709f4112827d144a28c44f889b114664b3483d86d7039628ba17bc58917e90bbe35b8bf4844b07540619048844701cc04e9211241e09f40e7915f0f3a3e1c2818f2318c902764cc8073013a25b413e8199252226244cf92cd132e263c4cd86d7039716242e98bf482c71384882409d933201cc4b6827d1e6a18b40cc9291211101ce039809d03960bbc1128003156635446b28199178234fa001cccb00061dcc3b88ae715fe2c0c09e83e5118104f61a585951c7a1b5c36c85d30d1a0c8c882878308aa13a4273813d02c5000e66581990006116c8fc812720b21a6434d83bf0a9615d432c86250496031c9b491a105724a246e88c5d1b71000e66581992522384c71a8885110e0d2c85d8c3512ce16540938e3d0192033436b854708ba117c11185d32116000c882863709d908965788d5b1c0a388c43988711996389c1a5895f07ca165471e86d10dae1b6411182250c72174c3469105089e1e0c2738de905ea4db48b48455027a00a486c42ef813a01cc17782db884e066417b8d511a6235941eb82da85ef066417b845b024e41642bb911485ef384c2a48d9e85df01cc7028d9507ae1654368866312be49ac6e041cb813a01cc4c38a37033228b4520845b024e0f94454409d85de2084039809d05de00d44fd8a090a9228b204ec07305de208451b4073870a0bdc87786d10d260bbc4108073013a0b0c0e5819923f211e48738d4d0572031c61a919d25b50b0e87786d70ba61b4435386930ae20b0c22d8e891ade443c1ed8a9a858743bc36c868d0dae192c36886390d260b0c1a6829f0696113c61a8f7b19e5113e8f5883308424bfc3c183bf235d0d3687786d10d262b840cc8479057a33fa161d0ef0db21a3436b864b0da218e43498e0f053e345a100ce0f1b96317c6f8409da1de1b3c827809d1a96355c6aa84e51bd61c0c21088331a85027687786d90d1a1b5c2e9809d04024c5c2e38cfa840343bc36c868d1c0236f46cc8d08813b387c6ff895906960f947bd87832086378a039c38505de0bdc41090ef0da21a4c039875d21de1b5c2e986d10d2615c404e86fb069a43bc3688693013a1bec367904f0dae174c2b88abd125e298c40d8819219e066488783e5256a10b4882908b08f2439c22e845f0402089421782c301921a0a1a6c45b262e3e02039c82121de1b3c82786d10cc615c481280731aae24746aa8d291bd642fc650842120ae350a039d02521de1b6434686cf209e1b5c2e986d10d4e198c2b889210ebe113c3d684e526924c5c6f591810a4a07fc427894d02920d141a690bf1d3601ca227d0251c0236f484e844f124637923afce1f1bfe256422a875f1247057c32fc41b0cbd24866c08d91262e363a410c4db0c864464923805700ce1ee484793110aca40b408691948ebb072c0cc91f921ce24840678d2c870b0e14177921103920bdc26e823321de1b3c82786d10d2615c42c6928d1996190c3ae8821123629641f28fc4923735149538aa4904343bc367904f0da21a9c2b8809d1042116c8ad910f25ad20866bc892f07ca29623aec6930df6027448d90bf1a811bee6c292a715710e1617b82ef09ba08cc87786cf209e4a346658643204a1bec52c8d4321de1b3c8278a591aee1b5c32585710eba0e1485f8cee8ebf378c8f98d8e8ebb25144ac909d12551bee2b88d811baa42fc4a642f78eba43bc368869305de0bdc3af803516a21bec87786d70ba6280487786d10d260664953847921ce229451482b9018e0f941a5919d1ef6287201ac1d5104200d44918009001a4674983856525ce465217bc75d21de1b5c2e982ef0b1a27c45198b4d05ed28064be931713011d7e87786d70ba61b443498c21033247e4948847914020b044fb89f50ebe27ca500ca03140a28043afc1d51eb11d76177858d2422483c12c87e31f6641e405091b48df7072c0cc91f913e9072e87786cf209e1b5c2e98571155e2ab43af875d0f5a4d2437d84e503952d4e23c82bd13c12d462b8898324ee28f25a6c1d504b23d642538eda813b1a4c04e4b3983324e3258ecae1155a152455e4a639c1e35842a48d9a8f7307544d1826b272e0ce43dc4a598e06494c7bd4a5184b20a5a25bc4e1272d0f6e27284b6870b0aec91f42f7944a28cc98b8a30853f4b8c14f42ef87b60e1452882ef14c643bc36c868d0dae192c36886390d2611ec52b8a4f053e2932177c3db14a20bbc0cc8b1d16ba15dc2c886d1271a0af45a542ef87b6294487786d10ae229645a9819921ce4e3488780c7057215344c7919d0dde2d442b382f6853f0f849098347057a35bc212842906220a7c1774a5987b6294452c858d1672332c12c84ad06b2318c8084b39a1de1b44349898d057a4bba52cd0ef0da21a4c14c8479057a2cfa528cb9f16aa43bc36c868d171e26645288d9916812946210842510662e0a213cac315ce152455943db94a20f6c5cf8b9716ba15245b743db884e43bc1ed86d0884f2e3c5b288cf084e2dd2528ca6321de1b4452c8693149e294404ec2c101392c4e16082bd24310f6e3498b3916262cdc1ed922c96732ce40cc8b4d08f12c4e160819908f10e161c28b1314c643bc4b686d70ba6332c9114b13974a0e14980856d0b1a096458991c721de))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa475382eb1d491ab605086ac8ee748043774771800600ba3afc19914991d767698ed907f23a1a3a5cded181e06c456d45c78b8e264c6e047279d7a45342fa422584fa010c1124703a32a159473e46fb857a486c90f84788783044493c855b04d903de1e0842906ce03da308c73d0c211b6e24791cc86ff0dfc83946bba1aa3a422e3c9931fc1070e2e386bb03863acc1d78e748d773a941d78e728d67053c0a890ca8d5f4c3c35790b301fa39c2357ce5b1cb9171e2e383af1ced12f625e8762879703cc9a88009003a0f2a11eca971dcd08e6047910282a7020403a823902a608f229ac5350e191a8e94192ae8cdf3afc44a464f81de34345898cc88c9b1ff4134463ba4160bfa31bca7101ce2b1a30ece7b074917c603d913a8bd33af47738599193d17261bc83a48b8f3acc7da421da10e08748514575a25a47342de454b88363e622a3c6b3052d149e19f85e88a2348949a2450f9f0e07da279cffd052513b683b925c89d3440482644e7a34642ac854445f87921f3222eceb1069632fa22ac44d0e964aa20ddc1bb06fe309a227c539094d10ee1f183d511dd109e0cc88aa87ff41dc779416389de058c8d88b5887db1aec8eb411f90ea13ac0b2863d0d221a4c104904f0d6e4aa42928527085e047a060c0c1212a03c21f2d20b06090f4e1ee8ee2879f0af432692e287970b2c1d243c586921c9a1d0c359058e0fa41d043bb868e463a1dbcd690582368a1d0c5d921260e2c80f42a799820b04153438988320e221c5c8451c2a23d468e438986ea3e621a6cca309aa0ce4723432b83a24c4a161c2bf057a314a138cfa71fa23f1c7eb84491e19059e04a8166840f0434136419784fa193c0cb8f911ec216fa0edc33b067a170a093c2db01a9010e3dc8d528007032c2c680150716000c13e930b03b6289c824826b0ac2055c0888e2c800700540ca80cb00060efc02181270a8e164436890e707764e32093d0590ae215dc1388c1c80871ec4001c01505b606541c5804301961654368869323f2439c063812708f2115c15c8207083a46741d38567260e000c6b2891b14ba34e2001c0cb0586000a16dc01f24d1093e7e6908e840f010c2c6850a835b14349cb41a99ee6081a042c38925a9010e065804303b20e2a021c0cb008615b420e85e50715010e290858d071608cc1a680152616065413782db0ae243bc82987150da21b3c19586930c3a189c8fc8b1d17ca090412792cf2522416423c804304a206b40d4802d015e117427986af0be21724042881b23121ffa1a6c0cb07161374119858d002a0d341d084ab25390e8626e839783aa3f321c5c19f00290e260eb8d228643138404d42c584b23eca138d059024e15dc1f288ea82c721d495586908197058c1918195071226a42bb929113e6164482c86d108ba117c9c6898f13ee27bc1c58323032a15dc2c886d10c3a090439d824b005a1b3c82786d70ba61b6c02184db0136141c0ea84e113f63ea484b89a50a4a10b4217827106a60c84341863b01960b121c4c163064606541cb8577252227cc1a68388872f058c4d4438b935215dc1c4c323032a416422d89f4869b13dc04d819e82c70e24191819502c600bc4e892911396141c4c5416387120c8c0ca838b0aee4a441a6859120b21b5c22d85d3148228e4514858904fa18b42df816314790d36191819507120e2c9488577069a16421c5c323032a26ec4d79291136626242c4827d0a0e18b42df89b5136e13848aa91f8871315c41918195071243bc82c86d108b61a4c5a943898646065494890ef069b1b443498479057a0d321c2c2f3244d0d364c689df21623ce2100c24304010c8e00a89c9002a26fc00a89c3137a00544c582bd079e49cc4e6803513810bde160838a85df09bc9cb42a7857a334a13fc7f31c1908ee13e83b684470e8c38091bf07410806236913083971064153416188320f4a09ec33f0f2502ee19b8160813b16a43de40778af6479a039c4190176468200ac07304fa01cc2c681cb261608c411d92c3002a162412c8396802b01cc2c6809d027a072c985822b044608ec00a84e10442129c10e85190d46455c19c833f0aaa15bc93790492742041405e81c903ba077c10090fd0f2e16ac08e812126ae01dc0cc934c802b106c13f91230a2210dc00a87f484ff14643518339067e157c8b3423b80e602740e5858d261608ac11d85c3084216fc2c4856f0ac2088c09e8267210207240ef87970b221b4433c827f258e0f1486187a315ae2aaa13fc0730b1a04f42df8589094e0274985820f0446170c0e5822b04764d2c96185610c9e442c13381dd210202f42aa81df0b56047409080770ade1e5c2c886d10cf2198c0828421044206649a690250cde0fb4974838907fe0e1c1248ec51a8508ee2df855f0b86106c21b843526b61fd2111c1cb104202720e5c13d00e6072c111827d0b1a4c2c8ec9295112e162412c86b8844701cc04e81cb027a09f42c6850f261608ec0b690d68397072c09e80730b1a09f498585c320ba4a5421d41cb80e609f4039809d010e16fa09ec073013a163409e84dd046647f4923930b050209fc8bc8b3127321624255413d813a02d49648072813b088c04e8073039609f4112896f0aee09042c886cf12fa189c021898312ea1cac4c0813d079625e20e5c22300e6027413e822503960664948832305ee) (q (ReplayFast.packedGroup 6 0x10a41f3499ba26e306a4cbc1b1132d266623091f68bf3399c0e0921081f70a2c8438e8f1d6e03f407d8e610bf239d24cbcfb3210e3aba4c9c399058d263e137930a8537174c32b8697246e0af422b829a898f49e407081112052131c13541b7845a06da4c4d24d0df925d60cc847923fe092a4b3cf5d0b3a3d8a497c3491e0924ae761859d1d950f4e27b82bf07a524a60d887e19d5e083e10792f48b1f13ac5ab442f8fc2032c924442d89ca1b7a1a9c19915b50b4e28693b083f747bc999417b8ae2163c367904f085a1b44353869323f20b4c8958deb16e20d4c0bd842f03f5248e2ca86d10d2611cc8fc4921867646e248dd0670516432a487c27d214523d6856938291df06649b348eb831243040f848d38902056414a48cfa11e00ba454d27112c9225e7db8fbe910f09ec14a44858a6217820d9d30503661212442c6471491109e21388ce90f7179c7e0425d89ba044420d85e5010e156c12e914724562de48e187e92566150a43cc11109ca44ac5c981c905e621ce9d5826c813f139404f4871879a10a443c452d8a5a026a40dc34717cd09e60e7827904d5205e2708b5885a7139416947ad83623aba3c1d0ab0f051a062d2853921b9182603381f28bc34e7476e44f795722d8c5f78c6909ee4c546c081990bc208cc26e860903e2062474f45e195722fbc27b8d831b0211643408c690bc23a542c286910d3a09f4902917689ef3604693868109ee361c1ac8ccf06923c3416387ad1ada1d9227bcb6309ba1a0463484a30466150427b8d850a8a0d0431583bf199e360422d91651a4d18266c18ab917de399c2c0931512523abc12081c501623aec304906d0c4e48ec75b47ad8a42333c6938359058e3dac81146819b0236240018c688a33106c28c45e19b16361c55c81991b0618f498a8bee898301c4260924a8b7706fc2c4925484230a5c10882928ae715cc40d458b9fd6410423f903086af03bc489430f9f1e10e2031c31f061e0b9c04c835700c5152e187858a86ab0c3c1aa9034830b06140d0451f87ea495a28cc111102d13062ce8d6d0ec50e5e12c84f2824f32ac0938a3a858b09f4119909f27320ccc847851f014a354a093c2c504fa2e8c09384dd10f612ac84f93990666423c1cb851e858b2e8c1628126836f073c0f94127824e28ea0d6c4db03aa4e5c4d180c3036e0ce426090632099049e0938e2f174606b403d808f039e08ac13581111aba0d7c7058ded0696146408d91171c560c0c17a8efa8a33049c5d181ad04560a520d6c1271c5e2e8c68981ad011a0424134826b0ac2382c2f081d5069e14642df8ba3024e042413581d50382382c1348567185a38c48ae8fed203609347ca815b230e40fc2128dec835b049c5d181ad0a9638ac2abc4db22f607542b285ba8a9706b42ab8e31024e38bc7058f071bda2de408885670a9506b62ab8127185a09045d1887b0fea01f40d68e2b132215842b78087144e37b46e381c906de443422d8e1a8aaf049c5d182f3134603847158ded05ea3572093ce1b04fa38c413c826f174630b443d868109b607542dd85630aca155c2ae846d04da04143d684e109a628ec4108111021a382c07581271bda1bbc8768d968f5b115c13e8e31185a15f413785b30dce1a4c74a8af68d0338bc13e8e31185a15f41378e2b0f5a1b9c3498870813f1eb437585d323b61f0c04f86808f6b11dc33487b490e34a9c57b484f91c6256c4ac92e112bd211663780ee85bf0b7c75e481b8b0215e461d4819a24227520e1c1c30ec51b7e21486df0ef91fce07387f30b3a1ff677a82e1003a03cc74047f39df20b8400e80f31d091fae42e85b08c53002c31447dd87ea10e23e6cd5d1ace4aa46b447bd82da02423ddc0d306f1179e2f38b9c8647067c19189a08f7301c44b647b1880e10e23d1c1d10169010e0218f391a391c5687786d10d4e19e421282f50e2a489c8c6826f0a9a0414469826a8087243c680804301de347c5e9824101b20f9a360c5a30b0e12a2021cb47189a09bc3f589e30d8209ac3d18d1722d6048c02147a381de347c5e989e304de1b04135811119ea342466282410afa116c17a83e70ed30dbc218914a8d8334240778d1f17a631344f18cc504de2a6c0cc82410afa07240c481d51a2e1b0466b8797121e077c0f1829107ce2da468080e700e20f342ce8f6e8d83116c68786910d4a173c8ad836905e6038467a4473832a00521f3cce107ce03bc6758ce308b21b046728a93033211cc348869d0ed22f1a360cc4115261b040018ce88d8306643608ce709b21f7486e8b3b0e7313640ea82332422354c7bf8e6b05b600cc0c390831e4e4c4493346c181de33ac1f38ce30c7a06c45e343e796761ce42b58c4113ae0f9c672846509b6208493c850185b64c1a1f3cce101de33ac2808ce71526275c65c81990d82138447c8329178e0bcc17a83090afa090466e83e706ca35aa39cc5010f46339a280cce10d8213dc280877119d1140662080ef19d6128c5e3857d19c22cec84f82330ad61b0427b8ce509ba140427087dd0d96457c13791db0b56423c0e487388d831b0404d8b3a8347136c3dd818903451b0654986c119c21dc467484a318824e6459d46c199ce33945e3824119c203bc22d8199254e33ac348869709ca15f44eb904f0d8216c447c836507ee10848c38cdc8f4733a42908f388f27) (ReplayFast.packedGroup 6 0xeee4968963129e0eec485446b81aa168c063855f26e2036c1d28e6901e6399445143c386de117210ac0d50b46031c2af9371042a35c406d8a10842b4dc406a80cf1271035606a93710d82085423580d50b46031c2af9371078511ae4948ab487870e941078eaf036239a423581ca842b4dc410786cf07861b0406a80c726e2419c75781b112ee468410a84392382404c1e6889087871b0406a85a3018e157c9b880db09ee10a41078eaf036222cc53283cd07851b3e36080d50b46031c2af90670df2036c3678ac28df303549b890671252261a367c1b10d8f4dc43f046c181aa4dc406789290395175636085a48787175480940d5818e168c2af937101aa0e9473481a701e6399447288df11c609fc1e788da81ab03545f88bc526e22fcc5f68bd9079e13da06ac0cf058e237c3639371078629d45e78c1f17c606641dd80d487870f0c1628bc308b247c45e543c387862f841dd8c1287870f0c15f90028d8f419c4dd90670b46031c2af80db22b22fe22fcc62b046617e43b1463f85c23a0478483b51de90ffe1ff82dc8c1721fc39746078846288a1fdc375233a3bac20a4307860e07ec1fd90748ab315643b380f90c7d156672f8e628a37123c8938784898f020c408852688f301c41e9cd73039500b67768e6d1d02395401681c7827217720d3cc13098e0352081d24b0b3a01c206ac9af17be035427b82c108f21a643348bcb07a6238206acccb18322f7c06a8bcb06b20d245fe88e107a23c0206acbb714e223843d383eb083a13d406a81030b3a146a081cbcb1d5a1e5c0cf84dd18320d644978bde81ab0efc2b590e70be6182c08181c7038a057c11081a7052e166c2ce80711ae60b6c735839301a9146e47080cf09ee2f2c6658bdf06b230641a48ed4898f0664538447384fa490c93d85bf00f604f40b7445d879a49b2222c5a9190d0f16088887286db0db4450417b82f612bc3b8417b895e05ec05a889302f705ec26e84af123a228447b87151996251493c841b1e360444915855926c609e487590091ad505ee87786d70ba60f1498b891d078a43bc36b85d30d9e413c2728deb0a4a1114491817a878b15c44ad845b221e072a0bdc8f70dfe05ea1dcc2bd07890d5e39c91a684ff09fc48882c5000623b213fc8d906ae23142be88ed048215ac1dc890d09b62264410879724f20b140ca82db120209fc482930708f20da422b860687730ee422e8043039615ac07782c51226116c953819909ca1a4434d88f9209e189446c82410afa4b3c99685b30b9e031c1fb826f1132131c482445d8772117427088c501de244c277890b09464e64476445d91da241c0778913118a08cc26e82c50772072c46c869f1216128c315909f077e0d0436f83e68773244407782c51226116c8b8836d8332072a0d4c11103510dae067897685b3492c0e5c8b9115a224445587e50396000c45f41cb916e22c416c88bb0396332c26e81d9075a22cc46091491169072e0e588b885b322e42b588b10df2136c8b5882124f21e5c39c82db116a22cc06c930722920f54917855d21ea23020e5c0d908b60b64270890f21a106a60e591ae81b3260c54481a901b21dbc13e836d06d64b2c0428a5f006e20821b5c36b06da15ac20e91a714bd0db61b581a904fa428c3b790b90b0a3e4406c80b5032e090c0a1836d0f2e027435f816d02d61cbc00281ee86db03640d4836b0ede02d42c2819715da159c57d8f91155e2afc96593af265635ac56c436b915e2c020d4cb0303522c0457680d9018e43bc36890e708e62a220d4ca7903522afc1b68ad906ea0daa1b6ca5f0ad606a455f841d234e2bec45e8aaf15c60bd40fd8ace86d72c0c5768a5f0ad62a240d48abf083a469c57d845b0afa47ac8c3811107720bcc19b833508424cac13c851b246a007c86692e515e906a658180d9018e2a2452f857d04822bb45578ae30eda0b0445e83d9071a199c33586690d56189496781950336208457d845b0d8e1aec1b2836b06da06a456c40d99512260c4b9841d0ada22bc58080d90b0a09f47c885bf098e04f47168109025d03665678a7912e6260c45e80e715c6107427a82410ada2c0c21480d904de131c56c8439060e3d24124810508ba3dc2457c8af151125ce53c8abf12e62c0483e8acf0aee164c368866300864ca45574973957e2b3c0218ae312e62c0c1dd8aae92e72b3c55f8ae300860f542c28a79117a29fc1f593a4827f156409f43bb85760eea05fc0bf01e5242605492ae90131364404457fa21215fa27ec4d909f90f7e1ef903886f711941bd40638052018a457c00315d91f964578a6707ce25cc2268a95079a03bc54f930d152210746658043151e0d2c2168a4d22d62a6235dc36924123f62342cfe523e5117635d8132889b29f4162800315390b165a08c47058a342c4ee844d0fca137486e87391a0e15ac1d687970d0a33bc6688cfb0cf60da44d2866527590b162268c4709ba1f9468682c51a0e43bc368867913ba1e5c66886850ab61174367904f1a1a42f45fd826f16f233ba342c44d09ba1e5c668927908ba33bc8948cbe858b08cc26e81d5058a090c7bf42c5a16216348bd84ab058912de0918d52889b2f34226845d99f6267c686444d99f6010c22e844d12120f341f3444d9a1a15f40219281089a09bc3428b41209e4cb42d884b71a0d26961ec8908933f))) (q (q (ReplayFast.packedGroup 6 0x5b407e8e8101ce039431b8023008204a408d90dd03ca09aa020c06b01aa072c145828f09023a0431b80e7258605ac0af81f7241e136c06c8a7710e229ec2c2868b08e6246a011ca690eae01042b582471d92395401181f903fa07fc7638fe28047025c36290c500460c6c1a18f5706be3c02123c1ed055503f624081cb033e03f47b78f851ef207fc3668f130252049455d83a903223e2207ec0e7149101ae0358ac900d62a8c0e580fd156a033c1238acd08b6284c1ee87e4848f01ac55180fd156a0b040e580cf14da09042b58247159e18ac26c8acb0b02116435d8ac524f225e2123c06b154603f455a82c1039614841238acb0b0e167c3f282c707ba0d241ac8764848f033c42d83d9158d03f603587e501fa1e5c564806b048e2b3426d8a52848f01ac12380d915460af41a481cb2472271c3498ad30b0a2b1c1f190f4848f03f420e806b1062294a07ec06b12f100d601a898081630624928406b88d602c4315806b01fa0f2c123889c81fb01ac07e889c88d701ac83b82cf00d61ac483b83e708d601ac2ea446b9d523a8c17482ed1d4a417c753424787ce0d6423540fd941a26ac4fe8247141d03ee357828f0ab103e6725819f0c8a3d347aa8f531e9e3d4416b866e816301ac44e855d00d602c44d581b101aa03ec2fa8eb701fa03e474784811ce917d60e0818b04cd02c62ae806b135606c412080b10bab0664507455d942201ae035855d0c562ddc87885d484970664160824b0c42188c34b87b48bab0f9c69b89391ae2033c1ee82bb1cda4e3c77645598ab21d8a2d9c19914a915761f385b30b3e161c2ae45b389521754464835907ce16cc2d484f508d516ce0cf835907ce1e5c6b685b30c823aa22eac35907ce15ac2ea92790f2e35b416385f50b663dac77645f5922e24dc49988ef124d175606a835907ce16a426d84f508d624f448b870f126e23fc49d819906520ee44a082210d1649ea235c5b31b6a36bc69a82bd06923c0473f80f908d62ff22d9c3e31e020d3c1a38d3a80d711ec03583e7095215761ac851d90aa2e6c75e44758abe4902128d08722dd07160d8845903323a5434d860f038906ee378914d18c901ae23d81bb04a206ec006847b003e06f400c83e705c647345cd832f00fa082c6328cb11ada01ac0d88d1b17b509461f3856b04a2007c0de841d1ada0b1c1d9c5f51dce14f416d876283770ecc20d81ba88bf06c458641bb81aa11ec1f382e1076610746b6856b1c2e17d477385990a7a17c446981bb0d9e06c47768e81122a2ffa1d9c56b04a346b441880b4842b07040c5913882c73bbc1768f0281ab09440b186f9042a03542d185610abe419c06c83b30d8e06c461c8c031ebe117c06b8c190852404c75c906e88bf46bc46143b384a21be410a937101b224a460188e7079a3062128c1630b46157c9b885a520ce094476b8d6d074a46bc92f86b120ee10e4170820f24963b6429e860d0a5d0a3673591b684a31f940e58ed707a20f8c563416384a2058c16293711736419c10a85a30aba15841468fb30fc6212c418814f1c2e05bc37085d516be3192146cb75033e0b5428e84271f7109460b186f918461be410a9371125203620b1c6f904a20a3458c86f904a20a343d99067187208542d1855d0ac24dc406c81990baa058c618428d84a2168c2b79067051a3ecc11984dd11d60ecc308924a876729b453d845f14e10a369b8906704a2085422c82b9033e221423a8691209e083c146924b052229b453d826f21d229c2146c5a504a24dc45cd819f110a14f43c98b0684a3035415c8241042a116437c85a30ade15842af90670fde20d4348869b209e189c31292cf032a0664340826f04a20a341d992f9101a385c41843b3948a3ae48fa428d81ba09bc10a85a30ade15742b0937120ce16cc2da84ef07660a343c08a530baa2b32146c28d1eea072a340c6f901b20a447d986811c2e25b237cc5a526e24492367cd111d6d0eee17082e3003e2ea210ac2150b4615bc9b88adf20ce2be452d8acb08be0364214876b14ea15742b085d515e62bac1dd91b1218d117e21487e31f661f940af826f08bd08562d1856f0aba15849b89067042a1ebc6008c2f183e305458a84290332175461491f91fb61a44615904f0f123eca10ac0d50b4615742b0937120ce1b3c0cc92cf0c421a5c8fc821510b22e4470385d5a2d61ce4988886921b645ea10ac6cf0332035496786210d2e47e487386e726e2419c37c86ff079a258c367819901aa439c37392cf0c4619a4310869723f21bfc42b821526e2168c874877d04de1c540cf8b670baa225a38ac5a50ad63ecc83246ff8b4615849b890671b922ddc6e1916b0dfe42bc6d5841b14211bfe137917a8df33ef473580d51ebe00dc10a85a30abe4982367c21501aa168c9b890671bfa36ec70e84290d9e404c83791af10ee3632367cdbb0d8337f41e689568bab46bc8374215a6e208545c8819f17322ddc5a18a5b03320f247de446b848225d210ac215271e085406a937120ce42140798e65125a258c4a78877127108562d1855d042a11ac8b5841924ae39f2235c21526e2419c2ea84dd0fc63ecc11986cb102908562d29371042a12a21ddcaf901b22bcc04f8ae8842b43c483c87e281ab11ac06a9371042a34ac067891e842b11ac06a9371042a419c6b682c70776033c6c682a72005) (ReplayFast.packedGroup 6 0x17ec7c68e69083a15ac09d85670e02120c15284a10f2e01cc01184f50386437c8f4828902122c5c8728101025306640d4410191fe04a4080413b85920aa4114813481870264039806100d6107427a80231736070c3cb8539095102ce3238299084e0f3401a409980460184039859f0b0e10742b5873d013206f428e853b00e1026606a802300c201cc2cf8587083a13d439e827f058a06f4038828f033218ca039c061083a15ac0cf82db23c6184492f93690f7606043cb90d5030607a4030841d0ad6469c8d78305268e497c878855f0b3e159c254835900e6025c21c809905ba0c6c00081631e110266773800120560c74192902e812f03bc28d8ee680e701840cb806d86b20184035841d09ea14bc3ed83d121423c0440d81a6800301849b480d5083a13d41c08eef1cae3c0c0368099206a0a2c08c854b0bb60504000829d0bc63fd40fe8fe880db02641aa854b053a3eba030c0610c22018403686b10c3901b606a859900c201b427680c300e615ac35883a50796159c35790790d5a1b2c04b82ff0166274a036c4ed00c2030c13f86b10c3a01b43c286f1251e23c204bd0790d9608f2036c0d504fe030c03987db00c215ac35883a50ace01b40b185e90c562542036c0c300e6008c03583590c5605fa030c0c3004604ec03080730fb63aac0cc88a080c3025c09d80d5018601cc011806b00c20ea41d285a926a203ec3578189033a0a3c5dd907909d206fc322806d0c56444c07e8fd31f963f5c79282d71f910186030806b016e008c0618073027618cc0cc85c71e120f3451241a98b8e0b141e88f0880c318a483b80b700c105fe450889f11463a3444a40fda6ba10a4303409782fe03f40cd813b018601cc5cd91c90796008c03580d501f6025c3ed827f00820f244a782d503623f9a0bfc0d501fa066c09d80c300e6008c315835902fe472407d87db11fe3c0a0cdc73d037103f6469819b0312067410a862b06b2472439e90cd00f62eec7b386af03de109c07e419d8776161c24a859e8337234c09d80c300e6008c035819d033612f43ed8eaa833b120483c8f690385066e011876300d605a40cc817f097a25320bfc0b7079505a61e483cd04fd04ee8bf80c38ad604ec20c906f087240842cf81690186087424a85bb01de0e543518ee682d304ec20c906f0b3e0354941843902d20a2458b90a302ae14cc106826a82d310f493d40c382761064941843d0872030c93d40e581ca3dba061c0d5027616a420c8289258605a400f800d20ee030c2e4416982761064837859f01aa10e41448b170f524dbc0b4839f177105a609d841920de167c21c80d505122c5c3d4936f0b522ee4061d06f0b3e0354035928308720a24851913d09c2174421080231ece03ec0fa889f113607244c480c3114904ee09d82230ace0dd4840843882b3087484690cc82771e4438092d30745003e46d800f11b904a60cc895f0862251208ad08f04d104060cc8427234e213a07ec793131903767aa8fc3253503369a880bf0ad1032640c8e6c812f008c03580d50ec60a3c78487db1b5614bc35782d501ba1ff204ac4270c8e42847e74061804601ac06a828f177641e486682dd0385010602083d11ff5010613f83cd179500e62c18241259e188430d86970c4e173c01c86c123f2381c1e68960807309042c181b1105a118412980e712b100d60738e80804701ac0e580410046072c035896f01ce025405b8629006a06743228f6e806b008c4be806b039625bc04a824100c200e44bd830712fe1ac422d80348073008c030856b083200e48d791a70229025606a802312de090403581cb00c246844bd8095019a03244be80e70b061cac3949333060e07ec33a82a30bae429c129820902fe172c2e681b508f611f43f94095a34225ec0e5896f01ce3d1c2e88f65084625f2030c06b004601844bb81cb06d6035c74d86610c4e25bc0738241214e3d1c137812880c3072c011806b078e25da011c1cb00d6008c020c3d10fc9008e030802304822aa40358583008215ac5278095083a469c556845b012e0ae4556845b0fde0dbc0d48aa4812f09040e5806b235e2a941838aa6812b072c55080cf085617cc080402380460254163856b1e6d0256011804100ee15ac7c48191083a497c8d791ad0abe159c1f2859f223e103203bc0f3029a025a011c02301b201dc0ac80bd016e03cc07a84f50ba2234c096801d021e022c04685a92196488417f9037106e44cc78084b325b901de0208e8080c3010401181cb00d629cc53480fd16d201dc14a915f00c203640cd81f91ede07a486e407794d201dc53940618082008c0358b691eda03f453487530eae072c2b5829522be3e1406c813b03f2469c86e8a7703d6077c7898f77012a018410285db0bbe18bc2f185ff04ee0d140b4857b08523e2a0fcc41b083a29bc5358a7108461e0c8f94129817a02fc13440fd833e22147b780f3012f0024901407780ee29c2020c0971cd6067c03581cb01ce29a406e80230d5e46dc3cb90f103d2036414a8041034d025e03581cb01ce29a453980230c6e01dc14a80fd0462025a07ec02300d6072c0738a7314d218dc03b80e522be03641a58f0106be3c8c19883331f5a29ea072c0e7012f2214754407780d6010406c862b14ea0f3c3f2404184de01ac1a5807704fa29ea011c0d5039601ac145828f0902)) (q (ReplayFast.packedGroup 6 0x202c3cb87428167000402a81fb07d61e5c398409980aa01447d2867b0cca00041df929323e61c2415d8704812f208c3898097101e1d1425d8796812f00041df8055009e033c74d86670cd6195c2fb87a101ce426407f83150fed02560028861107a209c00083bf00a2025c3d285851f22108404a409790ce1e944138001077e014421880958dca1c5a002c005012a15ac25d92790de9025600083bf0ad6025425d92790e8e015402787370e76033c1a382bb071a4c7c18940958ad6025425d8710812b12ec93c873e800b0254440874f08362184002805100aa02d4088827921d6025c44485e52322156c722871d066e01fa04bc88d00ee200a04ac74f009a0bf4088878f03aa20848ca85b900664a8a040c111083601340288055009e014c2d5922b0ab6390c7228e41066e045432e80a3014a150a03bc055009e014c8c99168800b01dc040827d08161d3c0888d6b010e461c085826b0b7e001409e84cd2725020625d856b24f21c44398873f0dea16147c8842121321d0a03bc8610e8e15ac25d927880e747f4034406f81961dc4035856d083a469c0018b2900de000c0358b05000615dc03986d3163d01ce21080cb0ee2000c0398077167a2d2a03bc5910da21b5c36c86930c72192c346829f166901ce07782bd064e393c596406f80062c84065806b083a15b48d3877080db158c1ba8377260d01ae3b880030b1a329c035806d18a62c8c5d88c3f0cda136c2bb8347064e164c63686d10dae18e414d8311235231c2036c0030a9230f416191fa80d7000c2c68ca70f9e47ec27b406980b601740408083106d018e9428e96805b001c01640618c6a07da020c9cf0196272201cc01f007100b600b802c8073136c23680388077136c0d081870073074c011402180424a8c3a84035a72a0a5a018c78b034100b62d481a10f31009e8e881308047134495684d48013002401d89eb0dde045a00dc32b0169003e46691d31ba5000601685870b3e003c245849501aa44bc0c4801b0c560d6400082c700d635b42b58ee7108a09fc02182c5019a1abc780828b1eb64c4c16381b9219a3fcc045808f0c9e1ad422080f70852148c7fc400f803600b43158359000235b42c3856b001e39ac0cf80f3004607b40f390fb1efe3c041bf88ff24f21ab43574023805a18ac1ac80011ada008c47f8f00804701ac016800f1cd603cc00d862b06b200041638d6d1d02346c73680e7019e2f62007c00f003601ac06a8001005a35b42c3859f0c56008c2b584c1051e009c9a880bd017e03cc07a85d114fe04b4243801d011a417478480fd03460c02013c0d50002008c01684c105120a3c6b6800f058e009c00d862b06b203ec47f8e811d32394c7d585dc801f006c016862b06b20004163806b01aa35b401184c1051200c407980fb001d00c606a8001004600b4260828f0c560d641638d6d0b0e167c2b58009003a01a486f809724f210e478485c70a5e0664138401b800235b401180d7051a00d4092812b26c200c486e801b21be32343b1403581aa0004016828d00d602dc3158359058e35b40118039098200d4144800f84fe23fc7708e81161e32c4126800e80730004016828d1ada18ac1ac82c70046067477382c503323aa201ac001005a01ac05b862b06b20b1c6b680351a363bb41b98bc2805b00b4254802d0002008c0358d6d058e0d6475e82c50086409c35a864f0eb20a9a016c001058e00040358039008235b42f8832f037e01840318e6b236e00b435789090c7d00b60008e6b236e01ac6b6863f12122c240168e9880c701ac01c8041065e17c40df8061000235b401185f9038614f4059872701ca09fa030c0d5000235b401192cb05b60ecc07d827e80834d0407a40398002008c06a856b007202dc05f80f300ee05342f4801b001200740378819037a0b8407c40398002008c03580411d7a427c0cf8038808300046b685210ad60104735819f05b646dc0dd8f011dce09fc06486af048e395477a80631dd9010606a859900d600046b680230ad617e401c85e91dce15940c5912d05c21b6c8d582e30aea1d8c00f801d001a4b2c03e808d0512472c27e80b50166037201ccd6d04fe0b140cc8f6f01ce2c1a000c02300d615ac030841d09ea01cc04c925f26d20d94063800100da43c48d680951d5200e4020406d80020264030847524bd000606a806b0046018404c9369083a13d403980c3235e0a2c0b58b17087200048b580950c5601b475540018c560d6404c91af01aa030c145806102d62c5c21c936901a64b0c105861902320a3c92f879706ee01cc18284df105607bc0c481cd00da3c243fa816306360002061c0610132497c2af859f06ee46bc039806b083a13d401180c30c560d6404b843901b609fc4a887db02c5036e21c81290c65030e030809926d2034c36e820b00e60944100807300c2026492f936901a61b7410582510f46498a04cc099018644bc0cd818900e601842fd873d02b206f48668c8d0c56122c04788470f2e0eac92b84d709be07bc033812506f2036a061c0d500e60184035841d09ea008c2b580c30c560d642fd813b051e1a2c0e182a5224e0b3c1d580fb00da23fc0808fd28277018406185fb1f1a39a4315835901aa02642cc8073083a13d42b5813b0ace1c0424182a502821e4c319827e8283035403580c30c5601842f680990b32) (ReplayFast.packedGroup 6 0x2e247c940f98002323a07bc6870d6e11440af8529044249ea028c27d00a2141c0d640e581de036a06fc01b25a9036e67c80db1bf637a40018c9281b7324c6f480df1bf2036c6ef834f01c70d6476a40db81b6252c56e819914aa35fc000859d182236b40738a23083a13d474240df95ba252c06f84a30d9230446fa8a23033247e434d8b8d0c4a13743cb92cf019e35fa06fcde915ba37bc0e28c1081b7252c1e88dac81ab0ab415a84a0819b3aec77c847f1e21032e2c48585024e158412b91510f5903260c482668187161412c8098816710d421b822e813302642c4820f1d5e0a4c1488585016603240618711019a3ecc06540cd833e005409381b11309032e2c28589094e3c2a061c0b30b12083c14882930b0a030a064c5890b0a155493c80c38902113c3d540b3813215845bc85851372000c4d840998b12083c7578291044216142b780990842170c27080b301863ecc06480cb27423062065c0cb27423822065c7ad27420362064c0c30b12083c04c82931f6616242c28eaf0166000c0af8481094e1eac60480df17fd030e2c48585041e3abc04c80b3052210842e18293014e44f44818e508167049c3a5899b084602ca04cc589041e0a4c2c28099019629842c48585041e3abc065829302be026406180c903622c6a065c29302be1624107809901864dd4149815f0b12083c04c80c30192032c75781b11621032e1498589041e02640af80c326ea295a064c5890b0a049c5c880df1709030e1078b771d5e117c52940b3980a1eb456840998b123ecc0598003018602646dd40c38166057c2c480c326ea301c56a87ad1bad030e05980031f66057c2c480df013237f2059cfb30b0a162409380998b0a16242538099202e076c0bb40998b0a162425390170b6e038a040cd77010235f40018c668103333429084f7069e33346bb8c6700020efc69282c706b20af43ba407786624ae202ac27b0212221c09781311f6209aa029ca43147e1394523404d809a014c02a8375114e20cc6b583f125d90156026896512a62524454893f12ba23a41b78505208d014e4ae80530d3219a44988953124a4e0c49f4053926201344b2881f124901364ae804d12d623f439288d5114e014613e822503aa41249cb806504d6055c286404d809a136c46a404d800a01344b488fd0e4a1c7c46a88a703aa20847e688e9032a013c093863d0362047c4a9404f83aa1422026c8d5039623f4858812711d209644cb402f851605c2002c005005e00ee4818594805f00bc01d8077013201340018004809b0014026805100aa013c02987490836044425d85ab1c8248ac040855b1c8a390c19b82fd16f2195446781e1248d02663688679000a014402a80990006032441f40998da219e435380050132000c0288053107e21ac3fd90550a9a47b204cc4d90f2e0014001874880ef0014001886c807700bc3688005000618e402a804f10a645a43fd402f8ef21f2c00287950aee00bc02880550196164436886790a321f1c201836f0f89001601d80050e6900ee00287d5000a1de406a80770ad6030c01d858525e64bdc31d81d501b609842dc403b818600ec06a8077009e014c066809902aa02cc79880e506062e1c6a940e580ee013c7258053065a496479781351e3e112420e84f7019e1c5a059c26303aa04b492c8302813301dc06a80c3019a4184027803b1c9615ac06d82b3060602cc19c92590fae04b4072826507ca161c38d81c101321f6c0678d7481cb013c0298f331e6216bc79540dba2324e5c2648500819b014402780532696196c0ea8f14818701dc027803b01aa01540298f2d1056098c0848f3b162e030c92c81351e421f5c06687b11e81033602a804f0b5e3d0c1998f3f08921f22061c077009e0154415810901aa10fc7a087d70f8e10943e4403b807601dc4158121018500ee06a807701ca03dc979803b060a0334098841d2595033606a812110621f2406d80cc8077446417d8037007503de18191190072050a072c051009e014c6a392591e2a075418140d580ee0144027841b1062044428c882b02620cd478c9259269e3b7c78e80e51e2e035417380ee81cb01348148111105612ec965932b083604440989029021e10448db856703ee21fc13440d5883604c401f8151071103267d2881280ef01342b580c900ee039406a87ca81cb0194033841b1f2e49e439681e5086a09ac141809081ab0134033806501ba014402a805325ee3e740f2879701a903768ca81d5048a09ac14282d281ab1efc3e387c1275e1f4203bc07709ba43c41d687d70f7e1f2c0288055009e035441e84f71f4a0b048d240d58f8e014402a804f231a19f432b831705821f0203bc07701aa219c06e880681ab032403b87d300ca019c3e4804d00a2014c06a919509b61c0c0ea8565048a0d746518f9f04d60d348348f9b08923e8206ac05501aa1fdc78387fe80ef1f243e985190f7e1f4403b87d681bb014402a804f1116213441d916922ea43da06dc7d70fa6035602a804f22d201dc32886770e99033602a8801100e1ffc78381110fed032609180c38ad612ec2d540b38dde46741bb830481333ca47a2847f1e79025e988809589b607541274005800a025404b8723012a001404b88490976026440e87970e9d026606783d92315025e04b84bb013202cc38587970de902ce04c84bb0166)))) (q (q (ReplayFast.packedGroup 6 0x32c00240bb858a037458f80dd19be136c06e8c4b000a16a441880bb0085037600285a9028e20c402180dd09b6330c000835919fe0d2c8f041478fca0b140cf819901ba00140008b45166e13641ac8b3f18c61d0206ec0050b5203740218831058a1d7c0a384a30b5220c40cf8eac828f001400080dd00861f942d48831033e0b143af81470b3a3ab20a3cfc1041e14e492540dd81ba1f94002800101de0b145eb845b03324a9c120869b0c4a279c96780c7028e039413f8d05060e0f9a0a3c5a9022240a41fd83ea81bb02ec16240c58d2a0f9a05dc4e50fca02ec0cc8b5911f207241798bc305ea2f241e289a681771f94120857d08b6139429085a903324a9c19488f91fb61a4417984210b9e0d941fb840f171233b204fc09f095e14842d6847b0a2a13948cd84a9029208547f881b1035606bc0cc8273028e2d6204fc57909ca027c95291d6800b037462789e5000a02d468c80ef1a42340c0628043198e376467b80bb10660e82002c0ef1a420b1406280431a061fc43f68bd51692075441084db1f9a06540278127038a001204ac09508ca4c42062cb4909ba031466c879713c903160778d21018a33dc68184250fca2d24627823317aa09042be82c506d220a409390b11a32116c4c783b0818b2d2462784dd017648ac4f240bb8176137411980ef25d6054444340bb87ce031412185650ac2156c2b387f10086340c4f28111083635ac8b0827921d60cdc80480912136044c1c580bb1a4210b468c40c5836a1c744f28111083642048ca80c51f3106d662784dd0e3a08cc07792ea818b348468c804309ca10841f3857b0b621b9c16281b516921a4c2b3856323f2346498891951cfa110c06281110c2906d60cc844c81bb01bc16240cb87d6000205dc2fd25464c82043c2571db5015e02b806500ce0374086810905a5011e28c804680d7032c0c3815b0176032c03581b5030e322404389c8836b0da40c3856f0b261b443318679070e06d462d8c7b08464eec82341b5830e32520cdc09924f5062e04c924e827b11642308e20823f02d44d040cb823e16146128aef0336032a08fc11f027a16145608ad1048202ec55885850b12049c22c856f06c504f62c28589024e20a464b8087140e0d9c50a411f8b0a1624093845901762fdc602916d17d102ee2c29092813300b413e80bb01323e4205dc02d04fa02ec09e85bf0133026498540bb84fa1e741cb402d8b0a3e440008ee90b3a0a3c13e90a3258642e4359856b005a24240dd8e2d027a102c20c843d17760ffc05d8093014216ec20a81c309fe047c0da818b0f1a068a0e1c58500023e4477485d10b3a09f42d68473093a119c95880ef20a23b940388eb51fee07fc11386170c5e09d40a28f92837700042c28ee90b3a4cea0dcc10b089506d63aa818b051e087403841a791fe3b520d1c1ef12d900b611d802c833b0fc41ac838b10be4032016c19d0346069c13e8187052239240d48099234e00b425241a9833e21ea0d3c19d0955068e12c819d80021614359827d25863ba410e85bf216a1294286859d00a205b40cf87b8804b00940e3419b84fa030a04cc28f0131065e81985c083170b6c92d905125610626109821e822710dc089926e830f09f4961858d04b2030c35c4183a37a0dc203bc07702ae41aa0c0c3e107aa35f20bfc2590a8d05de9a086e082c731f45658dbb02c606640bf8d3682c705dc0b18dc91b8636c48448dbb033247e43498a110d6e34dc98b8dc509ba332c1d68d711b4e3fbc219417f82ee00041df856b16ee469c26d8a11083a49e46b893671b4d05de09380031b75058e2c28001105e300410e8a7f0f3609f42ce8b2a82b7314c61f84f708760d1c5408c6b0cda03ea0acc5310d4616f208fd09f27124e62002c005023d05560028682829b00142f540ed800a03b20a1c33f09190506943804c827706643f2412f85820664125854f0aa211dc95d82f682531edc093412589963a0a060c4a311a1004600880c1164d040688e9244802303042d68011033e231c08086b30502428c14a85331d5904062d68101162d048e2ce8ee882431acc140915e8217167424f40c18b0a042c71680c0822b161492284ff09461262085c6b30216030612a80c0821716b4008810b0fc503062d680110eaa030429890a30f0a057460540c181820a142d680e500222e04060821d1d5e1acc865912d02b60454878849f239225c4943866e8183419c2d68011170203942b580c109f21e148968115235a045e1cc849e818316b400880c1022b16b407282c700222e04543849e818316b40728b810b0a15ac87880c1150e05c424f91c9250e227a085c0010b5a00442ce8101213e432c484915e820309f406d40ff800246ea07ccb4f0e19020677a859d1df1004607c80e5002235ec6478001077e03640cc8a55128d00460088a8501f22adc0e58a6f01ca0afc07c80db0002161453f82c7096a039c562401181f20394040819901fe03940cc8001077e036c2c2801114aa250a07fc8d711e503e606d80ff01f21614479889f0f2e3e4485c8177013903fe46580f981f2036c2c28a7f01fe095463b8761176903fe07f80fd81c600042ce80fc81ff48f407240fd86b23c1207dc2f11672192207cc0db01f2251c6d48ddb181a4dac07380fb06b22e242ce8f7c81f736a44a38c0d01ce036c9b58ddb06b2) (q (ReplayFast.packedGroup 6 0x4a9c34c865903861adc3438c55007631e41a5910509c21e14210845102be49f40018005057a4db201ccb2509b631e40ea8519007231ec6408b2518aa2a0c7bf81c304421adc95a403b8076320a0e1c693038a27a40b1403b8b1a31ec0e1815b194e00ec368930318a9070e63d81c718fe00ec3688693038647e20e3c9c3083a070459241c598f2066433c869323f231fc59281d508ca141c26d84d5190a3a54179854d244e00544e141c383322a0a021c04306fd070602191a68377010c23741938086064a0dac043092506ce0218b7e835f010c7ef41ad808610220d5c04324f1063e0218b0a831b010c990418980862a5a0c3c04323590606021875a82f7010c3994089808602220a3c0430bc904ee02188248253010c0c641038086495207ec043031d03ee021914e81df010c86a40db8086447a062c04320e501be02185688047010c2d5401180de004200ac519000500462c6825925be0fc476b4003802a004464480050006323c1a48c56800700445428011176a000c12a81c51702322a00ac0111912001400a801111e600145428c7707a203ea008c00301b600446ea8023000a0d1c00180db01fa010c0018011018a00041f5841d0bca2e0a075cccb06b1036e062800300020fac011800501b648a46ea80eb0692332c6ed40eb800600041df800501f62b5206dc0eb1b4a008c001800101b60014214834707d60314665843906b23c0a075c023000a0d1c0018001077e0af407d8ac5004600141a3800300020efc15e80fb01b610a490986870d121a4c3388a6f0046001407590910a9a48da075c023000600041df80051286072c4a28011057a06643ed938d0d0e484a02fc49f0009008e0118d250006350c00083bf000a24642d98aa48047031420e84f519962f746a089191a660d640738b891cfd005615e8c568007000c037805e8007322402f80031706375402f818701b615c400a8de50b221b5c2e980231bc64c5c6a1402380be061c06d8841018a136c0ea8fcd009e37840118fff0b1d00566ea884100be061c06d8571018a332c00a8d77032a0f5c0758de320fe033c0bd40eb80860d5a011c46d003e002c02f818701b6031400181d7010a378413791cf1bca1364011405f9bce0d4c6488d491bce001415e8b8b01d637dc1a483b90df60c64110805f1aa637cc272819b01b503ae6f38005171603148788ddd1afa060452a804c81cb1384275812881bb0d2400240c5932a27140628a2100020efc50c801101b603742ce80e5143e4e6484f8a1709c20d0436f8a0a81cb031451089c512f600040028a19077e27b491e82bd01f503764e280c51442286406e8a1b12f606645c08005143e0394137829104420ee44f640e5818a28844ca8a1901ba286c5c08a1f000a25ec0cc89ad0022036c2be87c3143a136c0ea87b709c21bec4f640dd935a07144bd40c59432000c4e240bb85d6001204fc2ed0009010e2b5856d008615ac2b6909280e702a48da404387de38fa019d0251b250016002803304fe00041f583e7000a00cc00083bf01de02ec86e87970832276c4d3824113ce27644e9820303f60c1c4f082f308ae39f44c64033937a00cc0ad841d017643740024033975e31140778c5100660b1458f82410afa010c30f809e808701cc33d86a901d6310c021929923be09bc179810504d6268c0e48c4b23da30f204fc57d163e01cc32987e702760e0c967407388ae116c6258519013639f462184e105e64afa021c425028d00ce0198c4900662f3c07780430066277c0198cd3000a00041df8d1519fa15f405d856b24f233c4212827f019e1a148f983fd09ce09bc33082f302be413c5a189a322be1faa021c0bb0f2e277c019c0c5006627843f282c500e613bc06280e5134e037405d869f013e08cc02140e5937a031605d80e500660314021807301d6040c3cb8189198632ec65e8cb708c210941b486e9255106260028001077e03bc019847b10ba010c039818919e633fc2128c9908a906260218461031233b434787e4831311846ec899909ee0546354814986d21f9a081cc4b188631146ec8c3c81d702ec1d6800481cb00cc062804300e602ec002856b17a22f0c5e58dd924f22f22062c073017600141d680e5179203142128bca818b001405d83ad01ca2f2403980c509de0b1422c8579246a0bd45e140e580e60314277800501ba1f9416280bb075a06c434f81b30466310c2128c44818b001406e80330fca0b1405d83ad17a233cc8788cd506d220a2039c0ef00e63142019c03301de3144019807381de001400083bf058a116405d856b13ce49e43cb80e519b6193c1b490f30cc245f45eb403381ba00cc00280bb21ba03bc039847b018a09bc0ea81ad0aae4e5c135811d031103160398043230a1b9c34984eb018a0372019c073008613ac06e8033230a1b9c34980c5858a21d44ff83ec806701cc02184eb01ba03bc23d826f017601a40ea855722f64e5c4d1826b042615941228243235604143218d5301d600cc30080c5188501ce06e80ef0176001408190dd00e61ce2081c2c50fca040c0ca857910ea1a4434e8627058a03745d7917709c20bbc85241038fca001416280dd08f602ec2b5810313d226f434890dd24f207548278c451886111490692d082070014000823324220704081414786d20ec206ecb1f017603743cb898c81bb) (ReplayFast.packedGroup 6 0x1bcc09380430066116426e81f1045a09bc06b80c309f5004e08b80d709ba01fc02181f1045a04ac27d81250ace098400984168257035c020811700fe035c137804b0066116c061826d008611140a340c3847e030c106411789ba01fc02181f103ea1e640a780d7028e0a140358257220e451c20f80c7025603c40a0404380fe053c06b8117050a01ac02080d709ba031c1e080f10086068412b8037028104b61a38004822f01fc137811701ae08343798127006611640ca80d70af2094c0ad82c108ee01043488519209e0a742da411781ae010403f84dd0782035c0ca804b0066000c08b8105056a094c1b48b7a822f035c020807f029e09b40c28067233d031e12282068187000c1548219001e0ec203fc07f03ba098c0a780d7006605fc098812d083a031c0e18253025e056a03fc0d70082030c0018263029e106c03f81308187035c06183f50082332c14d40c38186098c0a780d7022e010403fc1d504be0744131821700b6035c295825d08363c6c032806719964644010818d058e057403f833706760ada08bc0d7243a0102061c0d70082000c0ea804b0066116c10b81c9029e13740db828521e2045c156807d00ca184c0618195018e471434886990d4a19a48f68fd904e906de665829e82eb07840d080370185045e1428116829f053c0ba80d70a2d05d60ba817f81ae01020bac4dd02ea085c0db84470c1205fa0bac8390466053c06b84dd02ea496405081cd03e6354c0ca81c90096150c40b80328467053c06b90e282ff046c8a141179072137414190f100d62cc206bc11707e6424c0bf842f01ae39b20bfc4dd022e424c1f980231c2e0ab47764117846613740bf85430a8a12ac2478147000a096408b860c82ff08cc0bf80a914a105fe119817f028d044e13f86fd049d012e025823c802300440894033802200ca072c01101c904f6008813c833b00440ce41a9802206a208fc011023d0506008814080a70044029404d80220132007c011001d049e0088126857f00442f342bb80221f3215cc011076d0ad60088c72856700446d042ad80221762155c011192d0aa6008887c854f00448ae42a38022416a14fc01125f908660088218853b00448cb429b8022458a14cc01109e10a56008880485230044431428d8022223a140c0111b9d09fe0088db684f7004464e4277802232ca13ac0111a5d09ce0088b5a84e3004469e425380223182128c0111acd093e0088d4e849b00444c2424b802228aa123c011148508f60088cae845300445df422780222b92112c01116d9088e0088baa843f00445ca421d80222cca109c0111759083e0088e14841b004465a420b802238e2102c0111ad1080e0088dd28403004470c41ff802230ea0fec011186d07ee0088a4683b300445be41c380222a2a0d5c0111429033e00889b8809700446b1804b000638440d58e3724fe070c02680cf1c660d2c1e18dcc819f00440268d6303f6332c6ce8033019e04bc57e41c3802230ca025c011147e00440ec81ab1c6e3844619804b00ce40a4069804d1b3a4c346e6404b80220764441804b078a35ac0e8837c809700440ec8111038606ac3968421083643ac7198e111c6e220c19b908f1ac60d2c371804b024d07ee0088a3e83f309640c541ab802206ac51f41d980222e9a0d5c1ab03f2004405a81d9195d06ae00880b5083604440d58caf01321afc09841f9802238cc70881f91ac60d2c0018dcd06de1084619845d009907e600880b5195e026413e8f9124f6412403581df0f2d07b60088c33186e139461d410f821e000a070c375000503561a780048097044413c8b7901c2006c13585670ac2012c866918701aa4caa0edd19d0005075e3b9806e83a7103c001403f807e000a0e6c14f10fe143a0d7c005242a242424f4137a0e227e48c187850b8d024e0168846808b24ac75d81fd1df200142258ef106b20cc495786cb014a0b340498e9d1cb200a4022807105b64bec77f8325061a04dc35e8e8b027202f474241158b0a128c08a862d248a13fc10d817b035e0ef419d8188838b0aec0024113986e30cc6ec8be8818707cc131812c80672e740e2811301862cbc6df8e03194a38a428892970cfe19e43768687146a43a43be90f104de13840198452822736fc6128241038a000c26d81d5018638a42bd8e0301ee138426982f310d2115c3b440f786de1df434a86e7020a19e41c28702818732945ce886f04fa03dc0898099018649ea07bce03039a21bc0288e2104fa38940018d59184a0d2c5778c17024e16248ee85bf0842138407b8679252d07365ce819b8466066a0e3c27d04d5071651a8ca5173a380c0e1804d038e0dd41ef840b0389071e02681c7083604448c38d6b0a3209e487590090cbd071e701841b10de32a46df83cd0222461c13c81c521d64d7c96041c59c4a35641a58e290a3238842168dbe81874e540618196838713740d5405780ae44620afcee70009011e71d82d8807700142548575089500e60238c7f007600e463d8b2509ba31544e181ab21e2000c63c815b05ea0b049d78c85084a4cf425f83bf0c56058a023c039164a137462a89c30356011c878800318f232140ad9149000900e64e18bb318f600e463f845b19023154541819903864a9c35b86910d361a9431292cf018e057c64284e510f20f6c89a800282bf00e463f8c7b1902))) (q (q (ReplayFast.packedGroup 6 0x12417a8252809309ac0e4845b22b608a40a8815a808f012c0088009001e083c0fe825105ea00cc22d80490aa208fc91382690cfe09bc376937c8023003c00480110096011c127899d04fd011e025803308b637641388dd90a420dbc2bd80470dce1a9c36185a70ded004600785210012136c0ea919500d209ac0728565012e09ec07b803880130024113800f020a0134004820f0066093c080827f0802466c34a804b0642049a004c04d020a003c01980090096116c0258011048201246ec84e50d2a09c2024c25105ea01cc1404009801e1094084810509b6075400489a3272e0bcc270918d0cfe1bb42d885730afa049c1148fcd00910026026800f084a0424004825300ca2e1c25b400984de136c086810900b200cc4108061012e065409392070ac60dec0b286e700120acc9c6406584ee07046ec804a809b041406b825301ae003c019827b00ca012c22d804d0cf643c415a81490451019621280132162268c9cb812705e613842b992bd2319013617a918d0efe09fa007c15f041a003c02680c7051a013c070850a809f01fc13c90eb009e02ac0018335256e4cac19b801f08ce36cc432400f840a00cc032804b08b60bd40ff82410202080c0078f4a80cb013406381d504d60184106404d818e0424048804d03aa119426d804926221354032937905b64462026c091020a081402582f502820134100810104060f3493a40c7840a058403f8091024e00cc0af820b0282031c02582a7020e0a841798115057105860b0804b02be031e019820509b6049c22c8201051a082c0a080c70d6e1a4c23887970571031e0ea80c709b6149495a84e1044218249d84161840a0bd4083815f81ae0832083c4af0066049c22c820b02820a9c08341598fb2094a0abc26b02ba0a1a0a7c1c5228a45d49b6414184160d2c10041218242402a09ec2f504ee0ad48a2867d04f6195c350412f89c609da056c09100fe02b205cc0b90bdd028e14b8023014607ac108412b9e1e3bf474541259c2e04d2090d00f07f23e8a08fc07703a5045e0cc8032822b0384055411382d21b7a088c32d26f1042e19887f882030a64100842304050016168800481ff0b9c00240cf86a20012060c2e9000902ce16a80048007104400140ad8826000a055c415000502a617c8002813310dc0014095886a000a048c111000501fe20d800280ef106400140738af61da2030c8430129016e003899080a3001c028405582d60152004c03700110126421852c808f094410284290efa118c15d84e10136012a003c049000e161466583eb01fd010e0cf86451d41001e003898b000e010c964827d2222062c04c927b0a6614e401185bf0b86101c2b0815725e248ca003d141000e16140bf4007800e12c40df884b028e010c02d841f228e066c03080730b7e17042988533086e101c048826904d602b412281e101e209540234073828e016c20f91471096137400382850026441c0028a87058e03048a3884b050a441c2588091028e010c26e80070a6202942de91e503ee101412f82db037501860a3805b083e451c00384b11096010c26e860b09d2018400981cd00e60b6c2fe8a87000a042c422406189ba051c02d841f228e212c305819b0086001c2df85c10a6205cc0fb82db0bfa05fc172807f0009016e26e87110092016c0908e2c80b7010c26e8711009205640028007150e051c05989932375012602180070955010e02480cf09ba051c425853f0a8a140c883828500b6106421b804280b7033c02484dd0a7e051c003806100b60e6480292b080b70124067884b09ba14fc2818545220e0a1411a84e121f2202484f800700d602ac0548255047e01dc2d0826b0096072402d40cf819e01242c28809023d01860038060819f033c08085a90132063a080c2550b4206a2067c04910124efc02485450962202413e91111f2208dc9618076815702a438e9178815316f42e0828522f1018616f800480b7049c019813d0afe0aac8d94049a68217c402d80cf00924efc26e814701564a742a080a509c247943ef81c9032a0184054804b16b200ca054c195020206b458b4061828e137494e80a50fbe06548f281c900c2150427080a902ea04064e68b59139102ae003910b22ae14d400985c2809301245b080ab21a5033e13e809924f63c8c117405b80b2016c89f81c710964efa062c19f21fe4a1c2138ea08187031401840c180fe150a059c1b902bd01fe0dc928e803306c406740078c5a09f427f8007018213742a084a3002618b2003c101248a001c00c80b3086a441c0604019800e040400c84dd00fe08bc060c115043901fe922801909b214e426e8007000a162427f833b09320ef409480c30182000c025807f04a5030e2c484a5191901fe01982bd043e3e0c0ec401980064914003800508421c1c01980190e42012c06192390d221a6433b8659022601fc1a3936c80ff1624080807e818700cc002858902020af403fce2d04a5006600387070202441c117821c800f001427f80070032017403a8083227e0d6c03f8003018614fc251829100960a5401982cb068e4072061d13f0c5a137413e93be80ff020c03a835b003213fc16e807f0a7e0ef42d4935a80ff020c03a835b00320b7402c913f02c2128c1f48844808701ac2e040138026035c66580408027004c8a080d70026010428c807f0026) (ReplayFast.packedGroup 6 0xd6420e83910096166c061804d0092137c009808f020601c406c8f0501aa037455340138012000420e83910096166c061802b009a01241ce91531ed2125c09d8067024a07bc0e78012805703ac018802a809b00240258001073a1074147885080630024000804b0b360e440248089083a13d41ce828905160f4c308807080570024000804b0b360e440248b9b083a13d41ce83bf000b1c64044804d009e03f475d8e6f1d0a2cac7828ee5006202bc80c831f028a082475680cf01da00ac0bc800502a9013e38c804d1d7639bc7428b2b1e0a3b9476080af20320c7c0a28209019e053407685cd016605f2026c0810011012e76d80499996002400184a88083253c4b1842902c5003e00791d512a9003e218800e807f258c212894e804f058c60a8429185d00666af81b117d5005673c8ed10bc20ebc0b1400f884a24d2004c00f00920022008c0e100ee04640b6803f0156014c8044009802a004401380190012026c270804d0081002600a802700120102019c0e1023d006602480150096049c008804f049a00cc08b80190c79014e04590b6809f009c020c011048d003e0078040809301240fc821c809307e402440358ff2065c3ee400389460d64000859d1daa013c00080030b3a00b40d7805f20e200d402b80530726047c02c81190eb9016683c83fe80af107403b85470f3e1d72029c4a3009e0004001859d005a06bc02f849520e21b6c1d38ef301c204fc02c9079033e03bc3cb806d0616078c0f48ec30c623b742918d608007013c01a80010b3a0e641c8805702de41e421e814b00a6000a02bc00107220e642ce84a30b0e015c88d86db20e20a940da85bd023e090c0188ed500b33b6409b8ea100b206642188423258a036202bc00107320e742ce804f0722015c09983bf0e7a00b4018805b12ce09247dd405b817a128c73c8ed11d4201641da8ed90fba024202cc641025a035469d40579dd6046c01680ab0fba1d72027c001009e16742518e690306069a027c03500021674251805f20e20844149805707360e4c8b580a3036a016483b8261224e013a02cc2610261015e25180010b3a015c20e80a30269015e000859d0b0e128c01a805f092a12241088293052e015c1d383ff21ba028c2b3808303d2077c01e819280af41c4244849500ee0e3c0da860304c24a1c47f81210a4e05743fc404f8eba013a01ac0010b3a128c03a807b00f201f402b839b073a017c36d907105ba0ffc3cb801300b200d4051813109be098c7ee40578002167402b805980fa01e403d807509e6004c149405780fa00042ce85871dd2400402b805f20e2062416e82af023e09843ae405780021674918858707320e440bd805704c2098c03784690062016414b924b02da02840d140598462029c062405780fa3da41c8839900ae00fc0558143030211943c3405780fa01e43fc80538a3e1d72028c163086240ea004c0090092035c029804d809a07ea027c0ab2656000a026c24b03560354089404b801207ea024c0090081011e17a814e804f035c00a4023829617ba010c08f0206131a00ac3230023002410f8011025a09ca008c00904e6002401180110426008400a8225043e181421281c5267d008e0108015001202d426c8273054600cc112821f03b2181421188f4804300540048225043e02d403f8187044609cc151803305820764302938301d2198c1798687264e02b200ac00919960a8c2568359057e067c7ea401382d61ef2008c009043a1e5c0358b6a801f0874004c009001e09f4003825b0339003e00481f9258600cc0088009000e004c0e7800f03ba011c00a84210046009c0108090804f0024009800f2586073c0ee8047002a008c210800700660044010807f004d008e2108011001200cc20e80230122009e04a8026808f004c00781df00121e5c03540158b820022007c0110012003c00a804701224c8c1344047800e011c2e28589025e049a023c0330842008e22d822904a600e412082f50b063d2a010c25302b60b0409e40158066004422d8013039212e43548653254e070a007c0330022116c270800f002a0242007c0330022004c27081cf258612bc00482690ace15842e0805b004201fc055809900464bfc19a851303c64acc958825b0922003a010c45b002b08a4129877b0071004e133856104d6024408280330022116c00485c10b7e1084270815880230024003804b0a0e015c25391e300a2021a007d24b0385002601980110096002403f8091001e005406b8013003609ac13481c9039e159c2b085650156000c1798335084212fc8ad81270d5608a465686eb0afa466200ac0330022012c22d800900fe024400788cd008e09bc00a80ad015610841b28567076209b40e491db048207b200ac04704de0024048807f002a09e487580110096003c179805d066a4adc63a908f024e02a419b804f021e157c2b1802124ca1282023c0150022012c004807f0122003c96182690ace02ac001804f05e6108425f8126802b002403f809100460054135826903ca159c09880ab00060cdc42340158022002403f8091001e00540f2825f0c9a04c200ac26f009601fc048826d0ace15842b280ab00060bcc19a81570fd231d410d84a1024d004600a80098012004402381d50e064654135805d0aca004c04b8276808f002400780330096011c06b801321e2)) (q (ReplayFast.packedGroup 6 0x2401880dd00490016000800906b1000e00080050012000c0144005800200843b080090056000e06a80e28003000400e8003002243c416381911d9d000e000801d000600340cf82db1cd61374878814720a2001400392d900bd001e76d807f23c6001c1a085f1268245340888531005e178400589a325aa00dc0098909023a1d72009d28712c200fc48f80471259001682881e7000a14f4024400580be46ac89682e5008246dc9438004801b000400e8003002a492c0068e17028e010c02780c4801b000400e800324963b6c29e8015007214cc29c8051000e017c00680450096051c76680170026017c89691ab1d5e019c1858019202a3b6200bc07f225a46ac07d875d04ca1112006d12d23560b9415880ad099e02d488381090eb9000e0df81bd011e17c400f873d00050006000801b002e01ec03e81bf004601340064023802a006c0008022802f000400a801b002e008e006862920ee0e740de82e100be00cc2428eda801b00040169287039600340008214802f000400d802d006a005483b839d007a0b8402f83610666005a000c01b005a002401d8027250e1ac402680010045009e0048026809b005483b839d0d620b7402f804d0047492c011403b8012006c01d803d802a18a41ce839b219a01ec04783ff06c2017a01dc009005a00d6943802786b2069a00dc3eb0029005e2f08032802b3b5c013803d0076006c76a85310a6e0cbc00b81a5268239a40788014804f009c1ac8052804f00d401340539daa006e029801b17363b42029ced7013e3b3a00dc0bb1dad005e76880c11d9d002e00f80170016006a004cb8100110006000823880a300040a9404f8002145a026c0012541012e00084ca80934d0c004404580024cc2021c001219101060009258807b18ac004403b8b4a002201cc597001100d62c38008806700044e5403180023162017c001050d00b600081708057000447d402980022ef2013c5a3001100960008c9a804700044b84021800200e200dc0850035004e04280de80230004525400f80020952006c66f1d5d00161858e931d9e393473c9387005204e40b3400385ca017a000c009019600240008003001e003473480f30732166c1c880c321ba1674009909f073a0084081800508f207ac011400580120004001859d001e004c84f80050b3600341cc801120f201640169006804735cc47f8e9d1cb239bc0128f92804300240008003001e003473480f30732166c1c880c30b3a0e74008822b177600ec23c40138026003a002c00f000a004e0098358800b0024000800d1736000c2ce859b07320e741c88011077e02243088e6901e6008403883d3005e0012010c0090002000c2ce800d17360e6473480f30b360e441ce83bf05120012007c0090002000c0cf859d002200f2001c00f0026000c00ec4a91db5004e0048001001a0e640a340038012000c90b400f8022010a006c009001e076c00680030002167400880130fba008402f907105c60b84046801d0bde1d72010c01102ee0024000800d0b3a45cc1ac40138012000400685970245003e0048001001a1674001801120ee0b8402f839b01b60d62006c009000200342cd8eda801b00242d08001002200cc2d4838f00ee0034147817720f22eec2408093005a1514081800f0026009c015400fa0e20b74095801d00450036004800100660e3c008803b001a4d0403b85a9004241141ad800f014a17bc3bb8e6b0f7100861ac801106664e64022400f801200cc03b800107360e3c01d800d001e4d04085812a801f4d0407a835900ba0cb4088822f05b611e2006c03100120084000839b00ee004416e8189003e003405f81a1001e1f74003803500c60db47ea400f801200840008189017e0e6c03b8f911e1e35cc0074021801200041cd80770b52023407a803112420cf419d853f004200d66b988fe8043018c010403380220124025803120e20ffc19d8033011a00d409580b9074d009e339849b0b160104013816301ce3e4a025c01106b2051c022c19f007b19147564035801200040089079011a023c2d0837701c20e4c825804b224e00d419f83d3051200f4022404b801204ac83892f3002600ac031800e809302dc9a883a6807b00240df81030ac64a7a008c41d00aa0042018cf0500273bc407f8ef880230024000804b0092004c1df80eb1de2004478280ff01010046075804900223c12010c00f20790046004800100260124025859b083a004436a8ccb20e213d4778803111fe3bfc6b9830901a2034c1c9803b007a06cc0108033025643841308b2b17bd00f600f824303ae0b8201dc129191900868968021061d00c600480110daa00c407c927a806300243cb80070002012c2cd8049002600ec9588921013a08ec05a4011801200b4004804b00920a2c96180010b36004c0188011092e075c2b180c90939004601880110fba0124838812b00120004025859b0092004c20e8119074e3bcc2b1856701622a32018c0110fba1074024803120e20b847798119025500c600880eb00610046009801103b500c6025828b0092004c3ee802b00a21e5c6658215019a145426184db098a067c13585530232046c01e402b9dde3c0c07f8ef68027002420e90dd001200ac000804b0b3601241ce8391083a004c26d8465266a01bc24b9071054a27e413284d6802700240008e691996) (ReplayFast.packedGroup 0 0xf16d2001476a80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26791 : (runProg 6 (evenMask 217) (s26791,get4 s26791 0) p26791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h91 h93 h100 h102 h107 h112 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26791 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4543 u102 102),(R Z7743 u28 28),(R u1 Z11 1)⟩,⟨(R u7 Z1139 7),(R Z5016 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5476 u91 91) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,(R (R Z5840 u112 112) u114 114),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z325 71),Z4715,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1589,(R (R Z5117 u32 32) u84 84),Z1589,Z1589⟩,⟨Z2633,(R (R Z5622 u32 32) u107 107),Z2633,Z2633⟩,⟨Z3754,(R (R Z6760 u4 4) u68 68),Z3754,Z3754⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4839 u76 76) u100 100),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1920 u102 102),(R Z5190 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2857,(R (R Z5690 u100 100) u112 112),Z2857,Z2857⟩,⟨(R (R Z3998 u32 32) u76 76),(R (R Z6874 u4 4) u68 68),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4917 u14 14) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2136,(R (R Z5285 u22 22) u112 112),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R (R Z5768 u112 112) u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4220 u22 22) u107 107),(R Z7254 u28 28),(R (R Z4220 u22 22) u107 107),(R (R Z4220 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4590 u107 107),Z7809,(R u65 Z34 65)⟩,⟨Z1182,(R Z5034 u14 14),Z1182,Z1182⟩,⟨Z2401,(R (R Z5495 u91 91) u114 114),Z2401,Z2401⟩,⟨Z3568,(R Z5858 u114 114),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1675 1),(R (R Z5138 u84 84) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,(R (R Z5638 u32 32) u114 114),Z2665,Z2665⟩,⟨Z3787,(R (R (R Z6796 u4 4) u28 28) u68 68),Z3787,Z3787⟩⟩,⟨⟨Z685,(R (R Z4855 u76 76) u102 102),Z685,Z685⟩,⟨(R u7 Z1986 7),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,(R Z5707 u100 100),Z2878,Z2878⟩,⟨(R Z4042 u76 76),Z6940,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4935 u14 14) u22 22),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2183,(R Z5303 u22 22),Z2183,Z2183⟩,⟨(R Z3119 u128 128),Z5786,(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨(R Z4339 u91 91),Z7340,(R Z4339 u91 91),(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4628 u114 114),(R Z7848 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5053 u14 14),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R (R Z5589 u32 32) u100 100) u107 107),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3642,Z6038,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4767 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1729,(R Z5155 u84 84),Z1729,Z1729⟩,⟨Z2746,(R (R Z5658 u100 100) u102 102),Z2746,Z2746⟩,⟨Z3833,(R (R (R Z6827 u4 4) u52 52) u68 68),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4875 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2030,(R (R (R Z5252 u22 22) u100 100) u114 114),Z2030,Z2030⟩,⟨(R Z2926 u128 128),(R (R Z5725 u102 102) u112 112),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R Z4086 u14 14) u107 107),Z7024,(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4981 u14 14) u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2243,(R (R Z5442 u32 32) u91 91),Z2243,Z2243⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z5806 u107 107) u114 114),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,⟨(R Z4431 u32 32),(R (R Z7529 u28 28) u52 52),(R Z4431 u32 32),(R Z4431 u32 32)⟩⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4667 u112 112),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u93 Z1485 93),(R (R Z5071 u22 22) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2518 57),(R (R Z5606 u32 32) u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z6735 u4 4) u68 68),Z3707,Z3707⟩⟩,⟨⟨Z497,(R (R (R Z4806 u76 76) u91 91) u112 112),Z497,Z497⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5174 u84 84) u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2825,(R (R (R Z5674 u100 100) u107 107) u114 114),Z2825,Z2825⟩,⟨Z3875,(R (R Z6852 u4 4) u68 68),Z3875,Z3875⟩⟩,⟨⟨Z765,(R Z4894 u76 76),Z765,Z765⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5269 u22 22),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u121 Z2957 121),(R Z5747 u102 102),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4150 u84 84),Z7141,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z1108,(R (R Z4998 u14 14) u100 100),Z1108,Z1108⟩,⟨Z2259,(R (R (R Z5458 u91 91) u102 102) u114 114),Z2259,Z2259⟩,⟨Z3380,(R Z5823 u114 114),Z3380,Z3380⟩,⟨(R (R Z4486 u100 100) u112 112),(R (R Z7595 u28 28) u52 52),(R (R Z4486 u100 100) u112 112),(R (R Z4486 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4554 u107 107),(R (R Z7752 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z5020 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2330,(R (R Z5482 u91 91) u114 114),Z2330,Z2330⟩,⟨Z3508,(R Z5844 u112 112),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z329 71),Z4723,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1637,(R (R Z5124 u32 32) u84 84),Z1637,Z1637⟩,⟨Z2642,(R (R Z5626 u32 32) u114 114),Z2642,Z2642⟩,⟨Z3760,(R (R Z6774 u4 4) u68 68),Z3760,Z3760⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1925,(R (R (R Z5211 u22 22) u91 91) u102 102),Z1925,Z1925⟩,⟨Z2863,(R (R Z5695 u100 100) u114 114),Z2863,Z2863⟩,⟨(R (R Z4007 u76 76) u102 102),(R (R Z6878 u4 4) u68 68),(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5289 u22 22),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z5772 u112 112),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4235 u22 22),Z7268,(R Z4235 u22 22),(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4598 u107 107) u114 114),Z7814,(R u1 Z42 1)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5038 u14 14) u112 112),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2407,(R Z5499 u91 91),Z2407,Z2407⟩,⟨Z3574,(R Z5862 u114 114),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4750 u14 14) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z5643 u32 32),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3805,(R (R Z6802 u4 4) u68 68),Z3805,Z3805⟩⟩,⟨⟨Z693,(R (R Z4861 u76 76) u112 112),Z693,Z693⟩,⟨(R u7 Z1996 7),(R (R (R Z5240 u22 22) u32 32) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z5711 u102 102) u114 114),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4049 u14 14) u84 84),Z6968,(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨Z919,(R (R (R Z4955 u14 14) u91 91) u102 102),Z919,Z919⟩,⟨Z2188,(R Z5309 u22 22),Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z5793 u107 107),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R Z4346 u91 91) u114 114),(R Z7409 u52 52),(R (R Z4346 u91 91) u114 114),(R (R Z4346 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4643,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5058 u22 22) u84 84) u91 91),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2463,(R (R Z5593 u32 32) u100 100),Z2463,Z2463⟩,⟨Z3653,(R (R Z6562 u28 28) u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2757,(R (R Z5662 u100 100) u102 102),Z2757,Z2757⟩,⟨Z3840,(R (R Z6835 u4 4) u68 68),Z3840,Z3840⟩⟩,⟨⟨(R u7 Z725 7),(R Z4881 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2042,(R (R Z5256 u22 22) u100 100),Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R Z5730 u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4099 u14 14) u114 114),Z7050,(R (R Z4099 u14 14) u114 114),(R (R Z4099 u14 14) u114 114)⟩⟩,⟨⟨Z1023,(R (R (R Z4985 u14 14) u32 32) u114 114),Z1023,Z1023⟩,⟨Z2247,(R (R Z5446 u91 91) u100 100),Z2247,Z2247⟩,⟨Z3321,(R Z5810 u107 107),Z3321,Z3321⟩,⟨(R (R Z4443 u32 32) u112 112),Z7543,(R (R Z4443 u32 32) u112 112),(R (R Z4443 u32 32) u112 112)⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4675 u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5091 u84 84) u91 91) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z5610 u32 32) u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R (R Z6741 u4 4) u68 68),Z3713,Z3713⟩⟩,⟨⟨Z514,(R (R Z4811 u76 76) u91 91),Z514,Z514⟩,⟨Z1820,(R (R Z5178 u84 84) u114 114),Z1820,Z1820⟩,⟨Z2829,(R (R Z5678 u100 100) u107 107),Z2829,Z2829⟩,⟨Z3883,(R (R Z6857 u4 4) u68 68),Z3883,Z3883⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4901 u76 76),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u57 Z2089 57),(R Z5273 u22 22),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5752 u102 102),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4163 u84 84) u112 112),Z7185,(R (R Z4163 u84 84) u112 112),(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨Z1115,(R (R Z5002 u14 14) u102 102),Z1115,Z1115⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z5462 u91 91) u102 102),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3386,(R Z5827 u114 114),Z3386,Z3386⟩,⟨(R Z4503 u100 100),Z7620,(R Z4503 u100 100),(R Z4503 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4562 u112 112),(R (R Z7761 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),(R (R Z5024 u14 14) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2344 u125 125),(R Z5487 u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3519,(R Z5848 u112 112),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5128 u84 84) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2646,(R Z5630 u32 32),Z2646,Z2646⟩,⟨Z3775,(R (R Z6782 u4 4) u68 68),Z3775,Z3775⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4847 u76 76) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5215 u22 22) u91 91) u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2868,(R Z5699 u100 100),Z2868,Z2868⟩,⟨(R Z4018 u76 76),(R (R (R Z6883 u4 4) u52 52) u68 68),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4927 u14 14) u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2164,(R (R Z5293 u22 22) u112 112),Z2164,Z2164⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5776 u114 114),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4251 u22 22),Z7284,(R Z4251 u22 22),(R Z4251 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4606 u107 107),(R Z7825 u52 52),(R u65 Z66 65)⟩,⟨Z1222,(R (R Z5043 u14 14) u114 114),Z1222,Z1222⟩,⟨Z2413,(R Z5503 u91 91),Z2413,Z2413⟩,⟨Z3608,Z5868,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R (R Z5146 u84 84) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z5649 u32 32),Z2731,Z2731⟩,⟨Z3823,(R (R Z6810 u4 4) u68 68),Z3823,Z3823⟩⟩,⟨⟨(R Z702 u94 94),(R Z4866 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5244 u22 22) u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2910,(R Z5716 u102 102),Z2910,Z2910⟩,⟨(R (R Z4063 u14 14) u91 91),Z6979,(R (R Z4063 u14 14) u91 91),(R (R Z4063 u14 14) u91 91)⟩⟩,⟨⟨Z926,(R (R (R Z4960 u14 14) u91 91) u114 114),Z926,Z926⟩,⟨Z2200,(R (R Z5433 u32 32) u91 91),Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z5797 u107 107) u112 112),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4358 u91 91),Z7476,(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4650 u112 112) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5063 u22 22) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5597 u32 32) u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3671,(R (R Z6725 u4 4) u68 68),Z3671,Z3671⟩⟩,⟨⟨Z473,(R (R Z4780 u22 22) u76 76),Z473,Z473⟩,⟨Z1767,(R (R Z5163 u84 84) u107 107),Z1767,Z1767⟩,⟨(R Z2767 u125 125),(R (R Z5666 u100 100) u114 114),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3859,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4886 u76 76) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2048,(R (R Z5260 u22 22) u102 102),Z2048,Z2048⟩,⟨(R u57 Z2947 57),(R (R Z5737 u102 102) u112 112),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4118 u14 14),Z7088,(R Z4118 u14 14),(R Z4118 u14 14)⟩⟩,⟨⟨(R u93 Z1054 93),(R (R Z4990 u14 14) u32 32),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2251,(R (R Z5450 u91 91) u100 100),Z2251,Z2251⟩,⟨Z3333,(R Z5815 u107 107),Z3333,Z3333⟩,⟨(R Z4455 u32 32),Z7557,(R Z4455 u32 32),(R Z4455 u32 32)⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4689 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1571,(R (R (R Z5095 u84 84) u91 91) u112 112),Z1571,Z1571⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5614 u32 32),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3719,(R (R Z6749 u4 4) u68 68),Z3719,Z3719⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4829 u32 32) u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5182 u84 84) u114 114),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2840,(R Z5682 u100 100),Z2840,Z2840⟩,⟨(R Z3939 u107 107),(R (R (R Z6861 u4 4) u52 52) u68 68),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R (R Z4908 u14 14) u32 32) u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u57 Z2097 57),(R (R Z5277 u22 22) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),(R Z5756 u107 107),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4185 u84 84),Z7212,(R Z4185 u84 84),(R Z4185 u84 84)⟩⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R Z5467 u91 91) u114 114),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3425,Z5832,Z3425,Z3425⟩,⟨(R Z4508 u100 100),(R Z7632 u52 52),(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4573,(R (R Z7768 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),(R (R Z5030 u14 14) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2380 126),(R (R Z5491 u91 91) u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,(R Z5852 u112 112),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,(R (R Z5134 u84 84) u100 100),Z1659,Z1659⟩,⟨Z2661,(R (R Z5634 u32 32) u112 112),Z2661,Z2661⟩,⟨Z3782,(R (R Z6789 u4 4) u68 68),Z3782,Z3782⟩⟩,⟨⟨Z679,(R (R Z4851 u76 76) u102 102),Z679,Z679⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5219 u22 22) u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2874,(R Z5703 u100 100),Z2874,Z2874⟩,⟨(R Z4030 u76 76),Z6925,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2173,(R (R Z5298 u22 22) u114 114),Z2173,Z2173⟩,⟨Z3106,Z5782,Z3106,Z3106⟩,⟨(R (R Z4326 u91 91) u102 102),(R Z7290 u52 52),(R (R Z4326 u91 91) u102 102),(R (R Z4326 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4618 u107 107),Z7843,(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),(R Z5047 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5507 u91 91),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3620,Z5872,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R (R Z5150 u84 84) u112 112),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3828,(R (R Z6815 u4 4) u68 68),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4871 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2019 71),(R (R Z5248 u22 22) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2917,(R (R Z5721 u102 102) u107 107),Z2917,Z2917⟩,⟨(R (R Z4078 u14 14) u102 102),(R Z6996 u28 28),(R (R Z4078 u14 14) u102 102),(R (R Z4078 u14 14) u102 102)⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z4964 u14 14) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2210,(R (R (R Z5437 u32 32) u91 91) u114 114),Z2210,Z2210⟩,⟨Z3256,(R (R Z5801 u107 107) u112 112),Z3256,Z3256⟩,⟨(R (R Z4421 u32 32) u100 100),(R Z7524 u28 28),(R (R Z4421 u32 32) u100 100),(R (R Z4421 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4656 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5067 u22 22) u84 84) u114 114),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),(R (R (R Z5601 u32 32) u102 102) u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R (R (R Z6729 u4 4) u52 52) u68 68),Z3677,Z3677⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4801 u76 76) u91 91) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1788,(R Z5169 u84 84),Z1788,Z1788⟩,⟨(R u126 Z2800 126),(R Z5670 u100 100),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3863,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3863,Z3863⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4890 u76 76) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5264 u22 22) u102 102),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2952 121),(R (R Z5741 u102 102) u114 114),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4138 u32 32) u84 84),Z7103,(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨Z1072,(R (R Z4994 u14 14) u100 100),Z1072,Z1072⟩,⟨Z2255,(R (R Z5454 u91 91) u102 102),Z2255,Z2255⟩,⟨Z3341,(R Z5819 u112 112),Z3341,Z3341⟩,⟨(R Z4474 u100 100),Z7563,(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4703,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1581 93),(R (R Z5099 u84 84) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5618 u32 32) u107 107) u112 112),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3735,(R (R (R Z6754 u4 4) u28 28) u68 68),Z3735,Z3735⟩⟩,⟨⟨Z550,(R (R Z4834 u32 32) u76 76),Z550,Z550⟩,⟨Z1908,(R Z5186 u84 84),Z1908,Z1908⟩,⟨Z2853,(R Z5686 u100 100),Z2853,Z2853⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R (R Z6867 u4 4) u52 52) u68 68),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2119 121),(R (R Z5281 u22 22) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z5764,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4203 u22 22) u32 32),Z7244,(R (R Z4203 u22 22) u32 32),(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨Z1129,(R (R Z5010 u14 14) u102 102),Z1129,Z1129⟩,⟨Z2310,(R Z5472 u91 91),Z2310,Z2310⟩,⟨Z3447,Z5836,Z3447,Z3447⟩,⟨(R (R Z4526 u102 102) u112 112),Z7727,(R (R Z4526 u102 102) u112 112),(R (R Z4526 u102 102) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u102 102),(R Z7744 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5017 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5478 u91 91) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R (R Z5841 u112 112) u114 114),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z326 71),Z4716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1594 93),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2634 u52 52),(R (R Z5623 u32 32) u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,(R (R Z6761 u4 4) u68 68),Z3756,Z3756⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1921 u102 102),(R Z5191 u84 84),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2859,(R (R Z5691 u100 100) u112 112),Z2859,Z2859⟩,⟨(R (R Z4002 u76 76) u100 100),(R (R Z6875 u4 4) u68 68),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4918 u14 14) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2145,(R (R Z5286 u22 22) u114 114),Z2145,Z2145⟩,⟨(R u57 Z3034 57),(R Z5769 u112 112),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4223 u22 22),(R (R Z7255 u28 28) u52 52),(R Z4223 u22 22),(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨Z35,(R Z4591 u107 107),(R Z7810 u52 52),Z35⟩,⟨Z1189,(R Z5035 u14 14),Z1189,Z1189⟩,⟨Z2402,(R (R Z5496 u91 91) u114 114),Z2402,Z2402⟩,⟨Z3569,(R Z5859 u114 114),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4746 u14 14) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2697,(R (R Z5639 u32 32) u114 114),Z2697,Z2697⟩,⟨Z3789,(R (R Z6798 u4 4) u68 68),Z3789,Z3789⟩⟩,⟨⟨Z687,(R (R Z4856 u76 76) u102 102),Z687,Z687⟩,⟨(R u7 Z1987 7),(R (R Z5237 u22 22) u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R (R Z5708 u102 102) u107 107),Z2888,Z2888⟩,⟨(R Z4043 u76 76),Z6953,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4936 u14 14) u22 22),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2185,(R Z5305 u22 22),Z2185,Z2185⟩,⟨(R Z3120 u128 128),Z5788,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4342 u91 91) u112 112),(R Z7357 u28 28),(R (R Z4342 u91 91) u112 112),(R (R Z4342 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4630,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5054 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2453 u107 107),(R (R Z5590 u32 32) u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3644,Z6246,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1731,(R Z5156 u84 84),Z1731,Z1731⟩,⟨Z2748,(R (R Z5659 u100 100) u102 102),Z2748,Z2748⟩,⟨Z3835,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2032,(R (R Z5253 u22 22) u100 100),Z2032,Z2032⟩,⟨(R Z2928 u128 128),(R (R Z5726 u102 102) u114 114),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4087 u14 14) u107 107),Z7026,(R (R Z4087 u14 14) u107 107),(R (R Z4087 u14 14) u107 107)⟩⟩,⟨⟨Z971,(R (R (R Z4982 u14 14) u32 32) u107 107),Z971,Z971⟩,⟨Z2244,(R (R (R Z5443 u91 91) u100 100) u102 102),Z2244,Z2244⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z5807 u107 107),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,⟨(R (R Z4434 u32 32) u107 107),Z7535,(R (R Z4434 u32 32) u107 107),(R (R Z4434 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4668 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1487 93),(R (R Z5072 u22 22) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2524 57),(R (R Z5607 u32 32) u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,(R (R Z6737 u4 4) u68 68),Z3708,Z3708⟩⟩,⟨⟨Z499,(R (R (R Z4807 u76 76) u91 91) u114 114),Z499,Z499⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5175 u84 84) u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2826,(R (R Z5675 u100 100) u107 107),Z2826,Z2826⟩,⟨Z3880,(R (R Z6853 u4 4) u68 68),Z3880,Z3880⟩⟩,⟨⟨Z776,(R Z4897 u76 76),Z776,Z776⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z5270 u22 22) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2961 121),(R Z5748 u102 102),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7163,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨Z1109,(R (R Z4999 u14 14) u100 100),Z1109,Z1109⟩,⟨Z2260,(R (R Z5459 u91 91) u102 102),Z2260,Z2260⟩,⟨Z3382,(R Z5824 u114 114),Z3382,Z3382⟩,⟨(R (R Z4490 u100 100) u114 114),Z7601,(R (R Z4490 u100 100) u114 114),(R (R Z4490 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4555 u107 107),(R Z7754 u28 28),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R (R Z5021 u14 14) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2334,(R Z5484 u91 91),Z2334,Z2334⟩,⟨Z3509,(R Z5845 u112 112),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z330 71),Z4727,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1638,(R (R Z5125 u32 32) u84 84),Z1638,Z1638⟩,⟨Z2643,(R Z5627 u32 32),Z2643,Z2643⟩,⟨Z3761,(R (R (R Z6777 u4 4) u52 52) u68 68),Z3761,Z3761⟩⟩,⟨⟨Z629,(R (R Z4844 u76 76) u100 100),Z629,Z629⟩,⟨Z1928,(R (R Z5212 u22 22) u91 91),Z1928,Z1928⟩,⟨Z2864,(R (R Z5696 u100 100) u114 114),Z2864,Z2864⟩,⟨(R Z4011 u76 76),(R (R (R Z6879 u4 4) u52 52) u68 68),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5290 u22 22),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z5773 u112 112),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4239 u22 22),(R Z7270 u52 52),(R Z4239 u22 22),(R Z4239 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4602 u107 107),Z7818,(R u1 Z43 1)⟩,⟨Z1210,(R (R Z5040 u14 14) u112 112),Z1210,Z1210⟩,⟨Z2408,(R Z5500 u91 91),Z2408,Z2408⟩,⟨Z3575,Z5864,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1695 65),(R (R Z5143 u84 84) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z5645 u32 32),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3806,(R (R Z6803 u4 4) u68 68),Z3806,Z3806⟩⟩,⟨⟨Z696,(R (R Z4862 u76 76) u114 114),Z696,Z696⟩,⟨(R u7 Z1997 7),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5712 u102 102),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4051 u14 14) u84 84),Z6973,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨Z921,(R (R (R Z4957 u14 14) u91 91) u107 107),Z921,Z921⟩,⟨Z2194,(R Z5310 u22 22),Z2194,Z2194⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5794 u107 107),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨(R Z4350 u91 91),Z7456,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4646,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2472,(R (R Z5594 u32 32) u100 100),Z2472,Z2472⟩,⟨Z3656,(R (R Z6713 u4 4) u68 68),Z3656,Z3656⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4776 u22 22) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5160 u84 84) u107 107),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2758,(R (R Z5663 u100 100) u107 107),Z2758,Z2758⟩,⟨Z3841,(R (R (R Z6837 u4 4) u52 52) u68 68),Z3841,Z3841⟩⟩,⟨⟨(R u71 Z733 71),(R Z4882 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2044,(R (R Z5257 u22 22) u100 100),Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R (R (R Z5732 u102 102) u112 112) u114 114),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4103 u14 14),Z7064,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z4986 u14 14) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2248,(R (R (R Z5447 u91 91) u100 100) u112 112),Z2248,Z2248⟩,⟨Z3325,(R Z5811 u107 107),Z3325,Z3325⟩,⟨(R (R Z4447 u32 32) u114 114),Z7549,(R (R Z4447 u32 32) u114 114),(R (R Z4447 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4679 u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5092 u84 84) u91 91),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R (R Z5611 u32 32) u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,(R (R Z6743 u4 4) u68 68),Z3715,Z3715⟩⟩,⟨⟨Z515,(R (R Z4812 u76 76) u91 91),Z515,Z515⟩,⟨Z1823,(R (R Z5179 u84 84) u114 114),Z1823,Z1823⟩,⟨Z2830,(R (R Z5679 u100 100) u107 107),Z2830,Z2830⟩,⟨Z3884,(R (R Z6858 u4 4) u68 68),Z3884,Z3884⟩⟩,⟨⟨Z787,(R Z4903 u76 76),Z787,Z787⟩,⟨(R u57 Z2091 57),(R Z5274 u22 22),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5753 u107 107),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4172 u84 84),Z7195,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨Z1118,(R (R (R Z5003 u14 14) u102 102) u107 107),Z1118,Z1118⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R Z5463 u91 91) u102 102),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3388,Z5828,Z3388,Z3388⟩,⟨(R Z4504 u100 100),(R Z7625 u52 52),(R Z4504 u100 100),(R Z4504 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4567 u114 114),(R Z7763 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),(R (R Z5025 u14 14) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2345 u125 125),(R (R (R Z5488 u91 91) u112 112) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3521,(R Z5849 u112 112),Z3521,Z3521⟩⟩,⟨⟨Z334,(R (R (R Z4734 u14 14) u22 22) u76 76),Z334,Z334⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2647,(R Z5631 u32 32),Z2647,Z2647⟩,⟨Z3776,(R (R (R Z6783 u4 4) u28 28) u68 68),Z3776,Z3776⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4848 u76 76) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1946 u46 46),(R (R (R Z5216 u22 22) u91 91) u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2869,(R Z5700 u100 100),Z2869,Z2869⟩,⟨(R Z4019 u76 76),Z6913,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z859,(R (R (R Z4928 u14 14) u22 22) u107 107),Z859,Z859⟩,⟨Z2166,(R (R Z5294 u22 22) u112 112),Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5777 u114 114),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4318 u32 32) u91 91),(R Z7285 u52 52),(R (R Z4318 u32 32) u91 91),(R (R Z4318 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4607 u107 107),Z7831,(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5044 u14 14) u114 114),Z1223,Z1223⟩,⟨Z2423,(R Z5504 u91 91),Z2423,Z2423⟩,⟨Z3610,Z5869,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4758 u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1703 65),(R (R Z5147 u84 84) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z5650 u32 32),Z2735,Z2735⟩,⟨Z3825,(R (R Z6811 u4 4) u68 68),Z3825,Z3825⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4868 u76 76) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5245 u22 22) u32 32),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2911,(R (R Z5717 u102 102) u107 107),Z2911,Z2911⟩,⟨(R (R Z4070 u14 14) u32 32),Z6981,(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩,⟨⟨Z938,(R (R Z4961 u14 14) u91 91),Z938,Z938⟩,⟨Z2202,(R (R (R Z5434 u32 32) u91 91) u107 107),Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z5798 u107 107) u112 112),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4360 u91 91),(R Z7499 u52 52),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4651 u112 112) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2479 u64 64),(R (R Z5598 u32 32) u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3672,(R (R Z6726 u4 4) u68 68),Z3672,Z3672⟩⟩,⟨⟨Z484,(R (R Z4781 u22 22) u76 76),Z484,Z484⟩,⟨Z1771,(R (R Z5164 u84 84) u107 107),Z1771,Z1771⟩,⟨(R Z2769 u125 125),(R Z5667 u100 100),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3860,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3860,Z3860⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4887 u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2050,(R (R (R Z5261 u22 22) u102 102) u112 112),Z2050,Z2050⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5738 u102 102) u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4129 u84 84) u91 91),Z7090,(R (R Z4129 u84 84) u91 91),(R (R Z4129 u84 84) u91 91)⟩⟩,⟨⟨Z1056,(R (R (R Z4991 u14 14) u100 100) u102 102),Z1056,Z1056⟩,⟨Z2252,(R (R Z5451 u91 91) u100 100),Z2252,Z2252⟩,⟨Z3335,(R Z5816 u107 107),Z3335,Z3335⟩,⟨(R Z4459 u32 32),Z7558,(R Z4459 u32 32),(R Z4459 u32 32)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4691 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5096 u84 84) u91 91) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5615 u32 32),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3722,(R (R Z6750 u4 4) u68 68),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4830 u32 32) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1871,(R Z5183 u84 84),Z1871,Z1871⟩,⟨Z2848,(R Z5683 u100 100),Z2848,Z2848⟩,⟨(R (R Z3974 u14 14) u76 76),(R (R Z6864 u4 4) u68 68),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u57 Z2099 57),(R (R (R Z5278 u22 22) u107 107) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z5759 u107 107),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4187 u84 84),(R Z7213 u52 52),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨(R Z1126 u94 94),(R (R Z5007 u14 14) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5468 u91 91),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3433,Z5833,Z3433,Z3433⟩,⟨(R Z4510 u100 100),Z7708,(R Z4510 u100 100),(R Z4510 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4575,Z7790,(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z5031 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2384 126),(R (R Z5492 u91 91) u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,(R Z5855 u114 114),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),(R (R Z5135 u84 84) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R Z5635 u32 32) u112 112),Z2662,Z2662⟩,⟨Z3783,(R (R Z6790 u4 4) u68 68),Z3783,Z3783⟩⟩,⟨⟨Z680,(R (R (R Z4852 u76 76) u102 102) u112 112),Z680,Z680⟩,⟨Z1977,(R (R Z5220 u22 22) u91 91),Z1977,Z1977⟩,⟨Z2875,(R Z5704 u100 100),Z2875,Z2875⟩,⟨(R Z4031 u76 76),Z6926,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4932 u14 14) u22 22),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2175,(R (R Z5299 u22 22) u114 114),Z2175,Z2175⟩,⟨Z3107,Z5783,Z3107,Z3107⟩,⟨(R Z4330 u91 91),Z7295,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4619 u107 107),(R Z7844 u52 52),(R u65 Z71 65)⟩,⟨(R Z1231 u84 84),(R Z5049 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5508 u91 91),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3632,(R (R (R Z5990 u4 4) u28 28) u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1723,(R (R Z5151 u84 84) u114 114),Z1723,Z1723⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5655 u100 100) u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3829,(R (R (R Z6816 u4 4) u52 52) u68 68),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4872 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2021 71),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,(R (R Z5722 u102 102) u107 107),Z2920,Z2920⟩,⟨(R (R Z4079 u14 14) u102 102),Z7003,(R (R Z4079 u14 14) u102 102),(R (R Z4079 u14 14) u102 102)⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4965 u14 14) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2212,(R (R Z5439 u32 32) u91 91),Z2212,Z2212⟩,⟨Z3257,(R (R Z5802 u107 107) u114 114),Z3257,Z3257⟩,⟨(R (R Z4422 u32 32) u100 100),(R Z7526 u28 28),(R (R Z4422 u32 32) u100 100),(R (R Z4422 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4659 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5068 u22 22) u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u57 Z2512 57),(R (R (R Z5602 u32 32) u102 102) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R (R Z6731 u4 4) u68 68),Z3690,Z3690⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4802 u76 76) u91 91) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1791,(R Z5170 u84 84),Z1791,Z1791⟩,⟨(R u126 Z2807 126),(R Z5671 u100 100),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),Z3864,Z3864⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4891 u76 76) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5266 u22 22) u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2953 121),(R (R Z5742 u102 102) u114 114),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7124,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨Z1103,(R (R (R Z4995 u14 14) u100 100) u112 112),Z1103,Z1103⟩,⟨Z2256,(R (R (R Z5455 u91 91) u102 102) u107 107),Z2256,Z2256⟩,⟨Z3372,(R Z5820 u112 112),Z3372,Z3372⟩,⟨(R (R Z4478 u100 100) u107 107),(R Z7564 u52 52),(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1582 93),(R (R Z5101 u84 84) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2613,(R (R (R Z5619 u32 32) u107 107) u114 114),Z2613,Z2613⟩,⟨Z3737,(R (R Z6756 u4 4) u68 68),Z3737,Z3737⟩⟩,⟨⟨Z553,(R (R Z4835 u32 32) u76 76),Z553,Z553⟩,⟨Z1909,(R Z5187 u84 84),Z1909,Z1909⟩,⟨Z2854,(R (R (R Z5687 u100 100) u112 112) u114 114),Z2854,Z2854⟩,⟨(R (R Z3983 u22 22) u76 76),(R (R Z6869 u4 4) u68 68),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4913 u14 14) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2126 121),(R (R Z5282 u22 22) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z5765,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4207 u22 22) u100 100),(R Z7249 u28 28),(R (R Z4207 u22 22) u100 100),(R (R Z4207 u22 22) u100 100)⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z5011 u14 14) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,(R (R Z5473 u91 91) u107 107),Z2313,Z2313⟩,⟨Z3469,Z5837,Z3469,Z3469⟩,⟨(R (R Z4531 u102 102) u114 114),(R Z7737 u28 28),(R (R Z4531 u102 102) u114 114),(R (R Z4531 u102 102) u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u102 102),(R Z7750 u28 28),(R u65 Z19 65)⟩,⟨(R u7 Z1143 7),(R Z5018 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2322,(R (R Z5479 u91 91) u107 107),Z2322,Z2322⟩,⟨Z3503,(R (R Z5842 u112 112) u114 114),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z327 71),Z4717,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1595 93),(R (R Z5119 u32 32) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2635 u52 52),(R (R Z5624 u32 32) u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3758,(R (R (R Z6762 u4 4) u52 52) u68 68),Z3758,Z3758⟩⟩,⟨⟨Z599,(R (R Z4841 u76 76) u100 100),Z599,Z599⟩,⟨(R Z1922 u102 102),(R (R (R Z5209 u22 22) u32 32) u91 91),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R (R Z5692 u100 100) u112 112),Z2860,Z2860⟩,⟨(R (R Z4003 u76 76) u100 100),(R (R (R Z6876 u4 4) u52 52) u68 68),(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4919 u14 14) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2151,(R Z5287 u22 22),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z5770 u112 112),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4227 u22 22) u112 112),Z7261,(R (R Z4227 u22 22) u112 112),(R (R Z4227 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4594 u107 107) u112 112),Z7811,(R u1 Z40 1)⟩,⟨Z1201,(R (R (R Z5036 u14 14) u112 112) u114 114),Z1201,Z1201⟩,⟨Z2404,(R (R Z5497 u91 91) u114 114),Z2404,Z2404⟩,⟨Z3570,(R Z5860 u114 114),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4747 u14 14) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),(R (R Z5140 u84 84) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z5641 u32 32) u114 114),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3801,(R (R Z6799 u4 4) u68 68),Z3801,Z3801⟩⟩,⟨⟨Z689,(R (R Z4857 u76 76) u102 102),Z689,Z689⟩,⟨(R u7 Z1990 7),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5709 u102 102),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4044 u76 76),Z6956,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4953 u14 14) u32 32) u91 91),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2186,(R Z5306 u22 22),Z2186,Z2186⟩,⟨(R Z3123 u128 128),(R (R Z5790 u107 107) u114 114),(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨(R (R Z4343 u91 91) u112 112),Z7367,(R (R Z4343 u91 91) u112 112),(R (R Z4343 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4631,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5055 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2459,(R (R (R Z5591 u32 32) u100 100) u112 112),Z2459,Z2459⟩,⟨Z3645,Z6270,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1734,(R (R Z5157 u84 84) u107 107),Z1734,Z1734⟩,⟨Z2749,(R (R Z5660 u100 100) u102 102),Z2749,Z2749⟩,⟨Z3837,(R (R Z6832 u4 4) u68 68),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4877 u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2033,(R (R Z5254 u22 22) u100 100),Z2033,Z2033⟩,⟨(R Z2930 u128 128),(R Z5728 u102 102),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4091 u14 14),Z7035,(R Z4091 u14 14),(R Z4091 u14 14)⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z4983 u14 14) u32 32),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2245,(R (R Z5444 u91 91) u100 100),Z2245,Z2245⟩,⟨(R Z3263 u125 125),(R Z5808 u107 107),(R Z3263 u125 125),(R Z3263 u125 125)⟩,⟨(R (R Z4435 u32 32) u107 107),(R Z7537 u52 52),(R (R Z4435 u32 32) u107 107),(R (R Z4435 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨Z287,(R Z4670 u112 112),Z287,Z287⟩,⟨(R u93 Z1490 93),(R (R (R Z5089 u32 32) u84 84) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2544 121),(R (R Z5608 u32 32) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,(R (R (R Z6738 u4 4) u28 28) u68 68),Z3710,Z3710⟩⟩,⟨⟨Z500,(R (R Z4808 u76 76) u91 91),Z500,Z500⟩,⟨(R Z1817 u107 107),(R (R Z5176 u84 84) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2827,(R (R Z5676 u100 100) u107 107),Z2827,Z2827⟩,⟨Z3881,(R (R (R Z6854 u4 4) u52 52) u68 68),Z3881,Z3881⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4899 u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z2083,(R (R Z5271 u22 22) u114 114),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z5749 u102 102),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4158 u84 84),Z7167,(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩,⟨⟨Z1112,(R (R Z5000 u14 14) u100 100),Z1112,Z1112⟩,⟨Z2261,(R (R Z5460 u91 91) u102 102),Z2261,Z2261⟩,⟨Z3384,(R Z5825 u114 114),Z3384,Z3384⟩,⟨(R (R Z4492 u100 100) u114 114),Z7607,(R (R Z4492 u100 100) u114 114),(R (R Z4492 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4558,(R Z7759 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5022 u14 14) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R Z5485 u91 91),Z2336,Z2336⟩,⟨Z3512,(R Z5846 u112 112),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z331 71),Z4731,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1640,(R (R Z5126 u32 32) u84 84),Z1640,Z1640⟩,⟨Z2644,(R Z5628 u32 32),Z2644,Z2644⟩,⟨Z3762,(R (R Z6779 u4 4) u68 68),Z3762,Z3762⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4845 u76 76) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1931,(R (R (R Z5213 u22 22) u91 91) u107 107),Z1931,Z1931⟩,⟨Z2865,(R (R Z5697 u100 100) u114 114),Z2865,Z2865⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z6880 u4 4) u68 68),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5291 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,(R Z5774 u114 114),Z3071,Z3071⟩,⟨(R Z4243 u22 22),Z7279,(R Z4243 u22 22),(R Z4243 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4603 u107 107),Z7820,(R u1 Z44 1)⟩,⟨Z1212,(R (R Z5041 u14 14) u112 112),Z1212,Z1212⟩,⟨Z2409,(R Z5501 u91 91),Z2409,Z2409⟩,⟨Z3579,Z5865,Z3579,Z3579⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4755 u32 32) u76 76) u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u65 Z1698 65),(R (R Z5144 u84 84) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z5646 u32 32),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3808,(R (R (R Z6804 u4 4) u52 52) u68 68),Z3808,Z3808⟩⟩,⟨⟨(R Z699 u94 94),(R Z4863 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5242 u22 22) u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2905,(R Z5713 u102 102),Z2905,Z2905⟩,⟨(R (R Z4055 u14 14) u22 22),Z6976,(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨Z922,(R (R Z4958 u14 14) u91 91),Z922,Z922⟩,⟨Z2196,(R Z5312 u22 22),Z2196,Z2196⟩,⟨Z3211,(R Z5795 u107 107),Z3211,Z3211⟩,⟨(R Z4351 u91 91),Z7470,(R Z4351 u91 91),(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨Z194,Z4647,Z194,Z194⟩,⟨Z1358,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1358,Z1358⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5595 u32 32) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3658,(R (R (R Z6721 u4 4) u28 28) u68 68),Z3658,Z3658⟩⟩,⟨⟨(R u26 Z454 26),(R (R (R Z4777 u22 22) u76 76) u112 112),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5161 u84 84) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2761,(R Z5664 u100 100),Z2761,Z2761⟩,⟨Z3854,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2046,(R (R Z5258 u22 22) u102 102),Z2046,Z2046⟩,⟨(R u57 Z2945 57),(R (R Z5734 u102 102) u112 112),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4107 u14 14),Z7082,(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩,⟨⟨Z1050,(R (R Z4987 u14 14) u32 32),Z1050,Z1050⟩,⟨Z2249,(R (R (R Z5448 u91 91) u100 100) u114 114),Z2249,Z2249⟩,⟨Z3326,(R Z5812 u107 107),Z3326,Z3326⟩,⟨(R Z4451 u32 32),Z7554,(R Z4451 u32 32),(R Z4451 u32 32)⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4683 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z5612 u32 32),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,(R (R Z6744 u4 4) u68 68),Z3716,Z3716⟩⟩,⟨⟨Z519,(R (R (R Z4826 u32 32) u76 76) u100 100),Z519,Z519⟩,⟨Z1829,(R (R Z5180 u84 84) u114 114),Z1829,Z1829⟩,⟨Z2833,(R (R Z5680 u100 100) u112 112),Z2833,Z2833⟩,⟨Z3885,(R (R Z6859 u4 4) u68 68),Z3885,Z3885⟩⟩,⟨⟨Z798,(R (R (R Z4904 u14 14) u22 22) u84 84),Z798,Z798⟩,⟨(R u57 Z2093 57),(R Z5275 u22 22),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5754 u107 107) u112 112),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4177 u84 84),Z7198,(R Z4177 u84 84),(R Z4177 u84 84)⟩⟩,⟨⟨Z1121,(R (R Z5004 u14 14) u102 102),Z1121,Z1121⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5464 u91 91) u107 107),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3390,Z5830,Z3390,Z3390⟩,⟨(R Z4505 u100 100),Z7626,(R Z4505 u100 100),(R Z4505 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4570,(R (R Z7764 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R (R Z5027 u14 14) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u125 125),(R (R Z5489 u91 91) u112 112),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,(R Z5850 u112 112),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4736 u14 14) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5131 u84 84) u100 100) u112 112),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2649,(R (R (R Z5632 u32 32) u112 112) u114 114),Z2649,Z2649⟩,⟨Z3778,(R (R Z6786 u4 4) u68 68),Z3778,Z3778⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4849 u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5217 u22 22) u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2872,(R Z5701 u100 100),Z2872,Z2872⟩,⟨(R (R Z4022 u76 76) u112 112),Z6920,(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨Z864,(R (R Z4929 u14 14) u22 22),Z864,Z864⟩,⟨Z2167,(R (R Z5296 u22 22) u112 112),Z2167,Z2167⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5778 u114 114),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4319 u32 32) u91 91),Z7286,(R (R Z4319 u32 32) u91 91),(R (R Z4319 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4610 u107 107),Z7834,(R u65 Z68 65)⟩,⟨Z1224,(R (R Z5045 u14 14) u114 114),Z1224,Z1224⟩,⟨Z2441,(R Z5505 u91 91),Z2441,Z2441⟩,⟨Z3611,Z5870,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4760 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1704 65),(R (R Z5148 u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z5652 u32 32),Z2738,Z2738⟩,⟨Z3826,(R (R Z6813 u4 4) u68 68),Z3826,Z3826⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5246 u22 22) u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2914,(R (R (R Z5718 u102 102) u107 107) u112 112),Z2914,Z2914⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z6993 u28 28),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨Z940,(R (R Z4962 u14 14) u91 91),Z940,Z940⟩,⟨Z2207,(R (R Z5435 u32 32) u91 91),Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z5799 u107 107) u112 112),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4362 u91 91),Z7515,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5065 u22 22) u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5599 u32 32) u102 102) u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3674,(R (R Z6727 u4 4) u68 68),Z3674,Z3674⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4782 u22 22) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1773,(R (R Z5165 u84 84) u112 112),Z1773,Z1773⟩,⟨(R Z2770 u125 125),(R Z5668 u100 100),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3861,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3861,Z3861⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4888 u76 76) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2052,(R (R (R Z5262 u22 22) u102 102) u114 114),Z2052,Z2052⟩,⟨(R u121 Z2949 121),(R (R Z5739 u102 102) u114 114),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7091,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨(R u93 Z1058 93),(R (R Z4992 u14 14) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2253,(R (R Z5452 u91 91) u100 100),Z2253,Z2253⟩,⟨Z3337,(R (R Z5817 u112 112) u114 114),Z3337,Z3337⟩,⟨(R Z4463 u32 32),(R Z7559 u52 52),(R Z4463 u32 32),(R Z4463 u32 32)⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4695,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5097 u84 84) u91 91),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5616 u32 32),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3724,(R (R Z6751 u4 4) u68 68),Z3724,Z3724⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4831 u32 32) u76 76) u112 112),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1879,(R Z5184 u84 84),Z1879,Z1879⟩,⟨Z2851,(R Z5684 u100 100),Z2851,Z2851⟩,⟨(R (R Z3975 u14 14) u76 76),(R (R Z6865 u4 4) u68 68),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z4910 u14 14) u84 84) u102 102),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u121 Z2115 121),(R (R (R Z5279 u22 22) u107 107) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z5761 u112 112),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4194 u22 22) u91 91),Z7220,(R (R Z4194 u22 22) u91 91),(R (R Z4194 u22 22) u91 91)⟩⟩,⟨⟨(R Z1127 u94 94),(R (R Z5008 u14 14) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,(R Z5469 u91 91),Z2295,Z2295⟩,⟨Z3434,Z5834,Z3434,Z3434⟩,⟨(R (R Z4518 u102 102) u107 107),Z7720,(R (R Z4518 u102 102) u107 107),(R (R Z4518 u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4583,Z7803,(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R Z5032 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2393 126),(R (R Z5493 u91 91) u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z5856 u114 114),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1666 1),(R (R Z5136 u84 84) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R (R Z5636 u32 32) u112 112),Z2663,Z2663⟩,⟨Z3784,(R (R (R Z6791 u4 4) u52 52) u68 68),Z3784,Z3784⟩⟩,⟨⟨Z682,(R (R (R Z4853 u76 76) u102 102) u114 114),Z682,Z682⟩,⟨(R u7 Z1981 7),(R (R Z5221 u22 22) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2876,(R Z5705 u100 100),Z2876,Z2876⟩,⟨(R Z4038 u76 76),Z6927,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4933 u14 14) u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2177,(R (R Z5301 u22 22) u114 114),Z2177,Z2177⟩,⟨Z3117,Z5784,Z3117,Z3117⟩,⟨(R (R Z4334 u91 91) u107 107),Z7337,(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4623 u112 112),(R Z7846 u52 52),(R Z87 u68 68)⟩,⟨(R Z1233 u84 84),(R Z5051 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R (R Z5587 u32 32) u100 100) u102 102),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3633,(R (R Z6010 u4 4) u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4765 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1724,(R Z5153 u84 84),Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z5656 u100 100) u102 102) u112 112),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,(R (R (R Z6819 u4 4) u28 28) u68 68),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4873 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2022 71),(R (R Z5250 u22 22) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2923,(R (R Z5723 u102 102) u107 107),Z2923,Z2923⟩,⟨(R Z4082 u14 14),Z7019,(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4979 u14 14) u32 32) u100 100),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2213,(R (R Z5440 u32 32) u91 91),Z2213,Z2213⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z5804 u107 107) u114 114),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,⟨(R (R Z4423 u32 32) u100 100),(R Z7527 u28 28),(R (R Z4423 u32 32) u100 100),(R (R Z4423 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4662 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5069 u22 22) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R (R Z5603 u32 32) u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,(R (R Z6733 u4 4) u68 68),Z3691,Z3691⟩⟩,⟨⟨Z493,(R (R Z4803 u76 76) u91 91),Z493,Z493⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5171 u84 84),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2813 126),(R (R Z5672 u100 100) u107 107),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4892 u76 76) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5267 u22 22) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),(R Z5745 u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4145 u84 84) u102 102),(R Z7132 u28 28),(R (R Z4145 u84 84) u102 102),(R (R Z4145 u84 84) u102 102)⟩⟩,⟨⟨Z1105,(R (R (R Z4996 u14 14) u100 100) u114 114),Z1105,Z1105⟩,⟨Z2257,(R (R Z5456 u91 91) u102 102),Z2257,Z2257⟩,⟨Z3373,(R Z5821 u112 112),Z3373,Z3373⟩,⟨(R (R Z4480 u100 100) u107 107),(R Z7593 u28 28),(R (R Z4480 u100 100) u107 107),(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4707,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1583 93),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2629,(R (R Z5620 u32 32) u107 107),Z2629,Z2629⟩,⟨Z3738,(R (R Z6757 u4 4) u68 68),Z3738,Z3738⟩⟩,⟨⟨Z559,(R (R Z4836 u32 32) u76 76),Z559,Z559⟩,⟨Z1914,(R Z5188 u84 84),Z1914,Z1914⟩,⟨Z2855,(R (R Z5688 u100 100) u112 112),Z2855,Z2855⟩,⟨(R (R Z3990 u76 76) u91 91),(R (R Z6870 u4 4) u68 68),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4914 u14 14) u84 84) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2128 121),(R (R Z5283 u22 22) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z5766,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4211 u22 22) u102 102),(R Z7252 u28 28),(R (R Z4211 u22 22) u102 102),(R (R Z4211 u22 22) u102 102)⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z5012 u14 14) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5474 u91 91) u107 107) u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R (R Z5838 u112 112) u114 114),Z3470,Z3470⟩,⟨(R Z4535 u102 102),(R (R Z7739 u28 28) u52 52),(R Z4535 u102 102),(R Z4535 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4551 u102 102),(R Z7751 u28 28),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R Z5019 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2325,(R (R Z5481 u91 91) u112 112),Z2325,Z2325⟩,⟨Z3505,(R Z5843 u112 112),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z328 71),Z4719,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1604 u91 91),(R (R Z5123 u32 32) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2640,(R (R Z5625 u32 32) u112 112),Z2640,Z2640⟩,⟨Z3759,(R (R (R Z6769 u4 4) u28 28) u68 68),Z3759,Z3759⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4842 u76 76) u100 100) u112 112),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1923,(R (R (R Z5210 u22 22) u91 91) u100 100),Z1923,Z1923⟩,⟨Z2862,(R (R Z5694 u100 100) u114 114),Z2862,Z2862⟩,⟨(R (R Z4006 u76 76) u102 102),(R (R Z6877 u4 4) u68 68),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4920 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5288 u22 22),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z5771 u112 112),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4231 u22 22) u114 114),Z7262,(R (R Z4231 u22 22) u114 114),(R (R Z4231 u22 22) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4595 u107 107) u112 112),(R Z7813 u52 52),(R u1 Z41 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5037 u14 14) u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2406,(R (R Z5498 u91 91) u114 114),Z2406,Z2406⟩,⟨Z3572,(R Z5861 u114 114),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4749 u14 14) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5141 u84 84) u102 102) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u84 84) u114 114),(R (R Z5642 u32 32) u114 114),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3803,(R (R Z6801 u4 4) u68 68),Z3803,Z3803⟩⟩,⟨⟨Z691,(R (R Z4859 u76 76) u107 107),Z691,Z691⟩,⟨(R u7 Z1995 7),(R (R Z5239 u22 22) u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5710 u102 102) u112 112),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4046 u76 76),(R Z6957 u52 52),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩,⟨⟨Z917,(R (R (R Z4954 u14 14) u91 91) u100 100),Z917,Z917⟩,⟨Z2187,(R Z5308 u22 22),Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z5791 u107 107),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4344 u91 91) u112 112),Z7407,(R (R Z4344 u91 91) u112 112),(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5056 u14 14),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2461,(R (R (R Z5592 u32 32) u100 100) u114 114),Z2461,Z2461⟩,⟨Z3647,(R Z6554 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z440,(R (R (R Z4773 u22 22) u76 76) u102 102),Z440,Z440⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z5158 u84 84) u107 107) u112 112),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2755,(R (R Z5661 u100 100) u102 102),Z2755,Z2755⟩,⟨Z3839,(R (R Z6834 u4 4) u68 68),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z723 7),(R Z4880 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2041,(R (R Z5255 u22 22) u100 100),Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z5729 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4095 u14 14) u112 112),Z7049,(R (R Z4095 u14 14) u112 112),(R (R Z4095 u14 14) u112 112)⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z4984 u14 14) u32 32) u112 112),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2246,(R (R (R Z5445 u91 91) u100 100) u107 107),Z2246,Z2246⟩,⟨Z3319,(R Z5809 u107 107),Z3319,Z3319⟩,⟨(R Z4439 u32 32),Z7542,(R Z4439 u32 32),(R Z4439 u32 32)⟩⟩⟩,⟨⟨⟨Z290,(R Z4671 u112 112),Z290,Z290⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z5609 u32 32),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R (R Z6740 u4 4) u68 68),Z3712,Z3712⟩⟩,⟨⟨Z503,(R (R Z4810 u76 76) u91 91),Z503,Z503⟩,⟨Z1819,(R (R Z5177 u84 84) u112 112),Z1819,Z1819⟩,⟨Z2828,(R (R Z5677 u100 100) u107 107),Z2828,Z2828⟩,⟨Z3882,(R (R Z6856 u4 4) u68 68),Z3882,Z3882⟩⟩,⟨⟨(R Z780 u14 14),(R Z4900 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u57 Z2086 57),(R Z5272 u22 22),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z5750 u102 102),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4162 u84 84) u112 112),Z7179,(R (R Z4162 u84 84) u112 112),(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨Z1114,(R (R Z5001 u14 14) u100 100),Z1114,Z1114⟩,⟨Z2262,(R (R Z5461 u91 91) u102 102),Z2262,Z2262⟩,⟨Z3385,(R Z5826 u114 114),Z3385,Z3385⟩,⟨(R Z4495 u100 100),Z7615,(R Z4495 u100 100),(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4559,(R Z7760 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5023 u14 14) u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2342 u125 125),(R Z5486 u91 91),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3515,(R Z5847 u112 112),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z332 71),Z4732,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1649,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1649,Z1649⟩,⟨Z2645,(R Z5629 u32 32),Z2645,Z2645⟩,⟨Z3763,(R (R Z6780 u4 4) u68 68),Z3763,Z3763⟩⟩,⟨⟨Z632,(R (R Z4846 u76 76) u100 100),Z632,Z632⟩,⟨Z1937,(R (R Z5214 u22 22) u91 91),Z1937,Z1937⟩,⟨Z2866,(R Z5698 u100 100),Z2866,Z2866⟩,⟨(R (R Z4016 u76 76) u107 107),(R (R (R Z6881 u4 4) u52 52) u68 68),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2163,(R (R (R Z5292 u22 22) u112 112) u114 114),Z2163,Z2163⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5775 u114 114),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4247 u22 22),Z7283,(R Z4247 u22 22),(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4604 u107 107),Z7824,(R u1 Z45 1)⟩,⟨Z1217,(R (R Z5042 u14 14) u114 114),Z1217,Z1217⟩,⟨Z2411,(R Z5502 u91 91),Z2411,Z2411⟩,⟨Z3606,Z5866,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R (R Z5145 u84 84) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z5648 u32 32),Z2719,Z2719⟩,⟨Z3821,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3821,Z3821⟩⟩,⟨⟨(R Z701 u94 94),(R Z4864 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z5243 u22 22) u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2908,(R Z5715 u102 102),Z2908,Z2908⟩,⟨(R (R Z4062 u14 14) u91 91),Z6977,(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨Z924,(R (R (R Z4959 u14 14) u91 91) u112 112),Z924,Z924⟩,⟨Z2198,(R (R (R Z5431 u32 32) u91 91) u100 100),Z2198,Z2198⟩,⟨Z3231,(R (R (R Z5796 u107 107) u112 112) u114 114),Z3231,Z3231⟩,⟨(R Z4352 u91 91),Z7475,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4649 u112 112) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5062 u22 22) u84 84) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5596 u32 32) u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3663,(R (R Z6723 u4 4) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4778 u22 22) u76 76) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5162 u84 84) u107 107),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R Z2766 u125 125),(R (R Z5665 u100 100) u112 112),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3858,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4884 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2047,(R (R (R Z5259 u22 22) u102 102) u107 107),Z2047,Z2047⟩,⟨(R u57 Z2946 57),(R (R Z5736 u102 102) u112 112),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4115 u14 14),Z7087,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩,⟨⟨(R u93 Z1051 93),(R (R Z4989 u14 14) u32 32),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2250,(R (R Z5449 u91 91) u100 100),Z2250,Z2250⟩,⟨Z3327,(R Z5814 u107 107),Z3327,Z3327⟩,⟨(R Z4453 u32 32),(R Z7555 u52 52),(R Z4453 u32 32),(R Z4453 u32 32)⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4688 u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1553,(R (R Z5094 u84 84) u91 91),Z1553,Z1553⟩,⟨(R Z2556 u114 114),(R Z5613 u32 32),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3718,(R (R (R Z6746 u4 4) u52 52) u68 68),Z3718,Z3718⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4828 u32 32) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1839 u52 52),(R (R Z5181 u84 84) u114 114),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2836,(R (R Z5681 u100 100) u114 114),Z2836,Z2836⟩,⟨(R Z3899 u14 14),(R (R Z6860 u4 4) u68 68),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4906 u14 14) u84 84) u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u57 Z2095 57),(R Z5276 u22 22),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R (R Z5755 u107 107) u114 114),Z3018,Z3018⟩,⟨(R Z4180 u84 84),Z7211,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5005 u14 14) u102 102) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5466 u91 91) u112 112),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3422,Z5831,Z3422,Z3422⟩,⟨(R Z4506 u100 100),Z7627,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4571,(R (R Z7766 u28 28) u52 52),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),(R (R Z5029 u14 14) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u125 125),(R (R Z5490 u91 91) u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,(R Z5851 u112 112),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2660,(R (R Z5633 u32 32) u112 112),Z2660,Z2660⟩,⟨Z3780,(R (R Z6788 u4 4) u68 68),Z3780,Z3780⟩⟩,⟨⟨Z647,(R (R (R Z4850 u76 76) u102 102) u107 107),Z647,Z647⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5218 u22 22) u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2873,(R Z5702 u100 100),Z2873,Z2873⟩,⟨(R (R Z4023 u76 76) u112 112),Z6924,(R (R Z4023 u76 76) u112 112),(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4930 u14 14) u22 22) u112 112),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2171,(R (R Z5297 u22 22) u112 112),Z2171,Z2171⟩,⟨Z3105,Z5781,Z3105,Z3105⟩,⟨(R (R Z4322 u91 91) u100 100),Z7287,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4614 u107 107),Z7837,(R u65 Z69 65)⟩,⟨Z1228,(R (R Z5046 u14 14) u114 114),Z1228,Z1228⟩,⟨Z2443,(R Z5506 u91 91),Z2443,Z2443⟩,⟨Z3613,Z5871,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,(R Z5149 u84 84),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5653 u100 100) u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3827,(R (R Z6814 u4 4) u68 68),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5247 u22 22) u100 100) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2916,(R (R Z5720 u102 102) u107 107),Z2916,Z2916⟩,⟨(R (R Z4075 u14 14) u100 100),(R Z6995 u28 28),(R (R Z4075 u14 14) u100 100),(R (R Z4075 u14 14) u100 100)⟩⟩,⟨⟨Z943,(R (R Z4963 u14 14) u91 91),Z943,Z943⟩,⟨Z2209,(R (R (R Z5436 u32 32) u91 91) u112 112),Z2209,Z2209⟩,⟨Z3254,(R (R Z5800 u107 107) u112 112),Z3254,Z3254⟩,⟨(R Z4366 u91 91),(R Z7522 u28 28),(R Z4366 u91 91),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5066 u22 22) u84 84) u112 112),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2507,(R (R Z5600 u32 32) u102 102),Z2507,Z2507⟩,⟨Z3675,(R (R Z6728 u4 4) u68 68),Z3675,Z3675⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4783 u22 22) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1787,(R Z5167 u84 84),Z1787,Z1787⟩,⟨(R Z2771 u125 125),(R Z5669 u100 100),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3862,(R (R (R Z6844 u4 4) u28 28) u68 68),Z3862,Z3862⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4889 u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2053,(R (R Z5263 u22 22) u102 102),Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R (R Z5740 u102 102) u114 114),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4131 u84 84) u91 91),(R Z7093 u52 52),(R (R Z4131 u84 84) u91 91),(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨(R u93 Z1067 93),(R (R (R Z4993 u14 14) u100 100) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2254,(R (R Z5453 u91 91) u100 100),Z2254,Z2254⟩,⟨Z3339,(R Z5818 u112 112),Z3339,Z3339⟩,⟨(R Z4467 u32 32),Z7561,(R Z4467 u32 32),(R Z4467 u32 32)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4699,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1578 u32 32),(R (R Z5098 u84 84) u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5617 u32 32) u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,(R (R Z6753 u4 4) u68 68),Z3733,Z3733⟩⟩,⟨⟨Z547,(R (R (R Z4832 u32 32) u76 76) u114 114),Z547,Z547⟩,⟨Z1897,(R Z5185 u84 84),Z1897,Z1897⟩,⟨Z2852,(R Z5685 u100 100),Z2852,Z2852⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z6866 u4 4) u68 68),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4911 u14 14) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u121 Z2117 121),(R (R Z5280 u22 22) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z5762 u114 114),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4195 u22 22) u91 91),Z7234,(R (R Z4195 u22 22) u91 91),(R (R Z4195 u22 22) u91 91)⟩⟩,⟨⟨(R Z1128 u94 94),(R (R Z5009 u14 14) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2306,(R Z5471 u91 91),Z2306,Z2306⟩,⟨Z3439,Z5835,Z3439,Z3439⟩,⟨(R Z4523 u102 102),(R Z7725 u52 52),(R Z4523 u102 102),(R Z4523 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4586,Z7808,(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R Z5033 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5494 u91 91) u114 114),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3566,(R Z5857 u114 114),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4743 u14 14) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),(R (R Z5137 u84 84) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R (R Z5637 u32 32) u112 112),Z2664,Z2664⟩,⟨Z3786,(R (R Z6793 u4 4) u68 68),Z3786,Z3786⟩⟩,⟨⟨Z683,(R (R Z4854 u76 76) u102 102),Z683,Z683⟩,⟨(R u7 Z1984 7),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2877,(R Z5706 u100 100),Z2877,Z2877⟩,⟨(R Z4041 u76 76),Z6934,(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4934 u14 14) u22 22),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2180,(R (R Z5302 u22 22) u114 114),Z2180,Z2180⟩,⟨(R Z3118 u128 128),Z5785,(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨(R Z4338 u91 91),Z7338,(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨Z88,(R Z4627 u114 114),Z7847,Z88⟩,⟨Z1235,(R Z5052 u14 14),Z1235,Z1235⟩,⟨(R Z2451 u112 112),(R (R Z5588 u32 32) u100 100),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3641,(R (R Z6014 u4 4) u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4766 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1726,(R Z5154 u84 84),Z1726,Z1726⟩,⟨(R Z2745 u61 61),(R (R (R Z5657 u100 100) u102 102) u114 114),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3831,(R (R Z6825 u4 4) u68 68),Z3831,Z3831⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4874 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5251 u22 22) u100 100) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2925 u128 128),(R (R Z5724 u102 102) u107 107),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4083 u14 14),Z7022,(R Z4083 u14 14),(R Z4083 u14 14)⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4980 u14 14) u32 32) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2242,(R (R Z5441 u32 32) u91 91),Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z5805 u107 107) u114 114),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,⟨(R (R Z4427 u32 32) u102 102),(R Z7528 u28 28),(R (R Z4427 u32 32) u102 102),(R (R Z4427 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨Z247,(R Z4666 u112 112),Z247,Z247⟩,⟨(R u93 Z1484 93),(R (R Z5070 u22 22) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2516 57),(R (R Z5604 u32 32) u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3696,(R (R Z6734 u4 4) u68 68),Z3696,Z3696⟩⟩,⟨⟨Z496,(R (R (R Z4804 u76 76) u91 91) u107 107),Z496,Z496⟩,⟨(R Z1814 u100 100),(R (R Z5173 u84 84) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3868,(R (R Z6851 u4 4) u68 68),Z3868,Z3868⟩⟩,⟨⟨Z758,(R (R Z4893 u76 76) u114 114),Z758,Z758⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5268 u22 22) u107 107),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2956 121),(R Z5746 u102 102),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4147 u84 84) u102 102),(R Z7133 u28 28),(R (R Z4147 u84 84) u102 102),(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨Z1106,(R (R Z4997 u14 14) u100 100),Z1106,Z1106⟩,⟨Z2258,(R (R (R Z5457 u91 91) u102 102) u112 112),Z2258,Z2258⟩,⟨Z3376,(R Z5822 u112 112),Z3376,Z3376⟩,⟨(R Z4482 u100 100),(R Z7594 u28 28),(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4711,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1588,(R (R (R Z5116 u32 32) u84 84) u102 102),Z1588,Z1588⟩,⟨Z2632,(R (R Z5621 u32 32) u107 107),Z2632,Z2632⟩,⟨Z3739,(R (R Z6759 u4 4) u68 68),Z3739,Z3739⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1919 u102 102),(R Z5189 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2856,(R (R Z5689 u100 100) u112 112),Z2856,Z2856⟩,⟨(R (R Z3997 u32 32) u76 76),(R (R (R Z6872 u4 4) u52 52) u68 68),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2131 u107 107),(R (R Z5284 u22 22) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z5767,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4215 u22 22),(R Z7253 u28 28),(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩,⟨⟨(R u7 Z1137 7),(R (R Z5015 u14 14) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5475 u91 91) u107 107) u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,(R (R Z5839 u112 112) u114 114),Z3472,Z3472⟩,⟨(R Z4539 u102 102),(R Z7742 u28 28),(R Z4539 u102 102),(R Z4539 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26791 ok26791)
