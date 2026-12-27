import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 999907975236206640) (lf 57349)) (node (lf 125355869642914) (lf 963870381587218472) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 138001058430984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 6272559592575707807752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9739988966106397196292) (lf 13690830855) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129753983303844) (lf 1116987273641803820) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206735) (lf 1130488178931875862) (lf 15101206735) (lf 15101206735)) (node (lf 16577781975) (lf 1071975467697504264) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1035953267681312868) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 16643981402) (lf 12886417590) (lf 12886417590)) (node (lf 9076770979996205891734) (lf 134702523793446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 1080987063388209176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 9150548936441364922432) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 138003608961118) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342673) (lf 7969930271034297679894) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204357) (lf 1138712) (lf 972888582535184458) (lf 1204357)) (node (lf 127005875298467) (lf 1080981565829988392) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301387) (lf 1103463281961631756) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317645164718) (lf 8191029983444245594120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 15301959780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 1130514567211335702) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 1071938084570038284) (lf 2007277) (lf 2007277))) (node (node (lf 46730922074131) (lf 11543085080) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911211163) (lf 7896044233139708969014) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498008) (lf 134706147672102) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211559) (lf 7969759133148945661972) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182403) (lf 9150611993433217990732) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 94560953106439) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 131952938975276) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1130514566540247052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 8191093033839028895752) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 1008906381149601846) (lf 647185) (lf 647185)) (node (lf 91882494649641645491159056) (lf 12885770304) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 117112149942421) (lf 1130512368456482842) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747780) (lf 15033171992) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592311) (lf 9150548930943806783542) (lf 4362592311) (lf 4362592311)) (node (lf 1558297154224209946) (lf 1130525563669954602) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 6125057705276382412822) (lf 3244337) (lf 3244337))) (node (node (lf 15101075601) (lf 8486322014807327686684) (lf 15101075601) (lf 15101075601)) (node (lf 12027736550504854511622) (lf 1117010363385856086) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676901) (lf 138004682817606) (lf 15906676901) (lf 15906676901)) (node (lf 3457381) (lf 8191327236412815376420) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 954857685043019820) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 137998641790996) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 855785093397463048) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 126458065109076) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 1130507971080994852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 116554273030168) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935583406) (lf 1008908577555562554) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338127) (lf 138003205521456) (lf 6510338127) (lf 6510338127)) (node (lf 3342661) (lf 999881586956959766) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 1630345) (lf 1130480481410842632) (lf 1630345) (lf 1630345)) (node (lf 15503777959) (lf 134706148081752) (lf 15503777959) (lf 15503777959)) (node (lf 3441009) (lf 8191246172719034187814) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 130856379940912) (lf 548869)) (node (lf 125355869642884) (lf 963875879145439272) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 1103490769484300296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 7969660047360073564168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 79174032212100) (lf 14227767307) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1130494776001740822) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 136348502524010) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 131956428636256) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348821) (lf 1103489671985922086) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490073) (lf 7969732111551181389844) (lf 3490073) (lf 3490073))) (node (node (lf 102265051635850) (lf 837755296490520604) (lf 102265051635850) (lf 102265051635850)) (node (lf 8338874188302428700867) (lf 105560230543424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 1130511271360757822) (lf 15101321437) (lf 15101321437)) (node (lf 3473749) (lf 6125057707475405668378) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204359) (lf 9060433944) (lf 999917876880851032) (lf 1204359)) (node (lf 1035927981061849222) (lf 1117015860944044072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1103472078054785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696987696) (lf 693629112627183624) (lf 24696987696) (lf 24696987696))) (node (node (lf 112710479126669) (lf 1106026) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1130522263792844822) (lf 14430134467) (lf 14430134467)) (node (lf 25636552798) (lf 7231799293808627335180) (lf 25636552798) (lf 25636552798))) (node (node (lf 46731190509573) (lf 963864884028997656) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126002723126591642) (lf 8486340043499488362550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272279) (lf 138001058709546) (lf 15101272279) (lf 15101272279)) (node (lf 3326247) (lf 999900282278887444) (lf 3326247) (lf 3326247))) (node (node (lf 14832345229) (lf 117658213859356) (lf 14832345229) (lf 14832345229)) (node (lf 15369674949) (lf 8265105231896812109908) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 1103500669115629636) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 855774093315014692) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 327687) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 837764094731173932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 134706147459084) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 1080963973643681803) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 117661435084876) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406084) (lf 1130522264061280282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 972854491231944716) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 16107044888) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 7896071256936496496698) (lf 4228341815) (lf 4228341815)) (node (lf 15101305037) (lf 16845832240) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 8191093041535610290198) (lf 3424567) (lf 3424567))) (node (node (lf 15033958544) (lf 8412679153700431380508) (lf 15033958544) (lf 15033958544)) (node (lf 15503843527) (lf 8855446079352376918102) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1130522267282505802) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 891803990382477350) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 954857686116761644) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 1130507970007253012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 972878683709308936) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 14362034262) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1130514568150859812) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275853262868) (lf 116555346771992) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362592305) (lf 1116994970223067194) (lf 4362592305) (lf 4362592305)) (node (lf 6376087583) (lf 16846274608) (lf 6376087583) (lf 6376087583)) (node (lf 3260743) (lf 936849887629803542) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 13690830888) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 1130485978969063432) (lf 14564237449) (lf 14564237449)) (node (lf 9076870067985174806694) (lf 6051162634893771505672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 1071971071664193574) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 130854635896894) (lf 286731)) (node (lf 56628540153895) (lf 1026932871938015272) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1103496267042521096) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6051207670890045292552) (lf 15906676941) (lf 15906676941))) (node (node (lf 614411) (lf 737291) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 134702523662358) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 963856087935844376) (lf 14161191059) (lf 14161191059)) (node (lf 4228341787) (lf 131956697071716) (lf 4228341787) (lf 4228341787)) (node (lf 53332287348761) (lf 1103492970520854566) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 7231871355800711905300) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 85769020833820) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 963882476483821644) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 1130514569895690302) (lf 15101305041) (lf 15101305041)) (node (lf 3424599) (lf 936849887898239002) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 9060565016) (lf 8191246185913173721150) (lf 1335435)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 6272631650169745866760) (lf 16175194321) (lf 16175194321))) (node (node (lf 112711552835717) (lf 16107044875) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 136351925076026) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369429) (lf 1103472078994309146) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 8191029985643268849676) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 1116987273641295896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 483357) (lf 7896071254737473241142) (lf 483357) (lf 483357)) (node (lf 136904298930389) (lf 1103490771766001706) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 7674755343157132083220) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8412724220483030745172) (lf 117111747289221) (lf 117111747289221)) (node (lf 1035953273856082082) (lf 138004682801220) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408225) (lf 972867685371478052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 100059182333963) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 7896071249239915102252) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1130488178797658132) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 1071947979906400264) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 1026922976333217799) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 1130494776941264932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 909828289194442764) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 102260621656088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309023) (lf 8486367067296275890234) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 138001863180336) (lf 14832738461) (lf 14832738461)) (node (lf 3244351) (lf 7969741119849947774998) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 14564253893) (lf 1026943867054456922) (lf 14564253893) (lf 14564253893)) (node (lf 1612353544697692198) (lf 1103500669920936016) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359083) (lf 882806693175001126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1130514567077117972) (lf 62127843418129) (lf 62127843418129)) (node (lf 974935) (lf 7453367386077380771848) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 14362165334) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 1103503965503078436) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687))) (node (node (lf 32437673631771) (lf 1008923970718318616) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 15034212566) (lf 138001998348358) (lf 15034212566) (lf 15034212566)) (node (lf 3195211) (lf 7305766419586253045782) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 15033172008) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712265) (lf 1130493675550572552) (lf 1712265) (lf 1712265)) (node (lf 16712081639) (lf 7231754255613330292744) (lf 16712081639) (lf 16712081639)) (node (lf 3375481) (lf 936842186350526506) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 9060024344) (lf 972886383511928902) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1035944469373550632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1103503963624030216) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 828744803935240200) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 7453151215494289850380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 327704) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 136354877866086) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865689) (lf 1103500667102363686) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 7969741118750436147220) (lf 3195173) (lf 3195173))) (node (node (lf 10537361557) (lf 7822194192156302082076) (lf 10537361557) (lf 10537361557)) (node (lf 14295802051) (lf 1035940071327088716) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1130522266477199422) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 828753601907441700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 10470088732) (lf 1071978770661621834) (lf 1597603)) (node (lf 1333088032240467976) (lf 123156845821996) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 12885639232) (lf 62125695639569) (lf 62125695639569)) (node (lf 12544182333624451366932) (lf 137999044444186) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 13690830872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423172670513840156) (lf 8486367065097252634678) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 52232909905995) (lf 1130517867088445482) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 1071978767037743124) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1026938369496268886) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 1103500669249847366) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 123154362794024) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 8265060173910305767468) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 1130494775867523092) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 855758700152225800) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1026926274868150279) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 137999715532836) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260681) (lf 8191246158425383026700) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 105560230330392) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372719) (lf 7896161328929044070458) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338139) (lf 138002265882672) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 7969759134248457289750) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 94564040146984) (lf 11208532131) (lf 11208532131)) (node (lf 1712327) (lf 126450951569498) (lf 1712327) (lf 1712327)) (node (lf 16577847527) (lf 134706148016208) (lf 16577847527) (lf 16577847527)) (node (lf 3506539) (lf 972878685722574886) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 12483387450) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 1116987273641672748) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901350691461298487312) (lf 1103503964429336596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 8191246156226359771144) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 131948912263179) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 15301640282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 1103475378334548006) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 6272631656766815633428) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 1117010363385823256) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 963875879414054976) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 138002669437008) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7674728322658879438870) (lf 3490125) (lf 3490125))) (node (node (lf 10773348923200854310916) (lf 16107044904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 1130496974085505032) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 5534689829625983565832) (lf 1974501) (lf 1974501)) (node (lf 3473785) (lf 114361557975088) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 999910174259494960) (lf 90117)) (node (lf 1026915284114751620) (lf 1008906378532012072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1103486371437723656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 199018786078794) (lf 666607514862911496) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 9740061023700435124228) (lf 13690830859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303820) (lf 9150666019036560490540) (lf 129753983303820) (lf 129753983303820)) (node (lf 16174948559) (lf 1103472078725873686) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 1071978766232436744) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1080989262411497483) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 125359358771296) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061472918) (lf 138001058676774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 1008911876090445888) (lf 15235342531) (lf 15235342531)) (node (lf 193520556769360) (lf 16443621560) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375445) (lf 8191327228716233981974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335429) (lf 100064618266648) (lf 999910180299456586) (lf 1335429)) (node (lf 127005875364007) (lf 1117010363385823272) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323595) (lf 1130484879725854732) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 1071939183813246984) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 117660227125306) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 1103496267982045206) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 6051207673089068548108) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509587) (lf 819749693805658136) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998078634) (lf 837769592289312822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622509781) (lf 138004682555430) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 972858889278455828) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230797) (lf 105563585773596) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 1035940071595622476) (lf 14295867589) (lf 14295867589)) (node (lf 6913024067) (lf 1130514570298343492) (lf 6913024067) (lf 6913024067)) (node (lf 3473755) (lf 7010528450110397169700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 94567060045864) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 1103496267310956556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 1071946880394756104) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 1026920779659116598) (lf 253963) (lf 253963)) (node (lf 91882494649641645356941328) (lf 131954281152576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510599237781) (lf 1103492969715548186) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326211) (lf 7969759128750899150860) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 15301640216) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8412724203990356328502) (lf 4362592303) (lf 4362592303)) (node (lf 1558295504352788506) (lf 134706147704874) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873))) (node (node (lf 12886179984) (lf 8486340029205837201436) (lf 12886179984) (lf 12886179984)) (node (lf 98531217821735768159698950) (lf 8412724221582542372950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 1103496271471706186) (lf 15369543845) (lf 15369543845)) (node (lf 3506533) (lf 1071975469576552484) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 134702523645972) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 882806691161735176) (lf 2007253) (lf 2007253))) (node (node (lf 927837190414745734) (lf 112157300195339) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 101717107957911) (lf 14227947604) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1103489671851704356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 675621311187435540) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 1008922871206674456) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565935550638) (lf 1035930175722438714) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338079) (lf 134705073340464) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 855785094336987158) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 12214255656) (lf 12013854883) (lf 12013854883)) (node (lf 1712325) (lf 1103463281693196296) (lf 1712325) (lf 1712325)) (node (lf 131407143526599) (lf 138004682965080) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 8191264187117543702566) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 882809992917844030) (lf 286727)) (node (lf 1368103) (lf 105559156588584) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 1130512367248523272) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177957) (lf 8191020976244990836744) (lf 16175177957) (lf 16175177957))) (node (node (lf 106507) (lf 14362402902) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 1130496975025029142) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161176) (lf 6124985642184786214924) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 136348770959466) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 136354475212896) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 1130511269750145062) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 8191093040436098662420) (lf 3522841) (lf 3522841))) (node (node (lf 837755303000948874) (lf 918820090991149084) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1613893) (lf 1080969471202115648) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1103490773108179006) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 6272631660065350516762) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 9328869400) (lf 130856380727384) (lf 1335431)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849485) (lf 1130493675819008012) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723467824) (lf 7305604282303086018568) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552868493) (lf 868363) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 1103503964563554326) (lf 14430134419) (lf 14430134419)) (node (lf 25636552766) (lf 7453160222693544607756) (lf 25636552766) (lf 25636552766))) (node (node (lf 10182728842672787832836) (lf 94564040146968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 8855274924974350483510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930391) (lf 1130507971483648042) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 7969849205141493235732) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 10469720092) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 8486466160781729382484) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 1103503967650562116) (lf 15369789603) (lf 15369789603)) (node (lf 3293535) (lf 891802890870849572) (lf 3293535) (lf 3293535)))) (node (node (node (lf 4630618117) (lf 1105960) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 138004682342412) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 13690945612) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 1130525562596212762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 999876089398820876) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 16643981336) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 864793389076840506) (lf 4228341807) (lf 4228341807)) (node (lf 15101304989) (lf 134702925594672) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 1071946881334280214) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 8486466129995403804700) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 9150593984532266614870) (lf 15503909063) (lf 15503909063)) (node (lf 56631493189671) (lf 1130525565817438282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424615) (lf 936839987327270950) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 837764092583575559) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1103489670777962516) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 999900281473581064) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 116555346771979) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 123159664394326) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1103496268921569316) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853262856) (lf 1080980466318344216) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575609) (lf 918839883140268096) (lf 12953575609) (lf 12953575609)) (node (lf 105784551419033653416149022) (lf 134702926594110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 972878684648833046) (lf 3293511) (lf 3293511))) (node (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613961) (lf 1103466580228128776) (lf 1613961) (lf 1613961)) (node (lf 16175128805) (lf 6124949611188743929864) (lf 16175128805) (lf 16175128805)) (node (lf 3424627) (lf 8191327237512327004198) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 909834889216999492) (lf 548875)) (node (lf 56628540137507) (lf 1117004865827602472) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 6124994647185017716744) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 1138778) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 138001058545686) (lf 16174948497) (lf 16174948497)) (node (lf 25233924184) (lf 7010429357724455305228) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403111059) (lf 85767946993688) (lf 10403111059) (lf 10403111059)) (node (lf 3959840811) (lf 136354743648356) (lf 3959840811) (lf 3959840811)) (node (lf 66526426882073) (lf 1130514568285077542) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 1116978477548240924) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 8265105227498765598796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101272273) (lf 1103496270666399806) (lf 15101272273) (lf 15101272273)) (node (lf 3490135) (lf 972878684917268506) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 9329000472) (lf 8191327250706466537534) (lf 1597579)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 134699570036748) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124990160) (lf 738665108900970504) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 112711552966797) (lf 16107266160) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 12214255640) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 864791190053584950) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 1130512369530224682) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 7969903248337021779988) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 10469851164) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8486511196778003169364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 999889283538354212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 105557411561479) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 864785692495446060) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1103472078591655956) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 765686706665242632) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 102263910383674) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 13691076684) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1103475378200330276) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 936849886958714892) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 102261695397912) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 918836584605384762) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 134703462531120) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 8191102048734865047574) (lf 3277119) (lf 3277119))) (node (node (lf 3422871587) (lf 918828887084204072) (lf 3422871587) (lf 3422871587)) (node (lf 1630405) (lf 1035951066443415642) (lf 1630405) (lf 1630405)) (node (lf 16040911075) (lf 1130522267685158992) (lf 16040911075) (lf 16040911075)) (node (lf 3391851) (lf 891813892429758502) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 12214951990) (lf 1237127) (lf 1237127)) (node (lf 3288702989) (lf 8412679162496524402732) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192721) (lf 1103496267847827476) (lf 62128917192721) (lf 62128917192721)) (node (lf 974903) (lf 7674728314962298044424) (lf 974903) (lf 974903))) (node (node (lf 9731940489) (lf 1117010364392734806) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130525563267301412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 693635709696950292) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 1035945568885194776) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033730115) (lf 954868681233039424) (lf 5033730115) (lf 5033730115)) (node (lf 15034212558) (lf 134703731900490) (lf 15034212558) (lf 15034212558)) (node (lf 3244363) (lf 7969849206241004863510) (lf 3244363) (lf 3244363))) (node (node (lf 55528088969221) (lf 15301640232) (lf 55528088969221) (lf 55528088969221)) (node (lf 1777801) (lf 1103473177297993736) (lf 1777801) (lf 1777801)) (node (lf 1974503) (lf 7453115184498247565320) (lf 1974503) (lf 1974503)) (node (lf 3408249) (lf 972870983906361386) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 196615) (lf 999907981276201030) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1117009263874179112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920104460) (lf 1130525561388253192) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235950) (lf 7010438362724686807048) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 7674512144379207122956) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 105557411561496) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 16107044970) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1130522264866586662) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 8191102047635353419796) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 774704903854850076) (lf 10537361549) (lf 10537361549)) (node (lf 15369543875) (lf 112157300310092) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 3342681) (lf 7010510435711887654948) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 1071978771064275024) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 125355869110316) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898132676) (lf 1103490769752735756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 954863185621057590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 123158187999296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 138001058578458) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 8191093036038052151308) (lf 3260675) (lf 3260675))) (node (node (lf 116558702747794) (lf 14227767320) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 8855301946572114755638) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1103500667370799146) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7010456384819777716246) (lf 3309867) (lf 3309867))) (node (node (lf 12953297041) (lf 7896026204447548293148) (lf 12953297041) (lf 12953297041)) (node (lf 12027664488512300269574) (lf 1035945568885227606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848296484) (lf 1103503967784779846) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375461) (lf 999900283352629284) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 125353386082344) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 8486421102795223040044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040730831) (lf 1103475377126588436) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 891787497708060680) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1080969471201902603) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 14227816532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 134702523777060) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 1071967771384430604) (lf 3293449) (lf 3293449))) (node (node (lf 117657878806662) (lf 1080969471201902616) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911309487) (lf 954865381624414266) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001999) (lf 134704133701680) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178821) (lf 101165136478230) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 1008900880973791272) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 131948912394330) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 138004682899536) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666164741) (lf 12885426183) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125901) (lf 9150593961442522431532) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473473078771728) (lf 1130525562193559572) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 7674755336560062316552) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 1026943867054456839) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 15435874394) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1130496976098770982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 738671705970737172) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 123151745499160) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 8412679173491640680512) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 134704671424600) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 7969876227838769135638) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 16643981352) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 134699301601288) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040037) (lf 5682263782215928414216) (lf 2040037) (lf 2040037)) (node (lf 3506553) (lf 118759604551728) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 999913472794427440) (lf 155653)) (node (lf 125355399856260) (lf 864793387331960872) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 199018786078762) (lf 828743704423596040) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 9740061028098481635332) (lf 13691347020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062944631225090188) (lf 102266795671606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 1130493676490096662) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 5534689831825006821388) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 1103486373450989606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 7453223277486374420500) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 774704900767809564) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 1026926274868363328) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 16846274744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391829) (lf 1071975468637028374) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 116557292929048) (lf 972891881070067792) (lf 1597573)) (node (lf 819750800901554310) (lf 123151745499176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 1130485979237498892) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 6051225685288554807304) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743109) (lf 15435874315) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189365801) (lf 12482986042) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 1130517865746268182) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 6272568601973985820684) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 864785690750451736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 8264979114614571089974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 134701583302698) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 112160655638556) (lf 10537312397) (lf 10537312397)) (node (lf 15369609413) (lf 1117004865827848268) (lf 15369609413) (lf 15369609413)) (node (lf 6913024035) (lf 1103496271069052996) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 7969759141945038684196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 94560953106443) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 7822239236948668891180) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 747672308155727880) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 1035927978913873974) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1130514567479771162) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 101164465389580) (lf 3350935) (lf 3350935))) (node (node (lf 47830433718291) (lf 15435874328) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592287) (lf 8486511180285328752694) (lf 4362592287) (lf 4362592287)) (node (lf 12765570287405265141786) (lf 138004682588202) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326257) (lf 738672805482364950) (lf 3326257) (lf 3326257))) (node (node (lf 15033663632) (lf 8486421093999130017820) (lf 15033663632) (lf 15033663632)) (node (lf 14430036163) (lf 8486511197877514797142) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 1130517869235929162) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539301) (lf 828755801064947750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288703019) (lf 8412670155297269645356) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 138001058529300) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 891813890416492552) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1117004865827602439) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1103490771363348516) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 828744804740546580) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 1026937269984591896) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844192430) (lf 102261695660090) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376087639) (lf 138003608223792) (lf 6376087639) (lf 6376087639)) (node (lf 3211591) (lf 891813891356016662) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 12482723880) (lf 15235080355) (lf 15235080355)) (node (lf 14027366537) (lf 1130484879457419272) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941383) (lf 138004683014238) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 7969930279830390702118) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3473791) (lf 891817192172601406) (lf 548871)) (node (lf 56627600613411) (lf 112156226453544) (lf 56627600613411) (lf 56627600613411)) (node (lf 112163810721930) (lf 1103492968507588616) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177933) (lf 1071938084301602824) (lf 16175177933) (lf 16175177933))) (node (node (lf 221195) (lf 14362001419) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 117659958689846) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 134700241125398) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 6272559594774731063308) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 10469212184) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 1103490771497566246) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 747678905225494548) (lf 3162395) (lf 3162395))) (node (node (lf 102264984453258) (lf 954848888546983964) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042021443) (lf 8855464081656258527296) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 1130512370872401982) (lf 15101321425) (lf 15101321425)) (node (lf 3359063) (lf 738675004505620506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 130856783380574) (lf 1597575)) (node (lf 8486322024707295297670) (lf 102266124582956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 1103473177566429196) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723467824) (lf 7969687068957837836296) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 95118293049477) (lf 1138794) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 12483117114) (lf 35737416605737) (lf 35737416605737)) (node (lf 963886882651390098) (lf 1130525562327777302) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 210014640521278) (lf 7674521151578461880332) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532539) (lf 7527136373262611120182) (lf 532539) (lf 532539)) (node (lf 16711885015) (lf 1103489672254357546) (lf 16711885015) (lf 16711885015)) (node (lf 3424553) (lf 7453367392674450538516) (lf 3424553) (lf 3424553))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 8855401042256591503444) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 909817289648767012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1138728) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 9150422824656682041388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1103464382010146836) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7969741112153366380552) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 102263641817146) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 138004682457114) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 954865381221548056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 8265006138411358617658) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 138001460478000) (lf 14832804045) (lf 14832804045)) (node (lf 3309885) (lf 747680004737122326) (lf 3309885) (lf 3309885))) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 9150611998930776129622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 134706147967050) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457383) (lf 972868784883105830) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 837764098019508268) (lf 319495) (lf 319495)) (node (lf 3020251149) (lf 9150539918246993887276) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 1103490770289606676) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 130854232850440) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 117656804606038) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 125358687682646) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1130517866685792292) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 1071939184618553364) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 1117009263874179096) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953567416) (lf 918839884214009920) (lf 12953567416) (lf 12953567416)) (node (lf 123710025162959) (lf 134703329247300) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 999900282413105174) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 14362001448) (lf 1351717) (lf 1351717)) (node (lf 1777873) (lf 1130488177992351752) (lf 1777873) (lf 1777873)) (node (lf 16711999717) (lf 6272523563778688778248) (lf 16711999717) (lf 16711999717)) (node (lf 3473779) (lf 1071975469710770214) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 1105931) (lf 936856486981271620) (lf 286739)) (node (lf 56628540203047) (lf 963886874261880872) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1103500665089097736) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 6272568599774962565128) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 15033171975) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 1103486372377247766) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130745) (lf 7231790286609372577804) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1035913683047514136) (lf 12013723795) (lf 12013723795)) (node (lf 3959840795) (lf 15435907174) (lf 3959840795) (lf 3959840795)) (node (lf 66526963769429) (lf 1103496269055787046) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 7453232284685629177876) (lf 3293467) (lf 3293467))) (node (node (lf 1946378253) (lf 94568469331996) (lf 1946378253) (lf 1946378253)) (node (lf 11953940561512599404548) (lf 8412679180088710447180) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 1130517868430622782) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178841) (lf 8191210137324945391642) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 131950455947288) (lf 7969930296323065118788) (lf 1335443)) (node (lf 26940786647049) (lf 117659287601196) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 137998104920076) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 828752500516749320) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416572945) (lf 116561118134336) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531272257522516036) (lf 1130494776270176282) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 12482723864) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 8265006136212335362102) (lf 532509) (lf 532509)) (node (lf 16711950553) (lf 1103492970789290026) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 8191327227616722354196) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 8855446078252865290324) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542276) (lf 1103496271203270726) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473761) (lf 855785095276511268) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 116557292929064) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649251) (lf 8486367059599694495788) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1130493676355878932) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 7969759126551875895304) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 1080966172666970123) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1130496975964553252) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 972878683977744396) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 954868679756480536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 8486421110491804434490) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 138001997414448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 1071947980845924374) (lf 3309887) (lf 3309887))) (node (node (lf 6644097059) (lf 954857684640038952) (lf 6644097059) (lf 6644097059)) (node (lf 13356277897) (lf 123152416637018) (lf 13356277897) (lf 13356277897)) (node (lf 15504007367) (lf 1103503968455868496) (lf 15504007367) (lf 15504007367)) (node (lf 3441003) (lf 909828290939273254) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 3020201997) (lf 8855401020266358947884) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632502292496) (lf 1130517865612050452) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 8191237149027105013768) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 123151745499147) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 134706147655716) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 7969687075554907602964) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 117654858416152) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 8855392024062220468288) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340878) (lf 138002266783818) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375437) (lf 8191210135125922136086) (lf 3375437) (lf 3375437))) (node (node (lf 10773096719422698307588) (lf 15435874344) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972891882010476680) (lf 1130494775062216712) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040039) (lf 7674476113383164837896) (lf 2040039) (lf 2040039)) (node (lf 3424633) (lf 104465953177648) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 1105944) (lf 130855172767814) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 117653784674344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495237412451287052) (lf 134706147426312) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 7305586267904576503816) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 42334217805837) (lf 15301927012) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1130512368188047382) (lf 5704933443) (lf 5704933443)) (node (lf 2056429) (lf 7969660049559096819724) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 6040125464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 16643981418) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438565912) (lf 1103503965637296166) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3309861) (lf 1071947980711706644) (lf 3309861) (lf 3309861))) (node (node (lf 14832345243) (lf 8412490002516081475612) (lf 14832345243) (lf 14832345243)) (node (lf 117111747289283) (lf 1117004865827717196) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 138004682752062) (lf 6778806339) (lf 6778806339)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 10470121500) (lf 1071978771601145944) (lf 1089541)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666396739890462770) (lf 7674584199774221926408) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494582086001678942224) (lf 125357211287616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522401300) (lf 1130507970409906202) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))) (node (node (lf 116558232961156) (lf 14362001432) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 8265105215404137693238) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 1130522265135022122) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 7969687076654419230742) (lf 3178801) (lf 3178801))) (node (node (lf 15100780689) (lf 8264961085922410414108) (lf 15100780689) (lf 15100780689)) (node (lf 12027736546106338197510) (lf 117654858448982) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676963) (lf 1130525565549002822) (lf 15906676963) (lf 15906676963)) (node (lf 3391845) (lf 8191237164420267802660) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 9150503889449974857772) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 1130496974890811412) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 909801896485978120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 112156226453515) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 138001058660388) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 1071978766500872204) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 1116998268757737496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144299327662) (lf 963872580879171642) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338135) (lf 138002668585008) (lf 6510338135) (lf 6510338135)) (node (lf 3195205) (lf 891795194289455126) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 1026915279751708712) (lf 12013838499) (lf 12013838499)) (node (lf 1777863) (lf 8855464099248444571744) (lf 1777863) (lf 1777863)) (node (lf 16040911015) (lf 1103503968992739416) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 130854233096230) (lf 3375473) (lf 3375473)))) (node (node (node (lf 22541666230281) (lf 12886007872) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 8855473077860397006892) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 134706147524628) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 8191291192222633558024) (lf 16712130775) (lf 16712130775))) (node (node (lf 1712273) (lf 1035951068658057312) (lf 1712273) (lf 1712273)) (node (lf 9076653868811560468630) (lf 868442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 134701314867238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 8486466149786613104704) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 138003206307928) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 7674755344256643710998) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565637) (lf 837769590141796392) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 137997836484616) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040049) (lf 6051198663690790535176) (lf 2040049) (lf 2040049)) (node (lf 3539321) (lf 15973417008) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 999917870841004080) (lf 286725)) (node (lf 1026915284114751620) (lf 102260621656104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1103489669972656136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 199018785882154) (lf 7010429355525432049672) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 9740061028098951421958) (lf 14228185172) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129753983254668) (lf 105565330604086) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948557) (lf 1103473178237517846) (lf 16174948557) (lf 16174948557)) (node (lf 1117028512710705334) (lf 5682263784414951669772) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3422773267) (lf 131948912394251) (lf 3422773267) (lf 3422773267)) (node (lf 16644513974) (lf 15033253984) (lf 16644513974) (lf 16644513974)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7674584206371291693076) (lf 3326231) (lf 3326231))) (node (node (lf 85772310036618) (lf 10469310492) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235375299) (lf 1035933474257322048) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 1103489673596534846) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424597) (lf 1071978767171960854) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138823) (lf 117656804573208) (lf 999913478834339920) (lf 1138823)) (node (lf 1035923583015338118) (lf 7114276904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 1130488178260787212) (lf 121509793849541) (lf 121509793849541)) (node (lf 24696987728) (lf 6125012661583527231496) (lf 24696987728) (lf 24696987728))) (node (node (lf 95118293082253) (lf 868359) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1103500666028621846) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 675616913140924428) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46730922074117) (lf 954857684640038936) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998013082) (lf 8412553067204515938358) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136903762043093) (lf 138000118186026) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863))) (node (node (lf 14832345237) (lf 116558702215196) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 963886874530332756) (lf 13758931077) (lf 13758931077)) (node (lf 15504023779) (lf 1130517868833275972) (lf 15504023779) (lf 15504023779)) (node (lf 3244383) (lf 101166076002340) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 94567328481320) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 7527109346167288709164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1130525561656688652) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 828753600028393480) (lf 2007219) (lf 2007219))) (node (node (lf 253959) (lf 1080963975187660854) (lf 253959) (lf 253959)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1130517866014703642) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 936825693676109836) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 868376) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 9150620988537844842550) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 16443179056) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 7969732112650693017622) (lf 3359031) (lf 3359031))) (node (node (lf 15033958556) (lf 8265096193911231774748) (lf 15033958556) (lf 15033958556)) (node (lf 14430101703) (lf 1008923971389489238) (lf 14430101703) (lf 14430101703)) (node (lf 9003074083391570215076) (lf 1103500669518282826) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359079) (lf 101166210220070) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1103486372243030036) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 936849886690279432) (lf 991351) (lf 991351))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1103492970386636836) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 7010438369321756573716) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 1035944469373550616) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1080966172667232314) (lf 1581121) (lf 1581121)) (node (lf 6376087631) (lf 16443621424) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 909828289865531414) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 12885426216) (lf 12013887651) (lf 12013887651)) (node (lf 1777861) (lf 1103464381204840456) (lf 1777861) (lf 1777861)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 8191291208715307974694) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 972881985465417790) (lf 155659)) (node (lf 56628003282983) (lf 1008918473160097832) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263322349706) (lf 1130514566271811592) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177901) (lf 5682272789415183171592) (lf 16175177901) (lf 16175177901))) (node (node (lf 352267) (lf 1106010) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 12214550582) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 137998776008726) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 666609713886167052) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 954848888546885656) (lf 12013707411) (lf 12013707411)) (node (lf 4228341803) (lf 15301689444) (lf 4228341803) (lf 4228341803)) (node (lf 66526963769431) (lf 1130512369261789222) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1103492972131467326) (lf 15101305049) (lf 15101305049)) (node (lf 3408215) (lf 828753601236353050) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 126452897726488) (lf 7969885257028256448574) (lf 1204363)) (node (lf 26940786663461) (lf 105564659515436) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194349) (lf 6125057697579801018376) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093893) (lf 16107233392) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055115281) (lf 131953878499386) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 138004682424342) (lf 1744981) (lf 1744981)) (node (lf 25636356158) (lf 7969669056758351577100) (lf 25636356158) (lf 25636356158))) (node (node (lf 10182981044251920580612) (lf 1080958476085461016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 483373) (lf 7822284278442500816950) (lf 483373) (lf 483373)) (node (lf 15101272277) (lf 1130511270018580522) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 7674728321559367811092) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 134706147917892) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 936838887815643172) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 100064618266664) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664867) (lf 7822284272944942678060) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 1130485979774369812) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 8191102041038283653128) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 102263910252602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1103473179177041956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 963872580610506776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309039) (lf 8412580091001303466042) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 134703328297008) (lf 14832803997) (lf 14832803997)) (node (lf 3211583) (lf 828753600967917590) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 9150621006130030886998) (lf 14027382981) (lf 14027382981)) (node (lf 1612353544697692230) (lf 138004682850378) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3539303) (lf 855785095410728998) (lf 3539303) (lf 3539303)))) (node (node (node (lf 581639) (lf 1080958477629521964) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 963864884297777196) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192781) (lf 1130512368053829652) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 7969849198544423469064) (lf 974951) (lf 974951))) (node (node (lf 5435957257) (lf 1026938371845161046) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 126458199326806) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1103500666968145956) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 117653784674328) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 134703463465030) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162443) (lf 130854232965142) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969251) (lf 737320) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564335753) (lf 1103472077786349576) (lf 14564335753) (lf 14564335753)) (node (lf 1892581) (lf 630578717843881992) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 909820588183650346) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 100064618266635) (lf 936857586492899398) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1130522262853320712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994217999302828) (lf 675614714117668872) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1400971) (lf 15033491552) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 12214681654) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 7305577262904345001996) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161207443) (lf 94560953106456) (lf 14161207443) (lf 14161207443)) (node (lf 3959775259) (lf 131956831289446) (lf 3959775259) (lf 3959775259)) (node (lf 53332287332377) (lf 1130517866820010022) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 7674593213570546450452) (lf 3326235) (lf 3326235))) (node (node (lf 1946329101) (lf 7527046286976412385308) (lf 1946329101) (lf 1946329101)) (node (lf 11953940565910645915652) (lf 8486466156383682871372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 1103500668712976446) (lf 1859683) (lf 1859683)) (node (lf 3227993) (lf 6272640672762163413028) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 1071967775276744774) (lf 1597587)) (node (lf 1333091880732508196) (lf 11543461932) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 134702523580428) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 7010501413119470108680) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 117660629778496) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522515988) (lf 1130496975293464602) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 7231862344203410636812) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 12885426200) (lf 85771907383428) (lf 85771907383428)) (node (lf 368669) (lf 8412580088802280210486) (lf 368669) (lf 368669)) (node (lf 1117015867454570708) (lf 1130514568553513002) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244331) (lf 1071975468502810644) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 9150593983432754987092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542244) (lf 1130517868967493702) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490145) (lf 936849888569327652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 918828888023990316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 1103473178103300116) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 101164196954120) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 105559156588551) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 136353133035596) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 134701180649508) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 999900281742016524) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 963875879145439256) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405487) (lf 918836585679126586) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 134703730999344) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 765694403246637078) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 963864884028997672) (lf 3422904355) (lf 3422904355)) (node (lf 14564335815) (lf 1117015860944044122) (lf 14564335815) (lf 14564335815)) (node (lf 15504007335) (lf 1130525566220091472) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 936849888703545382) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 12482723851) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1103500665894404116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986798647) (lf 7969885227341442498568) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 7114276875) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 15033172058) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 138004682539044) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 6125057704176870785044) (lf 3178773) (lf 3178773))) (node (node (lf 50029859659795) (lf 1080981565829988376) (lf 50029859659795) (lf 50029859659795)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 14967029966) (lf 134704134553680) (lf 14967029966) (lf 14967029966)) (node (lf 3457357) (lf 7453367393773962166294) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 868392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1103475376321282056) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 8190984947447971807240) (lf 16712081637) (lf 16712081637)) (node (lf 3449251) (lf 108863999754288) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 196619) (lf 936859785516154954) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1008923970718318632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 138004682309640) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436039342) (lf 7969669054559328321544) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 112162668904506) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1103492969447112726) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 8191020978444014092300) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 131948911853592) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 136355548954736) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495457816) (lf 1130525563401519142) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3162407) (lf 765693303735009300) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1008918473831350348) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1103490773510832196) (lf 6778806307) (lf 6778806307)) (node (lf 3391835) (lf 7674593222366639472676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 963856091224653852) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 11543593004) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 1103492968776024076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 7969732104954111623176) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 100064618561590) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 1130511268944838682) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 8191102043237306908684) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 737304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592315) (lf 8486466144289054965814) (lf 4362592315) (lf 4362592315)) (node (lf 1558297154224275482) (lf 1103503965905731626) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569))) (node (node (lf 15101075613) (lf 8412535038512355262492) (lf 15101075613) (lf 15101075613)) (node (lf 12027736550504384708614) (lf 1080981565830021206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789605) (lf 134706147934278) (lf 15369789605) (lf 15369789605)) (node (lf 3424613) (lf 8191264186018032074788) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 131950455947304) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 7896161321232462676012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 134700106907668) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 972852292208689160) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1008918473160097803) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 125358553464916) (lf 105015777091763) (lf 105015777091763)) (node (lf 65427317907527) (lf 1103486373316771876) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 6051207677487115059220) (lf 3178765) (lf 3178765))) (node (node (lf 117659959222406) (lf 963886874261880856) (lf 117659959222406) (lf 117659959222406)) (node (lf 105565935583414) (lf 8412679170193105797178) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690001951) (lf 134704670638128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227973) (lf 972859988790083606) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 94565113888808) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 1103458883646619656) (lf 14564253833) (lf 14564253833)) (node (lf 16577781959) (lf 1130525566756962392) (lf 16577781959) (lf 16577781959)) (node (lf 3408241) (lf 8191237165519779430438) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79790579942186610048679940) (lf 12885426187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119165653132) (lf 9150620983040286703660) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595533) (lf 138004682407956) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 8191327221019652587528) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080987063388209163) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 16107044954) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571222) (lf 137999849750566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 7010501419716539875348) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 123152416636952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 8855401031261475225664) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818520) (lf 134705074077790) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244369) (lf 7969903249436533407766) (lf 3244369) (lf 3244369))) (node (node (lf 94569074278532) (lf 864791188308672552) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549855972) (lf 6124985639985762959368) (lf 136355549855972) (lf 136355549855972)) (node (lf 3187075) (lf 999906875724562480) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p39975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440c369513189c20552886c7db0e25361616a8367225d031e88680c70d3a0a0414c91131b0944ae146806d0d36033c88386ef06ce1ae41af872305aa085a53cca790e3d44960d7814ca21b44cc16a912b018e35a48988c1f01da01a413b8d450516449434d910d06c2070c14e81a51a4631fc11986bd00821c7c35986d300fe36140b082e7195d44d60cd9116a2671a6c886835ea26344ac02d9082a25f0aec84d8216a25b1ffc38f512ba24e031a894c8010e1d449e34e869b05060a1c04b829922454496063869d0d36034406a80f505060a1c891c1db04bd41e620890a3085210946e08db11bb601bc2258371223e379422f85730aee15e42699078a2431ffc3b1511f889601bc0d980cf0dd61bbc35986b90ef61d9c23a855507754476067911b8e1e446640086ec818f031c6c251178d36445604a818894ff1954324807300ea0be453f40c7818e444e34d836b06c104c60798088818f1a6c09880d501b21adc6a280c71ad2098c67b82671896016c05a829d1a460b541738caf00b607fc01a90f7034a333408281af00da31fc8418c1f02c2010411980ed211f053403f86fd14f31ffc369431390021be2063cd851ad2031c189869b040233dc1178d2314f20b941b24a79818e0c4c14e8d231ad208bc1008cf693bf201c3f346b78d36025c35b4845884a102a421c099211d09163608726818f277c34d89cf108e29e46a28243048a0c4c51d859b1082210c42289d9018e0cec886835f06c20b5406a829d1a4635a410b87230d721bbc88980cf01d203b46258c1f00a20222889d0ff07f61abc30191119012443e40187d2a21b0dac6c2510b85ce0562884c727019e1b0437950ef8d36442253cc69b0d6f0a6412d4209a0d63792063c0c7199a06bc65781711b0908061008023041105c634d82e702630dac1af40c7818e030c05f831314761a6c04a8189031a06640c7819b004200d407f811318fe312c6578047013e1b7c37086e30d661adc35c86b10e7e1bec0b8820319ee07bc09581310036058c0b0838d1bc6307c1f48db082e3032405f869b02e20d841b382bb1ad1266e04a91088e4b032406386bd83a2085a0b8c0c9018e1a6c06c80e1053a0a648858d231ad235146f281d10aee15cc269817106be0b5410b87250d7a1c0c4cd8ccd031a03fc089810d195e31fc0a881630b16378a4cdc1af21de32ba0b8c0c9018602fc1b3910d0576333439e86b30e6606fc123817902e2266a189c31314fe29e2886c69b037e0622885c69b036e06cc6578ccd2213044c0c6510785764416067873d22071ffc375510180b202d287fc45308a22a0e6e090a31b9d29fe34d80dd06c929e62fd831314fe0cec541829d1a4635a453c904d13c129e61198a79183d2a0e189869b06c929e653c808894ff1a6c06a8364862729fc18986971b092a0603a829d03b2089a53fc31306762a041f985f90bde307c6c28a8314fe2784172866f1a461aac11987e3901a18a4365c6cb0fc52a0618985070676293253cc69d0ca2190402a80570b8d293633390db0d550c4e19d90f306251b1e012803903fd0c4e34d90fb0bf617bc5368a8114f2293453f849b0cde168435588090d8e1f4c3f48605062618f287dc69f0ca6190487d50fd81f2022287dc3a9099143e6235843aa1ef1a6c87ac095031943ce19d904ca1e3118c2bb504d8cce4132368c8050da21fc487650ef85ce3612876c6670d1943ae40286d121d31fc434650e78cc60e8c2a684c88d9f1b3c3a550e58cc6149c34c50e383c6079432e50e1896e1b363c5868f0d9a1fea86dd0db1009437e0548444a1bb199c35650db8da21fc434750d98cfe197c17f8698a1af199c34750d5a12200ea869c6730d591d1e4038746a1a31e1440187b0a19f126c25b42dd82960b723f5c7eb0c791e1e3fb87868e131b3438450cd8f061e76403879ca1971e7440387f08d931b243a482dca19314fc863c63d0f421fdc3f550c58f061e36403878ca1871a6c192832705a20962860c62f0d4d42fe01a80370b6142f633c85112177052c27150b98532095a85bc29704b142d62a68611075e10ea859c6a90c4e201440387dca1631a2c857c57d215b1fd43fb87b2a157126425a50a983ba076c19450a78a8e0712852c10f026d101e1bf8406a147026422e837f081d42860858136a13f04dc01a8204a13b0af484dc71f0ffe1cf2194c69b0651426606b81c4a12f1da484ac7db0e05424e06d80df007542460ee81df0cb9423e22f840ea11b03e40e1508b88ce038a844c5490881421e22c856e88f3112423c45818ab21602842c0f90389420e07c908180e2022283fc10b027141f62a48444a0f718543535079877641de23a90758ec6140e3ff877a880f026422e840689fb140c32684fca0e716443535071981e14ec60d506f838a1624353506d879e13f2833c09906f2419a835c58d20d311642b95067883e115420350658cda146c34750638c2a4186329864520bf1544353505d8536096a82dc3f90c0d416634685b720af1fcc3dec8030f79415632986450c2a414e2a486a6a0a30fe42a1504f89021244071504d8d1a1aac825c7f12093201c40250478cd6144c34750458236061a5e4d045176a142c5e450458a1e14545d64b758cda1a3a535cb75066629aa821c4a5094e00ea820c1e1052e08b281fc555093e14f211bc211046d) (ReplayFast.packedGroup 6 0x6c404681671a3601f40348cff046a0a3c668830b060e0d9c16a91fd19f60c6c1a983ed07ba1d5468b8d0f0f5a112c8e851fd80b609dc0ed81fea3f71bb4067511b8636033c88d817c8a07033c23a85030dd547e665a90ef191147de693831b1a9947d604b8974a3e7042c8f8c07302b147a603480e723d131960b08c64a3d3027c04091e3a33a1b8a8dbc31b048d321624f85550a7d314624d84b48e97023c12341898e962564628818898ab1a6c1968aac98a343bc04a86550c921a7489a912705fa25d4141418992b243bc62891b7190a025434d8189033231540b08946a36f25648f191b703fd47960b38165189d478e04a869b00420632628c69b18a20cbc5564c5192b207b489a8a3f12ff1a7414349758d3647a24acd1e318a225645f6896980e2014c87e49599972478c628874b13ee1a7c32086490ca608d41198cbb196632d48f2805f03b20ba465e82051902170c4b489751992132427f850102ca0504231915f12b125d64b48cbb23c61a5c58e8667128e2bf48ee852515c525a657889f7197232ec4b4874b046632d41748c8112ea15c466583dd09c233024bac9f7197232ec8f18c51046a32cc34b830b00be06fc297814092d332e44fb82351966478c628805f046632d40ec8cbb040a170c3a582e91902479465e869f0c82194c66484c902ca05044b4895912ea06fc284897ea3df1d9c1de51ed8d2e0c2a8f5c7810eae1ba24acc69b12b11b9e39d87ad0dcd479617291e4a3cf0154841495992a60cfc4ac51e38e9627dc65d91e717da251c8f18cb3197208bc65a82e91902058c1f98cc8a3c7479c8f18beca3d3078414b825ea3c7478c84151e78e9632ec4fb894702c2320417491e5996a08cc65c51e3823e1a7c320865300c6016c26781ad23ab251c571812513651cbe3f2872ea207033c88180808e972a5c8ea83490e9547863b391df86ea0eea8eec49b0a3243828edd0ad0afd4766086819903151d2e3a591d58d362ab23a5c74b152d204687b9135006a008489381fe8e970cb43a58ac0900b20243cfc8030f3d1d2e4028b1d23b22bf4339874b0eb220448ea86aca3b30b1c33989f705b608448ebc5f5162920163398afd0d1a1fc4403880521ba47561988559136606fc58351d38afe42b434747f58fee1fd28e8c6f3019d473e65e90ef192d473664990ef1975472e3c987b9101d1e1640187848e7f093439b87350fde2004391873f0d7a459c1a085c90582189430c51c98c4a186a8e3c6710aba1ab28e2c0950d3609748dbc03521ed45a60228082a283025434d803f008230e4634810d033e062a838c0f5220134a61508cdd88b62616318861e9083201c40290dc8df31be440086d4857f031c8d982a1057e2104681822f046633746008055236d211e8388bec90831adc324865505421a6c1b291b3057e0be4877913b23820d841b38a7f139e276442388411a52188c30f80e30b92189407281bb038245a44c285730ace05d46654d29888e118422d84671a52441c0788dd71b8a14ec6634d2982f215a466542bf8d360a841b291b314fe1adc17885dd0c36188c1138625088e116c233803521ee44ec8a0869b06ca0bc41b08367192601ac6948d79051603c415f51c388b6038a8e0c28b051a33ea8abc4670ae544c60358d411a66455c0db9130a37f0dd400d519988a611448cc51bd8d360b9c1b251bb81e644f28dcc10d21ed46de038808901ae46d631185f30c3d442e039910aa257186c3118625088e0afa84ec2a1051a01b40e8912b088e188c30f85c90c4a42748b351b3818e0a8488951b1804243f266ac7ff0e6530ae66a8c2b186146be69b90a31a6546b604b82990d36096c12f8261039644aa8d5c0cf2353450c35e51a78fde1c8a8d2cc8b18ba2fe48d1c1610299468607680e917c1467e117823317e13356138826719a946763f786d6a337303c8518c0aa31b01b4119918ca333344c8518d0ea32f01ac067914502a9465626984e10aee347a8c9c0f1019d464607e85930391463e07680e922721b145f04c3d8132428c2058c3d084a36da615c26318554636020807ea3171a6c32a864922260be41b2518990021b82882d1050579461e16a86bca30b41243dd51839b6e45e46eb5181987a45e462349df8c7a277c3dd517f81ee016c05a517d90021cd28a1d1430e4545ee0369166a2f3118c8ae51778dd61ffc36f517580ba02e289ec09300a202d2422c69f00a2014c0d646c588aa2112360c76d019e1b1437a46b38e3e1c9c35986c10da61dac89e46b98d7245ce37780cea2e3033c37586ef0d661ae43698767227b44f4041516f8fde1d9a8b4d0ef0d360d841b2836705aa0b0439e86b30dd61c7c067821d22d145b613b825aa2d701b40378d0ea2d305e465a516783a20862422c09310890f0e1ba84e10785459601a825ea2c701b434d82170d7a072c69391618532097a8afc1bf0ae5457627b8576a2b735648518d54a1df02548775159a14636f28abc0ff020a43dc65b51559982428c662515380fe00140a642bf857e033a8a8c09f0576453e370914d90021cfa8a5c0530111452604c845501c5451e3f78700a28b1c048a1c7ef0ddd0afe37982bf0e871b043a15141a27e332c0db8c80a27f06bc0d98caca27b00241de513b811a023c65b513981e203b460951018126069488051378ffe1bf2899c0cf2207)) (q (ReplayFast.packedGroup 6 0x17249338db3240e344c16c81d1043d35d66e2844d01de036c06f80d708ca36cc8df911f048d05ee29d81b3011a05ec6ba809908c200b4207486d8a7605e434e869b00e6490422d861f24d649cc69b8d5901fa038c0498c410506099c4365273813249e4205526b8d3a1a6c04b825b04be038c0ed9272a48301cc0bc869f0d3a35d414992810a7606cc04680691b8a03bc22680cf0dd61bbc3ff87ef0ef61d9c920861f0c4618942e492670bb636ca933c44d01de01a423d855507814906046853b1b8a03bc0d98069089a033c37787ef0ece1bb440087350e1e1bac3ff877b00e6036c06b84651b6646fc123911f02fa03fc00b83bb23ff134c0ad51bf80d2072c00c81d1077a47fc689511f831e1a7c34e8261223e02d405d805d0875447e6e2844d188202742ac84749aeb14ec0d9808d02f649c493391ae82f73714226926482f305e40bd8d75223e037415091bf1b35447e88f8d9b22263602918c6250581447e34d831b237e3504015802704bd35d60ba8179011a01a49208d7508d649ac14482a1053648c4695922b1a9a039c01f826722ee027a6bad241011a1a7c34e8d7501321184205840f08220dbc1bc8445013649ac14482a12462447c929526ba4fa35d6920853b1b220a848898d74a48314ec34d831b24d600ac013802d01ba037c12f9240a4eb46f46c051ab9bae023422492751a820a448d552759bae112404691ad1ac946fe046869d0d360c6c6a0809712ea0a6c12d927104be347c6e581cb03b60a546798231008646fc6eb845b24e946fe03480ef0892442406785c90dda188c40084650d6a46fc6de528181321184205840f24ff038c1bc80f5088949f623091b4a4f717cc311526d9b220a849365279891a038a93bc0f501c549b68de8d74a4d714ec0bc808d0d3a1a6c18d926b24a2025c4ba829b04b6097c0e581db24e236cc936845724eb038c939c0f7050d49c634d926f812e0a6c12f803908c2103a936c0691b6637146898ce908ca03bc22682950462188c2e49108a4d70c6c29d817502f20234034845324ce11ac07e845b130a34dc92d80990816039c01f80e3082202841449176a4cf114c29d808d0d3e1a74932809908c2102c207841100720dbc1bc844524ce03d493480e3053634e2932c0690d3634dc6e2809712ea0a6c0779264930b116c14d8984a4d3023488fc0ef223d499e34d8289051e097c693526584be344c0ed829519d24896067823100864892931d1f51a8949869038d54a4bf37942708caea4bb312c3628ddaa463366c6ca8c390a7648c292dcd41186234e429d86c51a6d4966034800901011bd637a80cea4af32b429d8ca0a4ab49146ce52539b1a366c851853b1b2149468d7853b1a81493e208840aa49b0584040524b82c2053a924c023044d491e2708ca0a48b0a4c6a2524385aa0892920c40f1a6d48fe8ce877ea47b0a4c18d80170032060c1fe824ca2e301a48b8523b89c2114c36083c0a47313848cb52379b82113c6e7523584c634aa919c6eb019d48c63628d90a45f48241478d2aa2ab11442299154a45b176c6aa522b88a2114c6c890a31b1948a669182951b3945668ac8dcaa44f033c912c6eb0ffe1b4c0415223879a0f7427f5109a2120862910c341042d487e10e909b0581487634b8304a437200c3f4c7e90c7927f619f89fc96430d0459051478682451a90cc69b16660d245a5521780d2021a90ac0690462010c03f521386360d4a908d19d0e8144ce8998086a41f134c2bc8570a41b1724311520b80d20202904c29305163532903c5e70c45480e0348045010147fe2e48226a3f31774311508f80d2454c3d68727042e0054003908ea2a701a436d870522a5450e8a1821ca28f1a6c19f8b228ea71f6c3a947119a9a0b646474171a28e1c4203dc171046601ec6a451198036033c88c86b4a3671bcc123873b8f5a1cea03dc171046208cc03d82890522448e34d8cd91a4e025c891407b82e21a2403d4d0b9a163332320c07309d2056a03dc231046601ec03e86409a170c6c6a2464199b219046a6836b061519063208c6102ce05846b08c8f21de32e4081833b0d360c2c183836705aa46cc61a80f523fa47dc685818f024a07142978aa0a367040c19d869b0322342c8fb809703b6097c14d8d689a1706c404691fe8c830cec34f86410caa192434e865300be0c1c90182fd186a01cc08590a1027a056c0c784af1a160a0c10085c30a4a1322685c08b00be025c0ed81ff040a00ec13085b30b860dbc04f8d510dc60e5c3afc7ef0ebd05c6344869f0c821a743298d031a1646cc8fc810b02e233fc11a8cd100be04dc09e81a50992170c1009205840a1ff60ed828282e3340c8d98d0702e20a3c67f470b8542031a348c10b221505c69028c2f0116342c6818171023e01f4344806923f2042c03981430a0e05a40ad870b09a613ac27487591a1e347c3fe84530d22033c33486f507821db63ab876ca3f3195432482fd060d476604a91d882e305c468381b1036a47e20b8d1b9196a06bc0b88c88a40b342c681868906160c1c1b5920380b2195432482fd240306948504d0b9a061a2468551ff86a605f43aa87ad0e29342e62c8161191243bc65a81671a361a7c8ff8c2f035a06446855177a2ee033a685cc2f0d3e1a741f383ed1a16111468b8419134947fe62c8161191243bc65a81711a0e) (q (ReplayFast.packedGroup 6 0x15da929c17322d2373c929844920d6376a929cd45012e25d4691833b245206c40468069019e1bac37787ff0fde1b4c3b38d69046645b46e0917908c632bc2bb810505b2134c8cb516d86ea025c034869b0776020c269803f008615dc6258cf701c245b28b4c1b1011a01a4233925323ea0a7c9038d3324ca45a43b387ef0dde033c1478d26a4a7119c2bb81b124b6494c932917909ce489467d8d3d1a4e322c0b2823324cf0b648475265a4c636cc6998449130a36da931c44f089634dc4c28dc4a4b70a3c14a8cfea4a7119c0d8808d00d2033c37787ef0ece1c8c8b492511a66477c14d920ca4a3119c2bb84d3036202348bc922519f61cdc64552258536176c31151df80d21a6c6878d331aaa025c14d825f0466072c10c516988ce15dc269806923be1cfe69b898524c91cde08282d9232d05ce0b98de50e7e05cc39b8d9d036602349129168a49f12240715169a1fe0a4c03480cf0dde1fbc3b386eb0ffe1dec36f90a31b8235a48b4809924ba376c1338455249e36b2912c0e701de49728b4c069013215942ac83bb08ea0dbc208840c8e7f05cc39f8d9d818e367239fc737013205cc87f81b3011a01a434e873f01c20a24205840f082200e4012836f06f245a48fa92511a5e349c934804501da496c067809b0dd60a0c3ff86df0eb6028c1ca8c2b0b66080a8b4c7370e7e0384144916901da03bc93586c51ab945a60b987370132103c1bc90ff03660234034911f819e1bac3ff86d320f301a46918d691b6208cc8b4473f8e6e05cc83c92630e7d41e604c869b01ca03b407380ef24b6097c01580e308aa357239fc173067648a439b90ff0366023403480cf0dd61ffc36f873e9b5b00fc051473f8132023434d8d4504b6097c130803903b6103467b841120f2010c0518c4a8e6f14ec0b98dce82f701a435e8179846635620b9c08d00d205e40bd81730132428c230840b24e2103c6de84111a820dbc1bc8dad008a1cfc6eb86c5188e039c6798289053e359468f826703a208cc1238083233a1cda679c09908c2103c01692730c3d1cfe046806901de112c39f8289053e0a846b28d1f1b3608cc0d892268e7f112c077861f0c4618942e4847720ea26220b9c17b02f202340348dcb02e6116c6798289053e0a8414d8d651a3e366c6a080ed03a208cc0d8911f1b7a48941fd873ea44b01a406786eb0ffe0f3c36991691b59447e22d844f10da4422679ccdd02e705ec6e5808d00d2375c077844902e60384144829f05420a6c6b28d1f1b36350411981d10362447a0bbc6190c4a0994882417382f6372c6eb844901de01a434d81770c3e18940b98d4119e603240d8913f1b360d941b082d505e20d9c6b28d1f213708cc160909b0d7933ce31185c902f6372c9298cf3235711240348375077933ce2ed8dbc931301a41de41738c3e18940bd8dd701de05e404680690d3a1a6c04b897504b6097c68f82610056076c0718cf304623594143828d220a029c0b9898882ef05ec6e58dd701b6035c2328dbd06ea48946cd81771a8246ac93a913ea4631af438f86b323df1ffc2e4873d2462186a8d5c17b1b960dd422480ef02f202340349253077a172430d86252356112406786eb0dda1ffc400877b0e6a47ba929cdcb089203bc04680690ece1fbc37780cf23570a2c6b241778d360d9416a8dd701de0234034897504be347c0e581db19e608c402180830da61ffc358801b02ee46aa912c17b08ca36f41ba80d701b611240778179011a01a40d891711a820a4c06786eb0dda1bbc3ff88010fde1dec39a8767077a172430d862523df11dc20883f9082610541258dad188e45d61309174a2e301a434d897504be347c0ed8295244a33ca436c5c90d7318c430c417b82f611ac436829b053e0a2407080d90a7606cc04692532146102c362840f06de499c935848700d218642e486b91a1e355411991708d7301a422986b923dd49ae07680e7186947be03491eea4cf14ec0d9808d00d2496c69391af19f6039c01f84530466489a929c29b053e0a2407080691a6e356468980ed046618c48b8473381061b4c3ff8733237f0994123517183a218642e48567221105ee43682a10512038406c853b02f6494c6c88d950816103c208836f24d105ee436829f0512038406c853b03660234034817b237e428c205840f08220dbc1bc91710b92186431292671a2e35746db8da7046603b42298045244d499e0d9808d00d203bc2269257819e1bac3ff92418ef611da8b8c1b3011a490468b8d5d1b6e08cc076845322e149060d9808d00d203bc22692691a1e35540e88233221146fe0348dc51ab2344c077844d03a208cc88fc0cf22121bac2e487ff0c321cf43128265057921b666e91b510da447c29d81b3011a1a6c223846508c236cc6c8926d1b8a0d9492b80ef05aa041427091970516356288fc53b0366023488f8623237e02642059271081e104469c91af06de49a469385dd238146fe6c88dc51a6e03bc226809712ea344c6ac82332359447e046869b01b6111c2308d911b8a34dc077897504be344c0ed8ce9046246b46ac486d99ba21b26bac69b012e097c015926a90db1a7c34e886d01321184205840f005a49fa436c17b052621b429d81b302f2023403492571b8a0414077844d019e1bac37686ef0ffe20043f7877b0e1e1cd43b3872302fa35d430f86230c4a) (ReplayFast.packedGroup 6 0x344c6688043046a020c36986d70ffe1fbc3b1874123560b0c8e4c5c92391448e07080df00d233fc6ac912306ea010c11880830da61ffc3b183bb09a613840ad8c8ea2c7038406d869b06c20d9c8b8825b04c2118403480cf0dde1fbc3b3872322c644ac88385c9046646ac689516381c21a6c1b282d501b633fc891823122c545c60348d2719f60a3411980cf187a47bc375510188ce038406d8173011a1a6c8808d1f1aca366c11991711a8245d618d8a06a203118407080db011a01a434d91752202097c0ed92911a0e3534670828d0466010c9135291811a01a492d80cf0dd605e412587ff0b921dec30d86250aba11ea8bac46101ae038406d808d00d2482406786eb02f21ffc2e4877b0c36189423d8477131210446838d911a9a10542098233220a30e48ba8d88a203035c070808d00d2349c6958cfb051e08cc0678c3d0dd617243ff861b0da61cf43128083057a00fc02082611862440462e528f88b611946db528d88ce116c6eb528b8aee15cc29485009ae311946b852898776005c1ba815519412d8634d8b610aba2d72943c1b11b394a060d881b31b3526262ae824a82f31bbc3f787670dda200438791ab131205e46c85143a286033a93fc2910d7949b683a8d9aa40f07442e6c5cd03014566400877088170264205473f80d21cfa6d3c44d0892456261ec069019e1bac3ff86d30106001c884473f87760dbc1ba8db11b9d092e03486ed0dde20043f7870f0ece0eec0bcc1b102e6023400b837503060c6c39f417382e6092c61e817924da0a748fc80c682f3481c6d38c3d02f2367493692751a2e3574146921ea4eb34a46ce526d82e605e483a9207987a05e490388d31b39481e0bc92071b39494e0679145029d481e6d38c3d240e0a2431185db245a0a34687520782f230f46d3921f1b1a481c85184491b21487e034869b05420d841b2861f0c460d9c16a86250b92176c9168d0f0466487a903cda702e630f42bb8179011a01a46838d8d1a9a08cc8bc84e7192e36640d781652265369e0bc8da71b39447e144861f0c62345c1468d5c9b4f369c61e817902e646d41509075a0d636526d3c173187a15cc2bc857709a605e403490751b3a0a7c6d3507582e630f42b985790aee134c0bc8d9d1bc7112c0348da705120a8414d8d2b1a0e35340e882331ba60eec1b783751b6236426e9c7630ed61ffc3d6877b0e4e11ec10c86250b9218626e4c2f106c9369e225861f0c4618942e48da69b6302642074a7f94fe038a6d3c3c11b4341d423d4c3d82f205cc2338d9c88f300fc1ba841501421b8c37087ef10021d9c3be911e82f305cc0bc824b81de03b48358d5c82f305cc6d88293063605e41fb845f049611e4399c8d3150511e604c817308be103c1bc90a31b4202346878d550466074402280690e65092e125817302f2117c6d8844b08f2234c4a9c09908be103c1bc836f006e00b42b9840b090a0a4c04680691a2e35746d381d10466011404186d30ffe1ac438f801b0d7a041416a8159194911e604c817308be15cc20584851bb5092e0b9817908be15cc2bc857709a60264207837906de102c20890a31b620a4c0d8808d00d2033c37586ef0ffe1fbc36f877b0ece4a046d080451aaa11d461e8267014505e66d881b102e6092c223857708f2254c6d9917909ce32846e4816502f2373c68dc29f240d05e665082931a260b640bc908e92a705cc6d8824b08f20c6c22483fb088e15dc2a9869b24ea139c8358953250605946e94479889e112c93f424b849636c4149808d036201a406786ef0fde1c040b992530aee134c6f188d31a3611e439b8db322f232826f1d2530aee134c0348dc124da139c082814f02ca378a942c62508f511e60b992530ae615e42bb84d31b620a4c04681b100d2033c37787ef0e021bb440087350dd61ffc3bd831b0aa6346c0e8824d07f21cdc93692730c32189423c848f2507460c652527380d217248848233245949b66e09179195d1cde0d8808d0e6d49762bc8474a4a7118c2338dc08b9b0cdc123424b82e617341258dcf247b119c469c29f23f1092e6d88293011a06c403480cf0dde1fbc3b386ed10021cd43878173247a49cc12545cd9b620a4c04681b100d2033c37787ef0e461bb44008735063605cc2a9925d1a2635640e88233049a459c2d086030b9a1f4e3e9880310121aa2125c0751b620a4c04681b100d2033c37787ef0ece1bb440087350e1e1bac3ff877b063605cc34d923d24a646ac88f83bb0b9210441fc841509a64924469824b0aee098406b84670172312a92ecdb1052602340d88069019e1bbc3f787670dda200439a870f0dd61ffc3bd831b02e648f49298069223e0eec1fc84d3049a15dc0e884671a45494e034926d241f11642338ddaa23f01a41dd920f08e936c60d88173011a1a6c92983f70132117c205840f082200e41bc911f24fa25d4938825d04c22a0c2258db124ba41e402291e3014549f604c845f0ae6102c1fb91af0896121469c511f88be02642078379067601a493e897524e248a488f528180d20eea93ec45f0ae615e404c840f06de102c20883f700d246bc93e87630ece1ffc3f7877b0dde11d40678d39051233cc922527fa0d6371293ec06924d9346e0348d0f22f2118c6448577020a134c273814f02ca346a93ad06b1b6d49ce070926d8aee134c1dd526988b2)))) (q (q (ReplayFast.packedGroup 6 0x489469391f7240d04266a681b100f635744c281078486349a03dc1730caa192434d807b088e033422584491b4e2a0c399921f22b6042485191791b22344c08391688213112c2248a831b4e05cc34d8d0f1b1a36cc119927122ea49f2083c2fd194202f618d82d91645021e119917480f7041c063810700f647d492a808d00d211ac34e863302f236740d880cf0dda200439a870f0dd61ffc369817a80f7100408380871b8201ec0d881af02124a0203dc1071b3a01ec04b81072452023403480cf0dd61ffc369808702f22a0c69182330106023403480cf0dda20043b8870f02e600f40048005000e00fc1ff817f0496312c208818f04c202f203dc107245201ec0bc440182f2041c20091f524aa36740d8808d00d2033c37688010e6a1c3c37587ff0da647d4235869d020e18cc0bd4401820e021c6e084632502041c0bc92291b3a041c07080db0d3601ec12f825b03960984691824b811a01a406786ef0fde1c8c0b98233220e085c16a914680f7023403480cf0dda200439a870f0dd61ffc369810702de3514685807a82f335a4083c0870d36041c150836502f2234c1728d7082f305e4125921f23820a349128d0e84971a6c150836505aa0234034846708ca343c6de8233051a06cc8d680cf235234ca0bccd5508ca489468d921f0dae349a083c08702e602340348179020e47d4469922f08ce11949408d8d1a66033c18d86ed10021c3c39a8183002a46fa083c08702f2092c08381b1035e4a046c68109a2ba325a083c08702f2092c0b9808d00d2041c6c68d0721464894119828d1b2234ac06781d10dda49cc40086230c321c3c3b880d901aa1894882826104ce098c61c8ce100b602e405a8411031e10041208180820f021c0bc8173011a01a434d828f019e1bb4400870f0e7e0c6c5b28183002a0424083876316c6168433785cf0fd3486c3e447638bb649cc687473f811a01a40438179051e033c37787ef0e46092c201829b244a188c2e491de849705cc04680690d36036c070846708ca4a046878d8d052a08cc06786eb0dde1ffc3f7873d0e46092c2e4861b0c4a44141608261228e096c16a86bd1a65092e687806922ce477a0bcc173011a01a434d8d4d1aaa06c48518465244a356468d8d2723ee33fc92d81d116ca49cc067860116c61bb433788010b9e1c3c3e481831006042408387e8810f021c0638087250e021c6ce808702f247d492a808d00d2033c37688010e6a1c3c37587ff0da611ac34e86331ad205ee6a2831b049505e6043817b011a01a49148179250e033a0bcd2290dd61bbc3ff87ef0da61d9c391873f09a615dc6b4925f00e6134c0348d2324be08cc0418007042e0b540af408782f6021c15091b4810f05ec469808703624a042bb857309a615e46f1408782f6023403481792412033c37586ed0dde1ffc40087ef0da61c3c39a87670e46090c03d831b1a0e08cc61e86bd0106021c2e482d50012188c1dd80dd09a6052c0af8c9680f705cc04680690d36060c1258005010602042fe807b16d1090e04680692412033c37787ef0ece1bb4400870f047a05cc34d91f7119a060c07f8017020a0eec8ff8c8e82f3090c0bc925b051a341a0bcc24302f6023403480cf080649c414d920d02f1100e0468069019e1bbc3f787230dda200438786eb0ffe1cf4369817319f634ac1198c3d0106172400280070c32060c10b8625067a0b02121cd4d1a4e49c414d9169252235920bdc243250e05ec8fa8243018e11ac34e86331ad249540468069019e1bac37687ff10021b4c38787351a8a0c5c125c173011a01a434d818316ce001400a80830562091a121c17b01c21a6c23382432502372489f424388c2119c0bd91f501c20ee40b980690c921a6c329824b06c20d941b382d505ca0bc4282876308060a2c4c48bbd04862d72201c08d00d2033c37787ef0ece1c0494489891b02100c92349899aca138464747638772350469b8c8b06ea44c427087070eda0eea125c46108ce05ec06b80e101be036c0b9808d00d2092c90480cf0dd61bb40bc87ff100217243bd870f0c364924312847b08ee10443b18dcb1b36105418d8c470302063c05b47638af626246cc8d9108260f9c6c4424b88c2119c0bd91f502e602340348d2b1a82349c69b828f06ea033c376824b100213543b88d3d07fe104c1f38d2e82f705ec943817b1a921d8c11e8d691a46023403480cf0dda200438786eb0ffe1b4c0b9816f0466020c0028d9d1a16060a6a4c0c724511d8e34e80e101b61a6c235817b1a8a096c12f81db050e00e41dc808d00d2033c37586ef0ffe1fbc36987671ad21d8c2348d231b9e08cc8b64763881a10a483c417b81c201a434d846702f603240d992811a3e35941b0836504660d9c16a82c324623502161c0e101b61a6c12f825b03960984897417b88ce038404680690d3644041b282d502f6347c6b28233051a033c8d4916282f70b0c11e817b23821b5e1488cfe82f70b0c070869b22020d9416a836106ce11840468069019e1bbc3f787670e461b5c201817b1a25100e0468069019e1bbc3f787670dda20043b886eb0ffe1dec0b983752356100c1dd85c909a6186c8958625048211ec2bc8b608daf03840348d5906ea0eec6a484e1237a323a161c69b01c244041b0836708c2036c046806922e2097c12d803503b609848b19123051a) (q (ReplayFast.packedGroup 6 0x113c048925b0d3602540c6810d01fe43bc03480cf0dd61bb437787ff10021fbc36986b50e021c8c121824b191231648ca924a84971a6c04a818d021a03fc877806903a2006c0208c61189e08cc16c86bc84871a6c04a818d021a43bc6938c5d1916092c67d410780fa01ec66288d306ea113c03d8cb9051e03b465a8233236a0a6c65b81d1020e15cc2bc857709a601ec03483bb1ba641ac663410780f632d411991b5053632dc0e8844f01220a3c076806902e6033c88486eb0dde17243ff87ef0c321cf4391862524420b0203ec07b00d21a6c06d80df01c2111c22d846708ca090c0b9807d21de063401a80ff021a097c4ba81071aaa36cc64e8c6f0122058406786eb0dde1ffc3f786d30e0246340a692431a1d041e34d80e101b601f40c6803501be041c4c4c5dd044d25d6904922f1a4d254e020924c820f1a6c07080db00fa063401a825f021a03fc877807b08ce05cc22d8243088e01a492d8975011e033c37587ff0da61d9c0838d591a2632841258c708ecf090c68b8ca518ea3574125c1612319041e1ba844724b601ec233817308b6090c034869b01c2036c03e818d006a097c87780ff021a25d404780cf0dde1fbc3b386550c920bf432984650a0a445c0c489530496041c1dd85c9228e100c20a89892256090489a81bf16c2311a03ec07b08ce05cc22d824308ca111c06b80e101b601a465c8cc5198e33041478091020e01f40678411082610542e486eb197e309c30d87ff00ba02e4312877b04c211ec895857906ce0722513c69b012a063407f90ef00f605cc657925f1a460b64513919694ff023c8cb4a2781ce1cfa3b8c44700d21dc44bac44701c2036c03480790d8233ec645809105b2033c8a291a492a703bc22380e101b601a403e86c112a3328463888cd811e01040b0910290071a6c07080db031a00d412f810d01fe43bc401886d836a32ba401d24501de111c0348d450ee3023c3b1c0cf0dde1fbc3808d2300d232bc63f82d923451cfe89a8c4a858701ec666424b80f6119c0b98461088e036c34d824b198a372c68990ef031a328407f82d92471020603d8cb721de322c34d8095031a043462e816100820624034846108ce11943608d4105860ff427080810e670eec36bd1210da50b0e03d869b19820b0c69946c180f61a6c6628d37058745940c6424b80f606241fc810682e706d40dc8cad21de332a083c09100d201f406785c90dd6186c3ff8625248101f603480910d8246aa03dc07b01ca03b4077807d24d635740498d690542116c8898a7e80fb01ec0768d690496116c03d80ed0d3605cc077810700fa3532125c07b048703bc0768d5c80fb0c6c503807b02e61a6c03e895080f7090c06382431a5201ea084c0692135021e6ac84511ac901ee03d80870486042422380cb02e6023434d8d5d11a6345c119909d140e090451341098676111c08392750211090e043824b0dae090c14f8cdc8487021c03d8243245649b2121c6d720d61ccc34d817304860c6c1618d1f0466281a399c08705864664119824306361a6c0b98a068de7099c52446d78486021c223807b02e61954324869b1b2a234c18d8d170dae36dc8518dc508a24a0c8c182d905fa2c8a36bc087088e234c03d844f08a637144a98dd68587021c223807b1aba0b0c14f926119e6113c6ac42c39a9a01ec6ae8243010e0b0c8ad845120d63592201d14724310b0e043807b089e114c6ac89531ac9090e0438243049743fc104807b1bb5090e04381811a56090c8d783f708a245a46a0424388a6498c93e8d408303111c938922524c9041e6ae8d27053635d2043c087020e031a0bcc06904660b0a084cd3905320422083c087020e01ec34d82a106ca05e414581811a520b540468d1705e2234c652928f251a04140d792388303041c0bc828b010e1a6c150836505aa0d841b3807b011a01a411986bd0e4e1c7c3d687ff0de61cf406782c103661894946861e82f3041c03d8087054234a4084c69b06ca0b541b0836700d234e404b89750d6e097c68b8261039608cc146912e810f090c6ce824b048601ec084808d00d2041c04391f5245e033c37688010e6a1c3c0b9869b0636233c0c18181002a040c0c7824704c2099c13181791bb51006269857682f331fc6258cf700be05e2125c08723ea3514121c07b021202340348107010e47d491780cf0dda200439a870f053e092c20082431b29100614f807b02e6023434d831b119e060c0c080150206063c123826104ce098c66e8c75188a33b4469805f01ae02d2125c29f23ea34e4121c45b23f105ee04b80cf0dd61ffc39e869b2286442416a81cb228e097413082ba82f303dc05a408780f6021c084922900f6376c0468069019e1bac3ff86d307c641e2043c07b010e04260d890752501021e08480872412041c0b9808d00d21a6c06786ed10021c3c39a81791a0e0c6c4678183030200540c7824704c2099c1318c2f22fe33420bcc6ef0fde1c8c22d8069046621b48b34087820e01ec0b9869b1a2e021c6ca4109820e01ec084845b130a447c69581b108050426083807b0d36345c69c8d95052a025c14d825f04b606c40e582610495041e6b4810700f634a46ae41079ad235340d8807b1aba116c08491f5053e041c930410980f6357422d8d4d036205cc046806924b633fc06786ed10021c3c39a81091aaa) (ReplayFast.packedGroup 6 0x26404080bf019201f403d869b196a32e40628cb705320d841b2825f06ce0b5401c8179081d031603d8cb9196a021c03e80c7010202fc064807d0d360a84230836106ca187c1b382d50c4a0422043c07d0d36021c04a818d006a458434d8087012a0634010803500fa090c6b49135224e0afc0ff8c2a810f020405f80c900fa01ec034869b196a32e41198087012e1adc14c825f04c20d841b281cb1b09021e119807b198a020405f80c900fa1a6c1618cb705420d841b2836705aa042439286250e4e187c30d87ad08b611942e4876b198e46ac660408180fa02040438177018d021e04080990d36021c0c68037081e03841044087810201f403d8cb519720a3404380c68103092c03e81070d360a741b282f106c247d403a86b9019a1b0404a91172372063c06391350376449c07186fd018a0a2c15f8c5d01020a940b0891c818b031403d818918c2349c61a804102c208fc8f446fd991e0a2c64546c180f632dc1458cb88d7301f4083869b053a0d8403a80690d72025488b818d237203fc0dd80e3088e1bf4067808f01221b0237ec07d0d360a741b282e505aa01a437787ef0e021bf4632814c8dfb01f434d829d06ca0b9403d91cc8d7301f408384798d360a741b282e500f632ea083c1070497092c076807b1971041e03e8107051211e4877918a88f301ec65a828d1971090e03e90ef0542462a083c07d020e1c2c104d0ef231601f2083c07d067601ec65c8cc5196a041c2249275198d041e119807b198a024403e80690d36033c8d686ef058632dc3f782a10e46461c1b2407d80f61a6c03e8cbd012a063401b81071b22103c2308d9c820f01ec03e91cf197a1a6c04a818d021a31a40b080ff005200d41258091020e341c8fa89751b3a0a7c1218209036e48f46cd420980d208240674243888e113c68d8d8c841301a437787ef0e02490c0a64107812201ec03e91cf197a1a6c04a818d021a31a40b09117031e092c8a08d4d231a1b5440086e1020e06dc6cd9075226a30e420a80a0820f01f46a6807b239e32f434d8095031a043463481610496463436987ff0dfa1bac146809101fe01a4067814f088e114426985771b3501f603d807d2146041c8fa897502ee090c0b9845f04122c8a121c0990d36090c161818d049600dc086840f088e01a46a28caf119a31fa121c07b041343bc666417788c2234a083c07d214601ec0348107017e032c0b9845f0aee36c459184d306de0de48778cbf1972330465a804504661ccc041410780fa496c04380990d36041c0c68037081e200c22a8dda820f496c1618087a14601ec034846124e236c401b837921ee32fc65c8cc1196a44ec65b804501da08cc04186d30ffe1bac38f80cf22ce112c2e486b9198d01f603e82c321de21b403e8087150601f408391f505861a6c04a818d021a092c877924500d202441048177019d082665786eb0ffe1b4c034895318fd041e03e82c321de21b403e808724520b0c34d8095031a043412590ef020e2d8c8ad410780fa48a4161810702ef114422482091bb5041e048869b012a063408680ff049643bc0348762810f01f404391f5058643bc125886d05861a6c04a818d021a43bc92283b9246e01a4083817712a234da0bbd0ef07721924329928b0122445c0c7920f08f21cfa083c2c30d3602540c6810d01fe43bc1dc923700d2041c04880cf0dde1fbc3808caf24be492c63f410780d234dc6508c711b96023c0b084e124a5021e1dc807d00f60b0c877808702e62c8c401920e810f01f491482c30d3602540c6810d01fe00d432490ef04960ee43298087251601f491482c3020e0ee491b8a26820f02446e740878d36038412f877080fb01f4469810700fa01ec34d8177012a43bc88b818d0496063c0868b610536021c06181b502e62c8c6478c4f191615dc2738041226a32a461291e504ce47a2043c07d020e05dc04a90ef04961a6c0c6810d16c20a6c07f925b00d2021c2bb84d30e0a33ec6448c591a26023c0b0814f0dfa1c0c3ff87db0da61bc412180ce8e0b01f4043857709a615cc0838177012a43bc88b824b0d3606340868b61053603fc010803524b61a7438286190e2208cc2fc9135037e0a0c1018c2b0ecf274419f89ce8e2335643888c8f0122465c24784491ab91c1603e80870aee134c0838177012a43bc125869b031a04345b0829b01fe496c03485c9245a08cc5b29167011e074439392730f5a1b6c382824319420b640aa4243889241ac3b3408780fa041c0bb809521de1a6c0c68029006e021c68785db16cd021e03e810702ee0254877824b0d360634014810d16c20a6c07f803724b6021c1198b6516d22d9c1218ca116ba31c25b4cc9d16ba31ba5b3c6490ca6488a121c1d1011e01a42e4927322ce11443938cad18f61eb416c816122a5021e6ac8d550e22323c0438091232e090c26983cc96c3496c31185db245a343c5918c9d16c231ba5b2cc5d16ba322a121cd27010e07449394177a4b601ec65c8cc5198232d4076823302ee15dc27b84e7190233240da82d902ca423a0bbc07b1982489465b81d1012232e411980ed00d205cc665915524e605da083c07d11a601f41dc810721de2c8c125869b012a0634086925b236a0a6c1218d5916c7344c6508c7116c308cc5aec2d902c2423a591c07b0c92194c9458172849744d4935424386ea))) (q (ReplayFast.packedGroup 6 0x144422805704c631a461c82af1b1102f603e80750806031420180f9058601f48fa8975036201d41b3836d23ce022401180510d7a1b0416a92130e9e20046b48cf7039e02f2360c075060e17d4114415980ea0ba40ac46bd880601f42e6c07501f20224011829f1311100e161831b080605e22b3c1d90acd100e03e91f5080603d4049807b17fa01d434e869b053e159c0ec8bf10502098c524908b108d159e14f840f80ea2622201c07b17fa303c34f869d0d360a0c5f086f304ce41ac5258a4908821b02161c07d23ea01d403d8bf901f234dc693869f0d3a479c044828100a60144422805718ba30c46158d2f055f110c0c88417132d092e03a805521f906260ec820482e70f2c280408188ca346a03ec07d198a0204666807b17da03e465a8071197a496c0c484670ae615dc2698579197241ac66380f1089201ec5f680f900da024465e8367037e479c65981cd045e05cc0da8c8122f2100c660417380f62fb4883824b04c244f4613408180fa33140488cbd196a496c0408cb900f62fb434e869b23ce0abc6598cb7050208bc1318766810332f40b98cb900da332c8aa807b17da01c41b391e7196608bc1258081184d060604b905c80fb01f46c88d9d1a0e353403d8c05030241d416191e719c10b0e233857709a615cc2bc80f108920a34036808d039a08bc16181af192e45e46c6840386ea374c1dd42c3845e07340788449051a01b435c91090dd617243ff86190c461cf4312829b246a0af20c0cd071b3614ec6a6807b180a479c670822f055e3534670869d1a560a0413189d882f70a6c311407d80fa373c03e817b20d60602123c33f1655060692d81b1011a35a46918ddb00da112407880cf0dda20043878735030201ec1578c1e830301ec60f80f9036202346a28d0b03a2091c1308267189644f4838818f0b9a31fa0bdc07d1b9e05ec03e8180855f03e403880970d36479c15780888303496c0d8808d00f619543248c1f1ad2348c6f2807101f201b487f853b0806479c16a82fd19ee42340e6822f0392063c10b85790e4e1eb438a87ab02fe15ac07f91fe82f701f492d81b1011a01ec1b3817b181e344c6ac8dcb00e2479c03690ff19d208bc1258081188105ee03e817b0301092e13880e9220d05ee125836724b606c4046807b183e379403891e721fe05ec0408c4a82f733dc074827102f5092e04b807b0d362ff407c91e704960abe011805112fe0972125c07b21022ff20c0c07d030211e40bc4181830201f41618d44830301ec5fe8d270de2103a0bdcd2319ee01b41179106817b0c6c0468735048e099c625407d8d3a01f404b829b0d36096c12f81db050e03d40158023047a496c0d8808d0302038c22d846708ca45ac05e81310d360a6c04b825f03b6096c130807b17ea211c89c919f02f6472488240bd80f604c45fe407da4b606c4046807b00fa303c6898d3700da074418d84791a6e356403d8c0f0d3e1a7434d82831882099c0748a49048e1cd440086ed019e159c6e5906b1b8a11042258a471b6610641ea8da280fb092c83586ef0de20b0c23c831b20d6496c0d8808d00f61a6c5fa80bd108e306c03681d108a201f440086ed0e421d3c06782af08062d2c16a82b50d790abe039831b0362023434d836724260b540ac80ff03061c4c3ed8739048e0abc50342c38636496c0d8808d0d3a1a6c14186f30586099c0748a4910d6292c29d83fb1a3e033c0e891b28de701ec34d88470de62f82378c31b01fa41ac03d869d0d36194c5fe8d650a76233c8f3828119b229241358c3500a202e483883e507de439c6308d511ac212cc5ad46efa0d6496c0d8807b17f2349c67d8d4100da114429d847900f62fe48358d4101fa023461880e9019e1bc43ed87a90dde07142bc85930ad634f426a83db1a651bbe42290828a071bc4067424b8496140c67d831b08f233fc67d8d170d3e1a7434d8283088230bc20a8267148d140e125840f08f2140a35cc4492325140e233857709a615cc2bc855300da496c34f869d0d360a0c22086b90636140c6ae8c4504ce292c52486c187f2291a281c06d036202342248503186a03c406787370dde30943f791e12301140e224806d0362023407584150a051ae6233857709a6496c0d8808d1a4e30c469c80e90892033c92886ef1a661fbc8f0440f88f2103a2e6c10302f911e602880710261103e34f869d0d360a0c220840f06360b0c23c8d5d1bae099c29d8a4885871a74141869b186a311c29d82c3149111e634d8415148e2d4c133853b1ac9103e34e82831a4e30c46a08d390a76105452b82c3a3ce30aa125d25b0362023403d8bf518262fe45fe806d01e2112418d81d1019e1bb4400870f0e6a091c130826704c62f845f8809300b641c407a8be5016a040c0c7817c84871164071423f89c22e42104d177014506260c481c2817b195432482fd00f61a6c5fa8be9180a211c05e40c5818a42320c4c845011105e603d8c1e820f46c40ac40c5908a43f2043c0732362056a03ec7350e1e14ec03d8c05063601f42e6408180a204c203ec01503a2060c689853b1a3d01ee03e807b23ea021c89a912701020afc4088c2a810301ec03e80c7010e025414e8075222e1a6c1b083650376038c23382f10102323c0db8d64810f01f423c807b80fa1a6c043809900f643bc0c68037081e03848c5407b810e) (q (ReplayFast.packedGroup 6 0xa641b14d1f8b6a346e3d587d49a2f1ddc20e4d138ab215fa687c7f321ad342e3c287bd0b6a18e425a4cff89321e1425a4cfb8cc21a9a650c0b3194133de3428504998333043034cf3875233b625184cc99d31574287857e99c30ea42684cdd8f0e12d266cc79b0c11334625184ca99970ebc2e34cc98a0e1652663c51521ad33063b88774997f15642a04cbd85320d8265dc74d0ef932e63f9868e996b0e2c2da4cb3826a133a657c5ab0b5200ea656c46b0af9329628a84b507163286222846b0b0532760de80e2992f14bc2ca4c8f8536322e0ed825899130244045841a990302440478c7098ff1a2c63dc7f50fa9106e237841a98eb1e843fa868e98e3166c3044c6f8936150a634c09324ed319601081fe8fd31fa42e84c6180ba02da62ec40b1b620de483e4c5980be0812627cc59035e313a62ccc591e7606dc7ca4c59836a06c40dc8f3e989f06cc0d88f74989746243b24c4781de039c0768ec6988b0ef461ec6d70105090e07e8242878701ac27083c3212e055261cd1370dbd30d63308204985f15240c38021016d30ae02880b6984f044c8f84c258c2a110a60fc0d701aa187a60dc0eb009610640514c178da6020a609c58f0d4d303e02180828bcb00dc0878111079a178e2f185e50cb9302e2d8865c980b1534600c6630d4d2ff65fe816102ce3dfa5fecee902ca3cca5fcc54f0d4d2fd62a880b897e30e0c1c0865c97db1db41dd4be9811e0a4c88d4be58a9210ea5f0d0a904092ef653c82169723118c1e64b69807e10649058b67a3c602825b2c6dd0ec611ea5b1c05f21412d8603980e296bb18343534b5b863606c40be4b5386c22d2e1b18b2b85960ca2591c5250946439a541c371077529be269815a9497119c4ba4a498542422a523c5bf0cb9289e20c80a0940f153426544338bb60f320d5c0f7035610cc05b49d98ede1bd4369876d0106274600483ba9313197c3534975854218824a9c4b3025925461bb83cc923b06940e148d384fa1a9a467d091040d23368ce808290db0154840486b85aa0c02423c371077920461b58300900f0a841b14803861a0d9c1ae437d83521a9a1bdc37d06f61972400c05b04fa10e405c47ff83661dba3fbc05321011fbe3d4857c8fdb03a402482710fcd1fae0ad868505e90bee01b815a85e70bcc32782fa8e731ce43a983528fcf022c8a84209811608223f2c06d22111f6e036914282130a3408446b380de1aca3ebc08f236d1f4607784748e6f0a5439b43c388a20f0a3e6c08b23d11f2e2a790a68f8f017c84f47c1811636b23dfc05f03fd020e034808280ff01a403f408580d202120bec08d02f9085e03682168147022c0514249811e09220bfc08d02fd060e0468182877f01bc1df43bd80de0ef204fc08b013d0eee03783ba878301bc1e0421b80da086a10fc06d043d08660368218843b01b410e415580d605520a7c06b029d0546035815082a701ac0a9414d80d605321ffc09107fd028604580a0849b023c12647b980e6452a3dbc7f70fd51eb63fb87ca8f231fdc3c847498fee1d22396c7f70e591eae3fb87be8f2f1fbc3cb471b8fde1c6a37dc7ef0df51dbe3ff92328d631ffc35847598ffe1dba398c7590e611ea63dc87b68f4b1ee43d247938f721e4a3c5c7b90f151de63dc87788f371f943eb47998fca1f323bbc7e50eed1e063f287c08d87201c3614771900e1f423b3c8070f8d1d5e3ab879a8ec71d5c3c047618eae1d8219cc7ad06711c763d6871c8ebb1f6c3d447558fb61e6235ac8010d691d36400875c8e33200438c463d8fda18f2361c7e70c790ce63a6833880371b0c00d46bf8d7e006a35dc6bb00351ad635a801a8d631ac400d473f863606c414983528e7b01b493f4735820a01ac89247338cfa4392393c097216d1c9604b90b88e47017c85240b9812602e2112c0750449102604c8408881b0264206422d80ea08b2114c0750451089e03a8226845701d4115425f812e097a12bc09704ad096604b825884b7025c12d425d812e0972192c69b0649132e33184ca82bf01cc0af40b7812602da05ac093016902ee04980ba82bb01cc0ae415b80e6056a2e3c6610b8d134633184d0899b198c26644c98cc61322267c663099d1a6632f869886571a6c19543278d360c9a191c69b06451c7e04a9044830f02540c3418b812a062a03dc07b23351c4e03a90408e2301ec60d470f80f6305a386c07b18251c2e03d8c0e8e0b01ec605470380f62ff2380c07b17f11bf603d8bf48de701ec5f446f180f62f92377c07b17c11bb603d8bec8dd701ec60246e18c2a0a02083c073020d04c6028807302611b068a687348d7b185421d46b98b160712201c58b038d0f3603b83cc8587130c0a042af8f5a1d520c6c55d14dd0566243843a819f1ffc38640c5811603a41388049013d01f603e809500f61a6c0c68029004243f46078c050122445c0cc818f226a43bc03d8bfd17d246845f08be5051e01ac0da8047018a027c37088010dda1ae40678c1308a241ac60d40c580f6098413391c517f102f601b83b6811301ec600407d80fa02f46628ccd01023304037844f197232f465d807b17da03e48fa8cb7052644ec03a91e7011232cc010803d00a2015c1318159184e32fc64080e9082e06d410440bd817a01f46a6807b180a03e48fa8d2b1b2201d434f869d23ce0224670828100a6) (ReplayFast.packedGroup 6 0x472442c85f523623e7c8de4905918e08444824fc989b63d027cecf9d046a3f227cfc67d1181392e03a80711c963e7c11a8fca917322e415b88c69203230c1088900a3d321c410888a2a3cb08bc1188e5ea3c3484415e51df9bfa058c70851cf8466059c77d51cd9c2e058c70151c9805200748dc88c1027a20748e0c07500e601c48e08e1302ce3b828e0c07500e205940b18dfea36701d40398071236546e6445881d0a22225a8d9ce2f11fb05947a048c180ee01cc251850090b317d473c88591182145c474c8e9042222ea460c8c1042223f242cc8590a2e2152710ce2101be15ca710d1b9236601dc03a8073003a00ac27e91c1117a38847c18feb1ea60bfc8d68231237e3f02710ce211ea547163a683929ea7034c0e44e2180ea01cc7108f53238246e417f85f5236339e42888fe1918223f410888589cf320648d888229c43470426d91b3117a059440c807500ee3f841199000917b01dc03980711cfe388426d8e7890af215c45e82110bea23c28e0c073236601dc27e888aa37f17ec10251b9a36646e4039807709fa01d4814901b1eda3f6c26d86990cf619fc8dec8f1117a084442b51b981be42dc2ba51b78aea39aa8d9c0df0a5a15d48d951b59cd63db40b08f28a3671a5c1f690269aa335443d747ef8fde203a8d8c211105d46be8a9881ca2a3454443251ad9032215c0a5884ea35301d40388e471f8e08d47cc4ff7846608c47d34e6580ee01c473282331fed469600e802b0409468e0118224a3431b643b4925907751f9614687e48d671acc10c519b8cae196c0f5519985960c928cac4eb02b5464e09e8137231b153c26440cd877a033410c518788ea2336466877ea307009401680330072410c26647738892104c1ff83930ebe1dca8c0c5e1211945fe06b81c8a2f3035c06a86228dcf10a400ac3790811001618d826722f205f400280150dcd45e638a910d0e761b943eb8007013d45de05a905f017145d629d81828dcf0a2c3735171835e04140aa516d86d60c8a8b4c0f5033602d28b3c4a922cb0e1c32e5163804604da10fc291043d458629485951b8a413a8aec79b0f45456e0ad82fca2ab250c4d7812515bd454e41c8125110d454644e81f11095453e7818f0909b63b7a8a6c075044e00c4071514b8fe61ef42da50c9858e05d486451478d361a9a8a2c6690d15450e25186850cb9450629990e6a27f166c2da513d8ab244f431c86370fa71f4c301513d8ab23584895513b8ef21f0a898c68509f544be2cd8d1f0c0544ae2ac853ca24b166c3dd87710c05448e2d08602a23f18540598282817b008405e50ff8f561f8285cc12522113de60f885ba9d5b14b485b4ea99ef23ab42098ea89ef3105420b8f7899bb0e2c66e4ff18a5642da7f7d0490d553ea63c584b49f47024c017801f012a04f40d64f9b8aa21102759c38f096920f641e83069abb024c04b828304fe184c87e48a18a5e1322442c093012e43fa43cc6a5050505ce340817290e7151c2918cd090d307c4426c59b0b6d20f685c80d901a20264049801f012e00c432f9081044a20f41b581bf00fa21cc43c884d1aba07fc4348eb303e2228445682411f361a9c2a8888511260fe476082711fdd3e6e44d80db01a2025c308860b110a1254459846f05623fc2759c0971d6535761b580971aba007c01891030c2608127cbc3f90c053ace7598f9706363e6c71b82331f513e5e7d18f4305b23e5a41ec83d066221e288dd11b02ca0b6478c511b9c0e059479542dd8cf20b72884c4990a1a12da862c6790296143409284e3218a12da7c5c3f90c113ace0498097012a3acc7c582671f19440e049809704fd44062e9865ca1ff183c14150fd803e00c410246c98d92202a877c5590a7d439601f920b23c61f0285cc02f23e142de33e8698a14f1edc40550a5852e0784113509f80ba02e20f3c1e703d2197284ec65d03d20ca284dc08f05164742846c1d9044d422e2c58574a0f301b40e686b0a0eb0a540dc9172a0bb08c40e681f49f5f03b40778faea08b05940a950418642062a7cac66f0d55095e0ed8256908321043f84f3f8b36416279dc49b0a7d3cce82b868c9b8b01cc6e245b98b3616e2776c41508263a526e5cdcb06113ba663d86049d8f18a46f2c6cb0ff1378e3c387d49b9719f46e54ddb9bb605840b38f849bb73cdc0b28eec9baf3a740b28e849ba7201429f4dcb9b9607226e7c67d1b9714ac6e4c3010d31371603b84fc9b8303f407a8e9a9b7b112c61e83c090d70dac4354db7807e36ce20a80a09b5b14ec1ff46e784ce1b9a6d3c05f02791b9e04f86e70e95368e0d7810502f9366e8f1809e92a701344a946f9812e0a64071412d8966482c37c812c886b10d405c860f0929366635a86d49b2b01ac9294d9180c6170c1024d8d80c600ea6c4c5ad0d0619726c2c61501560a0a360c28b05761b043a542498516073c13182489b03453c15e4d75822605726b8c32105320d72392c3210e4935a63028d65867608f41914d618f4a203c3d1879b0c0618d43544d5d85020a0c8f381a90336234c376870106361baa6acc3551aab0b2c1914d51a0921aa26a6c46f216535261088fce9a8b16642db4d418932142425b4d3d8ba234e63b387ba9a6f14242ae91c71a6715fc3d4880e9a5f151c26441418cce477209dc141004204ea695c3a309a1349e32486a69a47))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a68dcd1b0c112106420868ea57315742bf52b78f161fec86b52b581ba00ea959c485256314d42ca52afa0923e52956c3a50b8d4aae0318444a55326d419a8ac2a54f203435552a587664a8e0fe85c6916322c43ea52a1935a0cd455d529f9a3616da94ec66720b14a6e55e9299866a26ba94bc9a7066a2ad294ac9b325270cd4560529183c20a5c12f528f87b217a42ff528d955e0cc44da495f8a1e257a945caa725130cc44d65287934e0cc4550461f8536187a93dc29b24f54a0e5548331135d49ce939927f866a0cb44d0527d860635ea93bcaad066226ca93ac9b706622ac263dd0d70b3631ec304527393460cc454e52718a2a145c4a5526da3161a9a8c3c0ef230d00161478004a2ef1a6c8bb4be983622fa23f3c0e90fcd04be026812ea4d711846d8524b8cde173a8d0c0ef23411dce1b98772a0eb01b483a4dbd81de36f21e1c1b70785179623285e4821303b408452298cb20c92889c049222545d60d99174a287198c8a1443581ee10d282ec04320b9289e0758a26a18b12648624c2f8a9630ba5b4c0eb16d11f5e14987d68f9b00fc3e648a18a8e22820f1c1e324954656224922890b3154442c4ccd82264652662c34121a51f0607387c0996f02340488cc5011e32dc9388ccca3170374039802d01be36c403a918b00f93e7e2938f9e835701640d5525b8c1e183493580d724b549ae306840aa4cb0de426752638b42182292dc0b9004a1032836c6a5192d3eb6233829b01c5397672e8e3b04663eb272ec22f04623972644c46f0af922c63fa868c911b0764112488385960bd22a2c6a50992193434c4541811e22442a288830a821e8c3cd8c888a832244458889924b6222429786a5011a02442a18541092e127c2a98d2f246222342ca83cf879e41b4930d13123e5151645888991122496c444852f0d4a0234048861121ce121444f88ab092e165464085530fb21e942a2525b811a024463787a30f364984046809118de1e8c3cd808f1913416c45548b19122023404888b10f4632fa458d25b11621ddc3cd8c8924c3220c308889f190222aa63acc75207d496e352808d0122022c306860b1156220c44f8c810fb21de43d2841d07160e3c444925b113222442a1903f092e223492fc5250991496e046809107160e3c444852f0992125c2a18890a4b3024404792558c0e1f543fa90eca4a707c46a2525183e21cae11c8d450f7a1caa097c4b3025d493601a80210409492e1708228a493076411452478c5a49166f28692a48703b423952418cb60be26e5c36b1b9548f61b883bea47303dc05d46b388c20a6c30e447388e61aca10fc1d1043d48de1968936a46b017c09f45b9871e16e2919c337148548c62a384caa37b00fc8de50f189de43c2615d0ff0c5126760e68295042d03ce0798c2a9333014c83f4997932e26741c78998a45f076c101522d8cba0dec915c5af0075436e33390daa4530dcc20983fe8e4f078439351bd81ce366c03f4f9d9f3a08cc8de491d81ea2472912c45f0ae5488e4c3899503e226ba482c19d030d1d262a589048c3700941bc91928c331864070861a8c771aac40587490f5a0b6c31d85d0a443166469ecd3d1a8932ee20c804b01d6112c1b88cbb15061d948b7874d0efe0e4c28b84749977106402580eb0a1a14441c98cbb08e9487e0468105035e44625dbc50d0a22144c5db514b8cd216648a5868c97eb034c00e8bf5016948662a684cea42b066c05b50dba1b61aa23f2c1cd0fc9484e3908216a41f091410c520d83fe171a84dc74b0e76426a904c2d51ae121861198860a40f196c17e51ff836e13840a751f9837e46ba8f7c1b510bd476e19a82baa37b08c47d54b5d8a922d728dbc657099d006e3b1801aa2f73794313511384e2028a42ec43710b93f860e682169cf70d047ca4e638cb6193c2824e218cd61a3a69bd11300f90a46148917a988b210487649058c1e1a9a3f2c22f0fc923a6014801d0cc604f20eace7b082e37d20e9c1d503a61b0a462c68b0d861fc2007c76922de42548b9800f029d230e32b864b0a01217e14a926690bb10e4353485b8cce1aa242cc6150166111240bd1db0d2511ce00c80071889084e42c869704250e362cc85b484270e3442c80df01ba01d429685fd0bf617d4109861d1fb9084e109881901be007401582310aea08147dd438d90b214b406f8071236d084e42c852d04260e3403988590d2e01d4179889711160cec69b8886871b14cc42c421390b214cc8f782131c4217ec42c86970a5a17f42fa83e7237a215442f8fe108e611b442d890110ba205c462820f041a01cc03880671c32398c0a4814507220e3488c485d80e601c40a58e1890b701cc03891ad1c31084e71091ef0bf62164283806701de47e42fa91bd10aa12647f088c3008a47a4409884f10b6217404190bd071a084c369878f0d621e140908d4090bf241442f485591d22152461c499096a1e243c187810f1a42f4462884f118608c46a251f98a5a21628f7c8590d2e47bc03a8073005200747a78161027a3c3a8fbc6d322420eea8f7c07500e2391a8e4cc4b014146e61028fcb8c261a9a42cc5fb10963f2c42c8075003a00ac10291b91f4208d47e651b9846246c61198fb09f972164425807500e2393400e802b0bf6081471f822f1cbd085690a86d3042a1dba42ccf5310b219f48dc4859a1b2) (q (ReplayFast.packedGroup 6 0x1f6496c87a50a0e4db4963c549258d4dc60b782c50651331e0c7936f264a0fdc19b8a3b0cc2451c2a4936d1472331c3d0536fa57e102a9b6ca3725ba28e25a5c18716954dae8918afb25ba2c125a5cb4b064d4da65198337134d4d9e11e8c70a6cb08f46ac5363859635641aa867f05fe1c9c17a4275871e09d29b0c60d066e26929afc337133d4d761998ab2a6b715743545359866e26c29abc337135d4ac635292b0a6ab183c305912f14751d9e3b387f0a6a716643349058a6a307c44fb534f8a2a2c129a6c1f113d54d2e165868305f14d261998ac0a68f0ccc51d53458d020f2c27d5343932a0ccc4d1533b8f0244fa89dc6690d19346e4d289af071e166c68d85b504da44ea8b2c38522c94ac624792b0a41b00e4012920c8f5717c451e4779866a4cea2dcc337146509d63ea87d90f561de42dc82750839331e3fa8cc6a6830b2c1aa8324a67f0cdc51f533d866628fa99dc337145d48361c3837924194ce602d80b6a66f03dc05b5335871e4cce2da9331a0ae435a89dd13b08394cbe4d2833515654afe22a92bea65b17cc570532b88aa1022994c38f2155346e4d289af071e346a993c69b059636225a5c18716954c960a09324a197432c63753258d360a0414192c10856234c6d88647006e061c1945323854218ca990c42b0d4d107e2a6841f08aa13242528db0a4c3498427e531f8a9a198c8a3531d8132410c26484cb06f204cc01d531b9b6211542225265813200ec09b9264a633159486d5317806e36c25dcc55d17714c563ea87ab227d064e08681368283064c2a880b302824c4c87a81ad1b4e0a1a989c035006e097c0708db0a6230cb4555530f9b4e4c2687a81ac828305040c952ff805a4c3a963c48b0b2949e624d9310994b0c2c66d4315a5f62c2a0a0d309047a0fdc18a8141258e181c88792790fbe2b7c6528ae4a58f2be457f8607194a1dc43ee5279893602cc2a883f70faa1f643c387a518de05bc0d6811f09760e2c42c8455262532968978627071611ac42c463d8ce60d0435541418d3602cc2a883f715fa2b8c4c48b1d0cce05040b792c6828306b408f8141128d0c56128823d0c7a49e46528887062949be1c5913e994b154493785510d36262405983f725fe33646528b030b3618243ec87a518de05bc0d6811f0282250266ccb1319b22c2a97fc5510d3626241fb8af916022bdc2cd851525fd49e604c84611b6200b41bc927910b118f657e863d15c54c4e6d881ad006e009409e53118d1e1fcc3c2879f096e31bc08f816f03594c3e06f8db0a61b0e1c6d853098aa24c1e34d8cfa994b126c2a892dd0f421e7c3c387b119494c0e3d2880f0d514b0e1c588588c7b1a6c2a883f7131218f4937c48b1b3b2164650c3e70b2918f658e8551160e4b4428a92dd07161e7c3d88ca0862b02cc2a880990c664b0420f92c28327064c93b926f047a0fdc9839309251a0c54330863d134e2684303913d0fb226b43d2905318de0c446ce463d847a0fdc1988aa10c0e44f488792d9154e1f7c28385490b2a11ac3134315a60e49dc937823d07ee4a1c941849b0b3618243ec879b0f4a31bc98189a106220c5431e913d0cce36749459275261715244c4530387ee4c1c11e92772506166c30492d90a0e44f4945854926054c26983927724de08f41fb85f9250e4a0c2cd86090fb21e9496e863309164a2a983caa525e30cc44d552eb8cfa13ea96fc4bb254f1e2c3e14193847a0fdc34d92df03261984953905325cb2b6c9758ae298ff19a463f9122a54f1a6c33092e525e2414c953530593620cd455f52a78bde181c3ea87f5260a44f49538b04a60b2bdc57d851522894bc6330905325e14b9658e92fb20a62c2a368c6d125d94a9e337926325ca1e6c19d92a6a5cb126c2d0866f24c61f543ec87b70f4a0b149728c6ea603044c0c352fd86822a5a978c5ef25e14b6624d87d50fb21e1c3d292fc83274b7c85183f7032549564db8335158931ee1b18324832708f496c85490d361a9c323863f25b24154980819324aa2b9a0c9c19324aa26da0c9d055032631ec30386670fb21e6c3d2880d18de4be43555303890a165263dcaf918f6141c28584fb15d1064e580849b0c0e1f543ec87870f4a31bc29e81930aca12dc57a850709f54c0658e8afd13662b8c333849b26021a2c3f987850f3e4bf2980c5070a1613ec57852d9a5b24c049758adaa6034c0492a8b0aa6034bec28a8c7b227a2be297fc6090faa1fd486b52fd98de064c25b52fba27a2c0266cccd925b9378e6f184b6a2cf459c6d852f986764b960b78324a5bf4b7c06b92e4a5ef05bc19d87b7058a0c9297ad10f25e71f7c31352f1960e2b8c57e8b150ab24b74977c80525db19bc35452eba27a2b72974cd450c524b9e11785d0a5cb1a6c32f86a70a920712971c67d0a5a13ea96fc65f0d361a9c21592dea5c342041fa52df850e36c40128253237d4b7624d912aa5b72ae455a8abb258a2b1296ccae325af2bf45838b1d258b126c895866725894b5601d82d325a712ac32e50cd8936433463752d195fa2c1c58e849b0a2a44ac866d0cd0969346e2cd8d1b0b692f162b28bc4a59f018c10252cd824a4772965c02504094b262458c5ca58f31bc962d0cb0d1933662cd8cd90f454b0e93c8444a58311fc95fc4610c654af614c8c9c897b1b3425e52bb95420cb455a50ada15a) (ReplayFast.packedGroup 6 0x128c6ce457d8d1e1fec3d485590af9499602c80b4840f02640a0866325fe081c2a392d125f2102c20680e1007200dc012838506f2499412c9335099e06649bb4207a5ae102c2308455215e081a861c6670ab24a542a7931d0a0e474a103c275040e3ea62fe8b1c840f09d496b840d1f522c3c01c840b01c2009410380d7017228fc5838afd15a60de41c281410132199c2ac93270d4a133c264850721ae0cdc3f889b320921ab419d90c2a64f198c8a3854f136627dc04e81f11d754c963068988a5d74cfc4d952bd8d364af25dcc559177109d62fe8274a07f0d048e34d9d8a4e4baa13ac1410cc61a6c04c92ff04ea151c968840b081a038401c8037004a0e141bc9335264a49922dcd0bd129509d696b840d070e0e1401c840b08c203842dc90a30282198c1fb8b01161615646ce8b190bd64c9c13a8b131536193c3408af5207e1e8c3d2879b101e31c46b290d2a18706648615169a6fe2b1263dc6830b5e1972458c5650ab22f2a2dcd2d7081a0e1c1c28025006e00e4205846108aa038497f90a30282198c1fb88b10b7242bc99a82591ab231ec2a7931d228e141c99685f3271245a2996cb0315f22a4c4a1855920ca36743fa9333161931ee20580e1081a00e42308455215e09646ac8387006e428c04c83f7030e430c9a4833b1d664d6451e48b1a5ae10341bc83850072102c07081410cc61a6c04c932d25ae1034012803925fe050433183f71162153c98e850718fe17cc3338b0515f615648e948b1881a0e1c1c280370072102c23080e121460fdc0c388b1260a4c9c63d8274a6ab1c9c1914d1f8b36347c8915349a686193c2f482750e4e0a74193534386520c9414c8258a66b151c0df9264a66709d432790c6a65b151c9069325899e0664353860f04b24dda97cc60f228d4b6e7eb82331ccd4b5e0a092d18c1a4c7a95ec2cb22852f0e2b28bc2a46748cc4db51698c1e4d5451e838b22d231fa958d0570d1541b6247906ca4f31a0432e525b83e227c2906c0d7038545a628384c8a1bf018c02f84cea18f15643d0880b197e09b697c90dc828309b40a08ae29f53182c90641418bfa0502759d12322223e52664c65f0d360b2c33f865c8fb32b6c56e8fa915c116e6305936e828316e43068cc904da0fdc56d81410fb22b742ac8eb2828318340a045b9999209b485183f708161034070845508c200e41c390af04b235648578adb15ce199c2dc89a7037e2b742ac8d9d15c209d43408c7515b142be30786329f5315646ce48b18cce22c48914f33a15e435a75bcf33227d31d62878c74999309b475b90cb15ce0fdc99691230faa4a5c3fa854b1992451275bc26d15ba2b6c2ac83f71d674cb46ced12322224bb268dd349147d2d2e7d487c28ef31de49a147ab8aa2437a136c7ab04da4ac43d5826d0c1e2d2c99f927896970fdc3d5860f0c1a102c20680e10072096422a86a504da1654283925b0c161a841c28eb71d66166c5a581bf26c20e3c99992331a352d2e75b859b004a00dc5a5937b1b3a063c24d9327270e04f41b18667035a0c8c0b782c5218e31ba759c5f31d653ade51d8b1315f2199c1998abd037e45548ee894284db17f41364eb3946e4af451e4d9da6f64af466ccabf066628f2136c7ab0c1a182c1fb826d161e4b441c78ad284db0fdc3d5860f24b6182c306840d06f2009401c820704d909d611285e884db36741368b0b15ae290c5808cd90ab20e3c1348fbc84db166c7599335271a2b341c7827518e209a41368eb69d6728e49c68a369b3b4e0458947ab8bfa4b5c8b487ab1b3a4b5c7599279936628fc0df93489d671eac6ce92d715fa2c7486583f70cce126c4d98b0f0a961654283868f24f21fcc05987851d662b4a96bcd9d07ee4b5a96cc69b20bd4af624d85a10cde448c96c87d510121edc9b986aa9b3b17f46ce51778f3a1dc49b547d9837e1f626ced2db1b3a45a633091470a924dba865c45526e136766ce92db2196122c95f92ff013236c462e802501ea45dc8b480b50c8e0ca495e8324a197367496d87ab07ee102c20680d708aa00dc01280b9264a432c9c3c9b726fb290c19981bf1589432e9be854b0b2a04f428381ad21ae05bc865537d9a362652992c9ab037e4dea6ced2db26de15242458d9d26494b662d0849b0f3e443c90d8c6f25b2498a9bac33b1aa94db69be8abaa5b717e43d5937526da4b6a9c2c38f1a154db61fb938516262c045858cd90b36126c96e8559047a1e843d28d59101e2a6c869867306764db43db5385a1460fdc9c2938727164e344d68a3920c215448a3863f2712141c28584fb15d54e3624d859b0cce4b742ac87a10f461e943db879b101e0b146388d6521b94e2e57b8a370a2a4e262cd90d70fe61ef488785b704d231c29c3c3f727014e1633383f72702166c99a92c5147227c49c1c1f120b14cd657b8acb0a2a4cd29c0caf9258a2c0a99dd33b0f1212d296dd37507ee4dec96d937d258a4dfe1998a42a6fb0ccc51c537b95724de61998a36a6ef2d4c8615375a57e102c0a0d3250282447a9b9c33b26db0b1419147aba6da1eac99f53718916102a9b6c18f264a4dba63dc64f18f54b6611e9370a59305bc19347d9a5821f62663c0f501691f666d880252592070405a47ab831e0fdc663936f264a0cdc91987d922461eaa663c18f07ee4dbc9928cc70b36180c3ecc337146e))) (q (ReplayFast.packedGroup 6 0x4e460f8884d21fe09928f4c52719a145de48c851713d51e4e0c6831522ee2ee457c936315da2a4c4a1849f217a1e4c40793589aeb35d40ae803505a64d0a8bbd177031a4e449b1855915e247a44a387910a221ecc2bf5391a2ee06349b1939127f94ffe52081f113f14e469f785590d522024405910f0f224fdc1348a3514564e4449053fd8ab24d8c9f7929f8d52461442651778b7a28dc2fa8afb25da20243de925313dd378e28493288d5f4fdc88886ae831b06346f19177253d4d9e31b853ea2ef0ccc8bb8a3ea53f06349bc8de29e77153c99a4de3957245dc560418d862a43342a8869b264a0634561869b0aa24c941998a40831b4a7c51f929f27fa15440c6867d0cbe4ffc2cd855926ce24845158517059615fc6f187b102de3cea9ffcb2314654b262ac859b0d5e4b2435453fd946e4a7e199929ea7470adc314529f945e2b042a8818d1572156494f859b26ce2a1c1658d6904c94d9e24d84af0ab219cc9ac88090f3e486c87782c502de4e8a94fcb23156909962cd862904ca09bc94f93f69e771e7c79d4de3a6ee0ca484e811f047a125c6f193f696f305847af418da6ce05bc5bc8333031a28dc9fe8a3496f32de455c92fb27fb19c49818c84a7f719c46a8cd510afd06362ac818ca7df19c43398a8ca6cf4d9c32782cb05a64fba9fcc5590aba25ba5bcc55916f14fbe6e4853327dd4d9e9a1832903d24d9c6648d22a7ef166c3025367a2fe15449bb9343007200d425684c1064a0ca40159366a13b1a6c84e9342a7eb07c448c5251842249429f9c5a127e319dc10885d0a7df15449bb81c9232204f40d280d7004a0e9c6d8843ca7474e8c9a153ed88be15ba8b2c46122ca36c2927c47d249d4fae63793e9a2ba180a9f3c03909594d9e2a88db10df202a4244843ca19b4d1c55e4b7387f20e3c62890cd0f1205bc3cd9367065129a65b9833314d14f961808eaca7c31a6c9a18329006a4f829f1cbf107994f8601c84ad03cd4f7e27f850108c615ca68bcd170f454f7602c813ca48f0adc92353db88ce15ba9ecc11702b94f5e07e81c8a1f30fdc87c53d58c521f7c9e287dca7a7117c20553d1856218a29e7c4a90cb94f3622a840aa7970fdc9e4c38b08754f1e1898764a78b443c824936aa5cb2b1c56d8ae307f24b929e1c023006a04f23c3c7a10f0e31429e0c55d25d94efe2ac9358a77b0b941914d238652348c19253a3804600d49d143158bf60c526b4c7df0fba443c82486a90d5e18d46b453598ce61aa2875c66721d6216a98ec45f08110e26159933e862b4c741c4831515962b6c57b8b010a2a17e457f846f1bca43a62f78afa9bcb189c6f291448fb31fe43cc85d0862b1f6498e83148fb34c7487493590fb24eee28a93b98ab2436a3ecc389158e0fe42f787d8a6b32b4c9cd85f9163611bc9ac53b78bde2c528bbd37126b943a61c48add160e2b341fc86670bde45dc87453b58a2e24c29d9c6b10eb60e52366c66d0d9a314235dc17d221a1aea9d8c1ad01ea02e29d7c49b20a14eb62378626a1df126c8774ee99dd21a329d5d0a309f50ece2a88611004a02bc1d9931aa7530ac499f53a785a20c8a9d2c6730c754e8e09e9376a74328cc1998ab4804f0254013938ea73f4dfc1914255805607ac12a80e2a73b02540189342a70f05040ac438987520e2244dc89b112e4e1a9cdc55915f94e661998a2aa3d32bc44a38a9723d24e4624f90bca6bb4d74518536d8b42181298cc66d0cd62a3297dca3506662ada8f4cafd0aaa2bc21c4c5fb071116f62ae855915d10e262a79361263a0e242de82cb062a4e4c98c91a9860e430e19d836c8b7b4e4498e831527264c6419d819906490e269c8854f0b7a196c26482cb060a0b4432c931d062a4e4c9b686610d361a9c9c48135026617041ee85ef21ae1fcc8878cd91ac20e248f491a8871300ec1c483f72246430c57e4d6193ce0ccc4e645bd8cc21a6c2a786a7272204cc98e85bd25f60cec192832302de1c9c6b0815b0cba17bc18582f30d0d4e4e9ca89410a262baa98cca4d06294bee18a92fb272a4db297dd319149a4bea983ca4106662b0a6b0c497260e4c746b092fb27264e5628d850f12794e4698e854f099e196c9c8939902de4e529ccd343035a008c0dd80b8a72b4c1c2a784d1099e125c283931d2725358657b8aeb159a2c1c9ca83f90aca35829cacaf7159a41445835393a6324bec86b87f30ff61e7c3d49393272a4e5e2378582a72b2b4c9ca8acaa723153c26884cf263a4ddc0b78315092e141c9c85395990a4144564539395e6321457f52fb963a2c0456b83f925f50c5658e8b0115ae0fe418a5391a722343a98ccaf715d64c6458553918f3e4e441998ac11566414455c5391947e28c48288a36a71f0c94193809726fd4e36498851114ed4e2e04a8097064d4e2606881c8a70f4dfc01d9381830a4d0a9bfc2d105a600ea9bbc1ad01ea07229b9c02301714c6e98d8442a4bf128c2a7925ea6e30fe489e522d8d0248b28bdd17b21ad4dae2d08d691f294b2631b833b0c0a14fc11e92c8a6c3128c92f53598cce42ca5bcc55d16f1456e1aa82cb22b54d2624b84c8a67f3b1c87653358946149c26453078a9e182c98353338aba4cb628790da8a8705bc2a153278cfe0b2c19183250e4e06148ad531d8cc21a6c308905ea45b1a6c01d82d124594b5e1bc840c9b3b) (q (ReplayFast.packedGroup 6 0x954418818d037e0634165864f059314d46e4425584aa0b222cfc6170d4d09562cf825510631f4c8b447c38f7a4bca12ac18d037e4e843db8d1b031a3fc4100867d0a56197c242818d0a961a6c2ca81bd0ada459c12a819b087a0e2c89f87c30f1631449bd4255a73a0c949a1832905ca07a412a47b79b9e06322cfc59f05930b243db87d3837e06323dbcae716021edc5b98b1c8f6f29741998b6e8f434d3451942c9859206322cfc18d0b3e4df23c9c6711f7e1aa235dd1590ef9167e0c681bf0b3e1aec0c68a690fa629a432f93e102de06343d0932706761e4c57846bb831a167c35d87b70fa719fc3d0c49b0a96121495985531a4615dc0b7819b08be14fc21e8cdd0f411ede0c6859f0d76126c32f93e10a96121495985770336117c9b1933a8d771a6c0c6854b264a29ac3e986650f6e159435d86a902de20249aa83288fa7197c9f0816f0d761ede1328a5e8d7719c42b2849f1ba61aa22cfc18d037e167a357c0d70aed167e0c6869b0a964c949bc859e8b73154c959459f97162e24529939114150b262a5869b059226222cec26515810e462a784ca862b4574828418d8722063418a8b02831b0c540c683910b3a0c541c8818d27722be22cec51b1285063618a8391031a2c4a1c8c391160e1674357865b0a9e167c28384cb026a13241c882d10732226a2cfc59f0722496c51c459f831a0e44585459d8f6e0e4435782cb14722a44336940087231abc16982d10cb606342dc83910a9e167428384cb099204d42cf851b073220c4419937e8b3f242c48493188b3b16e40c68b1d2736205a1c8c5b90f6e0e4428a8ae287231abc3db85b90cce0b140c7830d1156229c5718afd2736126c86b87f30fe21e143cf921b1a16412425b90ef0b3a167c1c890dd020606c435d45b9a45616e435782d305a2193c32d87d31126146c4109404912748ac3e985b90d5e0b4c168865b102e153c2ac888f112614949ca47d38b721f4c28a922d14651f4e2dc86af058a1f4c9dc8a368fa7166c333933113de1f4c4f5522d8cce48b2a02c54f0a0e23049cac4cb099204d498cc399007548ae35785bd059616e498c939523a51f4e24d88c48b731abc0c68b0105962a6c2dc87b70b3615643398b2315ae0fe43e945b9831a1abc16282cb0b362a6c57a86791602155424f921b0f1e16e28e5c6810cba16b62d6922a82b318341d181588d5f1abc8e58b06a4b7199c92d51cb8d5e28e48e5866728034bbc4f853878aca09b29a4c38b26914b261ce84cea3971abc0c68b0a9f7f472c2714d1f8a36143c49446af8d5e4b2428d89471f7e1abc964851b0a2a141c250939d1a3e4e52916d2ef13d5347e49d881d0cc6153c2518cd11646132409a893907160e641fc8d1f245a25129c1c49b04db1fcc3f8879f209209b429f5381899642760cc909ca6ab08f488793f6a66307c49a852ef8b364e0a964cfbf27721aba420c667108112d655a849b0f0a1e7c96484b4a2b74cc42db4fbf8d5e28dc57e893f0a363efa82bc28f01e2441a7dfc9ef03e2415a642c5f315f51abe0c683150d361edc3319355190a128c9c086af1ab21a1410081e704b203842b991670ab22c7452189fb03e24e449c38fbe8d5f156458e8a9b0ce61abc0b7915b047a0c8c19d86ad10121e7c65f83f916462b5a8adc55928011abe3578b1c990b4d540c684a1270250146ac93410e4e05bc8ad86830ab22bd458c92ef190950169aa818d280e05bc2ac8af50f260ceca028322a80f15641949405847a500658e8a9b0b3644429c3c3f9163e4b4456b5355831a2c02981c52519a1431e1fc90c6a5930e2c3068487270e10ec2a983f70a791edea00818d16164d5498182cb058a063458e8a9b0b3619cc580849b0f6e1e843ea880b25914c0e9c09355031a2c740c6859b26064d040b78d59047a2c0487787a30f361812981c18d15362c043398559280a05bc98190eea80b1564357c32506520cec11e86aea70306349c08a42a807183422250d389523622402c55921de20148695111a6b244443025401831a0c5458953fda3d611d29c0c333031a2b129b1c38b087909a63ac86de84cb09943ef87bd221e213413493f6a62b4c549fb5057a0ae1a4a84dc28b2135496e92d9350a6ab063457353518d16415e82b884ca5cb146428589708f8b183496c4731847a182211bc7c50e6208da0c6c315031a4b945814fef9fde1f72972c18d160e063451c85fd25c91d76281875d0ad54b96584939113e14a7e165935511052e4e15b8c2b10991e4e338849f0aca374c35644a1806a4e0219cc56517250b262fe8616831b06349b1831505922be42ac8a3b15260ce42fe8b1086734d6440686cb27a227ca164c5fd031a1e4c18a84a126c6197c0c7830d0c2e451c2a792e504020b2451f894726a20ce2164d29f06ce4ff443382c8a7fb4a7ca0093fd129227e40f88338a7fb4dc4a018a88a53f17f49fe44a1862a06343c984a1128e28fc34d8551264a08044fb81f106722c8c57144a18d36154499293fd0cbe4b642a0936306ce063c186820105921284a01939113c5128634d8551264a25244fc81f106722c8c57243398a2e14b42fa86191f850b262cd8a3710c60ce451589cd0ce644f49ac929f07fa20240f781f30d7e1284164921aa8074d6440686cb04c9500654789ef0ce607c494f53fd8ab24e6c51b8aff13de) (ReplayFast.packedGroup 6 0x1a3e34793792702225a9c1c0df01ba183c30e48efa29623ba9c0c50f0a36209a9bec68f11d90b6e16382daa6f31a3c9b1c897116a222c2ae821291db225c2ae855911d9352616a83068d1f1a3c06f85251a914d5628a91d28d1f037c3478d498ae63712347c67d116a141c34086850cfa1994327889701ba01d4438888711461a3c9aa836510ea0d2442583071a914d56447934d8ab24e0a460c525118141e603a80730cb2192c17c4c17808641e460b533b87ce133a0b5c0ef02d536666cc8082a64f14b46e253258f7a443c6a29319a7ee07b411e828099ff435c67f87f2a5d31664404880b101a1ef43d686cb25d14c3e30991b70b8d4bce33491230b421814313933f08a217440e890cb81e2426a62ec40b0c1a432c62e52dd8bce3722959c54925654b4e3379220a343112c8d04a5f8166297a0acc54d02b14a9630a92a499971844665511381d2444a8e7c10b02b5186e1c2861a842b01b410a511b82c2446a007c06b001d10fe11891ce887b10fc352843ca38703f48e14dcf9e4e39a40b08f6a96a7029c14344438126026422140d996ee373a013c095012e03645a98026800b03a400252b581b24ad2937d1290da92f5e893807c978303540e448b191622f045eb525b8ae211a2916c40b00f948ae19683411509061601d8185271d46f634293ce8f0f1e1c96e516793de0fe44f4509d865a28b2377d38d14f50afe38182bf0ddd3fce34d87169f4b0ebc2224ec98d024b4a761cdd303913ae604c909c8d6f1adc7f98ec904d63ec235bc6b704c609c476146b79d72099c7d242bf8d6e0afc1338700944f012c5135159a6264c3a888c1db04b9319601a8c64a1771e7465f509d86f200ea2d4c40d0b520de42e3509385420d92844c101029d41b69a08306a0430a6412f4ffb9b6201f27fbc38508113efe0ad82f89f37194c3534f2b9cd23fec1198fd89dab0a8431147eb8fd60bca5c0cb811e5538d63418b770cb92816020920a93fb28144fe89fe8b7316e471a8ff71f3139be17c8e57822e19726e9c0d506c1373e34292d296ef0b346e7496180ea03744b045b98b722dda6e7c2cf007528161a083491409372614f8226978315745e045b9846a08bc723459f8b72167a6bac54f208600ec09984ca9ad3279c19689e49a4702cc7cd4cdda2621a1432d82f496430cfc5904c25927e159449e4b8197023dca5d3c2b713e12e060b08e6e92f74fe44bd856512e12dde7e38ff71cad2dce030813c96e32b141968ab094ef152c4c44a6b821e044432e4a5f8aa23092527c30b05e9291634b901492df0cfc7ca496180e60d84179495d867e27924abc33f20992556543834915391ede1a088048e2f152c353459f8b3e2dda2dcc7b70a161edc28c8956880b1c5c285851912dd0b2600e802d00e201dc1db83f4837b06340df801b0a0e06342a582c905964e742dc860d091616540de840503364d0c192802b149218ca494c56521d522ae45586aa8b73346c2dc8929148228bc498d33f06d241322dcc2c9031a24a48b482cb145e29042a58d61056e18a42dc8d6892530ccc4f393911585248e289896a8f6f2dc428989548e2f25842898ba6860b0c14844459f970214344ae42c98036141c0c6854b0592183424587c50b2a191c691819b080b1104182cc5d080a210a164c01b0a0e06345b782c900360c142cf851912461674492459f949e29142cec341209912d625a850b0a3224a225aca5f0a26249a164c2c922d1108e21186a685930c1468d87b70b3606342a582c92566193c2a9857701c20d8c191823d222228aa182c3330b3a4c1a12aca6d14ee1434498401b8fa6095425a801b031a152c32d8a6b0992132c34482cb060a0b4409a83a305a6063c34d830d0732424c20490210b3e18942479025033206948f984491f263b547b58da301d6105438b876308ed167e331854b0b3d226e8f88500803729ac12a8663031a2dcc34d854b0d4e12d400d8dcf20da123c2bb84630d261fcc3de8dc90943242c268401b94d609540c68b73096a33740c686630f8a1a6c2a586a70c4a1284344857911360c146ba8d2324621344793906d091e3dac0cd84a521e20eac0808577204a01ac76a840d21264064223808b01d6011c81081cb06ea006c23d4dcf8cc6063443984a30d0a42726e4d26f1a35337644d887296e70954331818d0a961a6c2cf8a6b04aa06345b7c54b0746121487384d1094a152c2ca81a5108610f2535c2550a5e0632304c23d0c1112d68b485fd096929a613891bc896b12d48b4489b8332348a25ac4b51136193c1658dc8913712d412a889b031a152c34d89890c2e19fc331938107464acc24284d121e2242e4b483f49137063412a854b0d36262425a86171136348a304c3f70c11242606a8362918b0c2c17c489b833234aa419c59b0c0512d60c682550a6245a213ac565106509560c681bf1a364e8413a82cb058a095444d859b066628dc515849b0969229e0a58f6a91374e8413a82cb058a095455c849b0b362a1c25ac66d118909d668d889b04aa4e8425a8a3716e628c40c68a370a96122c333868f0c1a126c3f9826d0f0a154c6288275279112d6199825511364e8455c8b73156606342a586670d1e12d43f9489ba60e0954453889a915735949fb48a7949a0da4449489b9582099451748939d8e435a419c49f217520c61c5914a84ab)))) (q (q (ReplayFast.packedGroup 6 0x440259cc5190a362ec2594c32f06662a72593cb27166e0d245a74b2786820cfc59344f596720d0419f8b2889df13bc27a90e29c2b179ca084b4d966a0d245a64e019c02058c70a426ba99609ac1318ea6a9973a8c1338f4494c712d453154c9924226540928a32a98f127c9f44f2f9dda3cba798d4c71e62105c74d54c78832104c74c48cd81de233495b54c5980e520c60652dd88ca4b720c4c66103114b7696e85e700720f32a61c4db0961530603183b6a1cb039c87254bf80b204faa41c05d0cc2198c1bc9482994b197c65252b788264ada93ec65f24f952f632f830b18c552e625894758cbe198ca3a85090a1e2b9aa3ac65f297251d2a38cd6f09c235fa64dcc9b1b7231b4a3884b0a977197c1818bfea973142c58554b7a3d611daa5ac65f06162ffaa21c0ef2886480c67154b39b2a003ca58c01707752c9619f8341164952be08c818aa95b109ca0b54ab821604f225bc4990a1612da1d7c611075d52a624d8125096d0ebe2a683af0885529e1d4936099c3151c2978ce0a94b0e2c9b053e987f24fa429e54a384d6099c77d54a18c2a417a3f3c03f0fcd37b66f694a11bd2098c6f754a184ce09ac7194e5381a2007c8404b2b812e02545954e31868239826f6cded1c6209c47294d2b8a6634aaa4fc60f131146de2a683af236e332a958d2b1227d5276222844107160fdc8974cfb8c2633ea951c613076a4a8aa4dc613228d52666a783d31aa5525e1c7913ea92b5254573414f820206dc0a75495871e2b5aa49c18f239152361b58806a8e703bc0768d5a84370734118821aa4e3524c56f47cf84a20c8a3d0c33513511b3e4f88b0303e228e229fc6cf0f9d12c625892710a32146c0b386610cc61a84a39847923ce5234a3a853f22aa0a1c33187a0a92707c4519453f88f2197c0df853f061630dc1f883e11aee32ec6b7548d81f25234a4954758cc62b72a39c65f0962059c5ff830b02c62f9c93885190a3651cc32f830b0cc6269c56d930120da2fac0ba8aa0a8e7198c0df8adca4e3059c32f866324e251cca3a8ae6a92742048f3805719c5523623c91e718520fc41f08ceb19763392a39c65f0cc614fc2598ae6a4e35234a39453f8cbe06fc1858d6d07d62ffa258c4b10cbe252a258c5070cbe198c49d9271127a25042589493127e154c32390ed188a1fcc136879f126a0c4429f54938d4618fc32284fb29230f642ca548f8dae4d8a4efc9df0b69523632f8519024a26da907c76b039a0a34907548b839a52261468218a90f02ac1435485a2421d6a83bc44b20ee4d8aa41c429076d52062188c60a39303ac9b18415239151fe0da9088a8fb0f4c6b6547b81de480aa3cc65f15e951de0ed93cea8eb197c28b8b0aa2c315b48b04bb39766146c4b354738cbe198c57349818a2a14644c0532d809a4cb2a38c4db09ae36eaa37c68305f93ba62d08ee8a817502c8914bf98cc62fe2a36c3851b6151ae535803aa06b198c17c8e6f2286056a522ca45206951a66858cb885db19742f490e305d9519e129832885db0a741768224a8cb15341d784c881b3036401d42db84220b6aa31c66106fa10e4309909e9c3b01a4035806f1c3951860ec8c58a86b50d411a9436a8bf156442d50b18cd61554858545d8a96061aa03c54f280d516e7fd837900f9516603090a08d9b145436654578cce3adaa2ac8730a8e148ca29c06109915146336868c8e431c8438c81f4a89f153c267544d8cde42ca5f2c48b17c92d4604b829b23852ce65a8834916714d9e07380828f3b0a6c12f46a98ab241243ce93670d51512e2a684d0a89303f42ca544783e22c4aa22ca9303e228aaa1ac0432869510e021920aa88300d409b543f820a053aa1eca6b026d50ee8488c589803151c600417f820a05faa1cc1e1081d50de90882baa86b08d403f5433a22e1bb214ac2950edd50c626d851ca85f0dd422783bca85b00fc90546c1839e098c360542b811e0a2c1319106a8531d84374542783c20a5c1125425a73a045c8f854238cfa057aa10c11302b5507e02990a0a83b014c09e541b81f207221bfc45d06fe0f32a0ccf950fc70adc3f1541786f24c72a0ac60f050115862b086a8a827042c0ae5411853e08aaa07c0ed23c2020a9dac5550afd4ade2248476a14f151c2478c9694db126428592b7096d249e85386ac896b12d44968515124d298e53693b514f512d628d851914c5095625a8254a81b189c87f85b4a187430c826540b8826189aa04c54d0889501e82184c8a0af11340dc9056a80b1e64406540183720d3c9f053f989561402979c6670b4243b482690eb27521fcc3fc81b9221e1e6436586050b9e01bc18792f28e730c640eb87390e954f86078844d220d4c662cd87810f364c642db52f5a5ea180a9d5c84327554f3e0318eb8a793142c67f5243851a490a9dcc2510319067e0cf8186a44f01a4913539da1c608a23a2c0f1057a11dc3b18744a4df05fc937920aa72b078c1e693e300720bac114538d836e135c844538188a62a0a9bec44b09b62a0a9b1c44f06ea0eea096c04102594cb61b884b30725305e7ec82d9201d23b60768082917b08c460b486190c24d8c44588970a0e38843fd87a925711b2633886c9238d218644588ed265a037c2ba88bd0426225c03a88370a223fac4309006a65b4cb444b53798ce2474a347c68f26fa225c9bc866523a5) (q (ReplayFast.packedGroup 6 0x3a3c1e1802f00521cfa4e7ce8f07863a84014802f088e1cfe8bc80e282fb0f0ca828035139e1cfc0be951f1d19273e0a68e97005200bc223844b2a550f0ea828ea1045a3a2c0c18e85029a3a5c01b80e105420a6c7498e8d05b22fa439f424d829a3a5c0c18e8501fe00a401780e52a1e038c74d845908aa3a7c1e18e98845b2ec40b78403045a00d44358297053a3a34749824d0e7d21ae201951c845b053474b8183005200bc01a844708a63a8474f829f045a038c167811d823a12ac35744038bba3a820bec14d1d2e060c742808d035e03fc207919709b63a742708e9f00d6474415791fb22520d4c201817c8e7f053474b81831d0a02340d780ff081e465c26d8e9d09c23a7c03591d1055e47ec8948b5b0e7e100e0c78367080505360a685db1d411f5e3128a4b1d410cae022950f119a11dca668e98829b053416a81831d0a3a441958e8b05b221ac749471586423a32195c035045105360c18e85081e03fc0a6844708c6117422b8e9f1d323a6c0db80912a1e465c26b83dd1d3905360c1814d212a1b641f08de71d1e0cac2f1d5052a1905460a880828bb308cca898151800e085a0a6c1831d0a05340db81af1d3e3a1c2e681190236379c2ec81831d0a03fc26984e71bae05422ecc037184630841e685e31d4105360c18e8501fe05342e68de706570f746eb4317a32e093616a82288307103c07f803702263a1c046831729a23a84150829b053e3a3c7498e8d1d16541418d806d0bb2060c74b952f1d3e49ac74c917508a244720c1c3171d420a7c745951b05363a3401080d51d1e536439e82d502be0c5c750829f1d160a6c74681d1081e008406a8e8f29b201b40898e8705423a4c18d9505022a0caca68808d022e03fc01a8c231842273c12681830e2a443439d85030fae114c1308e9f040613e4523424d80420c5c06a8ea1053e3a2c747840f2102379c036950529a2044c743808d049a1b548fd844f08963a6474d951320ce542a126c3171d420a8408a811305360cac7438e931d1a0c6c01080d51d1e0a7c74594d9139e074420790811bce038401b803522fa1d343eb824d04c2080c6d885b30b863a6474a837507f201141ca54d984665362a8dc3171d420a7c745806d02263a1c747950529a20384046840f006e469c5f491728bb33a8408b8115184630842ec54d1862e03540898e87005200bc0d981b11d3e3a4c30eca491d410c5e7508317022e04546118c210bb2188a18bd51b1d162ec430e8e8d088e01b40898e87011a103c07f8ea108ce118474f8e990366140c886831722e92ec65d88de701da3a3a5d8d50f29a1187630e8e932a423a441738bb0aa43111ca8d8e8b00da044c743808d081e140c8868ea101fe00d423384611d3e548474c461d82263a1c08a80ff006a0cec750952d221a187423384612a4a3a7a30ecea1022e04546118c210bb218725f4c44f1b623a6230ec0371d42549c0898e87011a103c0d8951b1d1601b408a802f0052038c30e91d10e760cec07f80352a463a340e88be9066e1f5aa92ce9922ea0c6ca92461d8c3a3a7c2289531a4d63a6230ed52f1d2e112c74d861d089e3a6230ec61d091a4c72a97c4f7169d54b6750952702263a1c0d8951b1d1601b40468117022a103c6118c210a0654a474f952d0896112474b8e9909ee178c1bf552d9d42044c74381b1011a103ca8d8e8b00da549c281802f0052111ca95cdc101c554a6226845329d23a5aa93c029005e0394a8780e308b63a6aa92ce8d2a470c9412f551ba9a6546aa90d1752a3f0c3412f551d806a089aa8dc0350449103e2078ea082ab055484b9362881f546c1448035081d546e745828d1d1d54462bd844d2a1e1d8ca8855199bce15ec226950f07a63a5490186dd0ec653343e8551782b63a12a8ac32321e9544e11988ecaa23533423a400f801e0eeaa86d2032a19543e0779502aa1b0f4c74a550b808a3a52a84c3f31bcd267616c899caa0f0f6474b550581da540e2e68de6939f3a347448e8f04fe098c4e743c188a60f02a80d09702a553fe91e8e94a9fb0f5c74d43c189c20f02a7dc5dd0c3953e6a13808f1d1953de16a8224a9eb03bc91354d9a102379a5a7c465079917361f08e971d1e173422594d08b9b0fac74a85cd1d1650e4a6c8a83169e1dac7428245020e0b54a7a81cd042e08bc74754f5a3ce3a22a79c5c9052e3a3403594e322de17841e08e96a9e33a14a77c2f11d25395e08a8e5694f329e40415435a3e23a12401c28b04c650d4401874aa9db134c270921ea9bb06dc0d994dca9d713dc74f54e987b23a6aa73c1e704bd53961909290a9c7023c1499172843b29e410e54e18896537e2248e971d323a842ed837e9b1b0dec6c6543985120a2c1468e8d1d1650e475054dd9d0a309c74354db8086535a90fc15d1d092d3e2e68e8b051a01bc1f983eb1d3a3a541b88e9123ce420c744803d07e207341178e9b089603c49be921f0eca1dac7438719048a085c16a82d91d262d3c1b58d711d1917362e68ea0a9b3134ca6c80871d09536626d83f31d39535e0778082a9ab098c11782bca9a70ba4748546d88be51b2a68c3f11d35533e4358e90a99b104420352679d0a375c93354cb98463084353510197623a42753c2351d112ec68f8811302be3a1c0d88e9306d624246e54b4f839e098c0fa4171a2e205c46d145d98bb2) (ReplayFast.packedGroup 6 0x78474582332a0a0d9474281b71d3e139c74e8dd7242e0f4c1264365852e3a4c3178e9b09be047474b81e11d163a3ca8285cd1bce13ac27b8e9d1d3e0d942bd951906563a643bf847507a63bb214bc45d023a3a5c0da81b9052d11763178e9b09be047474b80771d1e0784745828d0b9a379c1199505005e1f6c74687e91d2a01143eb92270da60244008912d1d32085c22e82d50df21aca3f4c11d07a63a5a3edc4df1d1e0784745828d0b9a379ca828069011e45cc2e68de71d1e078474582330c5e3a6c8ce87d71d2a047474b83d106551f5e02294d68e7f00bc8f882e31d2118be08e950689bf047474b94e90e7e3a7c74781e11d160a34a8285cd1bce08cc26f862f03063a4c08e8e9700ee11247508e990132292239fce8f03c23a2c14695050b9a379c11984df0c5e060c749811d1d2e01dc22684511d363a8474c82a1229118be08e8e970c5e3a7c22694fc8c5f047474b84e729fa0474a6f44df823a3a5c017815b09ee54a474f447385aa00bc0a39434853f00bc26981492a2d047638e83b91d1e0784745828d0b9a379c1199505023a112c75084730b920a7c74680970536038c0398e8509be204c2f1c0690ede45cc91389d90da6469c00392170296085a26fc1b509be3a4a14fc1e11d1617346f38e8f04660a34225950508e6172475083b9023a0a7c76a8e9289bf00bc6118c21035e06dc7438e9f149618bc48286a6853f078474581d1011e112c2e68de71d1e0a34119950500d200bc14f917313b2469c26984df042d0a7e22585cd1bce3a3c0f08e8b051a08cc01781b51d0a0a7c10b8729225a1b4ca89800902b6134c5f6429f836a178a0f0c1e1053e3a820f0c1e10e3b053474d41e188061c7474b8e8f044e07848a642498516092238ecea10bc211948a646b39d260b64a1a4601808a23320a6c14d1d41178e16a91011d09137e16a82d9243d13762bd8b6529ad07de11881cd0086535c0fb871d0db5086e10d845b808629e2213d0e3044d0af602b9080852f53ac742424984c60af2105c02f02b505462258846823b3a5c745828d00de543c223802f1d4211842338e991d3e02441ba811d23a21dbc8b982450da645bc1dd94ed09aa0b5414b8e9c823b00bc0db8e850b9a04746f393630ed61db412286dd062e05420f0cea108c23a642338e9f06ea02440e5806f2a1e111c017820b03b207847448e8d0516098c21391d122e6426c39d916f04920eec1de860129da137c26e84e10fd23a1418c94ee884f53740db81b929e1054e1ee8463184630847478427079a134c27b84ef1d0a375c2f186d3226e08a411382d5053a054c0da8e92884f00e46e48ea0881f010c0728083046a3a3a1b2c507005e375c8858e90865708cc1469505005e46748d392170bb2375c18bc2d523e1093674a804504661f5c4668e99045b1b743b186d3226e141c119828d2a0a0dfc1e984d31d2a544474f84f71d0a060c74987d7045a533c822422d81960caa0c1ce85036a499a0a6ce8f08b6173407e8de7029a08cc745829f0bba45320a6d5050c62116c0a6822d1d1a1b4c0c18e8b053e53ea116c5cd1bce020c02283e31d29060e017912d05221cf42e482d523e23a1416c89751d2505362e68de701fa18c422d809705362d445b080771d0a3a5c1f68e9d1bae136c90b86d726c63a6435985c920ce53fa08eca6f005f00dc0a68e97005e111c5f4402f8e7e0c5c7508365023a3a7c017822d049a3a2c0a68e9703063a14035840f0b9a379c74789d9084e1dac3b682450dba17640a39216884f053474b824d1d163a8408e8e9f1d1e1cfc2e68de7248617240c18e85081e01ac1168317005e0d944ec81b51d26292c3178467006e4d8c1dd8e9906e2102474a842729951cfe1268e8b080317346f383c384663a3a18bcbb11d4208b41268e8b03063a1420780ff05420a6c7498e8d036a0b6453f422d829a3a5c0c18e8509b63a74269811d1d3e08b4750429782a25422126c86b049a047474f8e8f2a0a060c742829d1d2606d4070840129e5093608e8e9f10d60a5c746808f081e3a3ca8281831d0a0a7474981b501c203fc01a8401062d08b6233908a805f00a401780e52a1e038c22c8e9a823b00d41168e8b07860a74a7b822d1d160f0c14e81831d0a06dc0a68e9709c20474743840f01fe09348cb808f29ca3a32126c03504990f0e5d883c2849b09342e4822687873a4c0a68e9701fe060c74283c3036e1384207919706ca3a821e1c22d1d163a3ca8282d503063a140db814d1d2e138401a822929e60892116c22d1d1d0d9601b8364845b540ca8280371d4208b41b2c0912a6108b60c18e85081e06dc748814d1d2e138407f8d95232e375c16a82d91d260dac90e411d829a3a5c0c18e8500d6103c04681af1d1e1cfca8285c9023a48ec74f411d805e3a3c1e180292a0a273c071814d1d2e04740bec44b1b8104760be8e93005e3a3c1e180292a0a273c071818302de00dc010822d05aa0d949bf811c845b02341168e8b03063a140d78e8f2a0a1cfc2e4814d1d2e103c07f91970fb6136c11995091d3905f6747822d1d16060c74282d902f9273e75081831d0a06bc046814d1d2e01ac207844708c2119c37a8e991d3e1db4523473f9d42060c74281af011a053474b806b081e3a3ca8289cf0dea1db439f846108ce3a6474f8a4786ea13841dd473f9d42))) (q (ReplayFast.packedGroup 6 0x6344d9472183be16fc62c4049845e073413880490e412d863f591f096b707c4588471585621c525a8c59925da501492547c38f8644fa53fcfef0c4d217e2a684c884d7217c1358ea494f3169c93c4a678a02042c44d442784560a7419142f785ee0be414e842694cb4abc3dd431587f20c543014a618b3218ba523ca79148e17ec2fa8a6513aa299c33792e925da15645304a798a2e2482525c7e10f5a4fc2523c57914c527462258476939f012c1c994290141260e10082050c1e1ff24bcc4671da9258e2e685b1217e458a4afc5dd2821233673984151ce121ae7548f7690bf026c1358f4304e23d5a428c9b115c204944a240bb81ea02ea423d359230a44fa060c7650daa0eec060920a9027101c99583f48d830c6c360412d820604b2408c4511b59201ea6b844b23ed200e02f805b035914fe61e936285b70b6c29f93f08fd3016499b47db821a061a39fc0f50e7b016405b472596422cc238ec5591aa11c5661592528d674d046ac83550226429417e462f871e16d230ec3b12431179e30a82868bc71c9ca3745cd806e009409b44df95ca04944da447395b604944d54401976e100428c851b175111769a78bb2881f026422f80e288032edc2008bca8807121483e4401976e145c5d743c39ed23c940b08e6686cb2eec2ae8bd2862f0c5c4c1896d0a1225e2195cdcf06563b940b38e18865705940b18e04862f0c5c9728962862f14544af42eb8c9a196c17b429f9f0e3a0c0b08f38852f1664a06423f89465192116c3a32895086630985c6842b127c9c3420b87160fdc52f41e18c7e349a0cfc32f154d060e30a818c82fb03dc05a41538d362fe20a6c6151a45047632c864b05e9030e22681b90edd00be15080e2802304340cf40098a7608fa003d0a30879000e00194391d1d000e004811d01ca17346f3800300223a5c06180071b825384226802f1d3e3a8474584e703063a44a468e92800f3a3c2e68de704663a2c74785cd1bce001c75340c380060b540618e8b0e3a113474f80111d2e032c0048e85023a03942e68de71d1e08cca70908f09ce375a061c0111d2e53a4017c0111d2e17346f3844d1d3e3a842f38152802305f408e400783b2047406a8403044d000e0038e8b00063a441728810800f000c748836b0b9a379c0038e89039a047407280d50006100401786d3225a085c16a801119aa3a3c4018e8d0432002474280c31ae208540d78e868023001c74481cd080200bc369912d042e3a44001811d01ca17346f3806908e61dbc1b58010805f001c74485cd1bce010c200820a800f100408e80d30b9a379c017814d1b8208b436987d71d2a001c39491a70eda078404780911d1a51dc74c41e18b9a379c08e80091b821f5c74a8dd701ca01a48b9829f07a23a5c4e894d6800f100408e80091d0a17346f3814d1b8208b436987d71d2a001c6eb821708e6052c0f083d11d2d001e2e68de7000e535a116c0030b9a379c0048e85029a3a441b58401023a0394034802f1846308489680110ede11cc0d782170e7a3a1c0e58e8d20821c940ce82790d4d0046047808d00223a347439209042d0536001814d06d63a420a6c40100060024742811d01aa030c0a681af1d0e08b4369912d1d42201c16a83610e7a1c52116c11d01ca173490b8de6829b10040a6811c81870024742811d01ca17346f3808f011a030c7468e872412423a0a6c0e50b9a379c034913280073a3c08e80e50b9a379c03480091d0a3a4c0da814d22e6469c3b786d300063a2c16c85d88007000c2e68de7045a010c74481d9023a0354112422d800600247428e93036a17346f38069023a03940a6876f0da60354446822d1d1105360018e9300123a1408e80d501a600bc047809100223a3474c814d1d12076c9e78e9505d60a5c369912d062e2234745431785b2085a175c11d01aa17346f38233044a3a2a14bc11d0b9a379c3eb8dc0829b000c0048e851d2617346f38235029a3a2c16c8850829b53e4001ce9300060534745424d8b164fb2116c5cd1bce08d4105c11d01ca020a0a6c14d011e3a3420190a4829b002474281b5023a039406a85cd1bce01a43b791730da645bc38e814d1d1e3a543eb82351d1246048468e970b9205420a6c0091d0a06d42e68de7023a039406980d1005e308c6108e8f1d220b84175814d1d12010c11a9226829b07646c6400380123a1474981b5023a03942e68de700060f0c42f40198db2480a001c2d500123a1474981b5023a03942e68de71bae3704747823300323a541e88e970bc6000c0088bbd2a25006602287d7244e1b4c008912d042d002610580091d2e13dc74f84eb1d3a17346f38e8f049a3a2c119811d01ca0cac3bf814d1d3611342bd847507a63bb474a8e991d421f5c2ed822c8013053410584d300121b4c8908e8f049a3a2c14685cd1bce08cc896802f1d36112c1dd8019062e085a004c02f23e217346f38e8f049a3a2c119820b09a6047407280d301a200bc6118c2105aa1a140048e9f09e2103c0418e89008a1cfc8488d8d1d29002614685cd1bce08cc08e84531b82535c2ec800917da1ca20f0c11d01ca17346f38069029a078474d424d805e534c8f841e193b2000ca6b411d88ba047474b807703c23a140da81af036e3a4c7438e9f012a18720f0c20b023a3a5c1e582971d2611743178e9b023a3a5c2e68de71d1e) (q (ReplayFast.packedGroup 6 0x435254bc1af287d068608681a1030d251e0748d81013d22a63269240902f151c29885948f6b04d409985ac8f670e9421d479187e20fac42c4581853a08aa236c38f0a2a51a211fc51b102d05060a08b07273608fc2368b1c83eb08fc58e8141160e160457185150f2211ac2378ad30d261fcc5b28b0f047e2c740a08b070b022b8c28a81f51a164b0c94a4791847e2c740a08b070b022b8c28a87b28b03251c2c08af1047e2c740a08b070a361a4c3fd87a9272e2c8c5694581847e2c740a08b070a1e19ac34587fb0f5216049cb8ad28b0308fc58e866b02822c1c28785810f2226ca3d9c1f5176e2b023c8c23f163a1a2c3fd87a902822c1c2c1814108d6308a2c0c1f5252508fe2fa8b150b020504583866f0f222bc42fe852d0c324e6c11f903c8f2317d458a866f0b020504583855d047e17f430c93c1207a203c29987a915c61c444a3433d8c1e2fe216ec33d05b918ae315818c8b0317f42c089468c57185496c4581963605045838c3d15e2145c5718b2315a611bc0fa8ac115fa16043da89f70d960adc31541f582822c1c0fa8af118561eca2d2c5990b4a4eca31dc5b30bfd07d60a08b070f6607d45f48b1c83eb0504583879116361ecc4548ae316462b4c23784a30cc6141c33e90d90bf617d454b89f7161e2c5433b82110c764e7458a84d3163618640fa8fe90aa60f6497148a997961eca31dc6770d362ab41a4863a8f671ecc8568b1d115219bc8eb48a982822c1c38e8afc8f670504583939b0afd0b1e0a582c68f2305044548af1160e15740a08c5906da22a45788c3d160e15fc3d987f50f22388458e82ff152e251c85e849f15f9316662c8afc992f076c3ce4c5991522bc461e8141160e4ed44548af102822c1c19d87af2092471a454c141160e17f458e8be9115131563078983050d22a60a08b650bf22c3c45485fd163a183c2f98b15228a16643f987bd1a8a16d40f6838b050e02cc569938524be2b8a454c5f9161e17f458e814116ca183c45492770be62c548a287f30f7a35140f69415050e094484c8c68987b05045838c2b8a22251a11fc141047e1b262698570858f0d2416386c898470e8c42c8b64847f08fc2368fa898431c7c280446d82822c1c5f490da847f2bc458d846d161e17ec58e93b702822c1c976880d21b61b2c283851515c608fc9d68ad297d3146c4a347118a2e15fa236caf1163607d458a8be915c605045838b2315a611bc3888141160e251c28d846c97db08840f54be982822c1c5e585f5102e2c725e5c141160e145c4a3471182822c1c799846d8bea2c720fac141160e4bb45d88599289a2d44404880b101a11b43de87ad0d9635142da85d10c52013c54181cd0eca1c6413781f48283050458d87110aa61f3c58e85f5162a17ec4fb8b0f176719bc5d8d2e925d90b7616382dc947f14c42654959a6020c92456cec70d191f3e388878b8aa643aa388c7cf163a050458d87110f16141c8bd47cf8a6a1e2e3e78ac10f162c7438885fb161e436454b8141163617d458a89f70b32292c313478b8e221f3c56081bf1366251c0a08b1b0cce2ecc3c58b151bca14645d8851315c62c3c57894a5052d1e2e4a387cf158206fc4d98667176651242ca8959147e2c3c3c588ad0a262bc45dec3cb0d02128c27d48ad95fa251c4d9866717662c3c3c588a9115a435c93b8bbd099248c403085cd0fb64dfc9c7832909021be25dec65b09460854578478b8cce26cc4a38ae30276146409290d718ee43843c587f30c722b4c3de862e977704948704a3f8cce198419b8a3f0c261a9c5d9c68d0a8e1fcc5718afd0f0a1464a5447cf82822c6c3e78b1d0cce1a343fc86cb0e2218b40a08bb316351f3e2fa83670e22050458d88a9115a2c5433792951a360cb453f854b155a0cec97e859505961f3c8274bb7a48e27da388c46b0e222b8c536c547192d052630a9146828b05240a291188f1725644d983370d4e185451f4711928e11ac0a084af0e2216542a58549136604ec5698afd024a0cc45568a6d0f121e2c3cc87fb252a2edc79a856515e22eec2fa83cb163a13f45ba930126822a5a5ddc6191e6d2ede28c8b1d0bea43642fd8b15152e27dc5878baf8b324fc2536c49b219e12ec28c838f163a17ec5874711928e2ef45698bbb0a921c444d98337147e18545db8a6d16391c462358507037e2b045d78b1d0cbe4cf430a885920be0fa4388856515f92ebe82387f30f0a0ccc51f885907162eba5dec9470a6a14a458e8af10b1e29b44d981bf15824f2462a8d1b071e33ec5874a6d824a29b25ddc52915e1229e28988a6976f25644c44ba9871e4ca495385b4828317f458e81410f021fe486b8507175105062f98b150bf22c3c2cc89f70bfa2c742479253147e2ea4283852f0a520f9c5718af10c5e2b4c42c8140975317f42478ba90b2a2bf42a589b30a8e2b8c58e8667259a251a5d9c2b713ed2ec628c851315c6529c5784baf98a22bf20a0cba90c1a15242458baf15c649dc0a0843b071633fa5d7c9590cc62d724acc9b30d36445c4ac8aad02ea2bf25d4c5fd163a2ec45d48ae30a32251a5d4cbb10a0e2ea45d78af0976317f458e855321b52ea65d485470cc617f458e856d094613248768b1d0aa61fc482490dd0676516c3534baf8bfa2c7428989469753183c68d860f147e06fc19b89b296cb28fc1978337155a) (ReplayFast.packedGroup 6 0x3bea0a3cd4900ea01cc038878b0a5220742c5814702d223ca0a3c50716ea14bc294807500e601c40a3816982963d3c70c82331eb5051e3fd87090fe61e142bc88e70f4e12740a382d91cc9051e0a38168893b019c09281bf107d0b662bc80670052007424e82d91e511e9e03b807500e601c47a78fd31c8e3f6c0a38161093b114c24e478b90aa1e2c033807500e206fc43e87a710de46942dc487d80ea01c4795486f8052007409b8ce090ab20dc427c067003a01cc038832b00520482413c53521b120560df80668f4f40cc413850b10490b660df8138854f215447382a711750ad603a91c11e310a9e033807500e600a400e814b1ea24704090c1bf026d019e09091ed110e019a0aacb791e45019e033884b00e2055471f88151cbd05560aa884b04661e9a0aac067109601d47d088151f99019e40e884b110e019c3d38233046a46ca033c84b110e01d4039807100ce385c062ce13045e3842033c84b110e22a406981c3034a06640c78f53103a21f403b807500e2019c0aa8e451c92389c6f591b3056a0a9c04681af018a1b7c3b7844b109e163472541559096221c45480d303860664090807700e221bc1178e5b1c52136c0aa82d504220b641848e590bea372c4784155820a06bc03880771cb6212c0aa92ff1cb921be42588871152048406981c303323d4c43e807700e238e47198e2509b60adc15a82a7055a02340d7810510de0c2416a919708a6112c720858d1c7921be038918b0bfa17d453b886f2706390a454c81d109601cc03891c112c222a411791de92c3059c0b282311dbd23be0b381651dc522a603980712399221e015801d040a04842fd830a8f4f207442580750f4e05947d882311f991e9e03a80731e8a1ade1188f4c84d737b435b816504d515ae89686d32a2512e622583ba893b433c2b587a722de2a0c1dd849d0971213e03b807500e2393c2298e489083184c5fc478b8f16371240ac07500e208d41178e4c8f9f0f9c2e342c98cd222b20e9ceab1ee905c605985e682d702fc90541278bf20b22090c81d109e21f40398071005200740b884af027a0cac7a99191116a01cc038801d005212bc09e832b0a520484438888b208e0cb443a82cb042a223a090c07300e2007401484af027a0f0c19585290b1e141c8c5807700ea019c3368b750fe61fc43fd87850e1220544458499029632447b28e191e9e3b940b581d3024e04843538333215621941b886131b3222743e7823126a105c642788b5110e0374069807500e60724297817105aa0d8c4208c171ed5210606e817105aa0d8c43e807300e238c41a081651ec505c643880d3038601cc03881c90a5e0cac0cc818f00ea0bcc454907912c20cec697830d257a4d2c1c583a902e2144c47788f082e301dc03990191ed63e4c0b884e1108140de03b807500e622a467b50338a32144c4734cc9898a2dca427c07500e6213c454907919922582818c67b0d3122e6296853510c1213e2fa85fd01ba037c3109031109e22e47fe503190fa17d42fe80dd06c6037c3108341202140be24786328fb316643ec45a58a8e16522d1c5a30b49400611a8e4c9fdf3aac7b94fe9a6ae28ea7d6c54f09a13a3e7478626896f049425b4fa98cc629ac2608aac9f0f10543e04f7d81e646ec2a486bc9eef02540714e918b7a3a4457b4f718d461652762cf711da603c47624f7181d203ac7fc43c1818e3fea009c1b709c254041e0400fa966004c0074eb58116024475a4f578892105423a91eb01453d0e047808b01223b0279cc52f1e67151c2684401a086133a06cd1bd01b10c5e20083169ddb136c26b90009d573aac27084d7205d3aae81884db20650e5e26d8c4a809b12cc02683969d5313547b2486b9d5221ac75584191ef9100e30a84029dd3142c28a8a1e9dcf112c22490369b67011c0c88db29d8f119c2bb4ea78b424fa2485c48f12153a9634687f3221e22b413186049d4319a47744e9f80b6081274ec16523dd3a6e0418c230082000a491c50b12453a662308408989731ec6258c1a9d2f025c7d647ff811a1ffa74ac4d7152d3a4e18f94ae9d2315945754e8f8826180a746cb75209618f2745c07100a651aa744c4df12913a1ea5180029d0b425c54b4e73811e0a2c8b94e7189aa135c7b84e6f8166185498d4e2188c20052703c4a7026d3816a32865719951ab633785590d59379e1f884448c5b11bc3164de58a4a04ea111c22305f91cde22487369baf381c0b28ee69b9f4c8c1b04dc1851a03c4a3d823323c136b601b8025027d3656175829d11511b0607686c09b1b023429d84510eb936060d881af1ee511ce239893e9aa3128c6974d2b81ea070a693c94b136e049457342f78cb20bda691c64f0c8e195432d94e69a170d248e34cff95460cc44d446b3859e1aca679c67126b5335633f9422837b16cc0de401b8b66006a5b7c52f16dd00160d88004947f151c51f4c7b88962a0a62cc54d25910afe89382be987b15346954be58c1a2f92615c0e72859308e01f936697d3058c9c64bcb89aa4e025dbc52519e5009e019802696cb183c143473f834a1cfa58ec1990fb52c6e251945481ef03dca404b15859e39ba587c079223509d6338827491d323a49364027803e009a583c2cd18f52bf630692c087030ddc1c084ce95e3080410281db10f12b4e07a8c60958303d490a4aad80be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27aa4d3c4b5066e269c28a89ac9cb30cbc4d04e5795e6144c4a449bf866a26fa727c5471bc5392e36b942e9c8b3d8c0b28e60913b1a6c44e4e438a4a33b271ac28d281d38ce331860f0d363fcc44e4bb98746111258acbb9162938c628a8ade9c334c4455f4bc589fe0f442824b3f8cd22cfa1b2c3650ab22f126f9c32f15512ce64c38337139925f659c897c9be3153c6f14ded831a2ca2542ca85065e28aa6f1c681079614942518a67260512a601b84a91135372e554832f14752ca6594909d145d371619b83311459366619b8986967f19ac3368b3e97572eac1404d7581ea0a0a6a8c61518093526520832f155d218633188609a1f199c3554cf794820cdc4da4cbda14a0a0265cc6131fe532ce165936a976b28f41978337155606344d8498193022ed428d896a995f2b540a083f915fd32760888b7298e30d541854c6981c20f3262accbd0501305e1918a4897eb035407084948a1f3ba42874bd1857e01f25e1c15705f92eee55b832d15452ec606a80b697574ce4141448d8d0a128c4ac447f891a11fc0714a6ba17e29aa4b9c9731756144c4b349738a32142c4b94b7987f22be25bbc32d15512dd62ac8af892fb25f428a896496970e644164b1597862f42556c96328790f3e29284a326c20f3c9814a4993ca0cbc4e64a1781ae15ca2f1c2cb06aa06342f14a15a2de538a4b0c2cb06aa178e9a08d592602178a4acc6630cba1a7c26549018cc61e2c42748f38906124c07148f18f0a378a287ca150a1e285a474c35b01c5239e23c8284919b0a0474f82829197055c09b48c7a8a6132a2bec6670af92306460893b0a262b62460c50b0a3224f245fc54f0cb620a41d58cb29177256417e44018266100245ccb151f7d22d628c8bba915f0e2c454c5231aa1228e0af8f6a856b154415a4237846e494a44ec33d031918de2878636912f1eec3b893f690c3128c430488f8d4a0a1a120c24118e1222e7c08f7b08263dfa443c88703ab075420a84131d9d075680984191da1007600e81d5082610646f948879da6407c20b901490fb42449674875984e4dda004c0091f511006004840090e3002474b486f80123dda06cc00901b121960048aac8f6b00243da440f8012103a2d6c0090b59218600491ca90af00248a4485580124f3a017c009005d213e0048e3490970024657483f80124b5241cc009280d20de004939e906b00248e1418580120612417c0091d7120b60048d74905300245bb48258012493a411c00926fd2076004938e8df3002437c4819801231a240ac0091939090e00482428f67002452440e38012038a3d3c009209d00ee004803a8f1700248214773a21e1f22347cf7f0d2e3d9a31bc55526f116160a481bc8a871dcc313453d85ce057a295c615131112761c7846d0c6a18dc5a585b485b34e1465c41218a32048215ac0b314be06b41fb8542854f1854059828484270fe48974203806a4f9a090d3851a1d037e1c7829681bb183483e40758332070a039c2e5284d01c60048093297e00ec8218067873a217a015c73f034a04dc09d811121cd00a672b815a803b23346f840099096007400485f51145007600e802b0012080c2958dc50aa6019c7f882ff0b9208442fe85fb0cde231c5d88900803b00ac038801d00ce00240148f9f027a080c29591f9056901c600482030a5637142a980671fe20bfc41188190bea17f42fd8673105e20d45d8882c805720741018067003a00a409082030056151c10984d10012037c1f18577102d00ae109807500ce002417f82030052007409e802b238201c428685f5054d01c642b800880570074033800900ea00a409e821305fe080c0158073037e46bc7758071235901d610980090bfa01d4427820280eb002403386990cf6037406f862121b201d473c8fdc842722e400442038012084c2a9932710c100ae004801d005646fa0ffc37107250026004884a83eb104c29e40778a1e42c2004c07700121a3c4608860828f08bc5f94127a12a468203bc009024e037c2b9889700ee22ec46593bb117d049e45a8009112e049c28d90650ff61ea4689888e824f19cc41b882526aa1564414407780ce01dc03a807310c240dc3428cf706d6481a069c211274900b630887b28013019c8c581470012183c600802d03ea23a48fc8070805b17e4069801d0a96152405b8c548013051c2fc802903fe051c24785490a8e049c29485850a962fd4a2e801d005a0edc0158203005204e406f840900ee01cc8d791511dbe3c0c7808f071e0a3bbc0018f0b083200220ffc1ff028d01c603a807105b212746ff822f1c05127611882351e1907fe00e8029102a04dc01581ff091e037c2fc915105b246bc2978cd10aee29b20a3c067028e06fc41c41f5a31600740158c352371051e0a38871103a12743c5883f003a00a40c7813703ea1e9c16c41f5831e454c297854719a23ce445a88af113a222c1c5866b1d6e07d23d3c01d0052063c09b918b01a601d403887a710aa02dc30a86a717c608c462b485580ce00a40c7807500e621540c582cb06aa51bc2ff485580ce0374015934104be09fa3d3c18f01a6007435287a6907f00740c7918b01a6198430986a70f4f152405b82868f1700740338029093a462c0158c35040a184c353945d26820cc443a449d866e219216cc07500e23bdc6fe82331df505a67868e030462) (ReplayFast.packedGroup 6 0x447c42c814d03b6025c031837910aa061498944dd889a13724dcc50b05b10ad68678c51023e0ad24d1c09701260a12488c0251b61243e2cd8eb71eee2132418c37f07e916d62cd85b526921b0a168c2d104a61f6c19440a78692293200dc1410036029c499401b814e006c28c8831121e2cbc19a89b8921f20c400d851b0a26029c48789bd122226ec4d149bd96622cd44ddc547294d243e418801b0a36144c053890f1222268c454838b0cce3adc4df49a3866a26f2488c513066a26ea487cb31166a2cdc4548b2307162cb41098b329063006c28c8831014e2a2a418c01b014e144c2a78831294e2a32418c01b0a9e029c289851b1062243c454838b28ae2a4a487c513151920c65a18b3d1bc64d844188b448f430e3c1094309921e142c48840a7814e0c245ba40a78612006c28c92971346006c28983090cda151c053868d0ff21e643d094a70bde27b49f98aee8f4319b434687f30f7a1e84454838b227e4a6a053c9a30036144c0538547294e2ada053c9a30036144c33680a69347006c28d8309254122be19a89ac8b3b24ec28a89408613167418448938a36146456e4309926e006c28c8ab513ce006c28d85130cda153c184868d0ff21e64a5385ef27e62df2184c66d1576029e55e8ab7115e3ada00dc141014e006c9cc8a86814f268c053801b1f51029e05389a300360c22053c5f91346006c053830993c62a6415b8892814f006c0538a930d261fcc88787bd0b36456c89f8a8b03da0e2c9c28f66814f1a24184801b0c1e1a4c3fd87a9014e2a446898a8e9347006c5434609855a29d225bc66119710a9e1588a5080373a3400d866d0d161fe43cc89e727e617bc55f401b854e4a6c1538b751d1a1824336868b0fe60a9c00d87850d120c244d184b702762ad455b81250a523c9a304c2a70c122dd616e89368c13006c153866d0d161fcc3de913f0c120e2c454868906120cd473289a88c1319b434587f30f7a44fc1c588a90d120c2430442a79d1a2af449b801b0cda1a2c3f987bd227e0e2c42681ed0b36152c8878689061240641538ab3270a2ad49b086099cca2ada00dc1c71d1a24dc00d8b750cda1a2c3f987bd2032443c3048abd1ef6407a304c60915792dd6336868b0fe61ef455d90190d121fe436585ff1be22b0c5ba93ad15652dd6336868b0fe6443c7bd8b7516f60fb47944b75874621625acc335130d20bea0886328e8f04d4099884a803717e400d46cd846638d2053cc012026029c6be427590b220bc0a6401b80364a6c00d8fbf0e8e4d1c4a18adf0cda1a2c3f8878d0d120c2413a8aed0d9a40cc58146cd8c1e19b434587fb0f521c442c1832d0aa611ac5548207029a1a6c57c8acf0d9a10642098d7306fa3b4213ac94304ea2be23a3c01b1f7e19b434587f120921a24184874716b2183c7c98b0316ea33123a3c01b1f7e19b434587f10e8e2bb47b28e3316b1029e1f4808880373efc00d80a7177619b40e3833524fe4a5c34d82d9134a14a493e8b5c977719b434587f30f7a44fc1c581d59152071a053cb591f7e2eec00d8689061240cc336868b0fe6443c7bd832d03aa029c56e82d91599029e336868b0fe61ef48878f7b227e1fec3d491d30b06154c05341d595420b6454f40a7840e029c6898aca814f0e2c0ea80a703912eee00d866d0d161fcc3de913f0716497a00dcfbf00362eec3368335192626a40a5890c99271a2418481c7066a49fc94b8f2b0d360b645ae89a49777198c0e3854724fe4be43bc42dd866a243200dcfbf0cda1a2c3f887470fe6324c5dd8f7500360b727bac68b0ff2183c98c4f2b82be3242304c66d0d161fcc5dd910f0d1214dc794893b05b218247bd893897772eec56c4f298d120c247ba4c938cda1a2c3f987bd227e0e2c6498f2b0c110b7679482dd145a4cc44f24f2b8c1e404a649cfbf0a9e19b434587f120921a2418486091e5640dc649903f128140de3f8904915d616f46624c938296324c19e44b7934624dc25b8ab4a06714a493e8d7d0e91407e89f838b0cda497c55d8ab308da2ad280ccabd109a40564f381f1145d404e600865311413efe2f98abf0cda1a2c3fc87990b424fc44f34fa9866a267a7cfc893149a216c82b86269f2730042918d7c9eff0dc44034f7ba6a2166c9588f7783da0e2c1534bbba21e4d442cd92b1270a07b41c58ac9054e006c5dd4f7582be229a7b3c2a715113d964a182dd155137b66f68778893b145424e45858aa216126d9c0eb1b6532762608c9c81bb122c06e4eb5811a3ad262cc4a518b121164228021222e1a7c34d805100a64c220a2c06b0289276603789d89eb70bfc1b642db8cee0b6a41fc69b107d186e01b861a89bb03bc26e412d82ce04b22ecc28d0bb1086e118821a9ea70a2ca6a473981ea518a149c2930e713cfe1199242906f4e2c41b4f2ba82621d2794c32d12692d66866860980362ca2153c2a70c12297a4a7cf3f028125364a6850b0a32253a4a6c94d0a262d62774c60f18013b9601280b100c24c6a767d0ed1d734c643fc4065815e0192755c1ed26a13a5e1e586810946299c6764401880200ea73cc349154539962978bad114d39660c68d48856b0e2c15a4bbd831a372a5bbcac3065a2aba483cb771579240e4838c8112052eb60ae9413094e48c24bbc5251779248e4918bad0a3225da6e2cdc51cb2265272ec9f10a2a)) (q (ReplayFast.packedGroup 6 0xca212ac24f0a96029482286890b5209547d1835b096e25344ab859e896f184c08e839b075a20a41c4c6850c2632f41858c5505e90d6e12784b704ab029459485f90b52141c12780a5208a1a2401382550d0a152c185835b253d0956491859f071209521adc35b0f4e16542b688148b53029482286890d6616a43098747023b08642d58cbd061604723a3c5a903ef0294344861304c216cc1f383eb07c60c2c7dc8e69204a07dc65e8fd88b5316a4359c24f0a960294822866129361aca384c0eb1ead1ace16586930fe241243f9910f1a364dac66c45a9814a2ca225ec32d1565093e82280a5049d11a618582f6849f093c876411d823a4084140424f8fe61fc48879049252a49cc6599304814b17bc05240d984420bf2052c0a501b20ea412786131346410a127c0a5037e03641d4925f272602940df85a882db195c3a3944e81b343cc05284bd0c260a046ae8287015a1a240df85f9214a08f423c90450c3203643338537062e1a2c5bd816c81b3184c5a986610d0a1acc10c839b25ae0f4c1f1882905fa01f406c865d049e13c423446b38d0a19645e1903e8b5317e481b44bd814a06fc0c685f914c640da0b6c7f313ee443c0b6445d82824bcc4b940a58bde11741d49045014a0d542d48dc488bb117425e45a98c261c2414042f78cae194417b44bda08a02941aa86930fe6443c6e28613050e0a04079823d20424a442d584bd16f649dc0b6d36d13e9029605285ef208a05b435985a882db02941d4816d0cc2371430982810432195c328864b1686539a359c3a90bde0b2c9a08e490d661494a1082fd0c9a192c2e386a5163a133a359d30105fa19343258d2a814b17bc052845d82da3dec333868d0fe6443c309845d050208f49b68140814b17bc05245a9859635648528883076b1a145dd40a586da41140b685a90c260a048528d5d050e1a241da85370d0a12f432c82fd02ae212c05281c48b531a4c3f9910f1b8a3564975823d26da2ed21dac16d0bf21a4c3fc86cb076a184c143828101e642945bd8fcd13e10ed60b690451b8a0b2c7248b39210a2dea0b6c3b5208a05b43098c2f05020a1c11e8ad30b8e43b42cb87f3221e181493b416d9ef605b41dac3a91142195c10c864d0bde0ed482244bd87ce08620b6d0450cc205b425e8613185e0a042d486b3204216ac3e746b380fa304a25ec5f902da14a482290470cce33dc9b492eb1b8a3ddc3498d590fe61fe411e8ea10f0a443c3658851221212f44e58f67172d05b60b68613050217bc11e86b28e1308642d590208d671a4c3f987851f2505b682286b30bde411416a8dc506da1a4c1658d591c9202ec3fd823d0e1204ec9758f771d4221440018f231e123c640b680e904351ace1aa8dc4876b37149a086b3030d0e861da83a114e9064e2a393410e3e48c44638192985f184c1438355185e0db2825c54f004204d49845037a48a40da823c9611b892fb61668bec8aeb15d484384670c6540de0c690371cb1298e22e866913021a245318f31149140de0cf93ad206d4116814801a99430f8c65050438a9e08643a3930ea0831a2c3fd87a9272d40fe309884b015a0a1a81bca31065e2a7a819ca37065e2a920cfc19f147140a6344901f860e430a80cc93506622432809c33113c9400651b833713553f364f493ad13f13efe0a0876717693ea657290cf15fd30be3098661228e2b4c0e0836b043230bc9144f9382823a844288ae1219e2bea7bdcf770a324da27bbc921066e24324d6c9ad1eeb0cdc51c4f67866e0504a058a3c9ecb0cdc5184f358d0a197428082e700f9396e140873d01aa097a724d0a52779347e2ac823e9817144495c4bcf904a1112461c5d51185284e23c83f1087907ae0f5865c925b00c401985b083d707ac3c546ef925a1bba4f0c4790505015e02b90829327264c509809d13c127767ce8e49045e396a44bc897109927568488c0a9007200c9d849d393ba274c4ea89b913ad2d1e1fc92f48ee7448c3b993f28ecf51443b393f294e329c45a08675168d29c633b8679179d24b668f892d0a2629c2514c50f1452288c2848a1a9e630ac44564f2f890a4caa737c5511cdd1fa639e87e901ae3b420bed31b00b205f405a843b01ae4c3277cce871df132d62cb8cb497772eec1924c7f87d613225a6c62721f231fa418c83108752c965928b4c8fb71f6c9a14f2d8c1a121c795c3a328113ca61c792df0c5d0d8e0708362969316642e78d390b6d2c868bf908a8c43035406b86208e4b1c941a48b2116913916722900e9da30f341fa4e8d97ea0fd2732c5711cc929fe3378a7e9ccb22c4814450589fe0f74282446988d2038a71fc6810b5a17a271ad0a3113600dc9d54e339e623cbc7964de384663b826becdfd045e37fa695c4c90d4a171a65ccf8302c23cd2649c1eb10e217a25ddd42105e52df67ec81651e9d276e4f089db2666275a5bdcb7b23ca46c471f4b7b9f9a40047d04b759f82401c11a8e7e82ab2dd4119815496eb3c640b08f50968b0a34076823300ff0b04908807e968703540e24b3da24a213259bc041007e000a59ac0fd09292cc62ae8bb29497292c9d64b2f8a8e14d425193030cfa4cd41e98a6694eb212c414914294a31d9c34649bd9a5626f2485c54709a234bc85390f1121526fe3de910f227e4f2c41949bd89160c14963484f9b1216b4427418582e2) (q (ReplayFast.packedGroup 6 0x3ee07d87aa912716cc7df94448b3b224c2ce490b80724b2a479cc2723e20b4c19248b58b520472453c1bf0711212e100811c8e8f0e8c3a347cf890a0e8c53688a11e7251b4838843c8e8f415445045bb8c2a3ae21c4c38921da1fe40a085bb0ddf185498c43898dde43b43f890490ff21b2c3f9910f0f7a199c6e2830d07124bac2cd884d19ee43ac99f86ab0c0a189c07881b9039e1134431909a8e1743b43f987bd0282166c4268d490cce3a92377d0ed0ff61ea42dd870b0e8e37149689001134e1bba3a3d0ed0fe61ef42d98727a44621344d9470b8b76122c2a4860d21da1fcc4df92ea8ddf344c7ba46b395fe2b9458485151a2518b62f98885168642644798623215d160e28d85828b7b14bc48545bb8a1e16a60f68667129d167e32d88a08a1f143c0529299023a029455e850f823a143c99745619cb60a1a287c11d0ac20cd428789a9252a166c2a189aa8ac304742878ab7252a166c55c85438aca531a287c11d038e047494a86671d6e0e2c1c788a9252d12de4548cb52285028e0518c3922e111b60798c6107e911a697684d52495117651a8337135109b6119826c875b16bc5f64067894a019a038c05900e10e6e0d98d8c85eb396467b402b80b200aa136c44b248509560c78472849f30546af823519dd0476127811d04c243b43f987f90f7a443c365825504da0e6c0a0913f109a013c17a84af075a2b3456a90eb0ab2150c41943ada1da1fcc3de913f0716443c2cd87f90d963a3c584925f26662bca17ad0ed0fe61ef442687f120921fe4365910f0cce0bd44f48881159a2b540f7856121d64fdc355933f0372189c18790ca8737047412781bf04a909b608e826d049d0bd6a4b82f5275a2b7217acb09093a2b9212ad0ed0ff21b2c3f9910f0f7a09b40a0859b227e40a417a8255221e3a3c94642f59ab208f49fb814084db183c87687f92632050212ac9a506622a7a127c11d014a43b43fc86cb20522b3c1278255037e2c0c0a093ad1622183c5b2833d08f22be49b783f90e1509560528acf135e43b43f9910f02820cc45548d59047a2de4303424f814a2b3c87687f30f0a2b7c1278b0312fa2be4962857d08263142127c1bf014a26bc87687f3221e093c1988aa8849f26bc56f86671ab208f40a086050c7222d44a14193909a050208ec255023a43b43f987bd049e064c13682f506b627a217ac38921da1fec3d482f513e2292444e89ef13f2156448c851b19110e2687687f30f7a0d6c59c426d837e09b217ad0ed0fe61ef41ad426d814a04741278255032643b43f987bd0cce0cdc4c392231ef241641c58639115222844d4865b135615941368dc48327064c51c83ad1241064e0df8dc50a5e064a12ac24f014a095487687f30f7a0bd41adc86902810b66568838f15c109563338a3114660b6428c8920849f04740528a3b1fd2093c87687f30f3e37cc9a08acf15be05bc57c93af0281093e0df89f321da1fe4365835b159d047612a824f023a0e2459c89e913e2292444e8df113f227b4237807713dd0e26052824f04aa1174333838907351176518811d049e095487687f1209228e422e8dc5150a37c451a8d0b1459117608e824f04aa43b451c87fb0f521a2422e889d1be21bbc2de8c891481117651c8f77075b347c51b439b93e62b3c87687f90d9628ec7f4835b96060e6c6f9889d1621095612780a504aa27cc4f489f1093a27aa12ac0a5049e199c12a838906b50e6e158862c86b7029487687f30ff61ea43de866714660d6c52c85151a26295a1adc46d071e1b3c2dd4255977a095451d424f849e07da17ad0ed0fe61ef44f989eb13d2525c0a0424f823a093c0df82f50cce02941c48fe885eb06fc2978f770d120c1c0528e4f175a0bd47dc851314690bd61ad9444849f02940df90ed0fe61ef433382551476093c7b293691ef60b6212ad0ed0fe61ef47f48f79066e4da41c789a4849f488c4cb85ba823b047412782f51671093e33390ed0ff21e640528255049e0e269778140849f28f41278a2a84ab43b43fc8799161a2a4c127d3f30281047608e81f7837e2ce208ec0a503ee093c34481bf1fd217fc28390ed0fe604741c5890a849f07dc1278689060e0e240f88254871314bc7dc4255814a07dc0df824f04aa1a2418390ed0fe6199c08e8f7725d60e2c9a888a9288a504c297835b914e28d212ad0ed0fe604741c58f38849f02940df8fe883ef029412781f704aa0bd60c68a4885d70c1c1b64255849e02940fb818d1f7e2a120fbc9a70cce1a2c3f987bd03ee3fa49b4838f1eca488c6a289c4849f06fc34480a5060e199c7bd824f0a5209541f985b9050b08ac14e836c849f029409d8689060e3ee41278f2684ab36644e9424fa9920cdc9114219804608a20fbc68b0fe63fa408ec7bd071a16ec9118337147902962f7824f014a0954175811d07524e24821411d849e0bac3098255014a41143308689023a0d6c0fb8219220632f432c864b0b560c5c185846905ea055c810884b015a0a120fbc2eb0bf2029482283ad07360d6c8818829023a0954344838917921174287411d86b60bac30980a5208a1a240fb811c86b70bac127869b0c2619841be828683ef07dc175c255014a37b212ac24f0a960294822868904aa0ea42978ce1294e228487d830b0c9a195c32d903504321c9c1ad91cf05d636541b0435b8332) (ReplayFast.packedGroup 6 0x1ffe07a8ebc8e1b101c7ea470187a23f62375c1671e1d0c861e98fd084af391c01f80691f8e022c07e8fd7089a039406a84150e1211d48c3826104ce1dec2dc8fc50ffe030c12b8f8f06423f3a27ec26104e2099c7cc8c8b1f8911169178fc48767061c7c7439fa1ca444c13082671f320e166478fc484ef0f647e9424b87da3f6211bc4e91e9d082e2cd80b3293a11ac10541fd8cbe18aa0e8c28f0c5106b615881f1046d05de0b88c97223d02ae69388511d42475203dcc890d3e1a6c309807b02ee07ec2e182770f3a02ac22241778caa19443248653074a13f203dc6e10c2601ec14140ab87e205e203dc07b0d8a01f469480c680f702ac0c186130d3e170c2218651254a098421d81772102428c8b583f728661c04381870d00f644e437e817908960744230802f0dd60c6c0d8909a82ef05dc1258178830702cc2a886130cc2060c5d08039006e00941cf827514be41cc2c983850d36464c9844183830645fc4c985510166198431594a120c63b0c6d883b328b600dc4499308830702cc2a88a5d173a07f42e18a5f10b211540dd80e3223e09440c181ad174200dc1c2889297432e742e18e6e9127224c8c94b9d8aa202cc309866112fe1a9a52ec09913270e9452f48e5a45a1a9a408c251050513f633085c70d3a1972255c4fb09fa12ac8f846b78d6e2dea0e9c1d31fdd169696385a50b2a152c4088da117421a944728287177a241614d881891cb165496385a50a9620446d08905080e02ec2fc813b0a1e15e42fe83e11a4e0ed40018e331dfa3bec7838f0b1bfa3c14780808b1326239452e830b06d603b44ee82a51dfe030c3bd4905974217e409d850f0d4a17f41fa8d2701f203cc8408021004a0a1c4828409076a3bbc7198f0b173a3c125d0c5f90276143c06b846508c217f42368b651a4e38cc00183b5174229745d28efb04ce225a5cec53b1739368696385951c42152c56985a50276204428786a50c4a15e42fc82870bfa0fac1e98d27076a3c0c77d8f071e123c2c6fe8f0508a603b426a8da126c520462ca854b0d4a169496385f9121608042f994c1177a076c102805507ea11940bd47ef8aba1fbc679426986e6105c4088269014139264a182971291386e286850912811f6633487d922752de65bc8ef89487008ca2048838376038a1daca4313f50d561aa82cb076a220a622c1350f15290ea238a428e6343b43f9910f0f3e15641fc8c45225632fc19d863902de1cc41934bb58a2e2ed270bc1ed0239036632d864d01b137be6f48def045e37aa703c1fd03f600ea59bcb37241537ce5488a8b1a3e2a3208cc65d2122046442a4dd781ea4ce231dc28d045e3f8210bc6e90ec61b8c3af916f06e205444e883950b92189431d4049839a08bc024828d042d365680a8abc9b1b285c27e4d7580c601741434d5d9f36133a6a4c18d04b534ae32690e68c170804330860b1a563fcc8884d2b831a44424fbc9f725d9347e2848d0b8aba4fea65ac611255932263308cb4977314bc1164b7f890a2ee235dc9dd0d7646524eec44908261f424add1372242138422994b123fd24be10190909007234c401442393ba401a210c421084524964ad892f124927767768f6109aa3d7235bc6b716fe322411789dd09b6384a644ce3909b638425bfcf9d046a08cc7e446218c42072221fc167087e28860b28ee0925f0adc156892e94133f04803822f1fd5256e15882ad12b51ade64484db1e8a1adc70b41d39ce2074a4ebc3f50b2a118c9f146099e4239540b08f58854f0a9c4eb8a0905662882153c609054e2dfa5c0cb811bae059c0b18e1a943f509c13f4a039406052c50f4cb58c22414a644c9dd1f55182615b860893ff27fc0a58a0898ff19fc34c4065826a019262dc3f318fd22e632688b898ab18642b888b12059247e99d84ca92373f4c2298fda922f247c48b82b3123530e65f68bc9114130be29990d8982720641434c0b8c26429411380d517552fb630985ab03f6171a5e4c65725461e2a5e1c5cd23052ef66ba8baa97772cd41fa4bb59a2643448674b4da2c2038a23fc68b0ff21b2c5a6444188fe11024b9c1d912e51e1e42c814d07160fdc3c3420b8f86082c97a4bad9a8243446054b97856e0ab45204a3793de07c451b48398cb60b3416788c7099620e409b4b7980063a1c1388f1e96974fd44904a85805242fc0ad4a7586aa3d6a532c5cd18b1298e292883914b304d41d5944e9173195c32d88b894af29941c643b180ce20b41d8813509a128e6521832f156127de8c2838c93a7466c26449cb83ce0a02032c3b100c9271606b84891da126cea4281fe812f025c0498282934f094c9d34997815a412a4b9cdc90c65100e05883a7080504265f18c570212316a234c7c9101211a2441c355110520e65a58838929f439c703822c8f57029c00d470b8aa202bc955441f89121eaa0c1d31721e9029e45a870b07460e2438588b5014e216452f8893083d029e3858389116a029c3069061074648640d28f2c814f0e2438588b5014e198c34d8551037e060c35340a7871222d40df870b16464e4c0534923874610f2385c389116a1c2c2a88fa30b66447c0b8924d1216076c01d83a71cdd229e485886491270f9c1f688588e17229c1c4818d0b3a224c053c70b145a029c5424893914e16742f98389114e0634333868b0fe61ef40c988931491)))) (q (q (ReplayFast.packedGroup 6 0x1baa02ec39505863f4c2258273001e340468184e50af2070c27484ed1c8e02fc02e800f072a070c27680bf01920d9c6818d0104e613a413088d31f8e16e4a1b889289fb14bc09d44ed89ca15e41ca82c31fa6112c1398d011a0613a472380ef09da017683880bb198e3c3c208802100ba058423a8fd11e9e1dfc1b8815b22de134c1dd44ed9a063404139839509d2391c077836705863f4c225806f11a61a9c2aa8f9889d303cc83d91ba89cb003c0e2839585863f4c225806f04e6003c6808d03034a066c0d48f0f1f1e0e54723816102ce3d3c7ec84fd03921ba43578fd106e213a47ed81a900821a9c74884d309da139440385b900b6170446988ce8dd306cc7ed84e989d215c2357c3671c8e03bc6808d030d4e003c40084391f32427c2aac27b1f8e16e4a158fc489fb09cc0d28f0f072a391c0b38fd901de066c7c781a905863f4c225806f001e3404681858b1fb61a9c0d984fd1fa2017440084390172224c7e3827b233a39cc7e244fd84e6066c7c781a51e1e0e5472381671fb2162c7ed81b30af20104161808d1fa613f42aa8fd50a761aea2aacd0304e606a468086a7072a06940cd842d100616e227ec0ef0896489c8c382890826206427ccfd507ff11847ee439588f209ca161c27308f209cc2358d011a06391c1ca83ff1e1e1cfc8388615058613ce02c920085872df4990907100b2069439f82c30d790ffe723816707ba3f621cac2731a02340c1ca8f0f02ce1c021cac85d0e7d0dde723803f00c2134c1bc83771faa3f4ca4990a084e709cc7e88ebd001e0af4723803f072a063c1ff8fd916fa059c78791cf09e6134c30d83771faa47247e944f3872a003c1398fd1057a391c1ff8fd902ce3c3c5be91cf23e61a14269810b031e3af401f83d31fa647247ea8c9d0132340468184fb10ca15542089416897343f445343ff84e60ffa1dec10b19910e5600782731fa20af472383e71fb22df40b394591e1d0e1607594b7014109ce1398e471d7a3f1c1c2875f04e6391c7e38ebd072a0e1620c86e30f82444c13082671f320e147ee43959f8e391c20c804b0716022c8b7919d184616e411a84b91e1e017c1ca83bd1fa613e48e784f309d6464a27cc3dd16f90ef61b88708872b3c3c03480ff02162df41ee8fd306e2112c1de8c7b072a19d42d18d3c8973059c0b08fd91e9e0a941b88c7b072a134c2d9924d02b509ce1398ebc863f056c7a7427387e60f847ec8cbb1fa5095e20c89ce841311e475e400f801e08220d8d1e31835046620c93fd144d003e00786ae81a33f641398b7c801f03f47eb84d3001e3f4406880f91c8e51ec3699121226e31ec7e984f71e9e046454b8fcf1f1e51fc58e8f0e81a303e40078fd101fa3f5c72381b11fa603442748fd919761ffa068c4d3001e3f4407e8fd71c8e06c47e98c7b0eca46240228371100e0344327865b01ae035428088191d7a106437441b189ce13dc5be400f81fa3f5c007811588960f4c7e9400f89a6034407e8fd7001e04547ec84e709d23f4c7a781b107d2391c8d090950b162a5c7c78e93063e06ec76141b187d2034472381611e1e043c6644115801e034428381151c8e06c45be816705de47cc78741158a0e0344327865b022a0f54280411581a2193c32d82ef022a13dc44d41b1801e391c08cc4d301a2035c06a88191d7a30ac369913702323d3c54b8f8f1d260c7c0dd836082330344177811523e1003e26980d10cb2193c32d80fd1fae34046818fcf01ea3af407c8e471f8e0a3c0078fd904ae06c40da8f8f1e9e13dc7e9827318561b4c89084b926c60dbc7ea931d023210442aa427382ce309c78782cb23b1095e723803f0116034407292270b7207746c8400f9f9e3f1c14780f51d7a03e4723803f00d2022c26980d101ca139c2748fd31e9e06d400786f5244e05843b685b91e1e4d8c0ee810f10aa3f52068c7ff01f2391c1398fd9041203f47eb80d11fa2095c5be816719763c3c7e984f7239d095e12b80d51f8e03e427c8e4681a3095c06a8fc701f2391c06884f989fa4392278c4491fa9034612b80d1041203e472382731fb203f47eb8d011a062df40b38f0f239e042c27c84f106f621942aa4257841203f47eb841104ad11de6808d030d4d09ce1f980f51d7a03f47eb83dd1fa6082472384770aaa0ffc0f68fc701fa3f5c01f837104e6308c37486e322de1d7c384cc7b02a20e5433a92208dd3035c7e380fd1fae03943e082b113a21dfc8b7908b0abf134c63d42738daa462413987c08aab3f1c7cc889323c6444a23bc411041203d475e80fd1fae095e20a8fd50832505c7e8420981fa3f5c7ed82570af63f6410482a587ba3f4a104c0d501ae03f47eb8fdb10323af41528fd514be035406b88191d7a3f1c27e80d501ae03f47eb88191d7a03e4723803f00d23f1c2bd8fd9089a03943e086e30dd245bc8ce8763184611dc15482090abe31ec1ffc3e71fa10a9607e8fd71f8e035406b88191d7a03e4723844d06ea10541528f870dc61b7c8b7875926c615541ff42a581aa13f212bc0fd1fae3f6c22680f51d7a03e47238fc7007e1df47ea841504ae1c2415291868efb03e4723803f1f8e3f7407e8fd7089a03945ce8475230e1df42dc91890f8209841338384973b03f47eb80d714bf104420c80151fa129761f58fd0932711d420880149127391c2dc94db1f31) (q (ReplayFast.packedGroup 6 0x3f6405f8579000a50c428e8f4f09a6473a08ac3d31fa60284002800f022a1dfc8ce81ab1faa0d7475e8c2b07b50d76214873c822b0f4c7e9835d072a09cc7ec844b00c2028405f8579000a10bc72380ef022a0ddc23a8ebd1faa104461583b70db21d542e1850f0a4213542aa4395814236b21bbc0bf0af203bc08a83d108e906ae1398fd922de06ac9b1435d84e60284007835d06f2019c7ea8c611d7a10541a383eb1c8d0d762578fd301420014007835d07d6391c1bb877f233a30ac75e83a30e790dde07782731fb2112c05f8579022a11d475e84110c150d7626084af1fa609cc7ec844b017e15e400284d30a3a1e543cb91210efe4d8c7ea926108be4c7437384111d7a03ac23a4347800a30ac36a91891fba0e7c7e34115814203dc7eb800f0e7a02fc2bc80ef022909ce05f80a109f9069e05080bf0af2001409c947b247e1f42050c0a1034a3af208ac411085213c423a40a192d2391c01f80a11fa2063c05f8005033206fc7c781151e9e473c26981a71fae0ddc0ff8411082a13ca0d3c0e700d215e4002858d20ce3f6c7ea80d1073614ec7e982891056115c40a4115800a06bc08a858d0b263f6c7ec8e950dfe44a40bf853b20ce3f5208ace4701ce01a40458fd704e604540d342739c8e00143698c2a834f06bc0029137019e1dbc39a8da305120d1c16a830d06ba3f3a050c0a101ce186a050c18f017e15e40508fd9034e0fbc1ef8fd71fa6112c08c41a7831e00147238b690b263f5a050c0a11e9e063c0d384110832105c7eb93cd1fa9069e0258005001e07fc3dc8e468143069c26b8fdb03323e3c05f81bf0096063c002827301421b7c06792371b4509ce20c858d1fad069e05f804b031e09cc3b486e5034e02847e98411082e1c32139c005212a2a5c0cc8f8e834f4df45e58fd7024f16347ed40bf9a02340c09380bf0842069a0ffcc2b01ce2d9a0d3c3cf031e049c05f8455000a003c24a81a71d7a0fc47238fc7072a1f320d3c127017e11540d341ab89a609ca05fc127017e092a0d3c059086a06ac23b40bf801e069c3dc8e471faa049c00283d91fa602fc75e80d109a613548438fda817f069402c80bf20fe069e7ea8127000a3d3c1f683d907e23f647e98e4709b603449b18ebd0ed2425454b80111f1d049e05f81ff1fa20184a558f4f1fae049c7ec81ff1fa20ef47e984db07d6069c72343d1882a3af21dec32103ff25a40078fd71c8e07fc0e24139801e104420c873d1d79049e7eb80bf000a003c2728fd100c20fa41e88e471fa60ef435c813920fe3f6c07f8f4f09c2049c8ff43bd9fae391c0778fd3000a063c0d28ebd007e30ac36986d5231202846db84111faa0ef47a7895b282e3f6a272c4e50c3725a472344e5817e04ec0ffc005031e06940ff43cf817e04ea0ffcb691d79069e00291a1212a2a5c58e8f8e817f07fc7ec80bf1fae12bc0d383cf1fa21abc7e9827309ca186c75e46af800a0f84723947b0dba1d8c35789dd1faa0dfc2ed8fdc8c3707fc1e78fd1034e3f6405f8fd7095e001430d8fd307c2391ca3d86d90eaa1474357c57b1fb6118c2b7461b879e07fc05f83b907ea069484243cf834e07fc7ec80bf1fae12bc1d1839907d60f4c7238fd3079e182e139800518561b643aa80d10a3a3f542bd8555a63a3f6a0d3c0bf000a134c59181a71fa613b492f83eb0732391c39f8ebd01a213ce2068fd489db003c0e244e598f6012c20c89b2834f2c8c7eb84af000a003c1f083d31c8e3f4492f804528f6101c39e86d51faa221c3a681a6898b10f435e91ba84e7136c8e78f4e83ff02fc7eb84af001e13147e88273082207fc1edc7f71c8d07fe002804528f61b543a681ff054909ce2628fd1017e3f5c257800507ba3f4c1b883db085e391c022827328f510be00787f687b713147e88419079f1cfc75e4393a8f6104c1b98273a38a1b5205fc3e3017e3f541348fd106e612bc00284d326c206ac75e804b082e0e4c3ad876122421b749b18c2b1fa60f6c7234269800a15c44bd8fda817f4f3405f8276834f0dcc1c940c991621eac58a40bf817e340c064842f18090346a478c2a81933f640028fd110be128c9348b1d239e3f6c7c78f4f09ae3a145e540bf882212bc00283ef098a391c7e8804507ae3f4c0ff87610dba482c02ec0ed1f8d00160648e4704e62df47ec81671e1e47cc085805d1fae003c002848101a202fc04a819911d2062a05fcfc70192391c1398b7d00ba3f5c0028481001e034437c8fc5051616347ed85791fb2059c78791cf09a602fc75e80e700d23e3c1cd8fd50c363cba068c05d1fae00142c68fdb090a15e47e380c91c8e09cc5be8fd902ce3c3c8e784d323e6042c05f8ebd01ce01a47e78b6119ba0a3c0684005801e01747eb80bf1d7a032472382731fb2059c7878fc7038a063c0cc8f8f034e3f3c0028fc5130a3f720d3c0c91c8e09cc7ec81671e1e003c5be81c503323e3c0d3818f0392473c8f9810b017e3af401f80e700ba3f5c1ac88571faa41ac7ed83cf04d22dcc7e840d181a2101c7c7839b1fa90e56130826704e23f143058f98858704ec09b8111099102fe05f81a51e1e032472381671fb209ce02e83ed1fad032602e83f11fad02fe02e8fd7001e11e472381c50b263f645be816709e63c3a02ec27300ba11e4723405d80ba0e54139800f038a163c2a48fd90e7a) (ReplayFast.packedGroup 6 0x1d8c23a8411082a2b4c75e405d80e248c47ec8f0f000a003c0e1815f28424d0486c8f8f1a4e0c2420281751299014602684d3005200647ea80711e1e001400794210d7207147c78fdb0a76244c2978254809b134c01480191faa01c47878005031e0134723804100a20174a108f8f04d2162c2c98fdb1fae06cc29d80ef24dd0146269802900a200840ad40519fa63f6426a8fdb009a134c134818f005201c46808d030a9616340af815b002e0fd445c80371d7a247c39c837d08720eda026c4d3010e00a67e9800f1e9e00a402684e109b63f6c7ec86b9031e11e475e83ef002d01367a780191faa3f4c9b180711e1e0404002800f0ed242548ff8a9728fe3f6c7c78fcf012a1ecc7ee40299e9e3f4c00c8fd500e23c3c0028e47008201340149362809b3d3c7e984d309c2136c7ed8fd90b164f6c7ee40298ed21db484a86dd02d6422200cc02907da00a47eb82a5000a01347e880191c8e51ec8ce80ef00d2014401480bf1e9e50847c7808d019606cc04d40cb88960264007917305120ffc07140bf8052014402e8005009a3f4400c8e4728f61b4c89b91ff013709347ed405d80e23c3c07f8101063d01460268fd1000a0144369947b0032391a028c4d3009a3f440149121226e31ec7e984e7022a3f6a00cc209009a3f44014805109a6006402e8fd307de3f5c00b80eb083231ec225818f22de1dfc92e908480bb00641ef80288033014404d804d1fa200a40028e4701ce01742738fdb022a425400c405d9c8e134c0268fd1005201c478780051fa62cdc3699121226e2a0c065891b211208da028c0710052013478780511f1e064400b83ef01ed01460268fd1005201c4787800528423d3c080824d1fb6017405f8fd31236014205fc3d70051017601494211e9e09347ed80711e1e04040268fd1000a3f5c152844b00a347fc27087070eda2a0a026c3e70053017405f802907aa3f42014c029031e01740898f8f024e3f6c0388f0f0206013475e8fd9000a254c08886f6805302fc0268ebd00ba01440938fdb1fb201c47878005001e02dc21284291fae3f442bd84b3025a14742698029210904b60388f0f0f2a044689b8be9025902fe0268ebd00ba01440938fdb1fb201c4787800f1fa6135405f80b7082210942148fd71fa231eca42932c817f049c7ed8fd91fa601740388f0f02263e3c0818005031e02fc52e405d824e3f6c1fb8e4700ba0442096c1311e9d049e9e9804d1d7a10b42158476822704b47ed8113031e061c01b88428227049c7eb8fd9009a3af40968fdb08be1b9c7e880711e1e00140898f4f0202254c37b912126fa428c7e94113825a3f6c22f8099001e044c4cd91f1059623a43f5412d809a3af40cd812f009a3af41fb81271fae04b47ec857b0aa601c478780f3085210ac7e8944b096616544e3412f824e3f5c0268ebd031e0fdc09680f3085646ec30a8476825b391c0778110824f01343628ebc809b04bc72380051fb2428c7e98c2b0db21d5436a874d0da644841fb81271fb601c4787812d20ce49a47e884d309660dc491e851f0fb20132097c3f1025b01c47878197002d049e72380e702233f647ea80711e1e391c0208005024e3f5c2bd844d24161b4c36e91210ec611d420884f902223f640938fd70af6391c226800500e23c3c020920b0dba1d8c4c9412780e23c3c7238041000a049c90586d32242419c7ec811182223f42093cd011a061082088cbcb080e3f4a023d48f2415005e7e380471c8e005c0888063000a170c3e6826104ce1112088c111008f0fac00bcfd71fa2289c37186fb22de00140388f0f008e005c7ec812b00e23c3c08081031e9e3e3c66694210abe3f4a00bca270dc61bec07584b312a6005c12b411580e23c3c00284d309d6053c7a741119c8e3e640028fc70b7229a207bc0711e1e3e3c0c88e4701ce00147e88b69025a092c7eb40bf97964f1c4a9402987a60f7401440a1a8f648fc4ee402980e23c3c0148f4f02023f447eb8fd9000a0f84723947b0daa0c4c0974029810e3f447eb8579000a34046818e4728f61b743b189dd1faa0dfc2ef85d5005101c605f80a101ee3f440388f4f021604447eb8139024e2664723834702290446088827680e304447e98071021b0f647eb4071885e391c038810d1f1e04447e980f71fa200146808d0328f61b4c7ee91370bca134c54b407181ee3f4413980a1017e003c6808d03034e3f6c2c685891fae04e44b48e47068e3af4932873d1fba234c43893dd13a601c20d3cb1d1f1e09cc7ec80bf0af2001400784d71d2a1c1c84a87570db2147425783db014200146158115a97e3af2088c0f704e63f6405080bf0af2001408a84af0a8e132408881a71e9e136ca188795226e2a5c1d941a7817e045407b81279152473a08ac115001e02fc13980f7077212143fb83f4822b003c050873d1d7a04547eb83b9017e049c7a781a70b1a246a093c1151fae09cc7ec80f71fa2028405f80051332391c61586d322422f2c09341a7814209cc7ec80f71fa202fc2bc800509b62a0c3b490950eaa2a5c2908f8f0a1e043491a411584e63f6407b8fd1014202fc2bc800f089604e407581a708ea391c3bf87b922de4df47a740f784e604547eb83e51c8e028407b8ebd07a63f4c0308fd9000a30ac36986d9226e1d540d584af027e042c0868f4f1f1e136c54b41ab84e6))) (q (ReplayFast.packedGroup 6 0x18144ab904d047a4dd455342b5957617f458482b51cf625bc7ca8a91154e0b2c0a0936b221e1f7c1b48628856b203436585fd16122aec5d38628833f26b40c6819e854b2a9c1b3868d0fe241243fc86cb1612098444a8899160a4bb47ca81b9069622b431393e125e6050213bcb05154e4a249a981ed0d1209cc0b885b30d9d09ce0a0859b161609a670b929c84ab095456642678946298a12ac59b13e20adc31487df221e180c126c3f915ed082e62a8bb709860d5462a91f327bd075e4928916825304ac9454123871a1ef43ef87bb20923e5414b92ed1cf65004314411384220a1400240bf81ce366c74d40aba466063451c40a184aa252409180bf129602844a180ab022604a205fc919024609544a481d7049a25042fd8943017e11ac105424d83ae048c12a8949049a24e423780bf04cd09360918b2303ad082e40b85530499075e133891904aa25242fa8945184a2eca094c0a11286095409489488247048c4a180a1129624ec0558939071e09544a48919041617d44a2866f071a082497487bb12661aac3b8882703ae24da105c123128602844a5893b015624e41c782551292250423782970415048e2fd894b04aa252448c814125e6048a133c5fb128502ae1338943015609544a4814104d2248430a93190256203480c82dd0d3624dc9858a75128224cc9df893e84d309544a493911231099e2fd80ab882209544a4894b014202ac4a142558bfa252c05085f9128509362fa8bb31289092e1c78599071a2ea43de8468817f18942d980bf128222a41c585f51c92251205fc93f0ab2513410540a18d120504050859b017e4a740f68ecf0c2a047211bc265028105262a481488143252c49b81410b361eac87687f30fe2443c82480a0817f252c33380bf1241082e2fa894484132ebc69c838c83af0cfc1a08141126a32cc4994129927225049d687e10fea44ec091c5ef1289044e0918113014a19842a388a90b8a451c80c4123904224f433583a9024630e448c8f311241048e49e866b127225049c9904082070ea42a38ce10a5e017c16140ab927218442f783a5128a19a408180ab08fe0502055c9390bde251433481030d161fcc88787850b661a2440f881b0a9a154449f893b121a126c8678c510252048c2d1921b028202ac89183fd03ae4eca081c1030a0e0e942f7861127261524242907d08f220c2081c5ef128a141c591859d0a92121408186d083574fcca02863c834f1974414939c832f0b2c45d41759d8e49a4319416b8d0a293a0a7c66114f104e6a2289e282630ed466d412f9696250a096cbe329723052095c5510c2a082a093c1ed112d0486a0993d9243104562888d0a8227153ca53410d824a2a2a07bca8d0aca2a3a079ca99042227e2068d0ed0fe241240688aaf15fe4134a2f833f1612043456140d1828203dc068898101e503de57f811301ee4c1c00d82cb21da085457987f120921fcc887869b0cc222cc9b592a9162e060c2d38ec921a6381c05241138226152c4da866701a22b9457f92cd1291044e07b869b037e19847e58cf6822309441ab83268207154c2ca40f781ee2c2458880d115ca1a24086804d12921464090869315aa1fcc3c2879f0205043657f866701a22b944a491dd037e3a22081c94915fe3ea404d84de81ef034457285150af203ce34987fb0f521aca068c0d101ee03cc5848ad502824a343988afe81ef040c588854f01ee529c579410381e62c2407b8af31292146c34987fb0f5215fc2a9925f12ee0e2c8a58b1681ef03cc584863715fd03ce0798e5701ee2c44454838b0cce040675b814081ef26ec72b80f395fe034433380f31622435c3d580f716ee0474755814081ef1fcc3de869b059612dc10a8af281e7435c3f9910f01a2050465791230bde2c5a068c0d101e501de335807718ea11ac1fb90b481e715343318cf702924a32068d0ed0fe6443c3de866702820344588884d121e4ffa068cb6f03060bd2065c553256503061088004817f050497789188143343c4ab8605067624d411e8d548137126c15a40878cd229442e8407197e213ea02ec0ad0505014673682331ff901361009307008e0134028830b1f4d014615982b113cd01360239307040235841858fa7056e28ba023d3071b2a011c15b8d60808f45a499f9306805327b40f88a34803315242a5850e802f38947c482331f19003e36781f1148e4ffa002c00f064200a47ec80711e1e005c7238041001e00647ea800509660e4c086402987ba003a00bc3e1001f005c1f88e4700e23c3c0208047031e003c00c8fd51fa60dd400280d101823af4189819b1f1e040c0954017808e063c00b8ebd1fae00a402880ef0099014600c8fd5001e3f4c9b1876d0dba011c0c780171d7a00a40388f0f000a2814026c1311c8d011e0078fd300323f540388f0f000a01347eb8051210a391c02080ef008d01460268fd7001e3f4c00c8fd51a02340c2bc805100ba3af4075841520ed017607984e9086e3df2028c04d1fae00647ea8fd3089e021c723404d805213b42c9858d0b223f6c02680191faa01c4787815f184e33447c7853b08e50136276859300523404681805d09da1634038859318fe16447878cd119ba43cc693400f801e01340e28051009a134c0148d011a06057c02ec8b900b9021e00c8fd500e23c3c002804101de02849058fd10dba) (q (ReplayFast.packedGroup 6 0x11a60b38154821b24cc086899e88ab28ac1a48a2c888b02d437080b6887f19f486c865f20de12aa21ccf111bfe3c6478b8f151e3605942bd8ee10d76309c29d8ef0886f39340b1815f1c2503de2fe80f6885b05940b38ede884303145bd40f781ee1084216443587c20d2c25488430955108633e90d90cbe17d42fd8b0d086a1614555832f147a52848318791084110d62fa90d903ea2b842fd8b0d162e028456884350a2e10ba21ad3850f624e5c217c1bf033d10b607b85f515dd10ae0148aec88533c5c0018f1318963c42210c0b31c6a2f421f4d38b10790e4623c886d050d045e01a8021217e20fa07bc5fd022e03da0fac67d03e90b6e5a38140822f045c0a04285850e0154578427387a6226a08bc0cb06d6045a0facf3b09460e440d3c3d30779045e2e48619034e43640dd81bf022e3fb4804822f04663f0c8f38e80822f09342d080a10a2e07d48f8811723e623cc1c88aa115160d2416d41f5849a145c2e4861904e62a2c1088f55151608442e4861902c605940fa87f71e3909ce33e84a327bd07d62e486191516084472841a78cfa028486c865f12be08a41158023006200d401c81e501aa03841e0908123e2069c251813d0253376c089ce231d02058c70640f78196436454682110b9203dc38981e30b020c8c73c93a481ef436454682110bf62bb407b869b04e639e468340f78bfa2bcc86c8a8d035a28d432f94a1159217f4579859921b22a3452581bf0251032e2fe90d9019603dc2fd8a9281ef436406589e30842032c86c83e9216e03dc5d940cb81420fa481890b721b2032c08989ec8197108421483e90b320a1434c864d206243640a5811303ea27ac24c850d1e52347c4f88793019627a20fad0e713d207d44f7442987d21a6485b90d90bf627cc57680c10296257c66a8f6e88430fa481890d908422a62212d24d1b4d108608989f8880b17f44fc43fd86622d521f4c3e907fa1a64326903121b22a545708d2f0a8e0e2c2fd8b0d1942154c423814087d340c42028ad1049a0fa42ae86990cca17f46a68b16880b40c41fe8ae11a561a621fed031216e2bbc86c9031152a0ff44d88a95014243142b28afa87fb126414281bf049a15746a087830f1a42f40504285a0620a141fe840515c210840df8d1f04991086142903110a210161429031023e1a643268a3f140e093457d8ad126e205021fec28507d340c485b8aee850b0a141fe90b707d22b621ffc21125a50fa62fd82850d32047c32690b7147e13341c58aed1d2227da142c3e90d32047c326903121b20ffc51f8a07099a0e2c1428005042217f44fc819f0aba4f044fb880d0bf61b2c9d68a1087ff0ff41f490d920620a14002821113d50ff61f4869907fa0284286814b19aa3daa1fec3fd037e42dc4d4812501410ff61f490b707fa27b410890d90bf62bb4002820912be12cc81543fd87d242dc86c824d0a1202840a588a287d317f434c811f0cca193485b90d915320fa451f8a07049a2a247488d4c87d30fa485b90d9133e06fc6f943e9a1b2043405043e59c3e39fc2708e7687bf459c0a0439fa72623041ef839f0a0e151c87d8cfa873f141c1cf81030142144c0df92fa87bf0f7c4a1851315d90f7e0a083e504c223049c9854707be166c3d582d50a0e199c876933f21d61fcc3f8904d0f7a443c2da81b906d20a4c30243e587be099451a8513125224aa1efd3930d120c844609457071616f2087c0350266043c3ed43db86962444840431b87a20f6c18d823302ce288218dce01063638ac26d8e0e87b718240aa831b1c590f461e891cd1cbd0f464778154818b05a421f83d102c603120b4c1691afa08d41198ef687af3bc46fd82331de50f5600b8e29045e389a00ec86b02ca00721e8c43f23990f3e0cc813a877b128c53343b3833e14441d8c46f0fdd0e9662380f101d237d2161c2c309a10e7e70280a487370adc99f439593d604944c343938a62151c4fb944d16a20e2c23583b9094107d624f8565289a4bb440487bd0f3e07d41c643778cc618aa1aec12517690d5e9248a1e86ab153c1d842f78c960bda1a5c3eb142505fe0d7817e868f2cfc538432181a22c7a18fc5af19250c4e30689bc8613110c5e742f78c860bda152c5251d2d09de021856b0c7509ce34d9093018d067e1268b0b02522c2412a819f054a2c143348309160609cc13b92d1028216742dd868a861304a42fc8b0885ff16847cb42a582522c242f5824d1616095487687f9033e2c0c13986ef0281093609485fd161104a60a0819f054a2c0c2cd81290f021e6c3659319227e18547478acc82530954126830916160bfc86c8507054a2c0c3c48129159a30bc7568add26522baa094c255033e09341848b0b14ea0a940948b0286130a94581819f04aa1a2413982dd8c2a3b3a152c5ef054a17ec58542a5960a09343128255033e19a47509365054909364f882dd161609345818a910ece17bc58242dd849a17ec58141238412048a15ac59b1c362ea2126c255014e2c2c548819f0bea27c458293f30ee61f243de910f1a8a4db40f6823d049a1b845664255856a2c0c0a082dd16120c2412a8aba856b2aec16e8b09056a2c144f882b7267e17b4585409b8f0a1e7c04d430995760b74584819f028222bc0c1812b16050b7615a85f316090ad615a8b0b00360ad458590ed0fe6443c55d81410b42) (ReplayFast.packedGroup 6 0x3e0a069c14b13c500a632f85fb00525284524858513e502761008eeb1e12052c09c40298d3a1c3c42283eb01f64202003c00713da005e00380290bfa43644f48017049a278c4fc846f0ce642cc2ac89ee802f06fc00b4029800e005c2fe85fb037e005c86c89f313f209340a0867d0142197c0fa89eb086a145c132870f2942273200bc0cb21b2278c0508987002e17d42fd89f513e61664014813b13d60e54378809d13d2034c12685171c120dac84c8b4304562c3c7758c271dea20640ca800281a717f44fc85490a5608dc4e6409d9e52126c4f740298bfa27e42fd85f513ea43645978b23049a27a42378b2313d227cc2cc82db13dd005e065867d130e43644f185f50bf60f844fa89f3041e19dc2cc836b020e12ac2808553092e196c19289ef21922792003c5f50052436407b80070bf6005c5468211013a49340ae92490f8e034c0508469086d034e01490d901ee001c2fd8017151a084404e924d02ba49243e38dff1e323b84051c165014102760f68079151a08443958aec8053001c5774017800e2bbc86c80f70052290c1148007002e028c2fd80a102be2a345648aed0422027406980e51bd605043b98417041103964b4802881a701e411a8b7b02ca3d3204ec72b11fa3e82014d0d901ee001c00b80a30bf602840af8aef151a26a45648aed042202740928ad901a600a4079842d02c23d1a069d0d906ae0a1c21086a507d6134204ec9a90006027451a835702d20fac1f883e10851028e2fd800721b20394926815d0402185413080f70f8e08b448581ed002e034c20891e70506076c10283a70806271484c8b4307fe15bc437800307ae0b4c05183651c15014e09d8053129d03ce5468aef146a494457640e5802e179c00380f708b9034e3898229249208ac1ab8023006a0354050815d210209ac51a401781ee43642fd80170e2608a4924822b00460354222401788f203dc00b81ed0f8e4934485805b040a07740ef8dd70196001c86c80f70cbe08b4256869507fe1bc432e401788f2001c07b8017018a034c1168059129d034e07b813b0039031686c815e802f001c86c815f01ee2b4c23c800701ee005c00ecb7b018a028200bc5cd0fd1001e0698007164603cc39f90d9019619f400384a301ee034c07983bd07a64cd40d0869f0d4a2c8c2e683c70812290c11483d907c217ec3e384af0cbe1a241b591f316f60a1c282906f01ca044400e8017146207c45674017802e045c7088e3b1c7a38bc39b8e36822f05947a082331e89044628f812f0f2a1d5400b91370db22a5c7088c2b1d4503ce25185fb0cfa436467683d307d6045c44d400f80da0a52003c11101ee04ec06985fb0cfa4364106800701e611e41f583f107c2479c84180f9095614040118229035a15b41ed8ff71c66003c130842904222a22007c13b0bfa003a079c0f70222371407b811101a603ca051c00304c21bc4208852b15e200f41698dff1c0637e410880e901450b4e87283d102aa05946f140f3a1b2032c2fd813b022e062c0b4924907ae0984106800706d617f41b380f284e70f4421c82331c1903ce05080f306222e020b4c1690e2608a411583570dc2008c5d8420da3e2041c08b4007800e37120d6d085168608ac0b440078cfa001c28090d9095604eca3681ad08f20fac1f8834b136238cc1fe41ad8cfa4364255813b035a05a4389822b06ae41ac37080d508d906b633e90d9095612a42fd85fd035a53041fa84590b1a2cd20d6c67d0a02194c30a930b1b1a10fa003d0d9019617ec09d911506d617f41f083d307b20f141e381ad24920f5c003820500b6032c09d800306d643640ca89151382270c1a48b80800f076c30c8db10546206400382d2835b1bc432f81690e2608a411584ef004603545a184452566428c1ab8e3316f2296a08bc035249a08a40b44111819603dc09d80d30bf619f432f81ad041a09cc1e983d9078a0f1c1b5938b022e061c0888819000e101c169ce3315a109ce06585fb06d619f486c865f271609ca106c0cb06d6032c2fd820121b2064409d867d0cbe4e2c0b483e104e506b607b813b01a617ec2fe81ad041909ce25481171136196c38f8324841b032c1b5820c841f309c610420d819617ec10090d9032219f41068325184e05a41f08c20841b196c169889b07c205a2007c00f041a08449af420d84023bdc5ad82b11e19003e1008a41146628ac51d8bb3042208242a98f191dee0e3c00792b3146106b606580a1061a04ec86c836704c20644079c1410c323cdc78e8211041a083c0798a8b1526145c3378bb325d2067c355855303724acc1a98a890e9e0e3c8be874b2629064638981e3084d034e2fd85fd01ee436408f819119da21440868e8922aa08442cc81ad299209cc18680d325a62ebc5d9820906a207bc3e487ad221e1f843138629089a0ae48ea932527ee3a3c30a8881213509ce05090d9021a09cc092928684e726841a480d2832317ec07b90d907160644428810d041245520c8d0d90cfa0f4c1f183eb01ee17ec139811f0cbe12bc2518b2323d2367428086a50d3e52b4613939d08e62dec0c881670141064656983d5050e37bc0c8922288e703dc5bd865f0d1211cc71c8e3d1c7638949b18765231236cc5698de888e7059c28f87550db22814072906e84e7047c0f6924d07fe128c1398cec87ff214408683ff22a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc44b3400d88b20034004924d1b4e001c26990d90042000c2fe815f17ea08ac1ec83e501420554014400d800e134c86c8021000617f40af8bf504560f6435b802880130074006800709a63eb409a90830012000c2b880f68097014c746822a801b436400683eb0012001c26980030bea08ac070856f01ed00361f5800921b2001c269815f00520f4c35b4009803a153c004800d0b861322006c009003a194c2e08bf8801307b400e854f0cbe080448590fd001246347d68653188a518446981db23ce00842068f4304c2000c00384d30bea012c1dc80c507b20f34223800d06ca2c5433a8b48801b00747d690d90196001c269815f095e00a402b809d001a39f47f38233200900360c780eb18360dac0cc82570dbe313c00683730ede400c1468fe2813b3afc6fb82331d95015e73a8fdf04663ffa025c01d231a194c19e8261000600841fa8bf51e8600747d690d90196001c269815f031e0dac0cc9269106a2cd40e98c4f088e3a4481e804b1d62136c76c404b9c3a108c074828f23f6462404f804b007e39d2004c0cb21fa242c100924d003a436400384d30a9e057c32f8063040a076c0ee81df0d2a0fac1e981170012234c8b69308803b007402b847900aa17ec57883eb0585015e00e80cb000600a400384d321b2015c03185c30f8e4934102815d03b607642fa83d30bfa02740c580a106d62e0430c831b154e14440aa8e80813b061c8544057800e134c0108003178617d42fe9099079a2eea00ec01d000604e407b40538cbe178404e401d800e134c2b8800380ae1a9400e85fb21b2001c269800302be11e42a3854b027617d401483e1050e014c050401da3ce000e00180570a8e152c34f85f5000e134c06590d90cbe007411481e303ca080c34a865c803b436400384d302be04ec00e80288007032c02b85470a9617d40108029000e134c86c80b50b2249240f6813b0d3e197c34a85fb125e242c100924d21fa530401d826102ba204c02d83f5169e0ffc0018e3304e6439470640b58a8e161c2fd890b298203141fa40578bf602d402b80a0816b06fc86c800709a6057c2fa802912d2173452187c704521adc062949080af032c1b590d9000e134c0af85f50cbe015c1bf807d013a02d406283cd0902165205ac029004a242c8418420813b08ac070939480af07040df90d9000e134c0af85f5004200a402b8479267202dc10c86b680af02d486c80cb06d606fc00384d302be17d4010802906ae02ec2658f33013a125c32d871f00ae32846c883251702154c0ed831b02822a7c5558ea7154902ee2fa90d9016a0d5c0df800709a6057c010802901e62d9435b80790176186406e8a9315122a541258a8a81bb052c06e885104223d52079d0d901960dac1f4800709a6057c2fa80211216479ca60811707ea17f44c487a704f2186415140dd9dc608bc77040bba29e0434428915504221caa05ac1bf21b2001c269815f0bea008401480bb04020274029c20100a6453c086885122aa052c108872b02ce3d1a04ed0d9000e134c0af85f500523ccc02b8ca10aee1084070822a80a751140a5805300060274771850d04e228ca010c029000e134c86c80a101e600842a4811102be05a40df80b508f2015ca2580dd0bf617d495984850aa6131430c837f01f6488ca2290c524e103ee07d914f02c63d2a05ac1690196028486c800709a600840af836b1702070401480f302221084a1381bf0bea06441148455004602d4135416981e600840b487cf027505a60df8021800e134c2b8802080a753240f891548043197c02985510c5605a423c896926120084841416981e617ec10080f7800e02840cf85110052134c7488b7480a7001c050819f0a2203cc01490d901ee290c3df8053168608945bd40f781ee04e600380a1033e144401484d321b22d0c8f390831d22468c50440f7800e134c86c815f045a03da079c00709a6436409c81690aa215340ca80f302be03de09d80070142067c28884d321b23a4465c80f681e705a430a80f2832b04e4364800682d3001c0508139033e1444269852b1d2215c46ef41398c2a15249858485000e134c06585950aee0dac22f807c822f1c3c37984db0e0904462fd820081f73c247d894c905623a2207bc4d30ae239fc7048e1f12f6052c08640f388f217ec14240e5a84e0a02069c50d0a222b72062c5f5172100a60698007014200a4288824d0bea27d42fd89f313de15941c984048053031407280d301e600a42e6800709a64364a0980a113c6052c1ef840d0d1d03ce6a886532281031606280070196034c05080f3029627bc24f80e5195235444f490d906d63dcc33c80290bf617d44f989f50b3203dc1c58ad306ae3d4416b89de81ef3ccc8c190990bfa102459a888a81e743644f140e580522ce2069c0a100520e5409d800709a6436406989e30296057c77540c5800e134c06240d38142001c28689ea8173094c1914029800e02840148511037e0932014c5fb019600a4050800709a6436432f836706d6057c0dd81bf0172034c130818f19523dcc7af828f01ca3d1c8f38e1f01e61f9c75740f384fa0df2072c28f1952063c05087ed1d5e11e40d2819b06fa09ec70f8f3d0d82182205cc4d302be063c050820101a63d1c7b98f5f0d9e0a3c3f68eaf08f2066c05c8e1f1e7a00f4076808d1b02489c223855b0ade) (q (ReplayFast.packedGroup 6 0x21fc04e88b701a6036c045887f0666219a045c0bb03fa032c8bf808d1d6a1a6c045819d293d022e0458091011e3b0430f8eda819745fc20540bb90fe0cb443b408d81ba32dc059808d012202ec19e85f70196238446f88dd197e1e8c3cd8c8111c5032e44f808d0122022c06588f515ba31bc1c78d16819722440468091011632fc3d187770f361074640838f11d502ee06e80cb0166093404880bb01d5032e046809111fe236c47c80f3197e15643d187a50f36203c66288c923320cec48186ad019502ee04680910116106c05d8775217623da079c8db065a2352075c8e3227a237206ec1a30cbe03742a086a681b7036c06ec0910116023c34d8cb701d630c406e8c4081d744d465b40e98a6a000a06ed31321ed036e2a08a7681a722dc44880d3000614cc44440d3811a02440478c6f0f461e6c0a08c81113e498c065c5ed114903161ca80a081770244045808f1982106a05bc33704c216cc05b90ed0fe61ef439340b784c2063487687f3065e1ef41ad89e4816b0d64071409d866a20ea014d20502e1007e30a80b68013002400689771c9e37c484c85728013007c004860f1dd22fe43164009801200a41d485fe80e31ff41434053889211ea01dc38925350026292800d00124f92014d25f03aa00ec721802924be1f1a01dc52509a6005c92f8e4300524d8400682a511522c8c2e6830706da479c3e5802b2132204c07e85f9110e25d456b80a1033e146c8154029a6c21a945918e430e7e0a1a010c03b1046519a00fc525001a1a7c9b086490946195432881a712b1003625186850042015c04e800d1646149400f8399005219444ac840d00fa01c43428a8100a62f1417c850108c61f1c2b98097837e0c2a029c0630d0a014a038c0630d0a05cc029c1572106032a014c00d0cc6008404e801f0d0a128c43e401fa6c2390c92f869f00be450c4b185250946232c0b9400d813a008434284a30cc6003400f8093125a25fc32e401f801a014c92f8399094629640148133003e015c3428663007601c485290e306161a74473808880e3128c029925f0a4a02d400f805700421a144628b2300a6497ca0b84a314b20e6401481330076003400f8525013a015c342866300e2079ca0a85fe80e31a6c065807d1ba61ee2006c05324be0e642518a59005204cc0108977220600ec110800c80a700a429284a300a61324463804a80a700a42928b23013a008434284a30cc61a9434f8547098e450c06282d100a616c4012838300e241a450b92e080a714942518173079625dc834941f07e900a6292809d00421a1425186632606014c721848d0d4a1a7c1d580291346218404b401f813a008434284a30cc6007c05d914301a64c0c02986a5012d034e33180bb0d0a0084251801f013a450c496896304ce079ca0a80570bfd02ee2928b2300421a14251869d0ca21a7c4d189590992231c96b804b00fa04cc5a98359169a4f7c3dc80ca803f149459180210d0a128c0b9897702ae007c328895927a602ec07c87b8803f1494251817302ae2c8c01086850cc6362458380d3003e099c4279301118e4d0435280c4803f1494251817302ae25dc00f80db22be04da069d3031c861a941d589a30075032e05d8379275503164e5856081770224885807c816f1534772409d89461a145db83a90a4a228492f809d16c64f7a04ec3a924be2edc59180b7004202748a185ab0946053c30980570d0a32f42b08c71032d02de010809d228616ac251814f0c26015c3428b23176e0ea445094a724be16fc60585f9014a158410581c6813b1a7ca53405780ae0ea404e91e90a4e128c463805700421a1402580b70ca21ccc05d839d01664eac5eb40bb8946198c96b83d31e6902de04e91e900ae149c25188c70042012c00486850cc60deca1d9103105a079c48e827e8097012c09b409d80ae008434284a30cc61a9434f914306f617d404bc5b113aa272a02bc52700421a1425193351e76217c67686a50d3e1ccc8a18a430e4215842fd89630bae230c348819680430b2c1668021012e149402b409789461854058861d00be0a1a02bc4a3118e1a942a78d7519da1c8c2b04021812e008429185471071008616680970042099c0e340218caa0b34165802100ae2fe45a18d23040a0a0202bc097059a0b3c01d86a5013a04dc84c8057070215cc731409d812e0b341334021812e19546a882cf0596196430988410742171c6eb8b430041025e04e8613012d027604e82cd016e1a9410289a2816f149406d84a326c215cc05ac3d32261027632a88730a8e33ec16786550d0a128c33184b92205015e17782e306d9014e1cc8e4280530f9c34281570051012e0ab86851bca00a61e993f88043348c141401d934e0632006c6810796008c18f8e3f0be6307a001c5f50005001e0ec8e9e8007001c00184d30ae2001c0148003001a436400480a101a600748408023045221b4504855d0499007607c800d8bf6032c34a85fd0012000c0108029000e436432f800d049a0284069870f00962c445498b0d003a2b3a025c0a1000e008400185fd00962c5c1d98ad08097001c06580a100060024069870f004217f486c8029049a134c2cc80530f760e342db838b03da012c5bd4053a0924f0200ec14b042211bc7c094251fc90036001824d0042000c2fe8b350bfa00240148007001a1444284896b12ca) (ReplayFast.packedGroup 6 0x43ac147844d037206445f98043034501ce0038013182234546ad8ceb28e608cc22d948a800f198432f80070bfd011e33086a103b20872003c2730bc2001c1338013008e177432f8661040217241f38dd919ea378411a8043076a01cc6df850b1b7901ce33189ea808f19842f080070402099c00985dd1bb2013c2e48dbf1b5e33d40a886d702b9001e139826b0bba098413385c9002619840238dd91b5e01140a887650eda462436e8c1b02ba31240038cf4808f1a840238287290601cc6758dc30086392c0ae407399ea3734021815d0dae46aa023c0630311004e1f6863f0c8a004c22b8459090213ec0ca801308b218fc322848108ae13ec7488ddc8027004c330865f008e33bc1ec82530bfd011e0398221002604b41ec83e3009e011c0b480cd0da6021466b9513199d02160ae8cfd04620212066c6a1050244848968173019a197c331823501da0574a45825d0db6342467c8743247a2f2c131824909a63474523858d073e29ea0b9ccd7199e334c1198290819b354c67e8d4f06e208c4066404780260884039812d07b20f8c027804702d303f437c4047853a0f8c3508281008e1b4c13286a30cc2197c3508819076a0864026415d846a23b2023c6a105020a741f1912102ba011c6968d31247a2f2ca1784d31a7e34d404c87a727b6350a0aecce519c650bc5e58ce719e202641214047a24201a40e780471aa6353c1b8923d02d2134c26d80ff191a0bc40ae40478cc2197c11a80ed0516098c04186db0e860aec1b38046825b172411140738cbe198403985c90bfd01ce1ec8c0907c6301c0098bef182a2fec11086610c8618fc32f807317e64a3c150812d045e483a096d23d285e51d4606849110ad01ce0098bef0442198432f86a1025a12145ff807305ca0a041128302825b088432f86610bfe30543228195025a05cc3488bfe84bb354ca458d0c84430fb411185c90026197c33183d904ba335c5f78ce519be33bc076806907c60a3c0278ce3044233c413286d3224250bc91e8ce709a633d42ee8ccf046628a424293d284cb335c076865f2a26482c667816519b60c1c1748c82844306e4229822117950976111826517f60974117827317e5097613283e3180e088c1ec8c0917f6094c2e4846b13f209cc5f9948b0e521db45e5825d247909ce2ee8c1c84cb0f6411185c9008609946a9823501da020c369912d29163434135c5dd1b7d09961f1804304460f6412985c904ca353c11a80ed01061b4c896948b1a1217746d7426586e20994139823104d509ce02185c9010a1b4c890912d019a09ae67e82678bba359a042c083010a08ec0b3802b18bd09961b880430b9211ac11a80ed13f2020c369912117960efc12ec4d92165094e2e48c151abe36e41f18043046a03b46d4808306e21b4c890912d1bc2177468c80cd839a0332125c4b118bd08ee07680e71865088e330865f0bfd013e1068c07009e2fba009c24b07b2004c129421d919a0802009c23b0cc2197c33183ed21fa49342ff85c9043a050c183830b1b4e0b54009863f0c8e0dac11182428027050c64d825d01b6004c63c425d82c2004ca618ddc843b198433184250cbe198411d85ff0b9209746358c4d008a0c1c62f82d505d2087462b425d8cbe19842ff924d07da191412e815b20d64d1212ec65f0cc619140b98ca7193212cc0b3839f12d9094e3308c0907da493460a825317ce095c5f18a6f0961095e33086630849094e330866309b612c42128be2847708ec6b6824b80c6198433186a10402242c61a83b7086201c211dc6610c8618fc32f86631216351c5ff80450bfe0f641f685c91ade35ec11d80050bd208cca898f3f0da6113c8908d73247a134c51484851d3108ee2b38d82843b08cc146821d2a25089642583b4841b01140218ce2832b197c331831681df010c1ee83ed07ce162c1068d6f1aee35b46bf84e101de0dc4648819501fe056a110c76d02a90866184811c8263198432f82010261083e330866312fa02dc25a420d87da0f9c1ee8d6f1aee3dfc6b6420b876a314a04dc5170135032e06590ee824b04945d6409b8ab2026a104c5590936249a102c2cb27aa0502081c10320b5080e3ea880b115507f619a89e683eb067c48392bb093a074a0f3d225040d07963f890490fe6443c982936b2529078e14d92bf0c45077e313812381e2113409140878b320b5487680870da20b249a9904d0ff218ec3cc86cb234e492c313844b01e2062a0eac5a10629046e9a09147023651720e9c4bd153d07061cd89ee82ef18447d2408b82ee484a007c08b001d06ee0458f9e828b022c0a241ad81162762061c08b0185069e045875c8347022ca7a41a18116489a0cbc08b27c1065604588bc8323022c3f2418b811641d20c3c08b24ad05de04586b482d3022c358415581161bd20a7c08b0a0504e6045876e826f022c8b941238116474208bc08b0d7d04460459104821f022c88340f781ee35ea025cb1b0095043695a822681cb4924072402f805e1be430790af090e2ef2081c23d177903ee3a387ce81ef12c463140f385d23852075cb410182288a06ec45901c5036e63b8be302ca313206ac18d1a92097406a937281a7022c09140cba2ba3e2a05dc7c502ee42ba04dc09b0f0e1ec4656409d820604ea048c10f1b89023e03680690475023609d86632879022e0a0925901a6))) (q (ReplayFast.packedGroup 6 0xb9c1748a831b2634548b7818a818718fc3228504802703c4a398069000e01cc01586250d46198432f80c31abe35ec2ca8dd11bba329c29e830705d211346cb8d1903720a3c4588b150466004a061c0f128e601a400380730c4a197c33185370af203bc6488c8d194632ac185844d06d611ec64a877b051e030a077c65f0cc614dc00385f30d4218cc330815f239e056c16a8035249a372404280a102320e540df830b194a03bc002411998a6317c13b8c5681e3001c039802b0c4a197c3318bfb182230645f38c15017e11341ee8c0900de14dca108bff0af22fac29e847b0366300c3bd828f0271033600386251ab62fec3008d5680e7050c31f86450a0a00ac00386a10c6601cc2b380cd28f2197c0a1863f0c8e293419d82fd05d6006a066c0070d4218cc33080731216044410082610ace00ac312865f0cc603c46ea8c191ac636ec68e828d089608cc136874521d6172c0668ba9143503c603581b709c203c2088c465086503c600386251b6a354c6048d0d017e11341468233022101ce01580070d4218cc330865f00e603c404285dd214a4b741408119076a436c2708d53046a302208cccf109c23392078c65f13f617cc06686630cce1a2c3fc879901e228642cc90db09c2173a078c6670d161fcc3c286a1019a1a8c4dc80f10a1e26fc05090b9132103c632f80f1016e276c0b89333141d03c635086330cbe16940df83dd061651c2066c66113e501ce00385f313da001c035802b0d4218cc04290a525ba0a0412783e700e62fbc6758cf119ae334c6728ce328e606dc2268e7322de31ea039c661085500ae283863f0c8a00ac0a184ff0cc61a8c2ca865f062d00ae039802b017f51cc0788bfa80e71a8c2838595000e328c03994b918e501ce085866316e61a8c330865f0cc61a846d393dd1aee33aca018287061604741da402b8a0e198c0158c1900e62f9c226857b017e2f8c0858b7302764f74603818f02322f7a05fc4b10966135460383d3181100ae00380cd017e1dfc8ce91a70d46141c2ca863f0cbe198c322831709a613fc27d84b10056351c07b947d0216369c022815d19b500ae00386a10c66197c18380f305aa00ac12b8c5f0bb2315a015c0070c4a021401584dc819b1a8c28385950d4218cc31f865f0cc619146b18cab062e35fc26984fb060e12c407982d502ae31e468e8da704ee33c205fc57b089a4a14003402b841a010401f804307ce314c0158c2880e73054608866318323dc42bd8adc802702dc0884007800e004c11185c900e602fc0668bfb1a4a33f4a398291225a1b4c3308663181e020c66b803d0082493409e8c5e819b02fc03982230b92001c00986610d420334100924d04c2233401181cb025a51cc0a38d15051a52248d3912d0e821b4c15d8367027d051ea3986a10cc2080446681cb0046098492685c90cc6051c1b381510106010409e8c5718fa09b42ed8c6c82a31b4c36d912d0e86522415d828b19f1051e32f86a10cc2080446681cb004649342e4813f0da644b4a44830b000904fe3318083008204f4a5e412d80e61a8433080cd040223340e58283017e088c2e48007002630445f9813f291102fe0398223000e004c33086a1010a080414180bf025a30445f98bff17ee172432f830705aa087c09fc7290eda30742ed8146825b1a843308201119a008c141890b249a172432f866300d251cc1198d15000a33e409684250616315c0b381611a32321c1f383dd06d619046848d0d1a0a3474225815103722852096c5c9025a3424a3d86d32242054468685db1a4104b6330866307a6520ca608d0d1a2202cc8d5813f0eda05cc62b40bf80e61a843308007010a080446680230506242c92682230b92004c3318d5b17f6349467e8d4728e604b46a7949907ce520ca608d5f1aae02cc05f91ab027e1db462f81738dba2812096c5c90cbe04b46a981510ed6091418382d5043d04b62ed8d66817f19843318167084a317a039c0130cc2197c039820103b647f41308c35007a018c02f80bf1ab62fec6198d4f18be51cc60d8419042e43946a9816707ba357a05fc0bf00e6076c61a805f00c600f4330820104c247f411180070026197c1d2812d046634546168d0918ae306c20c821721ca34340b385db07ba3782096c01300e647f41d281db186a018c01e866104020984111865f02e502fe03991fd0026076c61a806300be00f4330820104c2088c003865f025a0e9405f817398222f7c6038c1b0832307410b85db181102fe0b98d1518860a3404180bf0db61d0c8ed41738b9205cc6848daf04da176c6cf41738b921f5c36986d5224246240a88c1b1892176c61d412d9ab62fec6198d4f03621f5a039c0cd19ae001c67e8bfb002651cc042807304c2303c36a871920b9033600380850446172400986a1019a04b46088bf32916307439480730bb61db41438147981250bc0a894c4825b088c0038085019a172400986a128e604b468a8d2100e6176c1438d0d181e1b4c89091ab02a23444a418d08825b088c0038085019a010c2e4856b291503362e4800700262fbc66780cd19d50216042812d17de08cc667412d846a051a042cbfb19ae08c467e407384461724330865f00e6001c00989f9010a2fec66b8cfd28e6086c1da866d115902162e4808517de333c066ccf504da176c672408581e2198432f83b5209a) (q (ReplayFast.packedGroup 6 0x212a009c479000d004600880070c7e197c331864507c20fcc6bd831709a6140407b810b283900460088d77000e1a8c32f83e107e60fac6b78d7b0b2a35b42a990eb129632ec23c8c3680230fc4003c02b00860044003863f0cbe1a8432280130c660fb4280806f1b05004e009802b000e17cc4bc402b807a010c02386470cbe01140b5802a808b00f46a580471a0a0a3460180ed025a001c31286610cc60d9c1608741233a544c607804119be1094633403d800e010c00886610cc60114247852907ea00f4100890b249a5304031898301664f748fe80430a52134c03f80070022004c2a9863f0cbe198c322889b06260b541b3804f0962436c693404f808e001c3128108807b01140238085009e191c01e83250086011c32f816b13f9013e02380850142197c331836d037e0c1c09d839505aa04645f140458026001c350804520d218ca022d1570025010e0398013000e1a847638632807b004c00386a102ea010c01e86c5007a010ca41801300220fd429492248087004c01e845f000e3174912403d8026011c0088553017e020401e8085009e017ca3983f501061b743b180a304c2014c021809509a614fc0228ce4812b004c2c5865f0cc614da029c053000e017c35086330026119c482405f800e014c040803d009e011c04280bf002602543128493091e121c06e86310512421c269805f01860984a078d668187035491c405f808e021400880070c4a08ec021853f1aa633940618c3a807b001c02980bf0026011c312866123fa08044c18261007a017c066848f07da421c269807f0d9a34642588c56819b004c00386a10c66119c93d408180a6001c2f980130d420202021c047010a001c3128d571a22339c61f828d0086030e138940e817f02fc029408187c6020431940bf800e17cc0098c1d0103119c0bd407f8496357a029c0070be6004c029897900fe191c02380850d420a0460b407f8c8e1984926951480a7001c3508633091e41a40094047808e001c02980110c7e1914039807f0be608a401a889a80ff0fb40294073800e123c8438012808f001c029848f0026421c35080070be64294023828100a60fb424780110c7e191428082e91af6083c09840538022004c2a980070c4a198433186a10c6617cc2b38dc9105e429414080230072072c0228bef19d6335c6728faf19a6336c034844b05160ba41728c8319be06d4739818722de467420883b7009e338ca218c7b06e20512022c6610cbe0202008c0130aa6001c330865f0d4200442f983d90c6601142b390a501862fba022c045002252d41b58bfe808b004c00386a107b218cc2f9863f0c8e011417e84f705f654ba022c0110cbe0baca5d401187b20042015c3031ad5004600386250d4218cca3985f307ba0f4c0088da91abe3744022802b19de093c0ae86010db6371c3a1824903c634ea015cd5f000e17cc31286610d4208044b982610d9a3462008c05309a6001c1e986610cc612c40158011007a0114027898318d6080492680db24690046015805309a612c400383d307ba17cca3986a100e61984331807f0da644dc0088201249a25cc13080bf019a48d406d805f1305036e0598406819b001c31280db18be31cc6e08c56802300ac00386a10c6617cc00985530cc2197c00881e301870a04040d0eb07690046015805309a612c400383d300e61a8c6298c8302ca2a5c65884070022500a03fc6610cc6482c0b280db191a10940ae82648057014c26983d307ba01cc03f84b128e61984331802b0efe4674040920b0106036c21280848103001c061804e80ff001c35080810c6500ae00394730c4a1984015820104c2030c05f807f000e18946ad92b71aad02fe0038625017d030e35086a3087612c4330803d008a260c39f8c6a8147001c31280a3017f353c3668d08814751cc0038625019a01fe3668d11256e3452015d473009e021401580cd017e021404186db0e861b4c8969137000e189464f8ce71a22059454b82771ea626745a28cc305aa34d46c783671ae100ae0278085000e18946a78d0919320a343668165066600aa029c00707a60f742f994730d4218cc03986610cbe198c08892dd06fe242c027808501061b743b1807f145251cc027808501061b743b1807f000e18942bc80a3017e014c6d240bfa8e6021404186dd0ec6001c31280cd256e3454675826f0d99028e0518c9e80ff001c3128da91ba24adc6e340738026001c35084f700e618cc17d811080e7004c27b80070d42123c2ba406f85ce0c1a009c01307da191431f806f09f6004c003848f0c6206546f0406f87b2004a015c0ed00fd004e0618bff0186004c0398be7005630542758c0900de304460c844d017e134c32f80ef180e31ec8b7830705ce0ba40788c0281df00ac06183e71829030e009802b000e1a843199473018603bc32f813707ba0f4c6af8ddd1af636a4226830701e601141738d19027e365a09bc4d30c7e191427d83e7026e35bc6b68d4706e2011440382350466336c2b38004826f197c18382e705d204dc6cf8d4f1b56361c684844b051e06e411981ac826f011409b8dbb1aa6362c686844d027f06e41478233034104de0228069089631ec1b8916f100e04b40788d6304663472096cd050466352a078c1b9031604dc1478cfc81df51cc269865f1ba237546bb84eb1b6a114c1f383071b4a) (ReplayFast.packedGroup 6 0x1de1d180390a9a069498d402d874606942a6802d08860d541f68f2a805b019430a8611005901be0148a3880cf001c3154065800e01943158b6f00cb007c98f86110c2a01943d58fe880cb4c7c30a923280bf1eac941402d803e02ac014c7ab1b95007e016801f090a12240e4401f803e00b4242846b164630bc014805f045a25a400982010ae201944a583b5116239047e08165239e3d22032c19f0142146c2be405f87da00b2014c02d00520fb47024029800e00b4244847d075e02d4308801f0a9a1b1c7fd86a6803f001c0168029003e0fbc299830b011252842a68615010249ca00fc3a3045a013c00f894e809f019c7374029805215341d18615088600b46ac8251104900a6027861500be02cc4cb802880bf00b42a683a30c2a110c244847d016a29947fd8d50809f00b42a686150746110c5f68bc907da439a019c19f00ee33fa016c02d0c2a3cac05883a30a9a1af442c8a65058614bc84c8db0805b00b47969071000e1534016860d07463572016c0070066025404183a30a9a2c8c02783af0bde18440bb802d106201fc6d880e100be01948468d5d18ca12fc0f0800705fa031c43240658c220ebc1d1854d196a46dc0b6817c809f00cc04a80870f9e0e8c02780991b6203842ff854d009a08042f18dc504b601941d68400809f00cc04a808701061f3c1d1854d164610ec491869d012e013c03783c924b501be2538093009a178c6e280a9015e02d43c5815b01b1013e00386830746024c03f854d24322c1c027865d00b201bc04885ac812f021c2ff403398b241c400384a5004a00dc019808701060e8c2a68f2d1e5605dc21e869d21460e1c2ff86830bd20bb442782e106da013204ac0870a9a11e47968177012a0e8c23c843d1b6215342528c5a812b11e407080d72102008c12c804d1ab2412c6e24087985e1f3c6f64085840225ec09781d71f65020e04185fd0bea1862041c0070f9e0e8c2a68085010e133c32686530cae196c8b2802d02b2248c2ff8201012617742f181810105021e00380850f9e0e8c2a680870c3217bc34185d30bb6178c0c08201075a0254264806707ea194c7298e8a812b2c8c3e780870c3217bc1008013074612bc208850707e641c421e857108c236c41b78a65031e025487688b1076a3ef47208ebb1f5e273a04ac7fb0f52344c0cf4087a0e23cb2042c0070a9a0214043830b01124302043c6190bde0132042c54d08f23cb40bb804c810707ac0578dc48103001c8a3407f8cb620a402c921880df01943da890080bf473c0ad84a7099d015e00386a6809f001c86f88ce808f517c009c05f008e01fc29680030102011c03f85fd00be14b40018b8b00de2e140278a0b11ae134c337871517664ba45298f9500ae06e455a801316d60e3c53082970f7a1134238846f0fbe07440d340138026011c02f807f0a5a000c0378b85141617f45c58715010a294a027c0830026013c023807f0a5a000c02f806f170a17f45c5808582562e22027c04700fe14b4001805f0bfa2e2c0378b85009e2e0c5b5846f0106002455a838f0f862e22027c04700fe14b4001805f0026020c0048ab504c22ccc0378b850bfa2e2c46b85f5009e2e1c5b5838f01a5020e023807f0a5a000c9bd407f808e17ec023807f0a6a000c041407f800e2be4023801300fe020c00185070a662ba41268e9101422b6c9f78a8f058e052c24c8aa509c616143c788f11595020e02f8ab880ff2be4748804700fe17f45df85f5143a2ecc577407f80be011c03f85fd1716282c5d980818bea2e1a03fc047185e2b6c039cd1f033d01be2fd804680bf011c02f85fd15fd017e02f8a8f13de011c9d1832d154a1f7482487df221e050465985f515f5017e02f8aff13de1f8c31e405f93de32140d58140809f02cc30a92b3090a0c12023cb01008e006c0278aa5008e0cb455c40558c1e02cc408855116561102027c2cb160243b43f890490fe6443c0a0936b15f617cc0278afe80a70d4c1578122809f2c0402381c11571011e5808047014e013c0438aff000e2c0402380530026015424380ba80ab011c027859904d22c02027c04f1602011c87687f30f7a015408e81ed109a2f6c2f98bd880ab0154580804721da1fcc88787bd0cce004c487814080ab2c040298046809f2c04023804f00a743b43f987bd146e064a027c047002605040958054808f2be40238013030606fc0278a0d00a6289202acb0121da1fe4365801315964eb4217404f802606fc580804f0026060c02a8b9b25e617bc5cc40559602013c0298bd525e617bc5e94053809e2c0487687f90d964eb2027c5f915fd012e87687f120921fe436586670d564cfc313935906a20d3c0cb404780261f4c8194045800e2d72021c54700964cd2015c0070291004e0a089ab20024bc45528335157200ac57c80431602004c80f40438c2629d400185ed151e27bc57d80e504221a5c002402b93560cd455c83891602000c29985350a5a028456d819f024a2ba2009d0ed0fe241243f9910f05964dac8744011825606f2003c0070cc21a840088055040230d40ed89e08023001c1f98013008612c4269802b0022197c3318d27062e197c04b40438056001c330865f0d4233bc1da803d88f20a1a009c00712d21a8400982870056198432f820a8057004400380f90d46198432f86a1072211e415e830b1bce)))) (q (q (ReplayFast.packedGroup 6 0x14a026c04d00b3016434d802c809b001c0268b0280a7001c941404d814202fc11f404b83f208e2023c019000e011c02583670cce43b43fc87f10d96412402682d5037e017c186934102de004c35488fb17ba216c99f86270d5615a4154805280bf011c025804d037e43b43f890490ff21b2c00386890642067c9d68cf3017602c2026d0ed0fe24124333804b0d1246a4355404b8032011c025839b01a1012e3338047003643b43f890490ff21b2c16a8007003223645c6933f0c4e1aac42d82a90372048c157804b06a5011e0038047120e06fc01e404b865a001c55e4047807a152c02c805f000e212c866403da1da1fc48248047033d006601e801f009617e44fc90ed0ff21b2c00c93ad13d100f600c85791cba435c3f89049008d006601e89872026012c2fc801903fa00f44c3401993f21a6c00c8d59268208f4026808306ce43b43f890490ff21b2c19b884913d6028428c81ba810727e4025803d21da1fe436587f3221e1e144c78991131a181464486270c0e18e44c58413018a12ea026c04b007a013408e819f0a8e015c2e2809d0e3e133a026cc89033d012e00389f2807b001c4f989f1037e17e44fc8d6104c224c487687f120921fe436588530cce216c355933f0c4e06e414781968033006c0cf81f7000e27cc2fc89f913c621241b382610095001e87687f30f7a013404190ed0fe61ef40c98019000e07b48814007816e196c00381ed0032033430787ab21da1fcc887879f0026125c01e85b30d1205042cd90511f1605bc11e8329132e17fc1d6878a819b02dc3298bf9000d02de3d590ed0fe61ef4003804d0b52143c05b80d3231902de003804d0b52143c06a80b701b20b2c0998cc921da1fd401e81411142033412a40d9800e01342d4850f01aa04cc6648019001a02dc87687fb0f521fc482488a1033e03641968cf3156d03666748aa281ab001c02685a90a1e43b43f987bd289e034e1c5913f028100f605b803d003643b416587f501a50326056833c800f001c3d5403d809a074a003c04d21da00f400380c90fea074c16580d38282199c10140c9a1da1fcc3de80c8800f00f487687f30f7a001c064c38f0c5e18d40804007819243b43f987bd009a006408e81ed000e213413c8d5916ad001e02690ed0fe61ef401e80c90f3e07b442685b71a8a2d5c2cb8ba30d360b2c9a08683005205bc0038b9f21de004a064c03d21da1fc482487f3221e013405b86670192034c355830f27ed034e1968b6c81930e3c080403d807a0134563403d807a2b9487687f90d961fcc05581408107143c0f68192807b16a400c804d0a1e02dc30786890192020c185803d0111032602680b721da1fd42d981f50596067c0a080c9019b431c00940c9958e4d3400940b7809a22d2022c089008902ce87e9102814f0d141a68a9c809b050416e80198282013487687f30f7a21340f6913f07160324887811d0c1a029c05b886900322f9404080b2814f013405390ed0fe61ef442681ed023a1fc4824910f019a0b2c9b5808512c228f2066c01321da1fcc3de884d0fe241242d98a2d0662488c066945f033d0336064804d21da1fcc3de884d03da04743068551091626fa064c04d014e43b43f890490fe6443c16a8367019205042cd866721d64fdc355883303720a4c3618539002502463298090819343b43fc86cb01a24f4402680b7037e3662059c3f704822792026c779009a4e8459490ed0fe61ef468d81bd292e4d72026c01321da16cc34487f30f7a02cc1c5838d19b217cc02640b39bda2ca445492fb0b3e0852056c0b30d3a0a1c23c80b30d3a0a048fa8287015a05c4130870301121bf4036828d233e0d9c1b58ac100fa1bb420593d3231e4a04223810e8167479c044836b00fa02cc205846102f102ce34f869b003e02cc8ac911e818f07b408e9495162500b63078589005a163c2d290ae818714b400140bf8ab2004a05dcacf1b9643b43f890490ff21b2c16a80bb11a2199c313933f21d61aac2b18369051e014a05dc00d1c620cc44d780bb08d645ea05dc0b30c2a01c4143870b249a09d2058cbcd16be2e541cf917b149a11ac19d832f066229cc0c289c8815f18542a480568157443c3de859b1d1e44fa003c007023502a600380ba8147001c5564099800e29aa04bc00711c9025600389d68123001c45c4087800e2a12042c0070b09020e003874880ff001ca1d4077800e5282037c00706f90196003871680bf001c3e24059800e4be2027c00721c500ce003837a805b001c8394029800e197200fc0fb005214cc001801f060200a42998003003e00b41bb835f07462c8c0908c3d026a15c42fe85fb0a8a107c2fa9081009e021472286210e4a2c94288902a805b00a429980032282194c60286150ef100a6591801300ca00a4016805f0066016202fc02900ca49d202cc02900ca007c02f9274805b00b430a87ce805b2ee42a68b7f00b214bc4a7802996de001c1d1854d005213442678653005a18441f6837d1e5500b6032854d074600a426784a7003e4c24059806e805300a40038b230ae200b4018801f074604842a685ef0c2205b466583470d0e107c18381d910da0774044865d097e20c423583d900ee22c458c8e651eda406c26d80ea80ef1a343fd87a90142160c0cf40299646007c0648571005a019418380770c2a08047dd80290769) (q (ReplayFast.packedGroup 6 0xec4000805f0bf62c4202fc00100b203a40cf80170006141c02f83b10bfa2b9202fc0010282016407482b480b300042fe8001002e016456c805b1592017c1c785fb15d9017e00080e9033e016402d8ac915e611bc001805d8002141c1f383ed1489016e000805b00ba03a402982f50002017c00b805b01d2067c02e80631a3e28ca031c00101d2016c2fd805d00ce08dc6e5405f8002016c074806700ba0164551832f14690176056807680b7000402d85fb00020284074819f00b2005c5768adf024a26ba02dc0010bfa000402c801701d2067c050805b15e62b9409289b480b7000405080e9033e016c02e805f06ba004a02fc0010bea03a40cf805913522cc44d8405d930e0004074819f0142016409289ec80b70004050801700b22b640748115033d01660618000802f005c00040559ede40b426b902a80a717f4000404da05640b426b8ea880871594021404b9766091c59d40479cc23ed411a8ff4808715644b8403d8002153c2a38003038d00ee2fa8000802317ec000c001002100be24c86710d8500b62b28aee801b1f7c3ee910f20920162004c009001a004601680b6801b149c008800d06021cca006c00d0076153c017852700221de201dc00d007600bc29380111bd900ee981802f266a018429380110d0a00342518ff100860e641e981990a021a4440e8b28805f003405b800d005b02c401781bf005900be000818c805b0004041401d9da63fe41388fb6802f14cc001401189a6005a005c03f03fd0006000802d06410006005805f00260074000802f008e1e840a0400b8026185401d81410022002c0cf403b8026029405d80ad015e067c00f804701360312017c05f003a00040a0859b001201b42a18012803b007419085ef0075007600e802e807702fc017869b007a017c30981410076012c0cf8c01002600cc023404b817e168452593ad00961f7c3ee82cb278900ce2d0866f05fe0fe424d87d527d64bdc759402f8066004c3098321005e067c05280bb015a019201ec07b005a0c840cf802f002500b6016801d017500be0a08011a6e2017c008818300a90046000937100be00440268331025600f2008c02f008e00049b8805f0022014c01e4055807a0504017804700a70d74062402fa6e2007c02f401d805a020401680530c1e00bc34d8065033e03440238013003a0c9c191816f05961edc025401d805e004c01680530d36183c03280d1008e00740cf81410bf200042cd823d2772015402586730682082440282c502de548a02ac02f00b6004c01680530d36183c03280d1008e067c0a085f90002166c8cc805502de032c02f405b8d36183c03281e680b318146b286aa80932adc1a08a00808b01240024033817600b405b402f805e00b4185402f805a02ec017802d010100be307802f05322044a0a805d0bf20112017c059005e00b4307806f039245fc07a8c130c1e0a0c18e802d121217e4066805b00be285c0a0818f0d361894103801300e20274342888700c600cc1db4071a046409c7358ed707f60fe401f838480df00bc016941a80b7079c0a64059805e00b49eb404583362f82017c02d091e01643078dce805b05042fc80010c1e00b40178d8501a6521a017c02d005e183c2438afd00b60dac05490990722011202dc487015201f405781c4805f183c01684870c6617cc0bd85f90be600b424380a90c1e18cc76a94150506016c4858837014900b60168071215e0fc42498483110a183c1b6802f011205a4037828280e300b4307902f215e120c2498307110a02d40e285f90c1e0324056806f012e21e411e8001112e031c98a402d80e20dac30785f30bf200048bc83910112015c016862d00de21e45b280d3847a049a038c5f322f20db430785f301a6038495f8d3700ae00b40e2805700de067443c807120da097a069c8850c1e034c056888300de025c14d887881a705ec5d540d1819a0d9c04040cd8192227405d400180022c4a062c001129502fe0008b18817700045b840b7800228e2058c001246502960009274813b00044584083800245a2040c00124a901b60008af480bf000456b405380022b12026c0011561012e0008a9a808f0004573403d800226da01dc00113f5006ea1382290b024e9a00cc01914fa0adc52a4019855a0ac45c7400b8a920202000c0010079001e05f819e8003002c1b3801b000e43b43f890490ff21b2c33380010bf200643448cf7267e1aac42d862727520ae4154833b037211344ca8863029e0db41988753060e0b541a9401b828200042fc800700f6184c009801b0d36300401d866700321a2419092f3014217bc96689b0807743b43f9910f15c6040c563401b8002001c309807b014a006c0fd8bbd23ce1e740bc8c01250d006e87687f30026443c3339277177a406411e92cd20b62692005c00724e6006c000800721da0b2c2f781e4800f000400580a523ce00040038689037e0c2c2a5808919f5001e00c8007275200ec003400b8032002c9d4800b0002060c01dc019037e0e6c517400b800217e40684007800217e40df93068003000402380071fd10006344804d0642014c18690ed0fe241243fc86cb0cce098402380190d12216c99f86270d560e6c15c82a9089a06e4000835305aa407c01d4001a1da1fe439780070ea21d4c38d814f00da01a4000800b009501360268053808e) (ReplayFast.packedGroup 6 0x5e5518aab0aca513200ac01100a600ec0cf801301aa03b406980dd0ab22eca005c01700a6007c01d802501760054074803d0996002405d80ef003e129c0ad80671032002400980bb0ade018c0c780eb007a132c24b803b00160a7c089802d17fa14ec01481d5001215942ac8bc68053156419c400b80863a0c81d8edd001640e2012c017007a132c253800919420fac0ad857708ce04a4050400b882a002a000c06f00010076054800e802f000400f83990e7e007400884c100c200248e7803d007602b40298099009e0094051801705fa015c45f80b30c2d0096000807f0e7e00ec00b82df00ae00a430b805b0b610076206807d07d60afa00dc00105aa005a00cc05901a20214067400f802e0002001c003172e2732001c2ad00050016000806f07e9000600080b1007600040228005015203bc00780c700a603a405d8001013e0bdc113803500720b341e084ad0051003e00280a9001e16cc0338089010d003e0088aed001e15740cf400f833e2c3400085071a664f02002c001008a057c01d800f000201140cf8005013601c4050807700f60304163801b00d100160078019033e00144f180010a0e15fc3d7904919890016000809f003a00940028ae0804b000404f8a8a803b0004022802515de2a34002c01d00090096007801d0032067c000804501421c443d887852212047c02e91b48033003c0cf8001008a00742ae809b15de27b4546800584220d0400c8004803b0fcc00040198b024924023400f81620002001c2b313f10006052800100a6004400c801d001e000a00ec001040202dc21580f11f4d0066000803e801f159400940038196000410080cf00022ecc00c8fa703e228f2000c001016e057c007800301ca02fc04580a10df202041958199003a0ca2001c00300a6029430c4003801e029405b8003008203cc1e68037004a04f419580a08083000c06b808308c6115c2ca854b0191000e007805f000a4044020804900be02940019011001e02dc22c83f5002215c4044802b00da193c191832500a2015c01e804c80a3017c002827904f616e4762902b1ede3a74736404980be0294001938b001e02dc024802b00da00443278323064a09443d380e307ea15dca248a6d009b02f4a2e404980be0014808800f016e15c4020c051016e0154024401d8c9e01b2001c053000a02dc80880e10186039c02682110022154c00180c4801f019c0368649015e019c2bc83f1003a0fac1f091e704c211e4762888f04fe165407c8871013a003c0838092801f007402f80050082103c773888708ea003c3bd404184a2010204ec0e50df1003e007834506a20272049d00f201a3b3480583971ec5017e05281010002024c05b82290b0203dca08815f0046017c80e902b016e404407d8f6e82030004052835681f7136c07040a5814a01b207bc229045600e463440c785f20bcc16580c681eb2d6403b40f3807a00241e68951094a1322025c09501760f32001c0030095012600180488033000c00c40a78006029a078c003054d03be0018bc081db000c70c40eb80064f5a074c0030c41039e00189fc800331fc00040e580060d8a070c0030e4903760018d6881b7000c93940d980064e8206ac003120d034e0018b7681a3000c59440cf80064332066c00319b1032e00193068193000c9064075800601d2063c00306c103160018b268187000c27a40278006009a05fc003121102ee001917e8173000c95440b7a16e000205ac00310f502c629a8000815b1a5400040a98cfe0002052c67b0001027e2998000813b000c596409b80062ada04bc003156902460018ab28117000c1af408380060722040c003038501ee0018abe80f3000c56140778006279a039c003157901c60018a8680df1a5c000406d8d320002035c003145d01a60018a9c809f013c08640638006071a02ec0031641011629680008083000c9158954803b0074050403f8006358200ec0030002018c733801d05aa00fc02080091fe214b40ab917f178240942fa88191ff2059c7698f252786369c11380451f6d01060008003007e018c73391cf02b63c940b390250a6a2f047fc804107ba405a020c0631cce3c940b390250082000407f803500c6399c00e82d500d217d42fd805d044e49341b8800525b63edc14681cd011500fe001800100c6399c00e867f05aa01a46bc8f690786059481285350a6614b40e38bc127860f3c0d28ff91f223b4c082803f00d6405c2fa85fb00ba089c1b8800501224b6c146808b00fe07347db406b80c6399c7b4816507ba4092031c00100c6019e001941a803b000c000807900ce071c5e0818f00de3b4c035803f0c4a17dc2f8822b000a3fe40368ed31ff20a344a3826104020072035c00300f2019c0378ed317823fe4036806a80df000c0e381a9034a21d41e1406b800201ac7b4815f23e63c940b3852d204901ae0018001038e00fc0738079028605941e1902503323e44296806a80db01e496d8235111a3eda035c0031ff206bc0e3818f22fe01ac50189ff13f20aac159809f0dbe033c09c817f0aae15bc81340678002018e29a80011fe2409463f80631e4a504c7b4816512d2399a031c16702c6399c0838f6880bf00e441180b880b707a413f405980061de200bc3010007000402d801700062b1c02c80e900e5000e029800100b203a40cf80030a0e))) (q (ReplayFast.packedGroup 4 0x3c0298079007601ec314866f0fbe4ba43de910f1f2a32cc5308833067602441fb807d0c2a001a006c011001a00ec03d400d80e601dc006801580a601e2006c5c9001a19bc03492e91f2a029c00a8140800f2ecc003806501b50056002866f25d23e545d98599056e02d4158806b012e0ae41548015089a05543b6801700361f242e792e71a8a225c59e87bb06320dd401783ba803702ac99286150121005e2cc87df0fc21ef43d692e71a890056002809701be189c04887df0c2a4c92006c2b700f619bc05a82a9061a006c03882cb002200542cc8bb325d23e540dc835302820abc00681de8017005c4e689f9003a00444f9803b000a27ac4fa801f001600ac0a089e90066004a00fc00513d6295c53f838b071e11ac07a885913d100760cf801d007627d4337871d002500760029176802f0ccc03b401593e60adc039400b92ba01da004c9f3161a506403940058076000401e801d002a1a6c004800b0992134432d84a512d2005c0258004802f000401e800b09921294253865709a20074029801f0022005434d80fd00ea005c01180310042185c0a9808c802f000401e800b09a203f42648081002a009c6224015801e014c01d8015013e002c45080090ca600f432d80a91e6625a404a801308d6034c00b80ed14fe513419f85650135) (q (ReplayFast.packedGroup 3 0x40038011001e014c01d8b11161a0adc004833f040a2aa2000c0530002032c003800500a6000400185b306660064518800d00760332006c62921fe2982002c00501b2000602980010172034c0a0800515ca021456a838f0426004a000c00702824e8c5c987df03da443c9fb823d0dc200340a0859b000e4e8c3ef910f0c060dcc9fb82b700a61f84396808f0f5a2e4c0f981ef065a0984000803b0c320054a0c8bb324960d0c3a5873b08a21dac08b8bcb077603fc26984e102b63e1200ac00505b100360038141227e43fc9d140078076005403b807b000e01ac008871500e5001e008814100e600140068077012e) (ReplayFast.packedGroup 0 0x4029800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39975 : (runProg 6 (evenMask 217) (s39975,get4 s39975 0) p39975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h79 h80 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7715 u88 88),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5093 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,(R Z5992 u28 28),Z1895,Z1895⟩,⟨Z2738,Z6736,Z2738,Z2738⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4269 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5308 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),Z6172,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3058 121),(R Z6880 u55 55),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4674,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5395 u26 26) u90 90) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2239,(R Z6410 u28 28),Z2239,Z2239⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4886 u76 76),Z623,Z623⟩,⟨(R u65 Z1700 65),Z5623,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6560 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3696,Z7283,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7755 u28 28),(R u65 Z21 65)⟩,⟨Z958,(R Z5162 u84 84),Z958,Z958⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,⟨(R Z2876 u127 127),Z6761,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z269,(R (R Z4292 u26 26) u90 90),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5330 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),Z6212,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),(R Z6900 u55 55),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z444,(R (R (R Z4768 u26 26) u76 76) u90 90),Z444,Z444⟩,⟨Z1487,Z5422,Z1487,Z1487⟩,⟨(R Z2267 u36 36),(R Z6446 u55 55),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩,⟨⟨Z685,(R (R Z4938 u26 26) u90 90),Z685,Z685⟩,⟨Z1746,Z5741,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4121 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5205 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨(R u121 Z2950 121),Z6803,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1207,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1207,Z1207⟩,⟨Z2171,Z6268,Z2171,Z2171⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1560 63),Z5479,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6484,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,Z7202,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z804 80),Z4961,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1790 u36 36),(R Z5794 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2599 116),(R Z6652 u55 55),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3780,Z7561,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5269 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6128 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R (R Z5377 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩,⟨⟨Z548,(R (R Z4860 u76 76) u109 109),Z548,Z548⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5559 u109 109),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u63 Z2409 63),(R Z6520 u88 88),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3641,(R Z7245 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5956,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2649 116),(R Z6698 u55 55),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3828,Z7615,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R (R Z7729 u55 55) u88 88),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5118 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6002,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6744,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4275 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5316 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z6184,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R Z4714 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5400 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2243,Z6418,Z2243,Z2243⟩,⟨Z3437,Z7091,Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4907 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1706,(R (R Z5628 u109 109) u117 117),Z1706,Z1706⟩,⟨(R u80 Z2484 80),Z6572,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3712,Z7307,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4018 u76 76) u109 109),(R Z7763 u28 28),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5176 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6768 u88 88),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z288,(R (R (R Z4298 u26 26) u90 90) u117 117),Z288,Z288⟩,⟨Z1189,(R (R Z5334 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z6220,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6909,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z458,(R Z4775 u76 76),Z458,Z458⟩,⟨(R Z1498 u94 94),Z5426,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2273 100),(R Z6456 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3506,(R Z7134 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4943 u26 26) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1752 100),Z5754,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),Z6614,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,(R Z7513 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5227 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z6098 u55 55),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6811,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4359,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R (R Z5364 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2183,Z6280,Z2183,Z2183⟩,⟨Z3333,(R Z6988 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z500,(R (R (R Z4796 u26 26) u76 76) u90 90),Z500,Z500⟩,⟨(R u63 Z1566 63),Z5512,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2388 126),(R (R Z6496 u28 28) u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,Z7212,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5023,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u100 Z1797 100),Z5799,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,Z6660,Z2613,Z2613⟩,⟨Z3786,(R Z7581 u88 88),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4192 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5273 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R Z6844 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1375,Z1375⟩,⟨Z2222,Z6380,Z2222,Z2222⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4864 u76 76) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u30 Z1608 30),(R Z5564 u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u63 Z2417 63),(R (R Z6532 u55 55) u88 88),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3647,(R Z7252 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),Z5964,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2665,Z6717,Z2665,Z2665⟩,⟨Z3835,(R Z7626 u55 55),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R (R Z7740 u28 28) u55 55),(R u1 Z13 1)⟩,⟨Z926,(R Z5142 u84 84),Z926,Z926⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6750,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),(R Z6194 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),(R Z6891 u28 28),(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1450 30),(R (R Z5405 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2249,Z6426,Z2249,Z2249⟩,⟨Z3445,Z7099,Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4917 u84 84) u117 117),Z657,Z657⟩,⟨Z1732,(R Z5717 u109 109),Z1732,Z1732⟩,⟨(R u80 Z2495 80),Z6580,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3719,(R Z7357 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4034 u76 76) u117 117),Z7779,(R u65 Z29 65)⟩,⟨Z973,(R (R Z5197 u26 26) u90 90),Z973,Z973⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨(R u116 Z2910 116),Z6794,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z292,(R (R Z4303 u26 26) u90 90),Z292,Z292⟩,⟨Z1195,(R (R Z5338 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2140,Z6238,Z2140,Z2140⟩,⟨Z3317,Z6914,Z3317,Z3317⟩⟩,⟨⟨(R Z465 u26 26),(R Z4782 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5434,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2280,Z6466,Z2280,Z2280⟩,⟨Z3515,Z7158,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4947 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨(R Z2556 u117 117),(R Z6628 u55 55),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3759,(R Z7518 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4131 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z5238,Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6108,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6817 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4397,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z5368 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z6352,Z2188,Z2188⟩,⟨Z3341,(R Z6995 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z517,(R (R Z4818 u76 76) u109 109),Z517,Z517⟩,⟨(R u63 Z1572 63),Z5516,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2394 126),(R Z6504 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3609,Z7223,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),(R Z5817 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6674,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3801,(R Z7589 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5278,Z1088,Z1088⟩,⟨Z2046,Z6148,Z2046,Z2046⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6857,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4602,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1384,Z1384⟩,⟨Z2228,Z6390,Z2228,Z2228⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩,⟨⟨Z602,(R Z4869 u76 76),Z602,Z602⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6544 u28 28),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3663,Z7258,Z3663,Z3663⟩⟩,⟨⟨Z877,(R (R (R Z5081 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5976,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2697 116),Z6723,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3858,(R Z7638 u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3978 u76 76) u84 84),(R Z7750 u28 28),(R u1 Z17 1)⟩,⟨Z940,(R Z5152 u84 84),Z940,Z940⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6754 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5324 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),Z6895,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,(R (R Z5410 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2258,Z6434,Z2258,Z2258⟩,⟨Z3489,Z7103,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z679 80),Z4927,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1740 100),(R Z5727 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z6588,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,(R Z7491 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4058 u26 26) u90 90),(R Z7841 u55 55),(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5201 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1201,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1201,Z1201⟩,⟨(R Z2160 u58 58),(R Z6252 u88 88),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,Z6955,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4788 u26 26) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 (R Z1521 u26 26) 30),Z5438,(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2306,Z6476,Z2306,Z2306⟩,⟨Z3522,(R Z7171 u55 55),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5790 u109 109),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6638,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z7527 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5261,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),Z6120,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z6830 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4445,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5373 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2197,(R Z6360 u88 88),Z2197,Z2197⟩,⟨Z3355,Z7019,Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4834 u76 76) u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1584,Z5542,Z1584,Z1584⟩,⟨(R u63 Z2404 63),(R Z6512 u88 88),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3620,Z7234,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5828 u109 109) u117 117),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2644 116),(R Z6686 u55 55),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3808,(R Z7593 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4260 u26 26) u90 90),Z141,Z141⟩,⟨Z1109,(R Z5290 u109 109),Z1109,Z1109⟩,⟨Z2054,Z6158,Z2054,Z2054⟩,⟨(R u57 Z3034 57),Z6866,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4639 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1391,Z1391⟩,⟨Z2234,Z6402,Z2234,Z2234⟩,⟨Z3413,Z7083,Z3413,Z3413⟩⟩,⟨⟨Z615,(R Z4874 u76 76),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5617 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6552 u28 28),Z2454,Z2454⟩,⟨Z3677,Z7267,Z3677,Z3677⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1879,Z5984,Z1879,Z1879⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6731,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3862,(R (R Z7692 u28 28) u88 88),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7720 u88 88),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z5095 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6737 u88 88),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4271 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5310,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2062 100),Z6178,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z3059 121),(R Z6882 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4683,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2240,(R Z6412 u28 28),Z2240,Z2240⟩,⟨Z3427,Z7088,Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4887 u76 76),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5625 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6566 u28 28) u55 55),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3707,Z7287,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3990 u76 76),(R Z7756 u28 28),(R u65 Z22 65)⟩,⟨Z961,(R Z5163 u84 84),Z961,Z961⟩,⟨Z1953,Z6032,Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6763 u55 55),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4294 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1177 u88 88),(R (R Z5331 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2112 121),Z6214,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z6903,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z447,(R Z4769 u76 76),Z447,Z447⟩,⟨(R Z1495 u94 94),(R Z5423 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2269,(R Z6448 u55 55),Z2269,Z2269⟩,⟨Z3501,(R Z7124 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z687,(R (R Z4939 u26 26) u90 90),Z687,Z687⟩,⟨(R u100 Z1749 100),(R Z5743 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2521 57),Z6608,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3738,Z7503,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R Z5206 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R Z6805 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4346,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1208,(R (R Z5349 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2175,Z6270,Z2175,Z2175⟩,⟨Z3327,Z6978,Z3327,Z3327⟩⟩,⟨⟨Z493,(R (R (R Z4793 u26 26) u76 76) u90 90),Z493,Z493⟩,⟨(R u63 Z1562 63),Z5488,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6490 u55 55),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z4974,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1791,Z5796,Z1791,Z1791⟩,⟨(R u116 Z2602 116),Z6654,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3782,(R Z7563 u55 55),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4189 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5270,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4539 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1370,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1370,Z1370⟩,⟨Z2212,Z6370,Z2212,Z2212⟩,⟨Z3375,(R Z7042 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z550,(R Z4861 u76 76),Z550,Z550⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5561 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u63 Z2411 63),(R Z6522 u88 88),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R Z7248 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5958,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2651,(R Z6700 u55 55),Z2651,Z2651⟩,⟨Z3829,Z7620,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R Z7733 u28 28),(R u1 Z10 1)⟩,⟨Z917,(R (R Z5119 u84 84) u109 109),Z917,Z917⟩,⟨(R (R Z1921 u109 109) u117 117),Z6004,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2809 126),Z6745,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z6188,Z2070,Z2070⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6888,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5401 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2245,Z6420,Z2245,Z2245⟩,⟨Z3439,Z7092,Z3439,Z3439⟩⟩,⟨⟨(R Z650 u109 109),(R Z4910 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1712,(R Z5629 u109 109),Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z6574,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3713,Z7308,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u76 76) u109 109),(R (R Z7765 u28 28) u55 55),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5193 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1959,Z6048,Z1959,Z1959⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6772,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z289,(R (R (R Z4299 u26 26) u90 90) u117 117),Z289,Z289⟩,⟨Z1191,(R (R Z5335 u26 26) u90 90),Z1191,Z1191⟩,⟨(R u121 Z2125 121),Z6222,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6911,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4776 u76 76) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1499,Z5428,Z1499,Z1499⟩,⟨Z2274,Z6460,Z2274,Z2274⟩,⟨Z3509,Z7141,Z3509,Z3509⟩⟩,⟨⟨Z696,(R (R (R Z4944 u26 26) u90 90) u109 109),Z696,Z696⟩,⟨(R u100 Z1753 100),Z5756,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),Z6618,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3755,(R Z7515 u88 88),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z6100 u55 55),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,Z6284,Z2185,Z2185⟩,⟨Z3335,(R Z6989 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z503,(R (R (R Z4797 u26 26) u76 76) u90 90),Z503,Z503⟩,⟨(R u63 Z1568 63),(R Z5513 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2390 126),(R Z6498 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3579,(R Z7214 u55 55),Z3579,Z3579⟩⟩,⟨⟨Z811,Z5024,Z811,Z811⟩,⟨(R u100 Z1799 100),Z5800,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2629,Z6664,Z2629,Z2629⟩,⟨Z3787,(R Z7583 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4197,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z6845 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4575 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5383 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨Z3382,Z7049,Z3382,Z3382⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4865 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R Z5600 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2423,(R Z6534 u28 28),Z2423,Z2423⟩,⟨Z3649,(R Z7253 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z859,(R (R (R Z5078 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5966,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2693 116),Z6718,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3837,Z7627,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R Z7742 u28 28),(R u1 Z14 1)⟩,⟨Z932,(R Z5146 u84 84),Z932,Z932⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6751,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),(R Z6196 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6892,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4743 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1452 30),(R (R Z5406 u26 26) u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,⟨Z3446,Z7100,Z3446,Z3446⟩⟩,⟨⟨(R u30 Z658 30),(R Z4919 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u36 36),Z5718,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u80 Z2498 80),Z6582,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3722,(R Z7358 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4036 u76 76) u117 117),Z7791,(R u65 Z30 65)⟩,⟨Z976,(R (R Z5198 u26 26) u90 90),Z976,Z976⟩,⟨Z1965,(R Z6058 u88 88),Z1965,Z1965⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z6795 u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨Z293,(R (R Z4304 u26 26) u90 90),Z293,Z293⟩,⟨Z1197,(R (R Z5341 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨Z473,(R (R (R Z4784 u26 26) u76 76) u90 90),Z473,Z473⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5435 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2282 100),Z6468,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3517,Z7159,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5769,Z1757,Z1757⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3760,(R Z7519 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4137 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5239 u109 109),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6114,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6818 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4408 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨Z3351,(R Z6996 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z518,(R (R Z4822 u76 76) u117 117),Z518,Z518⟩,⟨Z1574,(R Z5534 u109 109),Z1574,Z1574⟩,⟨Z2401,(R Z6506 u88 88),Z2401,Z2401⟩,⟨Z3610,Z7224,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z825 1),(R Z5062 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5818 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2640 116),Z6676,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3803,(R Z7590 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4256 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1090 30),Z5279,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2050,Z6150,Z2050,Z2050⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6858,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4614,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5387 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,⟨Z3388,(R Z7057 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z603,(R Z4871 u76 76),Z603,Z603⟩,⟨(R u1 Z1666 1),(R Z5613 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6546 u28 28),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3665,Z7261,Z3665,Z3665⟩⟩,⟨⟨Z880,(R (R (R Z5082 u26 26) u84 84) u90 90),Z880,Z880⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5978,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6725,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3859,(R Z7639 u88 88),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R Z7751 u28 28),(R u1 Z18 1)⟩,⟨Z941,(R Z5155 u84 84),Z941,Z941⟩,⟨(R (R Z1948 u46 46) u54 54),Z6020,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6755,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4288 u26 26) u90 90),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5325 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6896,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1461,Z1461⟩,⟨Z2261,Z6436,Z2261,Z2261⟩,⟨Z3491,Z7104,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z680 80),(R Z4929 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1741 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3732,Z7492,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4059 u26 26) u90 90),(R Z7847 u55 55),(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5202 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1971,Z6074,Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,Z4330,Z297,Z297⟩,⟨Z1203,(R (R Z5345 u26 26) u90 90),Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6256 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,Z6956,Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨Z2310,Z6478,Z2310,Z2310⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z798 80),Z4957,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1787 u36 36),(R Z5791 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6642,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R Z7528 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),Z5263,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2013 71),Z6122,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z6832 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4459,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,(R Z6362 u28 28),Z2198,Z2198⟩,⟨Z3357,(R Z7026 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4835 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1590,(R Z5543 u109 109),Z1590,Z1590⟩,⟨Z2406,(R Z6514 u88 88),Z2406,Z2406⟩,⟨Z3632,(R (R Z7238 u28 28) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R Z5066 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2645 116),(R Z6688 u55 55),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4261 u26 26) u90 90),Z155,Z155⟩,⟨Z1112,Z5296,Z1112,Z1112⟩,⟨(R Z2055 u36 36),Z6160,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3046 121),Z6869,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4649,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1392,Z1392⟩,⟨Z2236,Z6404,Z2236,Z2236⟩,⟨Z3415,(R Z7084 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z618,(R (R Z4876 u76 76) u109 109),Z618,Z618⟩,⟨(R u65 Z1694 65),Z5619,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z6554 u28 28),Z2459,Z2459⟩,⟨Z3689,Z7268,Z3689,Z3689⟩⟩,⟨⟨Z897,(R (R (R Z5086 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨Z1885,(R Z5986 u88 88),Z1885,Z1885⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6732,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3863,(R (R Z7693 u28 28) u88 88),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7724 u88 88),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5102 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6738 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4272 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1127 u94 94),(R (R Z5313 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2067 100),Z6180,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3060 121),Z6884,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨Z3428,Z7089,Z3428,Z3428⟩⟩,⟨⟨Z631,(R Z4904 u84 84),Z631,Z631⟩,⟨(R u65 Z1703 65),(R Z5626 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R (R Z6568 u28 28) u55 55),Z2481,Z2481⟩,⟨Z3708,(R Z7289 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),(R Z7759 u28 28),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5165 u84 84) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,Z6036,Z1954,Z1954⟩,⟨Z2878,Z6765,Z2878,Z2878⟩⟩,⟨⟨Z285,(R (R Z4295 u26 26) u90 90),Z285,Z285⟩,⟨Z1183,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1183,Z1183⟩,⟨(R u121 Z2117 121),Z6216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6905,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R Z4771 u76 76),Z453,Z453⟩,⟨(R Z1496 u94 94),Z5424,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2270 100),(R Z6450 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4941 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1750 100),(R Z5748 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2522 57),Z6610,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,Z7508,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4123 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,Z5212,Z1041,Z1041⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u121 Z2952 121),(R Z6807 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z5350 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨Z3328,(R (R Z6982 u28 28) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z497,(R (R (R Z4794 u26 26) u76 76) u90 90),Z497,Z497⟩,⟨(R u63 Z1563 63),Z5489,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2321 u61 61),(R Z6492 u55 55),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3551,(R Z7204 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5007,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u100 Z1793 100),Z5797,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2605,Z6656,Z2605,Z2605⟩,⟨Z3783,(R Z7568 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4190 u26 26) u90 90),Z87,Z87⟩,⟨(R u30 Z1078 30),Z5271,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2022 71),(R Z6132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z6841 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z334,Z4545,Z334,Z334⟩,⟨Z1372,(R (R Z5379 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨Z3376,(R Z7043 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z555,(R Z4862 u76 76),Z555,Z555⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5562 u109 109) u117 117),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u63 Z2413 63),(R Z6524 u88 88),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3644,(R Z7250 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1857 100),Z5960,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2656,(R Z6708 u55 55),Z2656,Z2656⟩,⟨Z3830,Z7623,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R Z7734 u28 28),(R u1 Z11 1)⟩,⟨Z921,(R (R Z5140 u84 84) u109 109),Z921,Z921⟩,⟨(R (R Z1922 u109 109) u117 117),Z6006,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),(R Z6747 u55 55),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5318 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R Z6190 u88 88),Z2072,Z2072⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6889,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5403 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2246,Z6422,Z2246,Z2246⟩,⟨Z3441,(R Z7096 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4911 u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1720,Z5640,Z1720,Z1720⟩,⟨(R u80 Z2489 80),Z6576,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3716,(R Z7309 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R (R Z7767 u28 28) u55 55),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5194 u26 26) u90 90),Z969,Z969⟩,⟨Z1960,Z6050,Z1960,Z1960⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6775,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z290,(R (R (R Z4300 u26 26) u90 90) u117 117),Z290,Z290⟩,⟨Z1193,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1193,Z1193⟩,⟨(R Z2131 u109 109),Z6224,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6912,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z462,(R Z4777 u76 76),Z462,Z462⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5432,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2276 100),Z6462,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3510,Z7146,Z3510,Z3510⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4945 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),Z5758,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7516 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5233,Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z6102,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6814,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4390 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R Z5366 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,(R Z6292 u55 55),Z2186,Z2186⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z514,(R Z4816 u76 76),Z514,Z514⟩,⟨(R u63 Z1569 63),Z5514,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),(R Z6500 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3603,(R Z7216 u88 88),Z3603,Z3603⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5805,Z1817,Z1817⟩,⟨Z2633,(R Z6670 u55 55),Z2633,Z2633⟩,⟨Z3789,(R Z7584 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4200,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1084 30),Z5275,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2038,Z6142,Z2038,Z2038⟩,⟨(R u57 Z3022 57),(R (R Z6847 u28 28) u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4590 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R Z5384 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2225,Z6384,Z2225,Z2225⟩,⟨Z3384,(R Z7052 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4866 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5604 u117 117),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2432,(R Z6538 u28 28),Z2432,Z2432⟩,⟨Z3651,(R Z7254 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R (R Z5079 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5968,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2694 116),Z6719,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3839,(R Z7629 u55 55),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3911 u26 26) u90 90),(R Z7743 u28 28),(R u1 Z15 1)⟩,⟨Z935,(R Z5148 u84 84),Z935,Z935⟩,⟨Z1928,Z6014,Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6752,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4285 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5322 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z6198,Z2080,Z2080⟩,⟨(R u116 Z3106 116),Z6893,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4746 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1453 30),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨Z3447,Z7101,Z3447,Z3447⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4921 u26 26) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1735 u36 36),Z5719,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2501 u128 128),Z6584,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3725,Z7367,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u76 76),Z7808,(R u65 Z31 65)⟩,⟨Z982,(R (R Z5199 u26 26) u90 90),Z982,Z982⟩,⟨Z1966,(R Z6060 u88 88),Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R Z6796 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R Z4306 u26 26) u90 90),Z294,Z294⟩,⟨Z1199,(R (R Z5342 u26 26) u90 90),Z1199,Z1199⟩,⟨(R (R Z2157 u46 46) u58 58),Z6244,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨Z484,(R (R (R Z4785 u26 26) u76 76) u90 90),Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5436,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2285 100),Z6470,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3519,Z7167,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4949 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z5771,Z1758,Z1758⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3761,(R Z7522 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1060,Z5242,Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z6116,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6825,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4411,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z5370 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2194,Z6356,Z2194,Z2194⟩,⟨Z3352,(R Z6997 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4828 u76 76),Z519,Z519⟩,⟨Z1580,Z5537,Z1580,Z1580⟩,⟨Z2402,(R Z6508 u88 88),Z2402,Z2402⟩,⟨Z3611,(R Z7226 u55 55),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z827 1),(R Z5063 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1848 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2642 116),Z6678,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3805,(R Z7591 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1093 30),Z5282,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2052 u36 36),Z6152,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3032 57),Z6860,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4623 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1389,(R (R Z5388 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2232,(R Z6398 u55 55),Z2232,Z2232⟩,⟨Z3390,Z7064,Z3390,Z3390⟩⟩,⟨⟨Z609,(R (R Z4872 u76 76) u117 117),Z609,Z609⟩,⟨(R u1 Z1672 1),Z5614,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6548 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3671,Z7262,Z3671,Z3671⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1866 100),Z5980,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6726,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3860,(R (R Z7688 u28 28) u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R Z7753 u28 28) u55 55),(R u65 Z19 65)⟩,⟨Z942,(R (R Z5157 u84 84) u109 109),Z942,Z942⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6026 u55 55),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6757,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z267,(R (R Z4290 u26 26) u90 90),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5327 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z6208,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3197 126),Z6897,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z436,(R (R (R Z4760 u76 76) u84 84) u109 109),Z436,Z436⟩,⟨Z1484,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1484,Z1484⟩,⟨(R Z2264 u36 36),Z6438,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3495,(R Z7106 u55 55),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z682 80),Z4931,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1743,(R Z5730 u109 109),Z1743,Z1743⟩,⟨(R u57 Z2515 57),(R Z6600 u55 55),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4060 u26 26) u90 90),(R Z7850 u55 55),Z35⟩,⟨Z1023,(R (R Z5203 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6801,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨Z1205,(R (R Z5346 u26 26) u90 90),Z1205,Z1205⟩,⟨(R (R Z2162 u46 46) u58 58),Z6260,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3324,(R Z6961 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4790 u26 26) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,Z5474,Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),Z6480,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z7184,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z799 80),Z4959,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1788 u36 36),(R (R Z5792 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2587 116),Z6644,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3776,Z7543,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),Z5266,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),Z6124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),(R Z6833 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4523 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5375 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,(R Z6364 u28 28),Z2200,Z2200⟩,⟨Z3359,(R Z7035 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R Z543 u76 76),(R Z4836 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1600 u79 79),(R Z5551 u109 109),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u63 Z2407 63),(R Z6516 u88 88),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3633,(R Z7241 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z5067 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5840,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2646 116),Z6690,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3826,(R (R Z7596 u28 28) u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4262 u26 26) u90 90),Z158,Z158⟩,⟨Z1121,Z5304,Z1121,Z1121⟩,⟨(R u100 Z2057 100),(R Z6166 u55 55),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3047 121),Z6875,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4654,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1393,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1393,Z1393⟩,⟨Z2237,(R Z6406 u88 88),Z2237,Z2237⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z4883 u76 76),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5620,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6556 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3690,Z7278,Z3690,Z3690⟩⟩,⟨⟨Z909,(R Z5088 u84 84),Z909,Z909⟩,⟨Z1888,(R Z5988 u88 88),Z1888,Z1888⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6734,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3864,(R (R (R Z7696 u28 28) u55 55) u88 88),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7727 u88 88),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R Z5107 u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u109 109),Z5998,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6739,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4274 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5314 u26 26) u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2068 100),Z6182,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z3069 u127 127),Z6885,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4711 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨Z3430,Z7090,Z3430,Z3430⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5627 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,Z6570,Z2482,Z2482⟩,⟨Z3710,(R Z7291 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4014 u76 76),(R Z7760 u28 28),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,Z6040,Z1955,Z1955⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6766,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z287,(R (R (R Z4297 u26 26) u90 90) u117 117),Z287,Z287⟩,⟨Z1187,(R (R Z5333 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u121 Z2119 121),Z6218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6906 u88 88),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z455,(R Z4774 u76 76),Z455,Z455⟩,⟨(R Z1497 u94 94),Z5425,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2271,(R Z6452 u88 88),Z2271,Z2271⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4942 u26 26) u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1751 100),(R Z5753 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2535 121),Z6612,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3753,(R (R Z7512 u28 28) u88 88),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4124 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5224,Z1044,Z1044⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6808 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4358,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1248 57),(R (R Z5363 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6276,Z2180,Z2180⟩,⟨Z3331,(R Z6987 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z499,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z499,Z499⟩,⟨Z1564,Z5501,Z1564,Z1564⟩,⟨(R u126 Z2386 126),(R (R Z6494 u28 28) u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,Z7211,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z5014,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u100 Z1796 100),(R Z5798 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2611,Z6658,Z2611,Z2611⟩,⟨Z3784,(R (R Z7578 u28 28) u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4191 u26 26) u90 90),Z88,Z88⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6134,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6843 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5380 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩,⟨⟨Z561,(R Z4863 u76 76),Z561,Z561⟩,⟨Z1606,(R Z5563 u109 109),Z1606,Z1606⟩,⟨(R u63 Z2415 63),(R (R Z6530 u55 55) u88 88),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,(R Z7251 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5962,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,⟨Z3833,Z7624,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7737 u28 28),(R u1 Z12 1)⟩,⟨Z924,(R Z5141 u84 84),Z924,Z924⟩,⟨(R (R Z1923 u109 109) u117 117),Z6008,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z6748,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2073 100),(R Z6192 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6890 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1449 30),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2248,Z6424,Z2248,Z2248⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨(R u80 Z2493 80),Z6578,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3718,(R Z7322 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4030 u76 76),Z7778,(R u65 Z28 65)⟩,⟨Z971,(R (R Z5195 u26 26) u90 90),Z971,Z971⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R u116 Z2905 116),Z6793,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z291,(R (R Z4302 u26 26) u90 90),Z291,Z291⟩,⟨Z1194,(R (R Z5337 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2136,(R Z6232 u55 55),Z2136,Z2136⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6913,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4781 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5433,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2279 100),Z6464,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3512,Z7147,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4946 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6626 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,(R Z7517 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1050,Z5237,Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6104,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6815,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5367 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6350,Z2187,Z2187⟩,⟨Z3339,(R Z6993 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z515,(R Z4817 u76 76),Z515,Z515⟩,⟨(R u63 Z1571 63),Z5515,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2393 126),(R Z6502 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3608,(R Z7217 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z5809,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6672 u55 55),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3792,(R Z7588 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4242,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5277 u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2044,Z6144,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6852,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4598,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5385 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2226,Z6386,Z2226,Z2226⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4868 u76 76) u109 109),Z599,Z599⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6542 u28 28),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3661,(R (R Z7256 u28 28) u55 55),Z3661,Z3661⟩⟩,⟨⟨Z868,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z868,Z868⟩,⟨(R u100 Z1862 100),Z5974,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6720 u88 88),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3854,(R Z7637 u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R Z7749 u28 28),(R u1 Z16 1)⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨(R Z2821 u117 117),(R Z6753 u88 88),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4286 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R u116 Z3117 116),Z6894,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4751 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1455 30),(R (R Z5409 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,⟨Z3449,Z7102,Z3449,Z3449⟩⟩,⟨⟨(R u30 Z669 30),Z4926,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1736 u36 36),Z5720,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z6586,Z2507,Z2507⟩,⟨Z3727,Z7489,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R Z7822 u55 55),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,(R Z6062 u28 28),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6797,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R (R Z4307 u26 26) u90 90),Z295,Z295⟩,⟨Z1200,(R (R Z5343 u26 26) u90 90),Z1200,Z1200⟩,⟨(R (R Z2159 u46 46) u58 58),Z6248,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5437,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2291 u76 76),Z6472,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3521,(R Z7169 u55 55),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4950 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5772,Z1763,Z1763⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6636,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3762,(R Z7526 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5260 u109 109),Z1070,Z1070⟩,⟨(R u71 Z2010 71),Z6118,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4437 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R (R Z5371 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2196,(R Z6358 u88 88),Z2196,Z2196⟩,⟨Z3353,(R Z6998 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z4829 u76 76),Z535,Z535⟩,⟨Z1581,(R Z5538 u117 117),Z1581,Z1581⟩,⟨Z2403,(R Z6510 u88 88),Z2403,Z2403⟩,⟨Z3613,(R Z7227 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z828 1),(R Z5064 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1849 100),(R Z5821 u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2643 116),Z6680,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3806,(R Z7592 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4259 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z6154,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3033 57),Z6865,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4635 u109 109) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1390,Z1390⟩,⟨Z2233,(R Z6400 u55 55),Z2233,Z2233⟩,⟨Z3412,Z7082,Z3412,Z3412⟩⟩,⟨⟨Z612,(R Z4873 u76 76),Z612,Z612⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6550 u28 28),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3675,Z7266,Z3675,Z3675⟩⟩,⟨⟨Z887,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z887,Z887⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z6728,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3861,(R (R Z7690 u28 28) u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨Z943,(R Z5158 u84 84),Z943,Z943⟩,⟨Z1951,(R Z6028 u55 55),Z1951,Z1951⟩,⟨(R (R Z2875 u117 117) u127 127),Z6760,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4291 u26 26) u90 90),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5329 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6210,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),Z6898,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,(R (R Z4765 u76 76) u84 84),Z440,Z440⟩,⟨Z1485,(R (R Z5415 u26 26) u90 90),Z1485,Z1485⟩,⟨(R Z2266 u36 36),Z6440,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3498,(R Z7107 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R Z4937 u26 26) u90 90),Z683,Z683⟩,⟨Z1744,(R Z5734 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6602,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3735,Z7496,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1027,Z1027⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u121 Z2949 121),Z6802,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4338 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R (R Z5347 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2166,Z6264,Z2166,Z2166⟩,⟨Z3325,Z6968,Z3325,Z3325⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1557 63),Z5476,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6482,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z800 80),Z4960,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1789 u36 36),(R Z5793 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2590 116),(R Z6650 u55 55),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3778,Z7554,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4178 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),Z5268,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6126 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6835 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4527,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,(R (R Z5376 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2206,Z6366,Z2206,Z2206⟩,⟨Z3372,Z7039,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4859 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5553,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2408,(R Z6518 u88 88),Z2408,Z2408⟩,⟨Z3635,(R Z7244 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5069 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),Z5954,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2647 116),Z6692,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3827,Z7609,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4263 u26 26) u90 90),Z162,Z162⟩,⟨(R (R Z1123 u88 88) u94 94),Z5305,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2059,(R Z6168 u55 55),Z2059,Z2059⟩,⟨(R u121 Z3048 121),Z6878,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4663,Z387,Z387⟩,⟨Z1427,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1427,Z1427⟩,⟨Z2238,(R Z6408 u88 88),Z2238,Z2238⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨Z621,(R (R Z4885 u76 76) u117 117),Z621,Z621⟩,⟨(R u65 Z1698 65),Z5622,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3691,Z7279,Z3691,Z3691⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5089 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6735,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3866,(R Z7709 u88 88),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39975 ok39975)
