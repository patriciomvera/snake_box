import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29457 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5100699659) (lf 90117) (lf 90117)) (node (lf 11544076450) (lf 139646432968756) (lf 11544076450) (lf 11544076450)) (node (lf 132506252353681) (lf 134702523777060) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800663) (lf 909828290939273254) (lf 8523800663) (lf 8523800663))) (node (node (lf 614411) (lf 1080987064931844192) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1080963973643862070) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 14161191059) (lf 954857684640038952) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 981901273039798348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 828750301761896460) (lf 123709890896033) (lf 123709890896033)) (lf 3244363)) (node (node (lf 88521223348365) (lf 819749694476828716) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 1144040757645852772) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177901) (lf 891813891356016662) (lf 16175177901) (lf 16175177901)) (lf 3408249))) (node (node (node (lf 1138823) (lf 100059853537291) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1053958868151468084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 1103496269324222506) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 891813893100847152) (lf 25233924214) (lf 25233924214))) (node (node (lf 774704907479523466) (lf 7822194192156302082076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 116553870311488) (lf 62126769446959) (lf 62126769446959)) (node (lf 999920078253867162) (lf 7674593206973476683784) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 10256777031044682629126) (lf 128649974415400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532509) (lf 1117015860944044108) (lf 532509) (lf 532509)) (node (lf 55531981545509) (lf 7453277316283856453644) (lf 55531981545509) (lf 55531981545509)) (lf 3424599)) (node (node (lf 4228112407) (lf 1116987273641459756) (lf 4228112407) (lf 4228112407)) (node (lf 5436399685) (lf 1103478674856214536) (lf 5436399685) (lf 5436399685)) (node (lf 140203907735727) (lf 891813891624452122) (lf 140203907735727) (lf 140203907735727)) (lf 9060024331))) (node (node (node (lf 1409392645) (lf 9328951360) (lf 1409392645) (lf 1409392645)) (node (lf 15771984035) (lf 1117012562409111604) (lf 15771984035) (lf 15771984035)) (node (lf 52232641470487) (lf 1103490773510832196) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243271902) (lf 999906881764573252) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1433735) (lf 819740898383806492) (lf 1433735) (lf 1433735)) (node (lf 131953275011216) (lf 1117009263874179136) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825498701903) (lf 7674701293364533772296) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 1319061) (lf 6711509032) (lf 1319061) (lf 1319061)) (node (lf 1144019320927797406) (lf 1035944469373681748) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577781959) (lf 8781587004781436207116) (lf 16577781959) (lf 16577781959)) (lf 3391845)) (node (node (lf 10625612834976808796176) (lf 963864884968865836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128656485138570) (lf 1103512759985618956) (lf 128656485138570) (lf 128656485138570)) (node (lf 16175194321) (lf 936849888300892192) (lf 16175194321) (lf 16175194321)) (lf 1008892087498440732))) (node (node (node (lf 73735) (lf 139646433067019) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1080992560946430004) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068487) (lf 7231754255613330292744) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 11879456909) (lf 1116978477548437532) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1035951066443415616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621479582) (lf 6124985642184786214924) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244351)) (node (node (lf 120407060603027) (lf 1144040757645852712) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 9150639020528540401750) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 891813891221798932) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3285391)) (node (node (lf 11208532131) (lf 100062269456436) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1103490770423824406) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7674638258362913259556) (lf 2007251) (lf 2007251)) (lf 128652189450280)))) (node (node (node (node (lf 155659) (lf 119856096297012) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 123151745384500) (lf 30239321546787) (lf 30239321546787)) (node (lf 131956429430928) (lf 1103503965503078436) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986667575) (lf 7305793449980110340134) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 126452897726564) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 7305604282303086018568) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 14161240211) (lf 1053936877918584872) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 1080980466318344268) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 7674584201973245181964) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 990879889489084564) (lf 8264961094718503436332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14228693124) (lf 9150666050922397696102) (lf 14228693124) (lf 14228693124)) (node (lf 69826572574827) (lf 7674737329858134196246) (lf 69826572574827) (lf 69826572574827)) (lf 3506553))) (node (node (node (lf 1204363) (lf 1008906378532012043) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 981902372551442484) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 1103490772168654896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007277) (lf 7305766433879904206896) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 85766202359836) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 6711509056) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 828759097586614280) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 12282159251) (lf 100062269456424) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1080990361923141708) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 936849886958714892) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987)) (node (node (lf 10805829783) (lf 981879282807177260) (lf 10805829783) (lf 10805829783)) (node (lf 180325276237892) (lf 1103490769484300296) (lf 180325276237892) (lf 180325276237892)) (node (lf 140203773452463) (lf 7674737332057157451802) (lf 140203773452463) (lf 140203773452463)) (lf 123154362793995))) (node (node (node (lf 4630814725) (lf 131948912050187) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1053965465221333044) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 1103512763743715396) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148553160883421374) (lf 999907981276201030) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1140957193) (lf 819740900799725596) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 117654455763008) (lf 3691405347) (lf 3691405347)) (node (lf 105785658223678075989245982) (lf 8191237149027105013768) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244337)) (node (node (lf 12416458889) (lf 1117009263874179112) (lf 12416458889) (lf 12416458889)) (node (lf 4362477601) (lf 9371981933915436531796) (lf 4362477601) (lf 4362477601)) (node (lf 9076870067985174806694) (lf 828752501322055700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 123705863954589) (lf 1008900881242652716) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921869) (lf 134702523645972) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177905) (lf 7305793446681575456800) (lf 16175177905) (lf 16175177905)) (lf 9328558120))) (node (node (node (lf 1122439) (lf 1053958868151468043) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1144050653250650164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101255893) (lf 5903624711100845686792) (lf 15101255893) (lf 15101255893)) (lf 3293449)) (node (node (lf 14026940553) (lf 1080949679992700956) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 1144037459110920256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (lf 3457347)) (node (node (lf 8043492070650799079562) (lf 94562295382060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 8634085152666482901082) (lf 15235375299) (lf 15235375299)) (node (lf 130307900137643) (lf 7305793440084505690132) (lf 130307900137643) (lf 130307900137643)) (lf 3408241)) (node (node (lf 11476983971) (lf 1116992771199516724) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1103473178908606496) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 936849888569327652) (lf 2023603) (lf 2023603)) (lf 94561490010119)))) (node (node (node (node (lf 548883) (lf 9328951348) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 131948912148532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1103489671985922086) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 8191246172719034187814) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000833945388945089052676) (lf 1144046255204073483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 9371909859828724056118) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 7305631303900850290696) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 10182836931262867980292) (lf 100059182432296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12013887643) (lf 1080981565829988428) (lf 12013887643) (lf 12013887643)) (node (lf 7181459523) (lf 7453232280287582666764) (lf 7181459523) (lf 7181459523)) (lf 3342673)) (node (node (lf 1302559) (lf 954857684640202796) (lf 1302559) (lf 1302559)) (node (lf 5839118407) (lf 9372063014101892137072) (lf 5839118407) (lf 5839118407)) (node (lf 110621361578709332567638062) (lf 7305631313796454940698) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3416479))) (node (node (node (lf 1597587) (lf 116553870213127) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 1053959967663112244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681647124) (lf 134702926594110) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 7674737344151785357360) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 981870486713958428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 139646433067072) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101304989) (lf 882806691161735176) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 100615985488019) (lf 123151745286184) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608588390430) (lf 1144050653250650188) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400242012121219110) (lf 7674701295563557027852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 12819095707) (lf 1080958476085723180) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1103512759717183496) (lf 1663051) (lf 1663051)) (node (lf 1144046262788341934) (lf 7231871362397781671968) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 85771235524636))) (node (node (node (lf 13221568645) (lf 119852807847947) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 128649974808628) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134471) (lf 1103496271471706186) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 1071978769453793374) (lf 3260675) (lf 3260675))) (node (node (lf 2214731785) (lf 954848888547180572) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1117010363385823296) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862871) (lf 8191246156226359771144) (lf 140202833862871) (lf 140202833862871)) (lf 3424565)) (node (node (lf 828750302433935496) (lf 1117010363385823272) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033746499) (lf 981902373222563926) (lf 5033746499) (lf 5033746499)) (node (lf 1966310) (lf 7305658332095684329492) (lf 1966310) (lf 1966310)) (lf 3457383)) (node (node (lf 15100813457) (lf 1144008871808630828) (lf 15100813457) (lf 15100813457)) (node (lf 12248998395249496195084) (lf 1103492969312894996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7674737335355692335136) (lf 974947) (lf 974947)) (lf 5100601355))) (node (node (node (lf 1122313) (lf 1144031961552699403) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 981884780365217846) (lf 3288719403) (lf 3288719403)) (node (lf 1843415) (lf 7010429355525432049672) (lf 1843415) (lf 1843415)) (lf 3260685)) (node (node (lf 7674638256168252833928) (lf 8855446047466539712540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 136347495727168) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556703776) (lf 7674512144379207122956) (lf 193520556703776) (lf 193520556703776)) (lf 3293511)) (node (node (lf 15944730714125) (lf 981879282806980652) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778560579) (lf 1144034160576069722) (lf 6778560579) (lf 6778560579)) (node (lf 129207851638955) (lf 8191246162823429537812) (lf 129207851638955) (lf 129207851638955)) (lf 3506545)) (node (node (lf 15235113123) (lf 117653516058676) (lf 15235113123) (lf 15235113123)) (node (lf 6510223439) (lf 1103486373048336416) (lf 6510223439) (lf 6510223439)) (node (lf 1108019663920054450) (lf 7674737337554715590692) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94563100622859)))) (node (node (node (node (lf 1138821) (lf 131948911951883) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 981901273039798324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 1103512761730449446) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 891813892698193962) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 1008892084880736284) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 1144014369366769718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 14295474325) (lf 117653515960360) (lf 14295474325) (lf 14295474325)) (node (lf 11946770586) (lf 1053962166686400588) (lf 11946770586) (lf 11946770586)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 6375612447) (lf 94564711399468) (lf 6375612447) (lf 6375612447)) (node (lf 117661100425350) (lf 1103469878763061256) (lf 117661100425350) (lf 117661100425350)) (node (lf 140203907735787) (lf 7674611231267590848538) (lf 140203907735787) (lf 140203907735787)) (lf 3441023))) (node (node (node (lf 872488965) (lf 119852807749643) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 119853479051316) (lf 11611234467) (lf 11611234467)) (node (lf 14832804037) (lf 134705074077790) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884563509310) (lf 936853188446388286) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 1053928081825628188) (lf 1433745) (lf 1433745)) (node (lf 131953275027628) (lf 116554944118848) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332690034775) (lf 999900281473581064) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 1319063) (lf 136347495432232) (lf 1319063) (lf 1319063)) (node (lf 17114325167) (lf 8634058127770183745620) (lf 17114325167) (lf 17114325167)) (node (lf 15504007335) (lf 8191246158425383026700) (lf 15504007335) (lf 15504007335)) (lf 3473761)) (node (node (lf 14966841503) (lf 8486457131592242069548) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 134702523580428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713616) (lf 7231916398394055458848) (lf 202317723713616) (lf 202317723713616)) (lf 85771235721244))) (node (node (node (lf 11074183301) (lf 6711509003) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1053968763756265524) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650887) (lf 1103512764549021776) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 7674755369545411149892) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 85768618377244) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 1053962166686400576) (lf 3557187621) (lf 3557187621)) (node (lf 140202699612319) (lf 5534689831825006821388) (lf 140202699612319) (lf 140202699612319)) (lf 3408183)) (node (node (lf 10404368998033136959498) (lf 1117015860944044072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 9150593984532266614870) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 7231916391796985692180) (lf 1925227) (lf 1925227)) (lf 3457387)) (node (node (lf 2885984291) (lf 954863182198259764) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 1103473178237517846) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6494019616045590200356) (lf 679987) (lf 679987)) (lf 9060515880))) (node (node (node (lf 1138699) (lf 1144034160575987723) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1116992771199598646) (lf 3154468903) (lf 3154468903)) (node (lf 2040021) (lf 8191020976244990836744) (lf 2040021) (lf 2040021)) (lf 3211535)) (node (node (lf 3422724115) (lf 9150638988642703196188) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1117021358502264896) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321425) (lf 6272586616372495335436) (lf 15101321425) (lf 15101321425)) (lf 3457353)) (node (node (lf 88521223397517) (lf 1053936877918650412) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778691653) (lf 8855473106447699329120) (lf 6778691653) (lf 6778691653)) (node (lf 1062978719843958954) (lf 7305658333195195957270) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473779)) (node (node (lf 55528357437477) (lf 126450682822708) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192781) (lf 1103503965234642976) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 7674638259462424887334) (lf 8121147495) (lf 8121147495)) (lf 1080958476085461003))))) (node (node (node (node (node (lf 155653) (lf 116553870114827) (lf 155653) (lf 155653)) (node (lf 11074289796) (lf 116553870311476) (lf 11074289796) (lf 11074289796)) (node (lf 16107962577) (lf 1103489671851704356) (lf 16107962577) (lf 16107962577)) (node (lf 8523800631) (lf 936849888703545382) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155211) (lf 1080987063388209163) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1116992771199696950) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 7674521149379438624776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157)) (node (node (lf 10403111059) (lf 963864884028997672) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1008922871206674508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 7305631306099873546252) (lf 15101206689) (lf 15101206689)) (lf 3293515)) (node (node (lf 121506840682637) (lf 819749695282135084) (lf 121506840682637) (lf 121506840682637)) (node (lf 13222035588) (lf 1080992560946430052) (lf 13222035588) (lf 13222035588)) (node (lf 131957302050988) (lf 936849887629803542) (lf 131957302050988) (lf 131957302050988)) (lf 3424633))) (node (node (node (lf 1204359) (lf 100060658843659) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1080980466318344244) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134419) (lf 1103512761998884906) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 936849889374634032) (lf 25233924214) (lf 25233924214))) (node (node (lf 139275) (lf 774704904525938716) (lf 139275) (lf 139275)) (node (lf 35737416605737) (lf 117653516156992) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253801626) (lf 7231889363602151653384) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553)) (node (node (lf 10256777044239291965446) (lf 131948911951912) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 434221) (lf 131948912345164) (lf 434221) (lf 434221)) (node (lf 195719848542276) (lf 882806691430170636) (lf 195719848542276) (lf 195719848542276)) (lf 3490135)) (node (node (lf 6375596055) (lf 1144008871808335916) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 134702523547656) (lf 4765294601) (lf 4765294601)) (node (lf 140203773485287) (lf 936849887898239002) (lf 140203773485287) (lf 140203773485287)) (lf 100064618266635))) (node (node (node (lf 2483134469) (lf 126450682822667) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1144034160575987764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834326425623) (lf 1103492972534120516) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 1071964475802632260) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1433759) (lf 7822239228152575868956) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1144030862041055296) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (lf 3326251)) (node (node (lf 12416360585) (lf 963886874261880872) (lf 12416360585) (lf 12416360585)) (node (lf 4362592305) (lf 1053958868151599188) (lf 4362592305) (lf 4362592305)) (node (lf 16577781927) (lf 7231799298206673846292) (lf 16577781927) (lf 16577781927)) (lf 3424613)) (node (node (lf 10625756950164884652048) (lf 981879283478380588) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128657491845258) (lf 1103469879568367636) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194289) (lf 999900283084193824) (lf 16175194289) (lf 16175194289)) (lf 1116978478555529244))) (node (node (node (lf 188423) (lf 116557293060180) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1117021358502264884) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 7305541231908302716936) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 14026940557) (lf 1144000075715313692) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1053965465221333056) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621446814) (lf 6272559594774731063308) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3309887)) (node (node (lf 14698127515) (lf 1117021358502264872) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 9150666042126304673878) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 936849887495585812) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)) (node (node (lf 11476967587) (lf 1035927976698888244) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1103496267982045206) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8191147092427720228900) (lf 2007219) (lf 2007219)) (lf 136348502523944)))) (node (node (node (node (lf 286731) (lf 123154362794036) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 6711509044) (lf 56628540153895) (lf 56628540153895)) (node (lf 131956429430928) (lf 1103475378334548006) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114800375) (lf 7674728331454972461094) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 131948912345099) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350227) (lf 7674539163777948139528) (lf 122610379350227) (lf 122610379350227)) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 1080958476085461032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 1117009263874179148) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 3440973)) (node (node (lf 990879889489084556) (lf 819749696892747820) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 9372063008604333998182) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8191246163922941165590) (lf 69826572574823) (lf 69826572574823)) (lf 3539321))) (node (node (node (lf 1335435) (lf 1053942375476805643) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 1008923970718318644) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1744981) (lf 1103496269726875696) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 7305793455477668479024) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 85767007666204) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 128649974612032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853205) (lf 7231916385199915925512) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 14429642899) (lf 116553870213160) (lf 14429642899) (lf 14429642899)) (node (lf 69823350956087) (lf 1117019159478976588) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848296484) (lf 1071957875780075532) (lf 195719848296484) (lf 195719848296484)) (lf 3473755)) (node (node (lf 12819112095) (lf 1008900880974053420) (lf 12819112095) (lf 12819112095)) (node (lf 180324605132808) (lf 1103492968507588616) (lf 180324605132808) (lf 180324605132808)) (node (lf 1144046262788374758) (lf 828752502127362080) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 136348502523915))) (node (node (node (lf 9463472261) (lf 136347495432203) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 1080987063388209204) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672326) (lf 1103496271203270726) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 8486322014807327686684) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 1035945568885194816) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195735) (lf 8781532959386884407304) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 1319049) (lf 1144030862041055272) (lf 1319049) (lf 1319049)) (node (lf 1597507) (lf 9150639019429028773972) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 7674584206371291693076) (lf 16712081639) (lf 16712081639)) (lf 3359079)) (node (node (lf 10805813393) (lf 8855446056262632734764) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 1103486372243030036) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 7674728328156437577760) (lf 132507057660081) (lf 132507057660081)) (lf 100059182333963))) (node (node (node (lf 1237127) (lf 1053958870366240852) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 100060658925622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711868629) (lf 6124985639985762959368) (lf 16711868629) (lf 16711868629)) (lf 3178765)) (node (node (lf 11879587985) (lf 8855392004271011168284) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 126450683117632) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818512) (lf 7231790286609372577804) (lf 193520556818512) (lf 193520556818512)) (lf 3211591)) (node (node (lf 1286173) (lf 94563100688428) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 7674728321559367811092) (lf 131407411962059) (lf 131407411962059)) (lf 3441009)) (node (node (lf 12013854883) (lf 1144014369366392884) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1103475377931894816) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1071957877390688292) (lf 1859795) (lf 1859795)) (lf 94561490010123)))) (node (node (node (node (lf 548899) (lf 126450682724363) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 136347495530548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 1103490771497566246) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 828759099868315690) (lf 17114783959) (lf 17114783959))) (node (node (lf 81000834017446539126980612) (lf 774704900767809564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1008906378800791606) (lf 12819226791) (lf 12819226791)) (node (lf 121510733439131) (lf 7674566185375712411656) (lf 121510733439131) (lf 121510733439131)) (lf 3326231)) (node (node (lf 10182981046450943836164) (lf 4295393320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142506) (lf 1117010363385823308) (lf 12752142506) (lf 12752142506)) (node (lf 7181459491) (lf 7674593209172499939340) (lf 7181459491) (lf 7181459491)) (lf 3375445)) (node (node (lf 2214846491) (lf 963864884029161516) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 1103458883646619656) (lf 6912925767) (lf 6912925767)) (node (lf 110621361578709332299202606) (lf 7453205266386399789082) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3359103))) (node (node (node (lf 1597603) (lf 116553870213131) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1117010363385823284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 134703329247300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 8191246178216592326704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 1008892084880834588) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 963886874261880896) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832803997) (lf 891813890416492552) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 6711410728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 8634040113371674230868) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 7305793435686459179020) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342687)) (node (node (lf 14966579355) (lf 1116987273641558060) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 1103463281961631756) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712696983726) (lf 7305658338692754096160) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 85770967187484))) (node (node (node (lf 10000375941) (lf 123154362794060) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 131948912345140) (lf 3020201997) (lf 3020201997)) (node (lf 14967038151) (lf 1103503968053215306) (lf 14967038151) (lf 14967038151)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391))) (node (node (lf 3288473609) (lf 963856087936139292) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1144031961552699456) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862815) (lf 8781541966586139164680) (lf 140202833862815) (lf 140202833862815)) (lf 3473717)) (node (node (lf 1269787) (lf 1144031961552699432) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 8634058128869695373398) (lf 5570617411) (lf 5570617411)) (node (lf 2031846) (lf 7674593213570546450452) (lf 2031846) (lf 2031846)) (lf 3359083)) (node (node (lf 1008894837821505680) (lf 9371999926323713490988) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920104460) (lf 1103496267847827476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 8191246169420499304480) (lf 974931) (lf 974931)) (lf 116557292929064))) (node (node (node (lf 2751602697) (lf 1008926169741606923) (lf 2751602697) (lf 2751602697)) (node (lf 3288719399) (lf 1008906378532094006) (lf 3288719399) (lf 3288719399)) (node (lf 2040023) (lf 7231790284410349322248) (lf 2040023) (lf 2040023)) (lf 3293453)) (node (node (lf 1204243) (lf 9371954881531346681884) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 139646433263680) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321437) (lf 8191020978444014092300) (lf 15101321437) (lf 15101321437)) (lf 3342663)) (node (node (lf 18143888187405) (lf 1008900880973856812) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 9372063002007264231514) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071986469458690250) (lf 7305631311597431685142) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 119852807749684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7583965263) (lf 1103489671583268896) (lf 7583965263) (lf 7583965263)) (node (lf 2040053) (lf 8191246171619522560036) (lf 2040053) (lf 2040053)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 136347495333899) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1008922871206674484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1103478677137915946) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7674737340853250474026) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 85768618180636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 954848892909928580) (lf 119852807651368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465551409306) (lf 123152013983820) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 2080595991) (lf 1035922479140831276) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 1103472077786349576) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090799) (lf 8191120065332397817882) (lf 132507192090799) (lf 132507192090799)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 123154362794048) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 1035947767908483124) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295802005) (lf 134706147819630) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884026638398) (lf 891820490707484740) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302667) (lf 1080949679992504348) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 1035944469373550656) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825498701915) (lf 1071957875511640072) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 12416376969) (lf 139646432968744) (lf 12416376969) (lf 12416376969)) (node (lf 17114325151) (lf 9150566961834990714964) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 8191264172823892541452) (lf 16577847527) (lf 16577847527)) (lf 3490145)) (node (node (lf 1318945) (lf 8634031084182186917932) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1103489670241091596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 7305703374689027883040) (lf 202317723713584) (lf 202317723713584)) (lf 954848891969896476))) (node (node (node (lf 13221666949) (lf 128649974611979) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1080990361923141684) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430036119) (lf 1103512765488545886) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795))) (node (node (lf 5436219409) (lf 1035913683047809052) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 1117012562409111616) (lf 3557072917) (lf 3557072917)) (node (lf 140202699579551) (lf 5682263784414951669772) (lf 140202699579551) (lf 140202699579551)) (lf 3424567)) (node (node (lf 10671595675) (lf 126450683117608) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 1053959967663226966) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 7305703368091958116372) (lf 61030076604459) (lf 61030076604459)) (lf 3506539)) (node (node (lf 2886000675) (lf 963870381587218484) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1103478675795738646) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 828755800930730020) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9328951336))) (node (node (node (lf 106507) (lf 123154362826848) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 954863182198439990) (lf 4228243499) (lf 4228243499)) (node (lf 2040033) (lf 8781316786604770230280) (lf 2040033) (lf 2040033)) (lf 3244303)) (node (node (lf 1812127763) (lf 94561490010152) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1144042956669141056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321377) (lf 828747003226963980) (lf 15101321377) (lf 15101321377)) (lf 3490121)) (node (node (lf 121506840682651) (lf 1080958476085526572) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 9371981940512506298464) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071985919098699946) (lf 828759098526138390) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506547)) (node (node (lf 55528894308389) (lf 128649974513716) (lf 55528894308389) (lf 55528894308389)) (node (lf 7584096337) (lf 1103512761327796256) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 855785095410728998) (lf 8121147479) (lf 8121147479)) (lf 4295393287))))) (node (node (node (node (node (lf 286725) (lf 117653515960331) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 117653516156980) (lf 94569074278532) (lf 94569074278532)) (node (lf 15034097808) (lf 1103490771363348516) (lf 15034097808) (lf 15034097808)) (node (lf 7986798679) (lf 999900283486847014) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 7896161326730020814902) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 828747002958528520) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227925)) (node (node (lf 12013723795) (lf 981879282806915112) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 116554944118860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714698912) (lf 7453205258689818394636) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342667)) (node (node (lf 121506572181645) (lf 7822239236948668891180) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 1144046255204073572) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 1335431) (lf 954863182198259723) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1117009263874179124) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 134702523875376) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 999900284157935664) (lf 3080313) (lf 3080313))) (node (node (lf 253969) (lf 8633850931400998748188) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 119852807848000) (lf 62125695672361) (lf 62125695672361)) (node (lf 990912328639266970) (lf 7305676339897124077576) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 136347495333928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434205) (lf 136347495727180) (lf 434205) (lf 434205)) (node (lf 195719848542244) (lf 891813890684928012) (lf 195719848542244) (lf 195719848542244)) (lf 3359067)) (node (node (lf 6375858207) (lf 954857684640301100) (lf 6375858207) (lf 6375858207)) (node (lf 5436399625) (lf 1103486371437723656) (lf 5436399625) (lf 5436399625)) (node (lf 131407411994799) (lf 7674701303260138422298) (lf 131407411994799) (lf 131407411994799)) (lf 9060220939))) (node (node (node (lf 4630618117) (lf 128649974513671) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 123152013983796) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1103496271069052996) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 909835988728627270) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 783713206245867654) (lf 7896026204447548293148) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 3691421747) (lf 981902372551442496) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 7453367386077380771848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)) (node (node (lf 1220745) (lf 116554944118824) (lf 1220745) (lf 1220745)) (node (lf 4362592289) (lf 1080980466318475348) (lf 4362592289) (lf 4362592289)) (node (lf 15503777959) (lf 828747003763834900) (lf 15503777959) (lf 15503777959)) (lf 3457381)) (node (node (lf 10625756967207516225552) (lf 8634058105779951190060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1053962173196812426) (lf 1103473178103300116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507191877809) (lf 7231979448788838760480) (lf 132507191877809) (lf 132507191877809)) (lf 94567328481320))) (node (node (node (lf 319495) (lf 1035944471588290644) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1144042956669141044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068439) (lf 7674476113383164837896) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 10805715081) (lf 1008892084881031196) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 1080987063388209216) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144036915530088606) (lf 6493920523659648335884) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3350935)) (node (node (lf 14698143899) (lf 1144042956669141032) (lf 14698143899) (lf 14698143899)) (node (lf 15235342531) (lf 9372062999808240975958) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245347) (lf 999900282278887444) (lf 131407546245347) (lf 131407546245347)) (lf 3342703)) (node (node (lf 12013838499) (lf 1053942375476805684) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1103503964563554326) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 882806693040783396) (lf 2023651) (lf 2023651)) (lf 139647037456424)))) (node (node (node (node (lf 548875) (lf 123154631229492) (lf 548875) (lf 548875)) (node (lf 56628003266595) (lf 126450682921012) (lf 56628003266595) (lf 56628003266595)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8191237165519779430438) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 136348502524004) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 963870382527004726) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 828750301493461000) (lf 122610379350219) (lf 122610379350219)) (lf 3227927)) (node (node (lf 1220629) (lf 1116987273641295912) (lf 1220629) (lf 1220629)) (node (lf 12819259547) (lf 981902372551442508) (lf 12819259547) (lf 12819259547)) (node (lf 6778806339) (lf 7231871351402665394188) (lf 6778806339) (lf 6778806339)) (lf 3457357)) (node (node (lf 990878240020267148) (lf 9371765739143089799212) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839052867) (lf 9150666053121420951658) (lf 5839052867) (lf 5839052867)) (node (lf 69826438324327) (lf 6272613645666841002010) (lf 69826438324327) (lf 69826438324327)) (lf 3187075))) (node (node (node (lf 1597579) (lf 1080963973643681803) (lf 1597579) (lf 1597579)) (node (lf 1333091880732491784) (lf 117654455762996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 46734814781461) (lf 1103503966308384816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 7674728336952530599984) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 954848888547082268) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 131948912148544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832853149) (lf 7305703361494888349704) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 12282224791) (lf 117653516058664) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 1117024657037197388) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 7305766414088694906892) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 14966595743) (lf 94564711497772) (lf 14966595743) (lf 14966595743)) (node (lf 180325276237832) (lf 1103496267042521096) (lf 180325276237832) (lf 180325276237832)) (node (lf 1080995317913796782) (lf 7305649331493499338784) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 85770967089180))) (node (node (node (lf 10000343173) (lf 139646432968715) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1117015860944044084) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 1103503967784779846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 936859785516154954) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 9371765730346996776988) (lf 3288473613) (lf 3288473613)) (node (lf 11289650596080848748562) (lf 1053959967663112256) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 140202833862875) (lf 7453376393276635529224) (lf 140202833862875) (lf 140202833862875)) (lf 3309875)) (node (node (lf 1515681) (lf 117654455762984) (lf 1515681) (lf 1515681)) (node (lf 4765294659) (lf 9150666041026793046100) (lf 4765294659) (lf 4765294659)) (node (lf 16644964582) (lf 828753600833699860) (lf 16644964582) (lf 16644964582)) (lf 3408231)) (node (node (lf 15100813469) (lf 1080958476085919788) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 1103489670777962516) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 8191237162221244547104) (lf 16174948529) (lf 16174948529)) (lf 4295294987))) (node (node (node (lf 1368199) (lf 1144030862041055243) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 954863182198341686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761493) (lf 6493920521460625080328) (lf 1761493) (lf 1761493)) (lf 3195149)) (node (node (lf 14027071633) (lf 9150548916650155622428) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 128649974808640) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818464) (lf 7305577262904345001996) (lf 193520556818464) (lf 193520556818464)) (lf 3227975)) (node (node (lf 18143888236565) (lf 954857684640104492) (lf 18143888236565) (lf 18143888236565)) (node (lf 5167947843) (lf 1053962166686482522) (lf 5167947843) (lf 5167947843)) (node (lf 131407411962027) (lf 8191237155624174780436) (lf 131407411962027) (lf 131407411962027)) (lf 3457393)) (node (node (lf 15235080355) (lf 5100798004) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 1103478676466827296) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7305793448880598712356) (lf 1859763) (lf 1859763)) (lf 819749699241558060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974415367) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 139646433067060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 1103496269055787046) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 7305703380186586021930) (lf 17114783927) (lf 17114783927))) (node (node (lf 95117487743109) (lf 85765396955164) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 8855446061760190873654) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 828752500516749320) (lf 121510733373595) (lf 121510733373595)) (lf 3162395)) (node (node (lf 10537312403) (lf 5100699688) (lf 10537312403) (lf 10537312403)) (node (lf 12752142490) (lf 1144031961552699468) (lf 12752142490) (lf 12752142490)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (lf 3391829)) (node (node (lf 2214846487) (lf 981879282807078956) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1103463281693196296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361574202983892762670) (lf 828753601236353050) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 116557561364544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 1144031961552699444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 186922681532436) (lf 134703463465030) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640414) (lf 882809992917844030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187975) (lf 85768618278940) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 981901273039798336) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008927827197329564) (lf 909828288926007304) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408169)) (node (node (lf 1237141) (lf 128649974513704) (lf 1237141) (lf 1237141)) (node (lf 12819292319) (lf 9150548947436481200212) (lf 12819292319) (lf 12819292319)) (node (lf 16040911075) (lf 7674728317161321299980) (lf 16040911075) (lf 16040911075)) (lf 3408225)) (node (node (lf 12819095703) (lf 1144008871808434220) (lf 12819095703) (lf 12819095703)) (node (lf 58829174300739) (lf 1103472078054785036) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974385) (lf 7305676353091263610912) (lf 1974385) (lf 1974385)) (lf 85766202163211))) (node (node (node (lf 11074117765) (lf 123151745384459) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 136347495727156) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 1103512764146368586) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 8191237178713918963774) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 981870486714056732) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 1008926169741606976) (lf 1466531) (lf 1466531)) (node (lf 140202699612375) (lf 8191291192222633558024) (lf 140202699612375) (lf 140202699612375)) (lf 3506485)) (node (node (lf 10404098780955983101962) (lf 123152013983784) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 9150566962934502342742) (lf 6644359235) (lf 6644359235)) (node (lf 16644964582) (lf 8781397857995132813332) (lf 16644964582) (lf 16644964582)) (lf 3391851)) (node (node (lf 1335331) (lf 100059853537332) (lf 1335331) (lf 1335331)) (node (lf 1495237412451287052) (lf 1103512760522489876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 828753601907441700) (lf 811091) (lf 811091)) (lf 117656804573224))) (node (node (node (lf 9740061023700435124228) (lf 1053962166686400523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 100062269538358) (lf 4228259887) (lf 4228259887)) (node (lf 16711950549) (lf 7305577260705321746440) (lf 16711950549) (lf 16711950549)) (lf 3326221)) (node (node (lf 1543675923) (lf 1053928081826021404) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1117019159478976576) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025212113) (lf 8781316788803793485836) (lf 123710025212113) (lf 123710025212113)) (lf 3408201)) (node (node (lf 2214830101) (lf 94564711301164) (lf 2214830101) (lf 2214830101)) (node (lf 5704884293) (lf 1035951066443448416) (lf 5704884293) (lf 5704884293)) (node (lf 1071986469458690218) (lf 828752501456273430) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391859)) (node (node (lf 1351717) (lf 123151745286196) (lf 1351717) (lf 1351717)) (node (lf 6510223437) (lf 1103490771094913056) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253)) (lf 981879285827190828)))) (node (node (node (node (lf 1335429) (lf 136348770959412) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 116554944118836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1103489672254357546) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8781541985277836836906) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 774704901304713244) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189365801) (lf 9150666024534118629430) (lf 26941189365801) (lf 26941189365801)) (node (lf 120410684874907) (lf 7231871349203642138632) (lf 120410684874907) (lf 120410684874907)) (lf 3293467)) (node (node (lf 1237015) (lf 123151745187880) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1035951066443415628) (lf 532533) (lf 532533)) (node (lf 15772442787) (lf 7231916387398939181068) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 4228112411) (lf 1053936877918748716) (lf 4228112411) (lf 4228112411)) (node (lf 126458200121478) (lf 1103473177297993736) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735783) (lf 7453277323980437848090) (lf 140203907735783) (lf 140203907735783)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 123151745286155) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 1053962166686400564) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 1103490773108179006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 909834889216999492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433739) (lf 1116978477548339228) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 1053958868151468096) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332690001999) (lf 7231979435594699227144) (lf 53332690001999) (lf 53332690001999)) (lf 3195179)) (node (node (lf 1237129) (lf 116553870311464) (lf 1237129) (lf 1237129)) (node (lf 140200551833775) (lf 1008922871475208276) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911047) (lf 8781559983183671934988) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 53330676293661) (lf 9371900847131911159852) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 1103490769752735756) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723467824) (lf 882806692772347936) (lf 202317723467824) (lf 202317723467824)) (lf 954848888546885643))) (node (node (node (lf 13221798021) (lf 131948912148491) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1117019159478976564) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 5460866824533992112136) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 8781587035567761784900) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 1053928081825726492) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1144034160575987776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1144037465621479638) (lf 5903624713299868942348) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3473719)) (node (node (lf 120407194837147) (lf 136347495727144) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 1117010363385938006) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 855785094202769428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162479)) (node (node (lf 3422871587) (lf 981884780365135924) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669)) (lf 126452897726504))) (node (node (node (lf 221195) (lf 1035951068658057312) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 963870381587398710) (lf 7449468971) (lf 7449468971)) (node (lf 136354475983060) (lf 828744803935240200) (lf 136354475983060) (lf 136354475983060)) (lf 3260687)) (node (node (lf 3422773267) (lf 819749693805658152) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 1117024657037197376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025113761) (lf 7305604284502109274124) (lf 123710025113761) (lf 123710025113761)) (lf 3162443)) (node (node (lf 86322065875085) (lf 1116987273641361452) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 9150666047623862812768) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177963) (lf 7305703369191469744150) (lf 16175177963) (lf 16175177963)) (lf 3252619)) (node (node (lf 55528894341157) (lf 131948912050228) (lf 55528894341157) (lf 55528894341157)) (node (lf 6510223377) (lf 1103473179177041956) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447)) (lf 9060220980))))) (node (node (node (node (node (lf 548869) (lf 119852807651339) (lf 548869) (lf 548869)) (node (lf 11544076420) (lf 119852807847988) (lf 11544076420) (lf 11544076420)) (node (lf 16107839632) (lf 1103496268921569316) (lf 16107839632) (lf 16107839632)) (node (lf 7986798647) (lf 1071957877524906022) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 1144037459110920203) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 954863183272247350) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 7231817306008113594376) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277077)) (node (node (lf 12013756563) (lf 1008900880973791272) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1035944469373550668) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 720662262378037388) (lf 8043600165833586163756) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561454579844) (lf 9150639029324633423974) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929895) (lf 7674728322658879438870) (lf 62129856929895) (lf 62129856929895)) (lf 3473785))) (node (node (node (lf 1597575) (lf 963870384875814966) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1144030862041055284) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 1103489672657010736) (lf 14698569875) (lf 14698569875)) (node (lf 2039993) (lf 1071957878195994672) (lf 2039993) (lf 2039993))) (node (node (lf 385041) (lf 819740897712701468) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 123151745384512) (lf 62126769446957) (lf 62126769446957)) (node (lf 999919527894007962) (lf 7674611221371986198536) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 10671546515) (lf 139646432870440) (lf 10671546515) (lf 10671546515)) (node (lf 368669) (lf 139646433263692) (lf 368669) (lf 368669)) (node (lf 1603336999258325028) (lf 909828289194442764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391835)) (node (node (lf 10805829787) (lf 963864884029259820) (lf 10805829787) (lf 10805829787)) (node (lf 5436383241) (lf 1103489669972656136) (lf 5436383241) (lf 5436383241)) (node (lf 140203773485231) (lf 7674728324857902694426) (lf 140203773485231) (lf 140203773485231)) (lf 9060319243))) (node (node (node (lf 4630683653) (lf 128649974513675) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1035951066443415604) (lf 26941055131685) (lf 26941055131685)) (node (lf 65427317907479) (lf 1103503967650562116) (lf 65427317907479) (lf 65427317907479)) (node (lf 140203706269886) (lf 936857586492899398) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187857) (lf 8264961085922410414108) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1008923970718318656) (lf 3557187619) (lf 3557187619)) (node (lf 105785658228184424395685918) (lf 7674728314962298044424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)) (node (node (lf 1515669) (lf 1035944469373550632) (lf 1515669) (lf 1515669)) (node (lf 35738356162593) (lf 1117009263874310228) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 10805829789) (lf 9371927868729675431980) (lf 10805829789) (lf 10805829789)) (node (lf 44535388921925) (lf 1103478675661520916) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177937) (lf 7305766425083811184672) (lf 16175177937) (lf 16175177937)) (lf 3489988619))) (node (node (node (lf 581639) (lf 1035944471856726100) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1117024657037197364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798001593970114710) (lf 5534689829625983565832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 11879456905) (lf 1053928081825824796) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1117015860944044096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 14698111123) (lf 819749693805723692) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1008926170010091610) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245323) (lf 1071957876316946452) (lf 131407546245323) (lf 131407546245323)) (lf 3375473)) (node (node (lf 15235063971) (lf 1080963973643681844) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1103473178505953306) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 891813892295540772) (lf 2023635) (lf 2023635)) (lf 139646432772107)))) (node (node (node (node (lf 286739) (lf 6711312395) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 128649974612020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 134702523793446) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7674737338654227218470) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 1080992560946429963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 9150548930943806783542) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 7231844327605877866504) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 46732801187861) (lf 1144008871808172072) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819194011) (lf 117654455763020) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 7305658327697637818380) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 990879889489035404) (lf 94563100786732) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6912794691) (lf 9372063010803357253738) (lf 6912794691) (lf 6912794691)) (node (lf 110620845065368920025317422) (lf 828750302701420570) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847))) (node (node (node (lf 1335443) (lf 5100797963) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1035945568885194804) (lf 1400875) (lf 1400875)) (node (lf 186922681647172) (lf 1103512762401538096) (lf 186922681647172) (lf 186922681647172)) (node (lf 16376496348) (lf 8191237171017337569328) (lf 16376496348) (lf 16376496348))) (node (node (lf 647215) (lf 963856087936040988) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 136347495530560) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101305045) (lf 7674638242969750470664) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 14429905047) (lf 119852807749672) (lf 14429905047) (lf 14429905047)) (node (lf 11732417495893667069982) (lf 1144046255204073548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231)) (lf 3162463)) (node (node (lf 10671579287) (lf 1053936877918847020) (lf 10671579287) (lf 10671579287)) (node (lf 180325276221448) (lf 1103503963624030216) (lf 180325276221448) (lf 180325276221448)) (node (lf 1144046262788374702) (lf 828753601639006240) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 85765396856843))) (node (node (node (lf 11074084997) (lf 116557292929100) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 1144037459110920244) (lf 3020251149) (lf 3020251149)) (node (lf 12618104419007622332438) (lf 1103512763877933126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 999913478834339920) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 85767007764508) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 1080981565829988416) (lf 1499315) (lf 1499315)) (node (lf 123710025195679) (lf 7674737322161552801800) (lf 123710025195679) (lf 123710025195679)) (lf 3391797)) (node (node (lf 1515657) (lf 1053959967663112232) (lf 1515657) (lf 1515657)) (node (lf 5033730115) (lf 9372062998708729348180) (lf 5033730115) (lf 5033730115)) (node (lf 16644964582) (lf 7231871355800711905300) (lf 16644964582) (lf 16644964582)) (lf 3424615)) (node (node (lf 123705863938193) (lf 1116987273641754668) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920104516) (lf 1103490770289606676) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085498367919390896) (lf 8781532972581023940640) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9060319272))) (node (node (node (lf 1630343) (lf 1008923973335646294) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 963870381587300406) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 828743704423596040) (lf 16711950551) (lf 16711950551)) (lf 3244301)) (node (node (lf 14027202705) (lf 8486511165991677591580) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 131948912345152) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260743)) (node (node (lf 18143888236557) (lf 963864884029063212) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704818755) (lf 1080983764853358682) (lf 5704818755) (lf 5704818755)) (node (lf 131407411765419) (lf 7674737328758622568468) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)) (node (node (lf 12013887651) (lf 116553870213172) (lf 12013887651) (lf 12013887651)) (node (lf 5436465229) (lf 134702523744288) (lf 5436465229) (lf 5436465229)) (node (lf 1728691) (lf 7674728330355460833316) (lf 1728691) (lf 1728691)) (lf 94562295316491)))) (node (node (node (node (lf 1106053) (lf 128649974415371) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 963886874261880884) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151171) (lf 1103503965637296166) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 882806693443436586) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 85766202261532) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1035927976699265078) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 7305649318299359805448) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 10537312389) (lf 116553870114856) (lf 10537312389) (lf 10537312389)) (node (lf 12752076954) (lf 1035947767908483148) (lf 12752076954) (lf 12752076954)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 4228128799) (lf 1008900880973955116) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1103464381204840456) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090855) (lf 7453250302382673575962) (lf 132507192090855) (lf 132507192090855)) (lf 3408255))) (node (node (node (lf 1089541) (lf 117653516058635) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1008926169741606964) (lf 11745468587) (lf 11745468587)) (node (lf 14295916741) (lf 134704134553680) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640382) (lf 891817192172601406) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302673) (lf 1035913683047710748) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 1008922871206674496) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 936849886690279432) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 12416458903) (lf 131948912050216) (lf 12416458903) (lf 12416458903)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 15504007367) (lf 7674737324360576057356) (lf 15504007367) (lf 15504007367)) (lf 3440993)) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 828759099197227040) (lf 62129856716849) (lf 62129856716849)) (lf 85767007469579))) (node (node (node (lf 13221601413) (lf 9060515916) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 139646433263668) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 1103503968455868496) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 7674737351848366751806) (lf 3326211) (lf 3326211))) (node (node (lf 3288604689) (lf 1008892084880932892) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 119853479051328) (lf 1466515) (lf 1466515)) (node (lf 122610245099679) (lf 8781587002582412951560) (lf 122610245099679) (lf 122610245099679)) (lf 3522869)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97322144410151951708749891) (lf 1008923970986836054) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2031856) (lf 828759098391920660) (lf 2031856) (lf 2031856)) (lf 3441003)) (node (node (lf 2617548835) (lf 100060658843700) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920055308) (lf 1103469879702585366) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059)) (lf 123154362794024))) (node (node (node (lf 79174032212100) (lf 1080983764853276683) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1053942375476887606) (lf 7449485359) (lf 7449485359)) (node (lf 1843413) (lf 7674512142180183867400) (lf 1843413) (lf 1843413)) (lf 3162383)) (node (node (lf 1812111379) (lf 8634112140179386712092) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1080992560946430016) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025212065) (lf 7305586270103599759372) (lf 123710025212065) (lf 123710025212065)) (lf 3424585)) (node (node (lf 1946329101) (lf 1035922479140732972) (lf 1946329101) (lf 1946329101)) (node (lf 6778626117) (lf 1144037459110953056) (lf 6778626117) (lf 6778626117)) (node (lf 1071986469458493610) (lf 828753600967917590) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424627)) (node (node (lf 29140078370853) (lf 6711410740) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 1103496268653133856) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 828759099599880230) (lf 8523817079) (lf 8523817079)) (lf 1053936877918584843)))) (node (node (node (node (lf 1597573) (lf 139646432870411) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1035944469373550644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698602707) (lf 1103490771766001706) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 882806693846089776) (lf 25233924214) (lf 25233924214))) (node (node (lf 774698310208405636) (lf 774704902110019612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 9372062982216054931510) (lf 35737416622121) (lf 35737416622121)) (node (lf 999920078253867210) (lf 7305658325498614562824) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235)) (node (node (lf 10256632915856606773254) (lf 6711312424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532525) (lf 1080987063388209228) (lf 532525) (lf 532525)) (node (lf 1053968771877191842) (lf 7305703363693911605260) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3408215)) (node (node (lf 6375596059) (lf 1080958476085624876) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575395639430) (lf 1103475376321282056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192058031) (lf 882806692369694746) (lf 132507192058031) (lf 132507192058031)) (lf 85770966892555))) (node (node (node (lf 4630585349) (lf 6711410699) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 1080983764853276724) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 1103496270666399806) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 936856486981271620) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302663) (lf 1144000075715215388) (lf 1302663) (lf 1302663)) (node (lf 131953275027600) (lf 1080980466318344256) (lf 131953275027600) (lf 131953275027600)) (node (lf 69825498701911) (lf 7305766411889671651336) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 1515671) (lf 123151745384488) (lf 1515671) (lf 1515671)) (node (lf 140200551833759) (lf 9150593983432754987092) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 8191291194421656813580) (lf 16040911015) (lf 16040911015)) (lf 3375461)) (node (node (lf 53330676293649) (lf 8043744281021662281772) (lf 53330676293649) (lf 53330676293649)) (node (lf 119860392116362) (lf 1103496267310956556) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192107185) (lf 891813892027105312) (lf 132507192107185) (lf 132507192107185)) (lf 963856091224653852))) (node (node (node (lf 1105927) (lf 136348502523980) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1144040757645852724) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 828739306377019400) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 8781587036667273412678) (lf 3383707) (lf 3383707))) (node (node (lf 10805715085) (lf 1080949679992602652) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 123152013983808) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973726) (lf 6051198665889813790732) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522871)) (node (node (lf 10537361555) (lf 139646433263656) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 1144031961552814166) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 882806691967041556) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3244399)) (node (node (lf 6644097059) (lf 1008906378532012084) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 1103489670912180246) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7453277329477995986980) (lf 2007267) (lf 2007267)) (lf 126453166161960))) (node (node (node (lf 352267) (lf 1053965465221333003) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1008906378532192310) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 7231799291609604079624) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 10403094675) (lf 94562295316520) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1144050653250650176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305041) (lf 7453178237092054122508) (lf 15101305041) (lf 15101305041)) (lf 3195211)) (node (node (lf 121506572230797) (lf 1144008871808237612) (lf 121506572230797) (lf 121506572230797)) (node (lf 14228693186) (lf 9372063005305799114848) (lf 14228693186) (lf 14228693186)) (node (lf 15906726061) (lf 882806692101259286) (lf 15906726061) (lf 15906726061)) (lf 3375481)) (node (node (lf 94569074278532) (lf 136347495432244) (lf 94569074278532) (lf 94569074278532)) (node (lf 101553901350691461298487312) (lf 1103478676735262756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 891813892429758502) (lf 8523800679) (lf 8523800679)) (lf 4295393291))))))
set_option maxRecDepth 524288 in
private def p29457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5432b474b8f2a1d4a399c7950e951b9637287648e631b9439947118dca1c42166c73105991ba639887628d4f1d84353464d8f1e19322edc77b0bb51b363bc85da8caf1dcc2ed43578dd20d5a166c6cd0599005632b80148ca3194400a464f8c9e0052326c64d0029192e32580149f3f067413d832e9dcb01947724f0381f6018c7814f9383263e4a798c06d1e613aa60438ea89f3b03a42054e8981da3a2204fc083013d08660368218878302241e0422180da088210ec06d0439086e036821a843f01b410f4243810e090a1cdc06f073504ce0358132813b020c04e409b8106026a050c083014110f62fa843c9cd302147344169810a05a21cec06f07393e6e1b08e8e9f33013c7424f9781d23c4a732c06d1cc93e5614b80c48d771aec1194f9380fa03dc0b681549f23146c01a4f2581a63c927c7c27501ae0d1c155439f80de0e7a7c6c4e109c63e2e20f84a49f1315fc1344f878b32191a371c7310dc51c1637287049f0b19ac34ac78d0d29081e10382149f0703d408f4f81810a06cc7aa417582ea070a7bfc5c305753df60fd8e729ef7078414a8f6f80da3dba7bcc033070d3dde0f082029eeb04a40854f73852216ca33ec4e7038902c633e80b080ef009400e80769eab03bc0624f459e3e024a346c28b1e891a1e3b086868cf7018405880610cf61df43468f55023d3dc61a381c09edf14fc10d4f6d80fe3c9a7adc06d1eb53d5e1a88f569e0f3c1c0584ee584f23b927b5c0ef1ecd3da637586ff8f1e1bfa7b3c087050a03121e1c08907853d9615a80c49e1302c478481209ec701b414380c48d630b8c3584f6185c63c9a7afc03901253d7633286be9eb715141ce46818d0202c27acc06102413d5e2ad83ba9eab0b7c10c46778cee02c27a9c20704211dd63c887750bb53d462e682be9e9f0184112803d00e91b2633286c89e2b034411382730d610ac61a382b09de702dc06186330b2616d415f46b180c23c5439886b1041e003c0028ef29e2b018433486911e293c1e78382129e9b173415d4f4b848a0ada7a4cf0b0d313bf600a80b11dfa1932360c7310d813d1e0f182688de71b943794f458b860afa78fcf1f01613d0e02a82591e83078c0ff46798cf202c277fc0b11dfe055279fc0e1056d3a5e0f08e969e7b105425c84849e7712e45bb4edd80da3b7279cc411085d08c603f82309e6f1c4437286749e6b1b0439886729e67038412e82b69e47020c070825d1e453cc614382188d731dbc35c465b8cb61c6a76ec2871db93a563cb87278f221c9a3c1c7850f0519fe33f80b08e2b1e4438a46bb8d763a541554f2f8c0212fc31c47938f2a1e4c7674f2d8f1a1aea795c97f063a268a794c1db0a5e0852356c77d0d5919963be86649e4b01941138f249e4f018c0588f0902493c9601d80748cdb1e3c3364ee39dc60ab2775c5db1dd61cfa791c05501351af63c786bc9e0f3c1c3564f1980ca3c62790c19302de02c40488f1f8cee1e343354f1d819a09441564f1b8cf602c2376c77d0dd93c660ed82109e2f0d4422283949e2b01d4001811e9e27013c74146cb8d9602c2788c66d0f1e1b1a787c08901893c3678480b08ca7194c0584f0b8efa1a32784c68d1e0f1df433d46538ca619f2365c67f055e195632a86ca9e0b16344bb46898f1a1a22777c063007a0344770c07501623b843304e97852601b417682188d371d8434d468f9d2e0aaa329c6530d1e047a354ceef0d513c0e0cd811e9e031e3435446978f1e1a5a77fc6971dfb1e3c33c4efb8d42070a77cc0d7038202c477086a09def02dc15b4ef58d1e1d843574ef3823e01d4778c6891ddf1e343304eed8d461a0e3c786829dd71e543b943c581120f12774c6550d613b9e3cb87558f221d52103c6b10162195433f4201840200741034ee583b6083a771c0b10d8a3b863c686769dbf01b41498edd83c208623b6c79b0b76196632c876c9db7007c01981fe9db3014473c4e6d8bee39b276bc59d0c851b7e1fd8ea48cbb197436f4ed583d607b42f84ed38e36188c32dc65b0f11197e32f87929da317e430f4ecf8bee18e2367c7910d9d197e32f877f0c453b36302839308953b2e2fb86229d930aa42dd4ec78c0618e2762c4eb0e2a1e4439a4ec383763b0608c81889d7f10542424ebd93323aee18e89749d7310442184eb7858a082c17347778eee176a38bc7850e2d3ad630586429d671c4c392c7950e493ac607582b69d5f112c389871d8f2a1c72756c315062e0b541214eab9d5617c2368c7850da13aae01780310a3d3aa614682429d4f18d42dc87930f2a1d9a752c61f1d4713ac3c187850e6d3a86301832b05cd3a7e207842e9d3b006c018838083cb07940f183189d370c5418c808703c60a3c1214e9986c20efa74bc6a91d2b1e34362439980de0e6c30b83989d271bbc748c7610d1d079e0f281e70be13a3e03783989d1b06b426f4e8b87b20ffa397c78d0e5d3a2627e840a9d0f030c0e94e8580d2039c03b4e8380d201da740c28b0b610efe04483be8a0314043174e7f89ea18ba73ec08906b60efa73dc06f06b20e6a73cc06901d201da73bc069073539d61d985609ce718842928e718f021d063c887409cdf0ecc2444e6d8c4218dc3bf8e6b8f2a1e4a734c10902d1399e2fe86229ccb07a414682209cc712e420a84829cc30fd4730422b841608aa730c3930751) (ReplayFast.packedGroup 6 0x7be0f781f10be1442e2f881f10631442603f82710cfd441e0f0821a881302dc2044f6987c20d441ca8f690775441627d84e2a20701940eb864aa2030f941a8852f072943fe07d8f08a1fb02041f18676a1f7038412b809ea1f3156412150f78bfe18da87ac0eb21e706ac06250f181d606b406247938f261dfa877c411090943b67388620a1d7107c83050e98a1614a2873d0cd018a021418c485786ea0de442b50e58b76438e32c8786a1c33a5424250df877e15ea86ec0ed01be33c26aac27304ee355286dc0390792024286cc481076d435e37286c29e6b076c0478f35046105560cd80fb02a9435627e8404a1a703541ec8f08a1a3076c2ad8234a19f156c2c850cd810e0a3c06244f781ea03ec66d418389ee060c0e950cb8c9a198a864c36107813c260318f089ebb3d7411850c7849243160ed8230a187017410150c180ba00d285fc5170c3217c285ec0b90c7e16ba85dc27103b2091c11950b980ee086a85bc1af020604ca85ac45307393c360ca8f0d0245417e82f84eaa167157c858c329045e0c4a857c72d0f3a1cac3a985890aba174431a42c1861a3f7215cc2c101720ae2856c2cf062542ae2848524a153103c21850a78e661cfa850c40f2141429628487410a49428e25f8f2f09da1cec3ce50a19e5e10c438b8798a13f12bc317509d8b1218da84dc4b11f6542661478340a12f15f4317509581c61022849c361073542462c08550a11f148c846c73d0ead0e262bf862e86ff0dfc00f8388a11719642de50898e1a0f52843c7811d95421638a87410a461754217508386f60f52840c41b087941fe0b1818ca0fb1c2439a507b825e186c233506fa0de158283cc717085d41de25b8ecea0eb186c09782fea0e708f418c45618b121582838c5e30c5d41be3a58706a0db1c5425f906b8e6a13aa834c4bb090d419e3c48622a0cb1e043115063895a41860b184a0a0bf1cd439b87150f0610c42e98622a0bb106c24f4f6585663d9282dc5dd0c5d41662d080c520a6415e2008504a0ab16840625053839e072406243d38eb61c3c1fb83d2a0a308f42ba4843847a0c4a409c813063a210a827c70d0e554136040807b2091412e040807f207941261fc83d2a08f18f418a50459e7a410e39490418f06188a81fc401018940f62858562a077104424450398c261922378c0650de21bb477490379e36002c108503581020f9433b50338106037c062503186b23a3a366c1c10d9a023a817c0e3205b015c04e502b80b2080a375c66d0dd540a60d6902781da0312812c04100c6032c811876f0d1219aa811c173011d0cbe13a8347065d408628a8572a03f09d41a3867f203b1b8c197501b819a0f2c0228092a03303341e580450f1d405e258818ea02b012c04e5013893239a2808c6130c85403e04786cd03854036073900b80a23a0a804c1a105c6047a803c41f0952132c24f500588ae04ca801c4ff0c5d3e4628e8f90a00318c42724fff8a3e17c27fec5f50c5d3fee041818c9ff312cc3174ff786ca0d8c2f84eff80fe09ec77f4ff5830602727f9c2891ea13fc6130809e9fdf1d3c394848283cb07941014fed83ae3d3c354820e9ea303bc7a84feb8a7a0e6a7f4c3dd0ced3f9e03581b501893bee3448efa9fcb15f47f1c5990aed3dfe1458f7e9fc3173420345cb8b9618ba7efc27d1e353f761a08fdb859e0c627ecc58104d53f5e14481b91ea93f5628a85789fa715fc1354fd183860244366c66d0d450d5e1ab86cc9f9f118c1ce4fcd811e3f2e0888fc98d0a19ba7e3cef504253f162be85789f870f340484fc1807201d27dfc1211dea08527decfbb01be101a7ddc5c70c5d3ee6071818501393ede16f83089f6b00cc1c14fa383b609c47d14fb38be618ba7d8c04b01ba3a0a7d7c44502493eb633b8efa9f5704847a481569f2b06e47ca4fa98d0e19427d3c02503fd3e96122809e840b079c1024fa39e4a198479682349f43184c3204f938c7e0a5c1a04f838e46176a7afc6971f253d6639284829eaf19ac34a81549e2b023c78a866e9ea70d641c14f4581c6027a794c35907091aee03f824703b21aea1afc1830c5d0d761af835d0be13c8603a8ef11e053c5e30984d10c813c5633280749e0f1cec2754ef381da1012777c41106ea10ba3cac6ab0d7a08d217dc2fb0bd20c0a33dc06d0cf51e461f58ef28d7709c435d478f80f63d123c6c0651ea51e160328f068efb032c790477b832a3bba158c27505611de60408f568eef019c794477387c63c5a3b7c1951f051d960378f548ec706547ac4761832a3c523aec07b1ebd01d6030807482ab01f40aa420f80ca083a049c07b012508ce03f823282af01f40ab415980fa0562047c07b011d0ee604083b8872b019c1ca421580ca0852108c0650421084e0328212824b018c092412180c60482091c0630245047e031811e876f02041db409180f602423acc3f9079d08d603f8234877702041dd474f8f0a1dda3a1c7850e9d1c863c287208def1e1437b46db8f0a1b6a35bc7850d6d1cf63c287428e131e44384464f8efa193a342c77d0d0919de3c686768c971e3432546fd8f1a1d72373c78d0df91b5e37386d68e771cf439d472d8e7a1cb2391c73d0e451c6e39e871a8e1f1cf438746fb8e7a1bea1abc76f06ad1d4e3b787588ea31dbc3a8470d8ede1c3237cc76f0df11d163b787448caf)) (q (ReplayFast.packedGroup 6 0x1ac6c0806d1bfe0fd41fe83fb060602fc086803b01ea332433086630cd21a2433686830caa402471b8d391a4a36440a8919d02f205ac6d08113033610ac090843f08f93646037806d1bfe02d400b8e21236209cc7d282ac9a7301a40378cb3007602fc048875d02d605cc0b88dbf1b420c3c8ce8e1904923882664c06900de32cc0368dff1e9e46b46f3459188aa01bc03585911b22362a2c8c1470b2247046394687816a005c04e459199920c0c1fe83f508aa164423e842b029a02d40378017007603d46c88dd31bda34e43438df382d60272343c06d00de384401d80c102261a1c3338f4f1e4a37cc7998e329bdb05cc7e44d9199920c0c0a3847d017e137c20d84ab238210f267eccfd1b2205c46814cfd82e605b467e465b8c4a196c74f4cd38d12047a664c59108aa0fd41fe814708da37e421f83a700de01b40358017004a31cc6c28e09029a03d46e487630d163a4433686671e9e3c946f68e2b03fe091412e875d1a6532fe18685f08c0b17dc31a459187f60fd422a806900de33443d3806d193e01ac64083f107fa02fc02f8027028e053463a8c9101ea0654664843f09be138c23f8631238e194c33c868105c20b8c37f86e5197e18fc66985910b2615642878605082e0edc1e08ccca38f01b40378069193e0a0413f8cd30c7e32fa664c06900de01ac640819501ea01b464f80bf1e120a0413c827f19a6329465f863f09c211fc1878fab19111e8e21b847c88ab0e841d283f107ea0ff41fd8303017e01a48e08cb1199211543d18cc588da137a3d1c41b0956051c21e445580d20e8403583a518fe11f40a68147087e11546478c73032a03d4090868b0d221bfc37487a308fe3eac643849b198a46be1a883b68f4701a40358c7f00da327405f84e10c6246bc3d18cbd1f26332c14091c58a5e164a87fc19b21fd470e255862e8f47017c171827f0f463c328e0c027002e0e0a7e4c0911f92044a8dfc28104e632ec2e18ca886070c0c313847900de01a40138017237e32cc1c28e50a37f01a40138017074a0e841c28cb09077189c0378069004e005c23c847310de20ec2a591be90771f5c41d80c1016a01bc0348881057e0aa465483a51c4146fe43e8385072646f67288cb29dd714242914c7380de31cc1d283a71ad131ce037806918ea0e846394e51874a0e9c71d4df9804e005c1c24889858a22226ebc06d00d232846eb82291bf1222628490ab0c0e3baa432c0b508090c0e2398627060602fc03684e31c0a0c0c43280bf09c6189c0378e4f235239242978e5090cb189c18180bf08f211cc27180b5004e005c727840b0a962194444838506f23902783c6391e0e1e728ddc4ad02c606228dcc4b3070146de1948eb4a36b12b431751af80da01ac19b82cf060946ae0368069193637dc1148dd4904f089c1128ddc8607182c23c84730c4e46ac05a8027002e0c0c205838500d232dc03787dd9c8e1f661d18e3e860746bc305854b0fb246b40138017070a01a43ee830310ca22241bc8cb1044a3792181c027002e0e1410583028fbb01bc0348cb3044a379a181c52f00de01b40358069229e0e4c31f8303104d1f660138017070a01bc3ea87d30fba1f648d9c39306f238ea8d8c06f00d232cc1138e20a35f01bc0368069004e005c6ff8c9b070a0e8c6fe51ad802e00941014f83a2be41aa302c6051f063b328d5c6411c9e46a605a913a865f065c19751a784e61e328cdc2cf06293e16067819f02e212047e18f85233546960eb91a3850208428d0c545220d467e05c863f0b65467607584fb03a5466e07b817102ad466630a8642a32f0ee42c786e90e0546562408158a32701fc03e8ca719170c3c6455191833603ec092518f80c6068c33f518d86d217c28c5c49b1d31462613c82149f57066c07d816d1f55461e372858e902320442c751858be215ae2b5918386d20f028c0d05322d545fe3a9872aa2fb01b410d802b018945ee3c087410a4545e62ce91778c2219028bac41922e7186c2f851718bae0b728b7c37922db142c291516b896214128b4c3770a45459e0d590cca2c712ec8b185d50ba645962ae8ee70c69458e25d90af22a545860fd82dd0da61b543a2871b0a4a1754218515f86f24212216c5d5085a14a28aec7690b79456e316818b0312014c04f51598a12148c1e791578e1e1d1a8aac50b211f423c2ae51538976120a8a8c50b0e7e1d2c2ae4fd58112021c7ea514f9c8632ec1d18e4aa29b326c6fe914b874637fa8a4cdf51c02156c703514783ea14928a2c73d0ed53b5e3088ed69a2b094468a514383f214aa8a0c4ad031544fe1fb85b8a27b022404284ad094544ee2e0840aa27339ac31b465d8afa197289bc37b226b176c38d842ea2670ecc7314d478b0a18da6a2cd471a8a05bc67351238952448a898c0830032021c015912f840609aa896c5fd1ce544ae3a286d2a25318b413451278b262046374867e8f931f240fb81fd0fb51f263e481f9102144962858524a247022404284cd094544861d9855ca23f0ecc241511d8766158a88dc41b094914d629a85f0a2331604134511784d63f8e00c802b04051e2e20f84d5094d197604480871fc50ba62fe82e90c4619743c55115897612127c5c089010a3e2a889c1cd031544463a78798a21f16642e7510d851a07a410d4ef19de2047a4a2c287220d07c64a283771279) (ReplayFast.packedGroup 6 0x1a40378cb30c4e01a40378ccf040e32cc0358c81029a324462f84e907ba110422380d901ea01b464f88850faa011c30f877f03ba202c3d4805f0b6a21ec1bb837107fe1c4400a4c5f80de01a421f8207021a02fc668830308aa137c23e8885083612ac2fd843d06d61f5630f91b10755081e0378069040e1f5463d8c7318be319c0a38c7498cf01ac034814d028e319c634844518d9317e63d80b518e6102c3ea91c1040e01bc036806b00d2017c00b8ba318de32cc64d8c7d19620f9c0d18445069a46a42e6914f195214bc1ca86f318fe317c7dc8fba98e71f548e0806f00d231cc6598cb1074232da639d1c10faa31ca647c06f00d2323c64983a1192132861d08ca0995731941d08c60990732ac1d08cae98f71f548e0820718f631cc2818c8323b218bc25b8d4a98ff01ec13980cd0d0131ee63d87d5238201bc0348cb3196232341d08503196d31ee63d84e70faa4704103806f00d2066463f8ba3196632c41f383a1069a32dc27f91d5237e356c62f51bf816a01a402f807b01961a048df8406a3ab01a40378cb300d631f422283e701821bcc3988395098e14b4297863123aa32ea8edcc631ab702d46ad840698ff081c25b81bb23821f546418d4b18fd320e27f8c73828e31ca63fc7d523b218ba63bc06b00d231fc1d08c8298e701a46398c76a3b301a48ebc1471729352e3168d4b0a0947562e085b09adf01ac0348b9718fe0e846418d5989fe354263dc7d5238201bc0368069193e32741d08ca109fe01a40368b9d1aa11f563ea806f18f635646b784ff23aa30d431751d589fe01bc0a38bcf0c5d35be4328d599ab20e9c3ea806f1c8e051c6b74e1185c61d826b5c61708cd31ee6ac83a70faa31ec0a3806f1a9635ba63dcd59074e470405a806f18f61f726b4c251012535663ea91c100de38ec0a38d689a9f1e1c3124d43898a1cc434947d5840e47041d183a51a86051c3ea4d4380d6350c2228d4e8fab35641d283a32382081c05a806f00da01ac3ee8d7f1bfa101c3ea85cd1c3d35661d283a32382081c05a806f087e353c0a38471080a1f726a7c3e7016a01b4035805f1c2235ac6a18d4f10ca101c0d184ff0b9a356c6ac8ceb00f6472a8e9c1d7041d47462e18880a39f162c19590f6a38f219427f91c6a39b17bc2f48466a397034c11382730cee3c24330800300e9472633080748fab111411387d4a38f218c6a851ab989646761d38c409fdb18bc2e488809cab02d47f04e2f83b61e326c8c2791e3135c61128fec9adb02d420347938f263b2a6adc0171e8a35562c0862e9aa7088c8d34c6b8df20eba431c027002e214e2fa83848b233eec20342078b22081c034885310c613e40a38cb89103030405a82be90c7081c2c88853110201a443183a1028e11dc6fc8cb090c7214c034919d040d215e0b1919a909f215c427837710c522064298c6b040d214e2c882071102214a6a8c62f1a9702d463dc5c7080d22061d183a706d601bc44084f918f52206037888090a71644103806f004e005c42984f9028e11dc1c28e511c7d34e66e483a51b9531ee0a38e4890a711dc4294c799caa3fcc71748539bf2051c72047d39c7e13e47204591840e009c00b8d390fa6081c2c88853016a01b40348c79193632c41d08cb70816173465487d7044646b464a4c79828e081a429c027002e34e44294c71844a37a2429c3a3074a02d40378853081622060a387dc90a701bc03687d7028e1f746fe85cd1b21202e44083f710a51646103880b00de01a40a38cb31ca21642635c06f00d2051c659480b9bf21f4c10381190f820c94405420780de009c00b820718d635bc1c18c7298d701bc1038d7109f21f4c103806900de31d40368d51016a102c2e68c791ab5081e10387d318d621946384c79844e1f5a638c3a51a9601b46a982250fad31ae10383a3074a31ac27c83551ad531ae6b68355804e005c23b8380840f01a4103847118de009c00b835518ee31cc437c46d07090d5621f806918da21ba0eec1df03ba195a1a9c52f05023c6c376839500220d541a98f2705ca0b8443ec61f0cae1dfa103c06918de081c437c14d18d1081e0348c79040e13e423b8c771bf231ca103c06b00d2319c0ca806d18d631e45ca87d3017e01bc02f83030f5221bc27184df110a11f41c9844308920e4420d84ab10fa10f4308886518ee036430f87810e8231ec2f88549058618fc3ba8c7103be09fc171820698f70dac283852310f51f4e05a806909ce11543e991ab080a31da636c06b00d2319c0ca80b5081601b4635806f18ea017c2e691a918da31ec6aa80d707d214bc3778395001a004478446ef8dde1bb47488f1b001204828d5c4e70fa621948d551b18df61e228d5c06908aa46760a38cb6a0bf18bc799c5c90aad1f4e3e981471e651df603e877c9f931bfc3554fa584fe1ac2799c45510ca3ccc6a5d1ad1a953cce0368d53044a0c0c719c7e31c333a8c3124e11804e005c2fa83851799374e66e819519b11f4e22a80b50fa610146b147d38fa60c0c23e843b00de115443287dc8fa71154013801708da16441d187d3070a38fa3e9c3a3016a01b420587d30b9a37e46fe8d91844e387a664c82723551f4e22a83030fc6417c3e94591816a01bc2028e4688ab01bc0348027002e11542c88cb31ca233246b08d3988760e12664c59100de11540348cb31c92))) (q (q (ReplayFast.packedGroup 6 0x1b407c8db3013636ec0ee82e104c209746d68225016a005c04e806f17ea18bc3e784b1080a1f5c1fa8dd085c302d400b809e83bb01bc0358d7301ea01b46d9803b00be009c00b8d0300f603240ee82e10cde023c04882450f5636b47a781d70cc61934341836d02263724172c42b07010b860ee806f00d635cc07a806d1b6600ec3428f0b022640242158dc71bf23fcc6e483a71ba107760378d03019201ac6b980f500da36cc01d80c1016a33f41708dc7034209fc35882251b5a0adc122825503ba36d2170c0c1016a01bc1878db51e960776036806f1b66076c13c80c900f6017c013801704621afc360864f0ce61d741b683831b91026e103806f00d603e46b980f500da36cc00a8f2504e6198479686892012371c0ee809b1a0633f418790c71b69026e103801501f201bc0ee816b00da36cc79286690caa09cc11380d3016a005c04d824506420aaa0eec06f00d635cc07a806d1b663c9433086630d0619b4069803b00be044c2158df91b920dd41b7809118d2340c6da8f431b5a1e9c88140f9840e005401d806f00da01ac0ee82e106060b940558195032e36046bc8d891afa0e9c1f98f25044e361433086630c4e3c043418df90856044c00780f9041e0ba423b888485cb0054103806f00da01ac1da8e0f1b1238c4792822704e61e8417243b5802a081c068803b00de01b403583a707e6070c35286650d0a105c7928d79076a382220bc06f00d638ac6be83b59bf203d41abc42b02250c0e3d4830307e600541d3835705c2081c068805f076a06540e186a51e161dbc16f830908f620ea1f9c4e708a90ed6037806b004e005c5f08d850c4e46e482f430386ae0b840ee8015040e01bc0358d8907e601bc1da8da9018202d415b82bf0b0201b40378e0f1896170c3178e5f02fe0a0469b807b06050ed6035806f02aa36221abc2e103ba0054103810d00de01ac034815106ae0ed46c48da902aa0fce0ca80f501a200ec34c86950d0a1a84088831d03810ed600a83a718c611dc238847b0f761efc32d87c286af1e7c00a820701a2017c1ab83a7076a0fcc63184e718e606641ee8fac876b01bc0368c13076a38221f9c06f04fe105c18791d107e5105e0378c3d1ca60ed663f862720bd0d5e3cf806f00da383c181827f04f2395c1878e1a860701ac0378d8900da383c068803b002e00941728f4f1be207fc122825d04aa34dc79a8e1a85cb065407a80d10076017c33086630cce1a2433b86830d4e1d8c08981c3087e10ac27384bd060611f2170c1dd002a081c06880b500de01b4035801702d605cc0b682e11c1e362469b8da9032a026c12282e51e46095c6f88e1b1e9e075c13c8f5c85cb01ac0378d8900da383c7188c7b1e4a089c35886611cae3cb418790c51c350b86103817302d601bc05a806b002e0b8404e8cf685c305ac103817300de02d4036801705c2027468742e1832a081c07a816b002a0e9c63a817301a200ec037805f0d0e34946998bbd0c4e31fc82f8d1f18f63c9411387610d62198433182e505c234b4344830f0ec6345c03f8fa318d219dc20b83b50a220d5a63fc027002e31f621c838098f701bc139827f04f238a41878e1498eb05ac03780b5002e027467e4c7388ee11c423d87bb0f7e1f0c20785fb08961c8c8334c6388aa1f023d4c207021a01ac034815083bb07740ca806b00de06646c584f910c9077605a81dd0809113e78580f50ede082432743f3850209e470e41dd802a1ea435281dd0cca01bc03683f31826113a1f9c0d11e9e0fcc227c4ff1ab50fce0378017004a080c60241dd802a081c01d86a30cda0fb4086806f00da017c80b83f30f3e11dc238847b0f761efc3e1840f0bf6187c3c3877f0df21c741d4844f06ea0dbc07a8c670c9a077468747ab802e3e9a3d4c4e7002a03440e183f3817e05ac011806f040e0fcc67e8169095205cc3d484f91a951ea60378bbd0c5d0fce0b58686802b01bc034820700d62ea46598c8101ea00540a68c91032a048478586a507e61ea466784ff0f56032c8ed47ab89fe139c034806f00d632040ca8ba9038605cc8ed47a989ce01a4037806b1902065407a81211e161a9405a801701b21eac0e143f380d201bc0358c81040e32cc00a814d1922065407a81211e161a944328ccf01b211540e1816b02e60fcc631445589d211521f9c0d900d201bc0358c81032a03d409086910caa3a440368c9f016a017c00b809b048a31d46528c7304ae0fec1f98cad0f5209cc0584c7580d201bc0358c81032a03d4090868b0d7a01b464f8279218931ce05a801701360914036806f00d2327c6368257192e32b4111827301ae0ab2633c17318cd31b605a801704b2026a634c07f03b61932633c0cb0121317e318834090f7186c18244418d0a1a620efc027002e12bc1c0401580d201bc2208ccf002a32cc10380bf016a009c011801708ee11ec0a681df09e612a42588cd102d20e041df809d1912330c6668c63008e3e120efc20700d201bc00a8c91088202d400b8505096e37e466181df0f5705ac0b9809d18c5077e103804700d201bc2208ccf01b201ac6408195002a139c07a806d193e017c0e186a50d0a3c2c089876f081e0dbc17082e508961c7c39187750f12077c31287ab0c9d202e0b98fd0888311046b644478082032c6f6444180d201bc00a8ba909fe3eea00ac0b5080a) (ReplayFast.packedGroup 6 0x7ec451445583ee07e445a444f9126226c0fe8894882f12c46aa43f3836a0d021dac23d04cd0e462f285df0bd63b541c7c28704350e367a4815886ab17e4284917b0c41005e29791a2802b005c1aa801510ca47041c64355802e00541aa838f07463564035886317bd0e3e00b8015238235ba1aac015002e0d541c6c06b18ee0e8c1d28d8686df17842ee846686af197c31a42e98082202a103c1d71aa5005e8e0801683bb13e423f84de8183126c0b440b588ce11f204dc4e70809017e0ca80d71e11005e0ee8017016a101427f84771aa201a44278ba6802f00540ee82e900d2030464182730136053464780d7032a081c07a805f002e331c1a68047071a1e941b78357038231a4326816b02e6329c0eb8cab18da32621c6c2e904e6035c03483471982464c0348cc7008e0d340ca82e901ea017c1ab866d0d0631a43268ca703ae0e3464c811306ea319c7a18caa86af1a2c1ab8678802f00540ee82e900d2030464182730136053464780d7032a081c07a80b5002e0e841f98391068e32f41c781c302d605cc04e8caa872309cc06b819500d2017c0e286a506de3c2c03f807d2012328c643830f19790cbe34886e3065d0e3e0ca80f500d2017c1b7807f00fa328c1878c86871b01a40b68c8a86df1a943508f0b0cee0d5e1c8812081830304440430380820b860b9822d81961b32060c01500d20774103809b05c2170c18183e905d214bc2da814d191e065407a8017045a331c06c80c100fe01ec65190fb18c1030614080c1017e01a402f86530d020b7c17186e5197a317c2c9422d802a01a40ee820701360b842e1830307d20ba429785b50c4e0534647829b01ea0e841a68bad20be0d5c116844501f20db67498394845b00541d081dd00d23354279822d1c661f5a1abc069002e01fc03d8ca721f63192116c207002a077402f822d111a0ddc42f430399ae0e84665422d850214bc1f480f5069a011c227875f0b263b2c3c386b9045a075c3288e9101f240243c942e980da01a46508c9c85c3189c156c5cd0aad083627c840483bb08340ee80150746026c0a6806d055a471c6d842ad841a077400a83a30136053405a82ad238e2fcc31385cd1e660c0a156c1dd238e08340ee80150746081c04d814d01ea02d46dc86271e4a089c13986610d121bf43f180f920121e4c6e68dc50fca13e431f840b1b9e16d41f491c4841b077405a820d09fe1012106c1dd002a0e8c10380b500be08341ab82ad0816173405a91c10816309c7dd42ad81a203d40608027002e139c27c8477055a0e040ca80f505c23c2c35281c302e63d4468e42ad89ce065406880b5002e470415682e181f2402463c420d832a03440ee80150746081c07a806d10ca13e423b820d05c203e48e08e0c85c3139c06880b5002e0ab678586a51be6070a106c4f909ce065410380f5002a01b46fc8d0d1c1a05cc77d80f883bf01ec0408d1083bb00541d283a3040e00ec04d814d055a07740ef82e901a208341b6862705c201d482f91ad1bad0b861d283a300da0b84705436d81a20e8c1d282ad00be0d5c8d6862706da0b8482f8e2c86db3d3c1b642e1807603d41704357832a034407a8f25044e09cc33086650d123c043b18393072240da106d1ad01ea083406883a5017e01b46898d09044a3d3c33086891e0203e43b190091a7e10fc1c98d3109c6469431f8d40841b189c06883a3074a0ab401d80f502e608341ab80750cc2198c34486830ec6044c21f842b08f90d5e82f8dd6841b189c06883a3074a0ab401d80f500be08341ab8f2506db417c6f0435782e60654068803b0cc6199c33686a706a7023c18f81c0841b01ec10642e9874601bc8e08d38841b075c1068f4f071a432a106c1d7044a01ec0648f4f0cc21a24780910302420e3c055821083bf081c00a809b03ba0e8c0a6806f004e005c0ef8c7d1a71077e63f809b002a0e8c1d2862700da382c0ca80d1040e00ec07a805f004e077c25684b3077e11f472c843f01020f841a887631e121a2c349864d0de608341ca41df813600541d183a50c4e01b4705819501a2081c05a805f002e027469a807b02e61f043e186250f121cec27583e7088a472c1a98e2d23a239720eec3a50746053405f80270046077425481df096213cc0b483bf1b96396c6d38e59088a12047d541dd88f611dc1d183a5055a077482f8027002e0e1471642ad90c631120eec477074a0e8c0ee806d044e37e470541dd88ee05348d680d3007601d43308f010d1203d40368df9074a0e8c7058dcb1bde09cc3b181d70726084204dc06901360ab465b801507424704658409b8136034406980c9002a0e941d182e91c46387c68d81dd1b6d0ba605a8fe1002a0e9403787dd186e31fc7f6409b802a0e94036809b05d2380c7a791ad1bd1097e12f8303a006102a174c2070076026c03a8e55235a332204dd1c101350ab63d480b505d103e60d184450241026e3308689002a0e941d1820700d638fc6bf80f50136140c3e98dbd088a1d8a04dc015074601b46fe83a51c7e19a432a86610dfa3c0406080b500de01a4012840b235216d42e6914f1c3e0fa42978277044e0ab478c858f048a43e470b4015816a01bc00a809b01f247047288e4705d3140c20242e18cc61a0c05a8027002e02741c0816b06ad077643180b5002e3fd47de40f9829a026e00a820700de)) (q (ReplayFast.packedGroup 6 0x9e0448cc702ee22fc7d9849506320b5447083c1004e007c7b2820304cd238605b83c1003e027489748bf917e331c46848bf998e1ecc66388bf195e45e41d88e1b1be6238445488db1182143c2fc82c50c461e043aa87750aba103c2c28fa111a537ce66388bf1c3645e418e8df31179386e45f917906420c944ff89f713da359c4fc4e17803e027270ac31d116522fe66387b3198e35a46638e1b1c2e22d445f8e151155386e1908325140227dc70a89ec9c2f0c7446c88e3119e3856285837b1c1f148c7388eca9c1b1c6c21a4e0b8bf62b4a704c7a11bf3455c1ea4df3916a22ac6b388b69be342148434ded863a236a6f0c8ab064227b2248c4a90c5d10b631187810e821c54216842e82ef08bc66383b102ee45e42488de111a20c7419288d9119e236c6b388e09bc323443d98c9d207a1d5c2b1873d0642377e8b6837b13d9359e1bd8354892317cc3058c931f6619041858491230932be19b8c918c2a19120bbccc711a205dc1178cc707621ecc18e832511b2233c81e87570e7a1e840fd889682ef08bc66383b111a205dc2398c90993f0dec74f4c918f66327c19089ed13ee32444f84c9f915622d44578c9186f640f42078c908ac722ac45a837b0ac505de1d88cc7045e234464f89ed13ee22a44fd837b207a1d5c3ad87170e1e10d40bb83d4993f359c3d98caf064217dc45588b506f6327a6b7cd6f14c937662f78314998f12b40b18cc69baf05a47ee4dd1859e0cd41894dcf862606c40b44dcd829a0c026e5c6130be1372626184829ad335a46b34dc789721b7a5a8c4bf16a137163ab873d22d936ee393906a9b730c7456b4af1863a2bc26dac2c505b936ce18e8ab89b630c7455a4dad863a2b6a6d4c603065618da0e3c1c70189369e2e8861e9b1703b40c54d898e5a1e7431a4d879eca173a6c2c71b0e8d36068bf84889afb18442a44d79916e0c844fc4cab99561e626b9c1af020605a26b7c32b13c935b6076840a9ad30c9418e88e09acf22f419089fe9a3f347c45d48eb864a23aa6aec7830c49356e3c086249a3b34746574d598652054c18a4d5382a60ca43a78d5185860c526a5c7551a831da42dc4d3f8c4e323269cc5ff0b1618d269bc50b0f8d34d60fd90aa9a6742ac2dd82230a6134c607782be9a5b0c844f948dd866a0bfa3d9c8dd0f65235619288d49a3f0c9446fc31d11bd235618e88d49a3b0c9418e88e29a2f388c6db84e91c49296e2c4858d14b5344e20891529a2310bc22583a109d5343e01a82d71a1b108c2f84d09882240ec759842e8ac7142c2b185229a0742143c04cfd864a236267bce6b18c5335e25d879299ab0c240a84cd1803e080a667c7252075158e8468562999b12fc2764ccb9d96187c2fd8a3499930de474f4cc7894217843174cc38b1239b232fc65f1e5d22ee45d832113f933062b08589197b1d4c3cd8636995f22fc1908a00995b35746b386331ac932ae3c18eca994f162c87b4ca5834e031246bc325063a235a651c0631e1923b619288ec994317dc7394c9fa0ca1c543aa842f0baa158a64ec9f7064222d2468cc99064a0c744684c99915a0c844f747b391720c844fd47ad8f661eb264bce8302a1324e305864483a7069c0e94c91a0f21d5a3d9c325063a1eca46ec31d064a23723fec2910b5d1eb63d683210ff9323e1f29196991701741c14c898196403a643c1b72009320e0ce8efe85d3032c1744c8186ee45621dac57f076931fe0218d6898fb16248b1419f833e465263dc5f522e931e60678fc298ef03bc7f04183835a060a63ac28921e931ce0d6910498db03bc7a64c698082408a633c27b04610ac606b82b08ef30f843bc477784fa1dda3b9c0670ee530f62568c3c90bf12ac42f47c383d61f0a35cc05d0d7111560d98454818306cc0604c658082319a631c32b1d8d31860dc8f928ff312b487547d181c63fc23b7c0630edd1d76064875c872314e41c845698366404a1e9c56907a61f442be857f0ff1317e1e183c108360d6c21e47f787860f041b390608fa315a41e987f70fa2213a61ec1630945228e316883b82c612842f783188fa31f44040807b0b0220ec44547f786461fda449c291018922362299030910b046421e47f7911e16043fb488187f213aa1e9c56907a615fc427c31d06461fba1e9c3d3063a211a1e9c31d0fa2020403d807f109e0f4c2b1485f82c61a1a427c50b107d20660f082188fa31f4442c47f986461fe23e8c3230fe215fc42d904b0a161d5c39e87c70fa10bf616782fc8f8f07ec292456990be20642b487c7010201ec2bf884e8f8f1fac15287c690cb17ec431d0431cc5217e040807b0afa213e40b8801101e20ee825880b8eb61c3c3eec37707a915a63e387dd0ad2205a3f2c3770a551f763ee87570e7a203c40087e38a1645a23eed04b101d15a6040807f0afa15fc15c87eb101e08040fc8dd90ad2377a3ebc1f921551f4e143821e8f9f00bc00d82028f870bac10e47c183c208723dfc5bd21c618923ddc5ef0601028607180a08f57091c7c747a9837218fc27047a783b646223d2c05902351e861bd90e88f3f039c15f475f8632095474d45118072144237ec52b228a16ea366c1d704fe083a35fc0dd20291ae612a8f408d0f106c25045198a3200d21abc5f706ad19ce2b783c08ca307a4754451181923c5222ac49b09c1113e2278455113a) (ReplayFast.packedGroup 6 0x47b670e89fa9bf347b48e88323131d34261d9837b1e72342438c81530ea637e418c520191ee22aa7c2ce2d1f0947fe70e8e28a3fb0c7445551fb9c5627ba75dc31f1d7547e618e8f40a3ef263c19189eca3eb1c9439f51f39fee0e7a8f8cd850a55270e4e1831f15ad47be1fb83cea113422439551eda3a227b2822c5fb208947ae2c284b71c651efe15487bea36f16148db42a7854e0a9449550e3a1c616f28f4c2a50b75479e21085f0a3cb0ec481d506da0da3a7a762c37507ea3b1479c51e3897e34e28f0d1c500ae06328efc5891b51426618c90990629477615382a51261476e2c486030c693ab61a08eaca3b30dd474f51d5896e1fe261ec4b718793ea67d481108ac7158c8658f40825f04bc8754177845e05da8e8c41106ea0fd41d9842f079e471e38687189da717f47698f38a38b06240c680df013d21ee097887aa383104473751bf803a3de288ac411222946e626a87f8a02723e480951ad9c5a465a8d4c2d50625468e2fc8a5ea32f25b418f89eea11f02ec8474021810a00848a75195a20a0c4a8c9c08500563fd28c6c31f12cd3d067a0896aa31317f42fd89daa30b25bc18f89f0a2f745ec52184b9146945ee25f84bb145145d650384b9140941ae1d9906a91f7244c18f88faa2c725ec18f89fca2b306ac0c4514f862a0c5c04391049b8f17ec6e3512f810a021c18b510585aa0b5c01a4ffb810a3fea869c08121a543e62fe85fb14dd43d61488642a1d70b3c19b8615200a0c12776c1131dda070a872c35b0781432e1d98c7c9b7712e46dd8e62a167143c2c690b321ed431e1e7907d09d54106820876aa18b130c30250ada1ca3b2a847c0c303723ab27f6c22f1fd941e625f8356a0d7105426190af0905419e2618634a0c30c8c18e8996a0bf10546e45043821a06ec0c45037859e0cdc18a5023859e0cdc1894e1d863a38725a8c4bb16a1405e1958f2ea02b07f40fd8906a027239c4ff500f83fa07ec4865009898612ec5ac488589662212802c65106253fd618c8315051e090a013c02707853fc61fa84ea93370c8c4cd490583fa241263dc2cf18f53fb6194831696af130c5ab4fd18bda0c4a7e1c1f9124d3ef67be88fc9f730ddc7c7489f83ee255244ec1f91239009e7dc802710be227c7dc802710be22727dcc0270bea16048e14fab8956106c7d3c05d00b210f27d1c4bb0e521e648348d599ab23b3a72ac58d1caa3b9c87b4f938be60b3c30785f09d473a8c7654f8fa1da45b27c2c31f12d9375e72a8ee71bad3d7618e8e289e9b0de43854f4b881e2d527a4c89f113923860fe81fb11fd2276470889c913f0c74192889e9e870dec6844f3382fe09aa72fc31d131d25de4fc831f12ed396e10c85489c53397c4bc49c5938a0c8c51e49d394ca0c8c4e94e25863a2a9a47cc31d11f1383e02e83849c130ca485648ad915a27d26ebc58d0bfe18d26b3c31d156121f6162887c9a230dec8424cbf8822142c2fb8d1309761ca4395872d0e9e1d4c3ce82c3207a42c476749a38a163b2c3c087410eaa1494125903c93430dec385c70b0e3210ba47cc323134123de18e88f586462652473c31f12f922b618f8972915727cc452c31f12e1228e2b188a1863a0c8c4d1456392fe0c7c500424f863a2ba20bbc2c30631009e01383c2811b05a46eb8316804f05dc0138f33011a22942c088a082ef009c2c08f33011a25b419388ac811b009c2c0862d0c520ec41279179197e3ccc0bb808d064a23d447388f91ace23da046c08d117105de013824f0c5a18a465f88a502ee0c8c2c08563063a26822b1d1790b02158c18e898f1ace266a2b1c581063a26620bbc62d0c5232fc8bc8581076205dc2b1831f13fd158e7048563063e38a4454903d045e228a2b1c8ab0ac6228c3c0822f1a21382618f89f682ef05dc4be4cbf8c16324c32083c10ad60d9c65f84a09bf308bc81e48a5804e0c942c088e0849f009c2c08f33049e22942c08e24849f093c191824f004e3ccc7048df89c1b38343a34df9804e16046fc442d86f60b6c2164e09864a093a487c1fb121d093e0138f330762383c72d8f4306f638a481e824f04963822714c37b1c513d0e19388aa9e830c7c4f64e0f9c1e009a79ac4bf0c693cce31687f69cb70c9c45a4e0f8b020ec44ba896b12fe142c1bd8e5b06f6152c707897c9cb716044ba850b1cb6423a792c165067612842f386449e471ccc3bf4f198a123c562fc8e729e1b17e44f14d118eaa40f2391c73b0e461c6c300840f097e3442782c2cf0c320c0277fc49d0be13ace4d08ea9864627fa74dc31d11693a4e19189989cbf0c7c4fd4e5d85220c4a72dcf0512fd38ce3058640913f0c8c44f489d913a0c7c454470b8e8a45b2046ca0f12f2294452c837b011a142438583d4941b455c8b645639da228320bbc97512d6359c4bb402782ee20ec01385631c66228445649bb93760c8c5104563804e05dc41d8e330ac60c8c6fcc31d113d158e44e83b1117222ac45a837b0a16158c291824f1bf120ee256883a9c4b0c947124e5786ce4632719c3251c653956287858d0ab9394e2a589769c67009c470470b8e1638c639e852291c30c8447048a186462282716c31d1c570c8c4c84e298eae1d6c39e870f0f42094c1ea48a591720c8c4524e25864e25e270ec3231339386e18f89789be70c8419288e1864e25a245fc0550139)))) (q (q (q (ReplayFast.packedGroup 6 0xb243fc84b72372158c16788f912fe259c4318e6691f303f416491b90ac60b3c47c89eb0bee486c48848f981fa158c0b184ad059246e42f784a5076217f490d89a3124d218e3c0877f0eaa39ac81e8fed1d9d176e1ef827d016110c64e389bc859310c42b1850b01fa0b3c2ed82c90862158c07e82cf10c6261c4b848638862158c07e82cf10c623e2164c2c90862158c28580fd059e176e47b83230e410b2609784310ac6142c07e82cf058605ac8cb88a30592462447c831f082227c439185da886303f421885ef02c612b4252811911fd243e2ae917f090d23fe2598c5e91eb185c2f885198a2e1462242c16306290b3626182cc81fb22b42428e1d01f9121607e8563090a142c2fb8f7d0cbf0c7419188fe890b243c23680fd0cbe158c28583230e42228c81b8153208a1212390c485082a21f418e8980890b0c744c9444d88220b363c0877f0e4e39ac6ac848481fb38a407e846d11e905564f787411bbd03f632f856313a603f481b8cab02a641144b740fd85be142c23f917b114617dc8c289bf082a05ac8308f2f02a61e5c3cc8ff50eea1c840ea80fd089a0b3434e815499570c7c90e49d38cbe158c47a8863130d26fe194831502a641124c3c4b312de259c25c8e67208a1e240a9873b1d8613b2431d189063e27c443183b31e8123d632f91971a123d02216c6230f021c541bd842d086922ae4db8987137e103c43e47e999563cba32fc65f0fd2480232fc8f5115623dc2b18163062a0ca419185f7063a197c4c948f593a622ae7298ea9115618c40b184ad062a0ca447a896f12da428c821920e91eb058c18a8329095a0c7c8c288f513dd274e48789d311ed3aa64878e5393a622aa3f4c1630fd23fd26d6cdad1481274e0b183150bea106c42f92110c7a442a487c563025e274c729890f1ce1394e1918fc31ce1271e4e3841112fe21f44c6499d81160f52473c2c50c061d3a3f4c163006612b420f84d787821292218c4ad02c604bc2f782cf2422418c2528f8b09ae3ab405c83c1003e471404f8e5286fb12ec88a8e951d8d092e2c491db1dce157a097c12f1d7a04bc18f824a86e70c744f0424b864627da097c8e7237205ac8d6856304960dcc309837d063a04bc165437d92e225e4208837d243e259a1bec50b0bfa399c3c0877505860c541898153045e3aca1b9c33705920c74165c99d132a2604285841110f90b264b889790fd61fa44b384110a1617f473387810e2a1dd479c843105920b2c1b9837d1f51092e8d6856311ce3aa418f83232372485c208861313f6092c90fd0372046054c1178eb31ab5092e4fd91b9242e104430989d50bfa142c30f91630f02092c3ba8d511d653aa618f83230ac60cdc4ea85fd13f6458c0fc891291f30c7c90b45638ac623e418f85631d5123e647c897ca40f1b9c3354d4f8e8a353a896c1fd0a1644b28fcc31f23f547d619189ee9b8b37149094e719ce21892759c7270eaa12149098e1b896e1614324487d8bfa21f24d0c22f0b0a157a473c8ad13420c748d689a111ce3acc70d903702a618943c08727230a3cf44554e1b9c364624759831f12e225bc43183b323f13ace18e8163206e0c7c4b3896f1cce103c3c08715085e0dec7a048e79342158c47c88e6934326848d68eb323ea481c4fd918913e227cc43183b313d948764b489fb13e2244c2fd921b83f2458a4d0d1ad1d66058c81b89a1240f0c8c4c9899d130217ec207850b10f926864fd89f1081e26847a04eb38ac63aca8fad037195e056c26f51638c3e39c67389124a27347d48744f599eb21cfa850d1390ecd22760fe889ca00b0b3c80282fca0c3180420a84c321c218e2795c4df192522b683088ac9ca705040c545638ac641842b188ac920b07ec4824df9858a18243a746fb8df61d1a640c90f06463f0a487c90f12fd23d68519043214122869098ee70c75158e640856311ea228472991f8914332042b188f511423cac6fc92069e5747dc25d916313f60ecc6eb854b12ed394e79584bb063a0c7c71491630766375c729508f9e5e0d142764d5182a6354247ad08f2401158e640908f11ea486c18f921d063a158a90dcc81211e47f447ac8a111ea487c90d83230ac5487e4c790cb1339487670e8978a4370c8c4fd5219863a458a4cfc99f13f9485e19189f29e570c7c79548a191422802579caf3242b0c7452b4cbd997a484e285855e94b7296c2c38a5ea11f32042398163211e484a885d10b1fe9484e25687f782c61fdc251521182c6418c847d08f09c5483e4bf90a112dd48361bc8f38933f0c8c4cf4f8387f63e0a385c37908221c2a905c50f0c0e161c904c20b0a61431e81d8ebba2fe1572716c4331b0a45b2640ce9323fe3aec6408e2d23f20c741bb83f5063e22ac4b68163095a106c863885e9c5b38b4905511b8966058c88d4e2d9c5a0c8c25989952412263a83ed07d079d482e4f789f313da12cc904c41b10be058c1fa8377218f129425b83b1218d320664091f907ea0ddc506c3b3141a0f3a640cc81240f11e4716520387660f3a640c5f313de27b425983f5076618bc64085830a9627e275dd2031d273aec74989f6a40748248ff9203063a0de418f88ab2372481c4b75209a40647b41bc9209064626548dc9207132548264f991b913e2481e207870aa40b0c744b848f591ea27ca901cdf923f247447ae4df99bf2) (ReplayFast.packedGroup 6 0xaaa919c61d0aad48c629c85f0a45f08a403a522d816e101a477c07f00fa33e235dcce519be1aec67148c78afe426a44cc8c71132082c477522b83d20a3410c522981ce0a1c15f522786c20e7a009c00d00261e32912c58b194e1db6154876ca4470fac1ef84eaa4431604133521f89521334250521d852a087a90dc4b7093d460e2f59183094944468888638a43312b47d952178b122634892521187ee0ddc907c5b9228a148a902c7510f35352e6a5855ca38f1d648e38e9ea4031d0438a852b05b610ca11fc23f046e03f23e2c087010609943e251f98a8a39ea8fbc7c3073e47cc01982f3043947b60748069037203128f3c087051a03128e8c0f70326055a8e5c10301810286050809d003e01541da83c09f5f068c7d751c581d208328d1c56f0ff9465e2cc85748d0f12ac34351938a2a41428c6c2cf060137660b18dd8a08f17a42f38163208e418a8c2c3b10ae545ce6aa80fc8897103c225515b83ea42aa820d0410b7532ce64d852f196544e616788429a6714243cb87990f361d043a186591a6544de828823d1fa141462bf9050a25b151c70e4ddb8afa376a3f6c4ad0fd931fe0668c7e8307037c0c14c69819631a24e9c4ad13a51e4614187908ca7018c329501f832e407a377c0630ddd442e0ca8ece8d5f1abc3338075000a084287fc07d21fd43d645580fca10f12a484350e38e8214aa53bd0e30c411c863908a76a1e316142dc50eb86ea196a870c237062d10c6321829108620c5c0838168a1470a2c8785087899a1412010c085010e02ec05e8fdd004104ae8828035022a057c211812aa0f7037404f50598296063a821c6970cc53506208843296d740246a08b6aa00b0c745124ff5806a057c8a74e298bd638a230dc61b23cd3dd608a8f749fdb06ac84c4fc38b363d2c2e74e138b3615d26edc5970ae9343630b8d0c9a2b384c68a8dda9f7b38d472086331c853ea611485109f1702cc05e82b693a705844e94f85883e45ca7aecf8d09453d2e142828b0ae93cde18e918c9def02dc2024c7981863bda5aac04518f105565aa815516c13b9e39290689d872d3c7618b7e9d9f03d40904ec3971e2cc48e88b729d7b156c1194eb386ce0efa6b3cd67142938a61678e290c3617c42108adc9d5b02dc2724ea98526086a750c44521fd04ae095810a89af12b4213816109ad2cee2b18f4b167505760ae84a09ca7186416885f0991f156c6474b2f832a3c22413cb2f192a209c6ea4e298c363432168c2d11c51342602b8f44965f34245974e2985a600d270ec2950435377e03291ca849f093c5274d5987ea13c26a0c4bf16a9342611482231935330e2e182669487290c5734cbf828a061a655c31d14292cd683d847c94872b6c5214b2f9bee209c6544adb95b612ec573497f87ea2cba0e5c5f712fd071e0e581c695bb005401a4a7184163a82521caaf15b63b145604a1189763b124e9c4270941271e3108ecb234524de18e8936937f0fd450849bd86560df24ddc9ff14ce0aa4492499f812e09a24cacaa5063a281a4c3cadd063a290a4c2c57f115712c43174863884a0f023fbc99f21391fd69028994825f04bc23b80fc8fdb058c2524651a27239ba216c0b9016e0d02165c50b0ab905561d98b12825f47fc8d6850b025e0b3c161898702aa0b2c18e850b05963d041bd831f12e2259c20885fd22690b2e2168323059510b64f989d513da10442fe913682ab03f425885e30c5e17bc4db89be825f47fc216812f0ca205543f692051a120c744b547ed863e0556216812f0ca21fdc4c3842d114617dc311832302aa1e02097c50b085a261c8fd831f137a04bc4b6470b85120d02216c70b130e261421691fe8e430c744f2442d938e23fc216919301fa142c4dd87f50822342418f8f4110fa1c843f688628feb142c07e831f12e21fd443188aa9377271c21689bb059625a24ddc9c7085a26ec68483231e8126ee4f9912d14e126164dd89c7130e47e44c249c7a1d6185419b813f2009261628589a5130a399c3c0874122d1218e268861310c5267e85892128e17267c4e38f851eba0c7418f870b12e1271e4c3899f138e47b44e989951a1247da4e9c3230e1627ca4e3c9ef157a26440fe8e70933f261c0b1842d062a0ca44e39219133d271e4e989c71eb9274e8f689c79986228a4c3c987202526fe16785ef01fa12c40b19063094a133c0448ead017207348ad49b7899a418a4dac4cb0ff1268e79b83fe931b1d046a047f78e162652328c1630fee426407e84b102c63fd400e91c50632194401983c1026a051c25285e706011fde07e84b1099e1fda4c3c47b01f925fe3008603151d240630084c3082a438431a48ff8676056c18a48f98672168432148638962416432045638822105459a4431867243d4189442d81fa12c426687f6859345fc73740fd9d2622b407e8e1d1c5203f6164846d01f904be2fb8f7d120103f609788f910c6158c28580fd059e0c8c21888ff0a1617dc7be887d120210444db842d135123e6164846d025e218c2b180fd059e0b0c47c897112fe25b465f83b312d523e628588f90bee486c48d891708221dd484348f993d617f490d892690c70b2423680fd05921fe425b91b90ac623e4167832310c623fe285898d0bee3ef2431c163095a17bc25283b10bfa188c43189bd085a26d247cc163095a03f42f784a50762)) (q (ReplayFast.packedGroup 6 0x53c5e585cd00da06ec2ee85e3056a0acc17f8e83003a086c2a28853966a06e44294b358c5617cc2fa85e10a0a2cd25e8c04f1eed2f2e093813d0bb519360ec8c6687df44b42a3814380660e7a094c127048a04a45ce8c0f028604ec5e28bd9204a3ec45db4129824e04a41f785db827e2e8a1f7c13d025304a4093824507de176c5cb8b93204a475a2edc129029e0fbe09385dd0bc60ad4122830125122ee45ee902517920e160268e82825304a409385dd0bc60c04177cfb1251104a609482570b8619342e68127070a051c177438580963a12177cb97173e2eb45ca819500fe03641ef80f50ca504a62e181271f622ec2093c1270be630441f782571d7a0c2416f838505da0bbc09480d10b9a170c2ed8d710c9b09e41408c228bb703440308c0b17b2193460a8c1900fe065474885da8c9b17d45ec876f1e062f145f3817d191d04a675e85f306120e14176928705be0fbc12b8c1117d62fa413c8d7101aa04a21c2d2871d7a17cc09f864d17ae051c5e180f517e2068460f830905be17342e18bf7070a2fec1ef927a8c9b3af409f83ef0536193492e83a7074a2f7c73a8be08c9b03446088c1f03b23af40a383ef048a06543268bcb04f601fc03085cd0b862f4c5ea83df0cf21af411983a70ab62f346288bd08c9b06540688c11183e076403f85e30bba17cc75e8309027e0c1403682df07de020c01e8061024e03d43b7868b0c9a0d2c2a985cd0b86085c2a2803500ae467461f8c5918960fa493d4c1f8bc617742f98ebd061204fc18283ef04ae154c2e6854518420e9460f5287829a3af293dc07f24f53af61f785cd186e0e9c1d28ebd186546961d3901586fe30ca75ece7518691aa61f5867687df30442f985f50b9a170c2a9852d07de2efc62c86a9182a15146258bc187460dfc62246a981921aa21f7c5f30aa6170c608824501aa0e9c1d28bc107de17cc2a985f51e9e3af42a2837f18813af62f98c0f0612051c09f814d05be2f145ec902517d10fbe1d283a70bea091433086630e5e19b43ae83f507de0f241bf8c4318823a647cd806f2492214c23f843f188e06442624bc18a5a2f045de8545176e1aa61128f4f0d524692647c0530235314602b85f5191d30462f985810b9a31442e18553182209746018c071cea4052608c5f518220dfc6014c118bbe091412a92550aea311460e8c49074a09f462092870a8a43243358c1118863cb40ed8ebca22f016c08d4c8f86b60e1a628c5cd18a209741d38c0698a3173462883a7177d31462f985b5074e0e8c2a985c3180e3164625852d04aa308467d827d219231441a783cb191d214e15a85811eca3d9c0419116825317345fb41278252051c09341298252214c9458c3290a700c400d8852a5170e9c2e68c36824f1734159802f2516178c2f08127021606c42ee85f3025201c40d3815106120c1410d81b30c5617d4282854516694a2e01180291ec946761d2919c9b9b0e9c5ef438581aa03445fb814d186d04a600d82b51d0604a42e68bac82534a2c00d9289025200c42ee85e30be617d41c28553174e0e845d485451b994a2e00d928902522e5c16f87cf173603cc01885f30bea2e641c285530b86065408f8ba70a5a2ec434883a11dd22ea42a28b9d0502075c10a52898be60c245d14e7580ae39d2943cbbb188243243ae83c91885433e13e90cea50b0c640d88312a507038c202528183ea0ed27aec4e11eba0312499c91311c224ca93fc30705f53d5e07d8f56a2631604898527d8112021c7e2486b87f213c2433c08710d633ec4334fd98106021c7ec4ebb87663aec2414f5d817602240428f5ca4f709ec3294fd58afe3f5293cc083010e4462815d02b030d49de6ba82e31ba949d627184a909493f6e04380851fb549ce0b781c2a4e3107c253526f8b023eca936c5fb1f1d453e01a8167229d49ae11e83b504d6038404e4311862217c27d0c4d51f4149a61bd916ca4c7498c512526786f2282a932c0f503460482931c37b1425498624d8e8ca4bf44341894c2b81aa034c615525d97c617345ed525b8be6155a92cc9f1064222ba4b9c91d148a07e44b95257844e2fa292ac5f506fd40561d28c04913f405444f89c8a2af0f5c8ab852aa4a705cc2274e858c523a147d882689ef301747bc8202a4a3038c203524f850209cc6174e138bbe18a47094e758bea3ca26c0c37f174d243e48783b31cea17546c0490f8766243a926c5150ae948263039208a497025c1364ff98bea3fe2924c4531f350d9e1b3849707894196842906485eb17c42a48ed505e9491e11c83189f6b00747da42f585260bd410c524587ee16f2921c5a31c6537c61ba8df0a4830184069827101610aae91782290555470e2fa91c2a47f38cc7eb8eb4a47b12ec302523b8bf612e47524eed81ea06547765239895212c40b4507b809641ea91ac0551e8943b62fb8f8e9eb31044285837b0a460ecc7ac4eafa1da45ba74fce9f081e3aba88fc415223d3bfe2c4855e9bb73bfc18c4cfb8a2a376a0b8d23502e233ea080c0ff0202128221ec4b3087948de2cb9020a46b05cc67d4d8f832e03643404d019d1e007c7414cfb9a0205b467d417182e2363a486c95d124a07f4486498b83ee07e452a496792ce27840fb898a92cf07ec0fc8966a45f00f491745af852e16ba357c2270d5d3ff601c808e8d9312bc7fe42ab8d92) (ReplayFast.packedGroup 6 0x19a43448655004a33a43d58bd2804b06440d8802509ee048203bcc5d0f2201dc01e927519bd01de006843701a2064403b807500123bc203bc061001a064406884371e423b8466d8283036233a2039c0c3043202dc03b400d80e6336409d800c80e70db4039800c86db030c10c801d016e3a0c006407380e614fc2a28cf519da0fa405b900b19d60b7c0a48cdd01860e84678836d19d21bbc06b82179ea23392039c0b7018642e2008c3e919e900360c880c318ba0034883821b221a087c66f8ca319c60b7c1148c3f19ea01fc13e8ce519b2339c1768f51070233c466e90cf01aa069c27b8652801b31740308191016e030c296853f0a8a150c67a8ced07d2003466c81b5035e06dc0d48ce919b633cc66e82830c6601f406883a30cf219fc67586bd0dd2164c2da8011043248ac0ea8ce318ce091415282bb19c9004605f80bb1766085c61f82f90262308466f400d8a7e33d42a28ced07d23174039800d19e606e40d6801080e7317405b80c30432078466f822919ca339c15f854b061100461c08cdc801b33b42228cf50a5a064416f81230d261bcc1ca8073001a0044329828304fa2fdc6744f7f81863dba651ccdf04522f4e7bf8ce48f230fa41f583e519da33cc9248cee8ef71e44672443785be48ac671827d00fe030c10c81e119be007410f80b71d0631743bd83e917a50e0662e80c31766328c16f8219043e007401981ed03d615142a185f119da0e8c67584370701328e62e80d119d2030c5d9927519be08a46728ce71efe33d414186ef19da151410d910d23ee338c21f845d00fe33cc1f58ca29eff02dc06185c30a7e3dfc2d6910d1fa51bbe0c8828307d21bbc2228cf30366336c27b807d0ca51bbe3778ca300fe49ee0068ce3072a14b4886527598ba030c0f091a119da0e8c8618ceaa4bb48bc66f467ba45601fc67140fb81f601f40c880c30cf5472616f82188f1b1e34628c677000a47225e9c54519d9009629f81e919c6078466f843f006600ac012839f19da11146798f950c7e06e45e98c7318a203c2913c27d19ea09c4672853f17a547b60da813297ef2fdc67151d784ea33940778f62a33b48ac6714ebd87b20d3c1dc436d852603a40a48cdd032a3af476c8e8323da33ac00e8cf3069a086c222852d06da048a7e3cfc7024544267fb839a953314b454c8cf1051a338c03f828719ca0a5467a806304de02e488486770dd21a848ce85930b6a101a8cec0c30c6218cc67984e309ce13f466e834703892a661468ce300fe0a1c672829519ea018c13780c301b60f7c2db86810cf21b9434b858f0b26156c318863319de33cc272847f0936336c27b8158899733d42db83df01b614b4137843f1532336403181a11f7e33841468ce322121ba42c785930ab618cc6778cf309963a627dfc1a100c60b8c7df8f1b1e4e1ab400782149f7f00240058fbe95330e5c54c481180fe076c10391a719be089c7898c5c89970e5c11790c119ea10fc296807f04de02e423184cb0936336466d8063033646446728405078233c42ac85b701b620428c8c26f050e0a246708ce903b60b8c896c2151dea4642860ccf501720f7c1f483eb07ca33c46768cf319de0e5c864851519f6437c265840a97a7031c0738c5d01de33c40758cdd2182338405c912d17a633b2896c0e718ba03bc86bc3a519e1433e5d983d907b60f746778ced19e6117491350c180fe065413c82251ae21dec7d282df07ba0f7c6748cf318c233d229dc2710a75302e21f8445181539de0dc863f0ade49d42724b35966a39da7b5c00f04213af600c80b31d053aee03480e701893a162da82b89c5f0e9427c8cf09a8b0e9c6754c8f832e09d433b427b80fe09ec78d4c5984e609e46728f6b19c5314631f84f909c530fe1128ce705e23382610c35d2181307e67382f119b130561238ce298231b1c86e4c0b82663362363c3a50d87052462e432d85e2339a157c55b04e201fc85d82470d861af437286c70cf2433c19682ae980f206466f423384fa08cc86b858e97ef48ac5cfc2ed19cd18f67818cda893301fc71742f799c6040e1878cda80d701745d981910332065c0ca819319e633a466c8cdb09f2115c03580850206138c26f90b70c7a126417b81e7173d1e1610987851e0200048e441498292339a5f8c223044e337c62e8beb97d23e5c6784be9874a2f9e62e8bd5829e339a5e5c1a5033a33cc24d8cda8d631ac466c4bb58452337a5d2c13f19cd2e7e1ae8034826f04dc66e4b35803e39e254cc45b1d1d04ee09d8ce690a714bc1a683e9072914ee123823084bb097468445358a7614d23b7c097031d05c60b88d4488c3116422885f088bb11742308ed48c9b399c54c43858a1214ca177cc0718060f345da415d895a0572094c4151d75049e093812905de2e640a6812717460bbe0a7812902962fba094c127056a04a416f9289070a17cc09482df06122f2412282ef1772049c944864d027a2f72326cc690cde3c2c0b980410be617d40ca910b191210fc273847c85df04a416f812705dd04a60dd8127048a04a45e58b3525122e5c4298151172a0bb4812876f174a2e4c345825704ba1af45cf864d1735214e09482b310a615145e9c21b00660e6a429c5dd0bc62f2c0938b352512051c17f8129024e2cd494485cd00da06ec4294b3582522f442c08b3524563ec41354b358252))) (q (q (ReplayFast.packedGroup 6 0x8c014800d07b6031467880e921ba31747088cdc83bb02fc00b8cf5033e33845d28cd9033618f467680fb01e600c40068297052233a467182e3066219a40ac83e707c20f6c23f8cf319de33c41e285a709f2138200bc19f19c22e9466c819b00fa18f467680fb0a5e0fa400b81dd19ca02fc103838f18ba0b8c32a8ce883bb005c31e8ced033e33842978ba519b2066c079800d050a0a246718ce903b64644171831b087e1ddc1c78cf30d5602ec34b8cf103ba056200bc023005200340f6863d19da0fa40cf8ce1174a33640cd807d00c603ec33f8ee906ba33945f88207002e314462e435d974a33640cf8ce1071e0b8c674863d19da0fa40cd80fb00fa018c33f86e906ba14bc00683410c62164c2da879f18ba34c486b438f8c7a19cc676435d8c7a33b41f48ba519b2066c03e80fb01e60b7c1218652833f00bc0cf835d017e0e3c672435d82a6067c34e802f06ba19a234fc4f909bd1a7631e8ced174a33640118029005e00341f483e707b633d46798cf1052a409c7aa8221018a0b4c074810b18ba109c21182ed1d591a665cf8218833f067c05d80bf19e233941438f50833f14b429c853f033e18f46768cf50ce70fa4334cba519b201f40cd859581e603ec329419f8c7a33b467a83e9174a33640cd807d00c603ec0798031001a0b7c1c08ce5017e48ac33c867f0d02338c34b86e90de6056423f90df078a33bc1a8855b033e0e542ca8cf3087e400231ec63d0a8214dc018801b004600a40178bb31a1e3a3a32ac289051e339467180bf044e1262262cba519b2008c014800d098918f6018839a898b3f5c0778ce91ec60b8c670446588a633ca21bc3a723f233aa1c8cef50f4d0e06143802f23910db6793835d85be0872198c69d0dc61b0434c86ad03b60b8c633820f05463e7a103c0bf0a5e081c5f58cde865b435c62e4243804600a400681ed818e0312082c105062903ee0f6826f005e08640f6824319ea0a0c07d424383da09bc0178f6e83db029c13780f30062006c0118029005e0034670828104fe09cc13c8cf519d2339467180c51d763174882830f19b607b4121875f1eca337c85e85ad19e60cb421383c519de3d3c821819e865b2ecc29a41ed99c209e4671827f19d20c3c01880290046006c882828119ea00bc0068bb30ada07b4679832d0846343c232810a865b18fc73b842709c907b6670827919c60a0467a856f19de156413f8ce9061e336c1398ce50052008c63a8cdd03da33c405780ab01e600c42748481033e1a7c3828731077613141a8843f1d1e33b20f6c00d18b1050e0a18bb303d607b4230431b85021114297912c85f30f7c1f483e519e233b467780890ec90bb63188cdd032a0b7c06380b319ca0a54006807101e2339c1768ce923ae0d1c19886e10a7e199415dd10724b900260d0866500c602ec13d8ce30cc2002433b827f19c214fc88642b1874a33b212fcbb3074e33ac1ae83a519da0e442a28461073d047e0d0806301760004001803d023e337c7858945074a33b42a38cf5034f0f7c1418f1a826f33a40d08cd9032e04da098c30f19c5009677487a6801b2f9c0128cf10176069c676800d19c20e9c6758e7b20622234296853d087e116c6798cf519b204c41408fbf21fe33a40d88cda846b0f7c090c3d90241085e21f8e8e8177035406c80ba834f00940c8cbe919e104ee2e6922c82630f9c0d38cec804b2f9c0068ce100ca06440128ce9035606d40d881b919ba336466d84f719e6034403e813119da069c09d8e910ec610fc7f9903119ca33ac1398227035300fc770413b804a33a40dc8cf3036206ac66e80d1026233b40d38cdb00fa003467080650322199c7a78cdf027602c20d3c3eb07c6048667a812119dd04ee0068ce1018609e413981a68263009467481b119b601f40d58cdd01a206e467981b519b213dc0068ce10322030c1f3844501f2377c7508e9119ca09e43338ce31e9e04ec66f40258186009410b412186c23faa012c02519b206a466e80d1035e336c03e81b719e600346708191016e089c1a38121038a139c205800d19c209fc03281910b6a17041588cf50d521b12090c02519b206a466e80d1035e336c03e81b719e60034670827f00ca064435186a10d7a19dc09883e719ea04846764025801a3384171827f016e030c5d98235004a33740688e111ae2339466f8c6d0b9a097a11ac00d19c2030c3488ee9046a089c10b4235801a3384171819101863e943668ee501a6337c0d3cce319ca04ee12a8c6c826302a4057800d19c206441f58cf3036e06e43588ce8824302bc0068ce107c633bc1b083c10ce6156467181db046902fe06b80d301771b0c66e407381a648ba012c1a9034e18f466c400d804a003462e832d00e5003605d8025035233740688061036e33cc0da8ce9001a064405b80c300ea198433486651e5a195405f8219245607540f08ce319be1eac13d8c6719ca0fac1ee8245057633d42e28cf0817f0cb401240bb804a030c05f80bb176600f401f8cdf19d6078410d82190c320be40988c20804b2f5401240fb973e33a203bc5450435009666c8c5d004a33740d58ce9035a33cc0d38cdb018601dc10d82191efe14b416f8cf51e060fac141869101f61ba4069877a80ef33740d581a703d607a418d402598ba0034068807719ea3dfc0f081e919be338c01e80750cc2) (ReplayFast.packedGroup 6 0xd647f540a5829a339a051c2870d3100a60cc90fc802f0054011800d002e00961458f54804700b40448cef07c23fac676401799ba31746728017001a03140128ce10046028c1768029207e14fc2d8402985be337462e8017015a003427184e1005210fc23f84f719b60e3409140a399d20d1c62e8017015202bc40c8cdf0a7e0aac7328c14805300345d9802909c5008e66e8c5d004a33840068017176618fc27c84e3004600a622a8cef07c233b42a3845d0435008e00684f70046336a012c7611c220b7c18d40238c7e02b427187a9087e11fc1c68762802f0a5414b8ce11c2233a2009c0310c7a33b400b8cdb00260f9c1f0810b19e5004e00b8cdb174a336407d80f3004600a400680a319e60424012801319ea056406280a519e243747c08cdd00be3392052c0a5020e3372085ccef09360efa083c025002633d40ac824302122e9466c80fb01e62cba009c0a319e6009400b8cdb0c7a33b40118029001a004c6728f8119e20e9475d8c5c814b18f43638cec802718f4676810719c214bc0518cf3004a090c0848ba519b203ec011802917e2004c0ca8cdd029240a419640258212041c670863d19da2e9466c80fb021600940988cf50a5e3efc6748289051e33946718bf11b221acc379910110a633bc73e8cea804b04240838ce1014633cc31e8ced174a336407980a5017602fc6788ce5098a0a2c142812519ea338c348852f004904c6084810719c22e9466c80fb01e60a5c1488ce919c606841718f6c821704240838ce1014633cc00b8cdb174a336407d80f3093633bc040810b026233d414b8ce903423d82098c10b002e336c0518cf3093633bc23f8109020e338431e8ced174a336407d852f1f7e3da4674855b051e338a085c109014633cc5d28cd901e6029405d80bf19e23394262828b050a049467a8ce30d161bfc0cd4109820e33840518cf30c7a33b4006843f021202ec05f824319e2339427c84c505160a1426f8cf519c614bc3d38fc90335042631e8ced174a336421f80a319e6005c66d8023005204240ca8cdd02923174085902921ad042e27d80b91d1a05840e94109820e338431e8ced02ce33a40848289051e0a5c6728ce319ea01fc0ed852f17e2469a084c43f021205640858cf482132e9466c810719c2042467382df02ce33a431e8ced014633cc00b8cdb00c603ec00686810cf21b9435e8393026208240ee8ce518c233d4187834119c618c41188593048a3a120eec22703d904c60838ce1002e336c07d8499026104265d28cd9087e03ec079810882cf2e9466c843f020e338407d80f305c604260848cf502b2194a084c109174a336407d80f30ca6042e31e8ced020e33842978585014633cc00b8cdb0062008c014800d00fe02044098ce319de126c1e280c51d5a15c46be4109820e33840518cf3002e336c31e8ced00620034084807f0102338c677829109360f1467a84e50ae214bc6be881282132e942ca8cd8820f059c5d28cd902160a1c67280bf052633a40d0801719b604240838bb31532185c9184167814633cc085828d19c60a5467a807f01f60a1c67280bf174a3364031829319d206843408705033619dc35080f3005e00340b38cdd068e0db40d0843f0cfa137a0cdc01719b618f4676847f09361de4677416782160a34671807f01f60a1c67280bf174a3364031829319d206843408705052a33d40518cf3002e336c31e8ced02ce10fc27d92611d1a33bc23f877882cf042c1438ce5017e2e9466c829319d206841468ce300fe03ec079802f06d9042e00b8cdb021200c400d8023005200bc5d98219043614e472940a3805e028c670810b052647240518ce102160a4c5d28cd9034618f46768445002e336c07d80f304863c9c03f8130821733a431e8ced01e62e9466c810b1f5e1a4c3798f0b014633840d1844500c603ec0b38f2704f649ea0b3c0bf19ca0a1c121410b814633841c08ce5017e0b7c5d28cd9034618f425b801719b60424017821d043235ac54c40a38c7a33b40cd8cf50a5e2e9466c8445002e336c07d810b00fe028c6718fbf061e33a2085c16719ca18f4676819b19ea14bc085863d19da2e9466c80f3050a0a246718ce905c60e447d7410b8486042a0cdc16719ca2e9466c81a30c7a33b422280fb01e60a2c1218f0902b3005c66d803102b1059e5d28cd9034618f4676844501f603cc05f816718ba052466e8f0900fe066c671419f8a5e2fc4009419b802e336c31e8ced174a3364079830f19d20b8c1978fae82cf02fc5d28cd9034618f46768445002e336c07d8031044e004c2978cf50216056603f808119c633bc2b781670789042e5d28cd901f6068c31e8ced088a03cc78440138de2004c1ca40178c7a33b45d28cd901f601f41988ce5017e005c67983e71d41005e0cf8ce90052008c00b8cf502a618f46768031003618fc08583e107b633bc67885c12346081a085c01719ea067c674863f00520cc467281dd0046003405f80c5174a33640cd807d02a6018c07d80f30062006c33c8697220a0564085847f08463ab20f6c14f18b9067e1988ce5033e33845d28cd905c607b2198c01719ea067c6708ba519b2066c03e863d19da03ec0798023005200341458243018a03bc67883db1d42194c67982df05c60c6e6308ce8840f441418c41ed83ba02fc0cf8ce10cd218f46768ba519b2)) (q (ReplayFast.packedGroup 6 0x3512036c007018e2f5462e806119e243740778cdd203e3392035cbd5000e0fb403580f1182247e4676406b97aa042c62e402385be2e9466c8ce90342001c0638bd518ba01847d28d71044e337c67280ef19e2003e0118f1b0ca61ab400783a7042a33ac1d2852d00d5008e00380ef19e22f5462e807f0412338a009c4e9098d001e011801319e2001c6768bd518ba0e9c8188cea8047008c0038ced00da33640d1846480db001c22d8cec8047004c6788bd518ba35140038ced06b2008a035ce7b19d9008e0118ce3010e004c678800719da01bc05d800d073643340628e8f19d20a442654023802633c4011800719da02ec0368ce104e62f5462e8227017e126429681d2802703ec0038ced002614b41ce81091766101c20285c700d633cc0cc850119b901ae23184fd1ba5004e0098cef19ea001c676800d00de042403590cd19c6156c0368ce103b602ec1398bd518ba089c3ca8d908213004c6778081021202ec0368ce104e602fc0098cef01022f5462e80610046001c67682270a5a39ec0d48cea8213008c05d806d19c209cc5ea8c5d044e02fc030878c80d733a400681a1034a065c66c8cf319ba3f3c2318e8909fa3b5c2714013800e33b4849852d00da00340038ced00de3c3c05d829b19ea01ac14c8ce906c202240118ce104e602fc0098bb31f360e6421f8fbf19b2117c23181ef0c9200d401b806b19d2001c6768f9b004602ec05f806d19c209cc21f8fbf19b2118c6798633034a2f5462e822700c21f9c770406b800e33b41b0802300de02ec0368ce1017e00348668ce31d1e424c296881108b6492466c81a319e5008e0038ced004601ac67a83e5021101ae006800719da01bc0118cf507ca33bc78780bb00da338413980bf17aa31741138ba5020e33a486690c11f35008e0358cf3017601b46708273017e2f5462e8227174a041c674800719da01bc0118f9480d702ec0368ce104e602fc5ea8c5d044e2e940838ce9000e33b4037800d07d60f8c67a8cef052e3c3a003c1590026003409b800705be01ac66c813308ae04e40988cf280d704dc0ca80a519b9001e0368ce117d233c40c88bd518ba02ec113827304263c0433086b30dca1bcc09b80bf01f633d41d18ceb1ae201d466f800700d60e5466e843f027233640d18cf31d1231cc2da86310b2504de0368ce117d233c40c880bb04e62f5462e8227017e004c006813702ce10fc09982df0f090646297814282cf059c0acc3e702b233ca0b3cbe919e202ec0368ce104e602fc0cf814282b32fa46788bd518ba38bc202413797d233c409b814381f633d209bc1370a5a2f5462e80bb00da338466c8be919e209cc11380bf001a0fa40cf8015093210fc2228ce319e613e420584e3219a3b5a09bc0bb00da33841398bd518ba089c05f8061033633d429783e910261e32036cbd518ba01b467882b100da33c403bcbd5086e3172036c06d051a338c14a8cf501762ecc09b8ced0a8a3d6c1cd909306ca33bc2bd855b00ee1f0430d87c319cd01de671829b17aa317466f8265045201da09bc06d051a338c03f829319d20a5467a826f017602fc5ea8c5d00c20fa409b814319de43941ad8e7d0ab20e0c5e5805d0cfe337c36090ba828701b41468ce3052a33d42ad813707d20a4c67480bb017e0a6c5ea8c5d00c205640a18cdf0d760abc1a385b503da33720accbd518ba08a466f814383c2430a09bcbd518ba0e8c6754077848e2422036c06d017602fc5ea8c5d00c200345d9807719e23c3c6778081028633b409b83e106a208a407d8cdf19ce33d48838e9710320bc417582f304ee14b429c8ce919b217c40d08f1b0dda0e543b983a3087e33cc6758e2f0c4e1e8a0a1c06d001a03140168545073504de03b8cf100da00341d8813719e6479c0628ce301f633d42ad814317aa3174717840a828703ec2e385770fc104de03b8cf1017603ec67a81dd04ee0d441f08081017e2f5462e80610026003478d86ed026e1dcc0ac8394826f09dc05f8bd518ba018481a86610a5a0aea03bc077028502ee67281910176338414380778a8a01da05dc20719e233940c8806f001a02ec1ef83d919ea33bc1458f0e8177339405d868d19e902ee6728167034e338c13c820719e202ec5ea8c5d00c204dc03f8f1b0d5a1e9c673819100de00341188cef011203141448ce905c604fc66c4231834e338c13c820719e202ec5ea8c5d00c204dc03f867f0d82434209bc1a719c6076c6738ce5032201bc0b3800d015a04dc14480c50d1a0afc15b808919ea16d41228cef0ab608ca0d3cbd518ba069c1128cdf040e33c41048ce4834f33940c8806f001a3d9c673820719e233940c8806f02ce00346718d910d5a069c0628ce301121f7c1188cee834f338c03f80bb17aa3174030828b051233d46748137034d08c629b853d0af633d42ad87e084131ae46a2420798ee33920c8cfe1032107b6281840a83230644676419b97aa317407d90d682cf059c0cd41dd8332068c66e813919b1059e3468cf502ce33842978ced0a5a2f5462e81d3874e39ec675419b98ee33c20b3c52d02ce33c42e6855082cf14b40a1828700ed058676a821a82b3307c605414984ee3c6a0a1cbe919d904c60cc8cdc80ef050c03b41258fa603bc678810b99ce0bcc175825e8213424c677410799b2068435840fb8b82339c31385568153) (ReplayFast.packedGroup 6 0x24844f28a65042229241fd82328487025c078423584223554103419f846a2984108819f1492299436f8a6304861e7439184791441090e4fd8a61087e29941088a4923c63cbc52c8d6f0c1a0c1c05684e2846b08440cf843f1492090c3a387891996298c2a58a5114b2142413c419f846a28c4532819f04aa11cc5314279a2d2283a12fc2cf0626443443d425594b208445248ed10f12090e39d8ff1141d067e2da82111492205440b852d0a96298c76587890e761e4c1ab82831d46067c27691871b1d08d65288a31046a11b45104235842229247c18a608467318c154908b0f3508c62ff858b1a6634e210ccd730629082632c82090b7908461088a0e842b1efc4904211842211dc51042138a124822108c47b08e2298c8758a30841f0fdc507420985522482103c979064e03f445c42059f5608120ffc1ff171216345c641ff8b12162c5c341f397162e442c38b8e83e307dc0fc8a5283df16244c6916c83db42842dc41eb8a063bca0f4c24103e5077617f8301052605820edc3b3059215720ecc5090145066e194819a83a7141c2e88d470ae906a610082030b023d1a0d3cf911f8906862df862e833f0fc42608ea283370b3c83a415982b2059c4a041918116092468a418d9fee3a3a0b3c37503e105661bc81f082931624909414381ca459a09bc6110c8904c61f190d8825b062c0298188824b016402a818c8247018411382731dc104861bd8e2c81ff03fc0b4411f80a60272085c599202104265b58b7e820f0fd483e8d588207133c0ae40fb8afe08f413540bf87f216e205dc7410d9e45c429240af8b32190a056c12d059e2372055c597232502962cd80c481470dec291407789a232ba037c545212501b60d984de80d7179c2f782fe804716042034017876642bc24340118a12483a007c415059900360dc84e2801315fc11e8578800f0a5c879400581ae0522001c0d91fd1000600182df000a33845d28cd90002001c0048edd19be489c8ce400997aa02940008009000d000e5ea80a50002001c001800999ca03c413b8142800700146708001174a3364003800919d2000c671922719be07840514003801233a40028ce100062e9466c8bd518ba001c06381e9061e336c7908037007a337c12a81fe8013001c0778cf1000a33840018ba519b22f5462e8001015e02ac0638283023e33d403a86610012334a002cce7174a33645ea8c5d000e031c0028cdf007a000413f8ce904f2338c001800b05be3c84081400b8c4e0c22002c00104e6339413c8ce30502001467a400380022f5462e800319c209cc1408279044a339467a8ce319be00162e182550571000e000800701662f5462e800d004633a413a91d719ca33c4085806c80032e9400380c717aa3174000806f000a000c86e83dd07be005c6798cf519c2041c18d400580ee33945ea8c5d044e0014670400380022f5403b800701e2002c6778cdd002233b45d28cd918ba01ac67080030cc21a247808f9b212610fc2968f6b0ec5002e5d28cd917aa0f941f1800e800733740358ce1174a33645ea8c5d00ee001c6728001002233b406380750016000c6758e7b206214b421f86af1d221d8a035c06f000e02e46038bd518ba01dc6728007018e48bc3308f2d015a01ac67140ad80de00040088ced0a8a3992002c07719ca00045ea8c5d000a2ed203bc001002233b400380b9001a03bc17c812119e101be000801119da0b7c0378ce1046a2e9466c800717aa317467890dd01de33743b08ce480df0b7c0088ced015a2e9466c8007018e2f5462e800519be005c67880ef19ca48bc3308689024610fc7ad4017802201dc6764011974a33640038bd507b60fa41f38cf121ba003e67a801719e500160f080070172086c8d0853f002233b2000c001000a33840078023973e001c05c8bd518ba087c76f8cdf045233940778545056233c2007c00f004501ae0ec853a804700040028ce100462e9466c8007018e2f5462e80611dc2000c01e865319be0b7c03540058002008c002800f800e2e9466c819519ba43740d18cf317aa31741d38ceb0d8e2234676400580de33940078ba519b2001c0638bd518ba018478d8ee11bbe1ab4002843f04220e4c296839d19d901be007800100462e9466c800701d633740ca80ef19e2031c5ea8c5d00c23b84001803f1e1201bc675400f800e2f5462e8227044a339466f80ef001e33c2037c43f074a40c4676402380fe01f417b400f97aa31741d38ceb074a01747a98cec80032e9466c8007018e2f5462e806119d206840008ce501de33c40118ce105c635c40078cde80470004672802300db2f5462e8007024a03bc6788f3103d6150c12f400180462f5462e80010452089c0378cdf03c23382000c007018e2f5462e8ba519b233a40d080011f4a3382000c02317aa3174000803d19be01ae0f0800701720862000cba519b233a40d08bd518ba018400380c700023b82005cbd518ba00fc0364001804633a45d28cd9000e02e403f80010016338c0358cdf03c601bc03686611e0202ec40c8ce081770b8c107406f800e02e45ea8c5d044e0864670406d800e031c5ea807518b901ae0118ba519b233a45ea8c5d045201ac67082e30f9501ae33d802399d2008c670806b00fa336c0408cef00fe338c5d9910d19ce14e430c82eb0be21274759406b85be2f5462e806d00d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425a2adc4ab2101151e23f83be8a87379c6ea852f1bd514ee2bf907120e514ce3138ddc898b13142dc4527866e02ba292c3c90eb914060a585048997227c4b94497810a329224ad17b099628da066c0cd1a52036c68d40cd819a033c7114247848e341a246c07b010233fa235c4971d6510c65c18b6f168a4704591436d8bf60db21decea924bd0eae2f88035884e109401a41a1868e1b2a0b2c5090e321d1437c87510a4e0eac112853281830cdc81189a10c8502863d88f490f5a08f405081a10bda179428a9073250a059445d8fe50b3219040608f650f9e0ed20d0c0a11e9208f482882eb0b461232050cf49115208f468e846b114e0cac30180a120a2161431b87990db6068494282c3077a02ac45b8a7111290ef67a480a120a2140445d84310b6106864548f49014241442808d1d08d6229c301832b0b0a18dc3cc86db001208f43d887ad0682031418983170586178c16b82d502d20ef48a78495112a025427a8a71034235e421888ba8a0316942cd848d82ca22ea050c46b1e9208f42bf85ed0a2a0c4c9428165068222ec14b82b30aee13d405085ce88d73d2411e87b10f5a0b3c6e88313066614947a4823d059e0c4c1948d1d091a4144280858508d512367a4823d1ba21ec43d6851d0a2a059445d8f6509ea0b9e02a820282cb22dc7a4823d0f621eb42da81650bda0c4c94288b505ce35a4246858b1a3a0ce478c81f50a4b0ed407d80e1018912366b48f490bf24104237cf1905364a02173c8a91e9208f42da88b702ca17b418983290a36177c283889505520b9c2dd876b0ece1d0c735920921ee229c8118d1c85cf3d2411e857f0b0a162c2bb8d1d1c6618bc24683be82cb22a47a4800920a2161445b823d0afe22ec3d887ad116a0b9c2dd87690ed61d043c190ab03ea0ed407d8f4b1d02038481180c5114e0cec9428ed1062e35a40b2846e85cf3d2400487ad053613d41da805503ea3c646b4852505ce0ef4882443191523d248c985a31a3a161429d82cf114e36a43cd8659115210c42dd453b9e92464c2d18d1d0b0a145411e83130a4a0ca4235ce6d1ad10b9e7a485250bd20b0c2f78321063a140445390510b0a002411e857f08de0c5c1948c61052e11ac92182eb116e22ec303889504160aa417385bb0cb21b72235c321063a22c445383b11a3a0fcc6d487970e4e14ec4598d131cc6234423588ae8a770c8418e88b107623ecc2578e9911a2119c2088dc9115d11be190831d11620b5c1d88153061a03046498d1d1b5224043cb88af0e4e41a423788b28a4b14042f99051001208f42bf907306264a1414b862f068212543058e690be114062f98009047a3e4c30782cf1ba2376c7349072871b378418e838c89fb0ddc8f744fb8802173a27bc2ed208601d227ac23d1f11134604388928997293c2618a2a898f2d5c5bb44c5878e1572260c115030d0e1e0288386893b13348bb44999f361522243d105213107fe32190a30c8901d601d80d100e907ce0ff81f288cb14248b444638bfe12ec31c445f87f216f222ecc7f1e223c7221bc22702b110c61548894884700c400f811a87b301ac1498234878b3a7488b439181923f021c7c0cb012507762f681dc871b0c9446743818b323e821b6c5fd0bee2a421aec1cb0c122a7a198c31d020d0cbe261824e865b2dac5b9429983260a6218dc6011e690be603f92408143038c05042f787c246ba0a1c3c71d7901a6034814285e713d494142f18c7e16ba176c16d23a10bae2be9196803300b400c42cd89564172164c57d246d0aee03d88ee80430ce4218401980320082158c57d1f850abe26c8f248557350c76741e38402080c0f1912880db126c0364299819649ca14ac2491ff909ee02b827986b60e0a11ac5e70f7508ce0d28633224d08568de8e4684230a4c10f420f86f64192103cff10e6a1cdc3a087831b4e45a2083c10714c6084452482070c4a1e2439d8d59141d08260d4826c840f081c5108a51020e0954531420793f6084452481bd1172081c53085f5096608d2103c10714c627ec10782148337340c3124107842229240838a590336081c5108a0f14a211ac2848377146245a40cfc6fb1cc1066e0838a59033e29841088a4907f6299411985ff0b163a9c2dc819b097e28c2103c19f14c208441048a48833f1ecc10882071492160490c8a0f1ff228f45108ec5097211cc5184107820e152c530410793f61ecc1088a49141e0fe40cf8a21096629441bb846b146209e451e911b04f60ec42de8349020d09e610889fb141e0ddc52483f9063e0c8425c84eb0e6a1cdc39c87410e121bdc32c852b07ae0ebc7d485bc833f0844524819f0413283c1fc8375041228f47628f39096e1c64719865921e1082610887b3141e0dd452491b91462471c52883b1187a3e0a0cfc7b304222924532820914420fec14a8a3d095a058c507918306ea41b451887f9083e12dc0cf8f9304f10a561088a4909763b145074209842229241fd8a65052a084452489fb041213aa14ac7b30422292425b84bb10be28f2104c2090e71066e53289fb0ece39ac87b819b1add0a3625f8f06851716047fc423393f60c1c119427f89663b0213dc377042229241fc87690ee21c248af873b0eb2288427583b10836486a13cc60313c909568af8d5a846708cc5328211149212dc25f84bb146228f43fc87b28467) (ReplayFast.packedGroup 6 0x13c61fc80bf10d622042de922304ee066477c44bd837e2aac56684bd15c617f45768477041e2af225ec1bf085e2bdc423884502d617f430f87870f12196439d8aab10d60fe444080bf033216f425e82771df110be0df8aab0bfa06fc217846d157a083c576442f837e2b340df8aab0bfa06fc30f87810e2a0a2c8ec8abc8827021c041826a859b3ec464d422d8a1e163490441bf837e11c416641bf91b213c41168e670f121cec3c087150e120b341228321063a25a41c683f51ab206fc23688d106ea10d41eb842f0082023c2098fca89e308b418e82cd08da21f444285fd041e13c44454885910a282a43ec46d1cce1e043a085fd11e913c61ba83f5111d13b67ec86c724960312116c8d90bfa13c411688fb11a2083c1c6422d8bfa187c3c4873b0f021c54384874102d609142768eaf15be2aa41fa8d591fe20dd41eb8199045a10d2166c87d09e20b342fe86210f021c545168a1d23b2282a442c5fd0c4222143c042cd89e217f416686210f020c74442c741116513c6278923290fb0c7416644f188ee236414584f090830ecc1ea42cd859a17f431087810e8223fc47d44f18bfa187c3c0874111fe1cda276c84115710b362fe86210f020b3423b871510fa2212166c2cd09da13c2442cab915924764554487d8e82174c420c7e3154113c62fe8ab715be083c55344ed91120b342fe861f0f121cec3c087270a4621f44208ac9155213b4278487d8bfa187c3c4873b0f021c543a0850b224a24dc16d887d110a2acc41a841509da2ad2444c10d0bfa0b3430f87810e2a1d0444489272249221630f87810e2a083c8548aa289e344cc56b42cd859a221456f42cd8bfa187c3c4873b096604644428ac901fa0a2c57783fb0dbe13c491d84b703762b5c0c7855b04f60b32442c5fd0c3e1e043a0850b1f1e1f8c1b58885081a21f44f6497393e20c8c4c94969864238524a0c31d1435143679b850d13a92256190889492770c7464e48e191c224cc0fc8968924f249c49bc9f113da327c4f7492783f60b6c49590a91259229e190831d114d24861fd89aa92132a841d98ab491ff1f8c1c644db89b6031247dccfd13ed23d6449831d116523be4f888dd864a234a46cc0fd1e91184e19a8612806b44f401a435d8bf60d7214ac0c90529004e1ee8012919f12b483f44d78062135a246c07d091922e60308ee08247034c091419d833a3d5a010c0c30041064614d8190916f035c64740038332000a009c199002522d62bf926a8ddf44bc37748b38fc63abc5014523825e3a4a286c32313010dc61b8850d0a45174e75785d31e9922be2c086c891530e5c2a446cd86760ce4366465f8cbe23ea3ddc7bb133625da44fc37314e9225e516831d1591224e6d98a1c89db12b48dd907f0376026427684b70069223e2fe831d143a3b4c75291d51471222e56f831d1489222656490a91571218e2c4831a90a7223c825888a907735e41928dec8e6f1cdc74d88d890330d143f448179b8236f41d08dbe898f2d44263481580b2061a408d1a905cd1fe601384a28fcf17f4786423387d608ca3dfc7bf04cd037e06f82688fc30c9444b47df80aa01640c747d3838e063a3e5c0e304d1168619e85a123311f0e49b89228f8306e427047bf917e09a23b0c4b916f50cfe30a833f0ec11eee18e897682c301ac0b044c7898e2d9a3d8c90512351eb605b84e28f5717d420d85f08f4f127c31585f086670ccc19a80c48f47249c18e893a8f2b031491c905685cf099c17382688f27049c63c479182721412102c41b04091e360dc80c483a30744003421984320c123c2c3290fd108162fa82048e6f0c8419289f68843108439b477b821a10f23bcc5a50189126624c90208eef09a40f382e68c270b3c0d983148b7f170c719410b882a1aa2057c5990afa042c0578f870bd217942df83148ae30a2c2fa84b30ae1135630984d50c891dce2d686428ee302e474340c18c2a03023b1c7630ecb1d941e483c71a451d9671e83cd1a4d1d8e6948e4d079638fa3b0c4d30c891d7e167833711fe1214795475d8966058c88d853b18bd0b4616883008eb306d4233475181c20afa268c1b122b1005600a84d0892f005424b43ab802a0eaa0ffc01503fd121e00a8486834f00540d34739802a460228cc0150a311cde00a88f4814b005405246fb802a3c3a012c0150049001e00a80068def005472946f3802a3d72378c015247d1bbe00a91948dcb005482a46e3802a3fd2095c0150255071e00a81c685a3005416846e1802a441236ec01522cd1b6e00a90cc8d9b005487346cb802a31d2363c0151ec91b1600a90328d87005482946c1802a40a235ec0151f29031600a80c48d7708f434946b98b32414411e85ed0bca3f9418c806d0c811ace0b190368d63186c82846af899a487c43184a28d5b16647c386410bce1794250830f05d51aae2ea80a28d5307ec444469d87620b2234cc015207e361a349cfe50b360baa348c51505923a641df80331cb51a361d991548cfb0dec1d98f5923d6455233dcd111ab519ce11e8fd1001119a66ec87ec8cab17bc3f64649895216642be905b0c1118f62f8861b802a3e422d1c5a32325182626686408b7f01b42b945af8672169c321459b8a360efa260c15f098100d600a883b20c608e401a45958b4645da2bdc223173908b6020822c8ae3425c07e455d8952)) (q (ReplayFast.packedGroup 6 0x3a407780b3104e01741c180310a6e11cc2a9439981de37dc13b80e91936038c685803900f603b46d780c70166303c1ac9031073210fc446845b08a238146bb83eb033222e402f882701e6079c4824b899936380c47a83a71cf637f25c3c1630a7506de0db84e285d717b4057830b05d52e0e11b82688d5714a438d86aa96f718042c4906696e7100c23a837e96e303447d64b6f8c0e17fc54f4b6b8ce20c8c6344131869e0f2c098920701212cae03f8fde939f11fc26e498b96562cb469c8b3092fb37ac71382511a55243648689cf1316403c4be49cf92ba262c4e746db83721b6a5b3c41509863fba4fbca2114a126667cb8f990b9d0f86033808107c23c6a499c2730446474a470c8e1126627dc0fb899896af17d42598b5708ee45ca49ac31d03f624d237bcfdb0ded2d5e2fa84b3212d1d6665a8cb909023212263c759098e2d7a5a8d0730bda00225a3c50b1cde38c43944b4586ee44fc8a2852a967f058c8da85e30631098e91a82631cfd1dce3c0877f0e4e39ac3b94b3d8a7a0e723acc4c70eb11bc606180b7057d02f605e80b31f163f6415f455d8aba0f022e2c5c50de12cbe72b83c08d331a642024b259fda0c52591ce57077d2c0e05c840495fb084490e8eb49437358463783a31abd26c6490897b87ea0fdc4e54921924226c24a2ca1b1bc9248e1698eaa921737fc1f38e048b6715bc2d947bf9d52387475a46c58d8a09b206fc0df0f7d241602e8adc8e471c8c3ce42d1809e04f416841e183c225120b2c39302ca33223d8c7b112f6242a3d8c1f903fa248a17dc7b1120a07e44b841618c1e17cc0b082fa833f0ddc0cf846495ef103c7a64467859e29f42334af58bfe0e4c25f8e9e94bb2bd418e8a5c95db40145604ae995fa0c745334ae3881e12fc7664a9996620dec5a742fd8c2a0bf2548c3fb242d29f61678337108529c62fb8e0a8def0b3c37b4007800e229a535c2392351251670e89450b9d29961bc83771541298e2f188aa85fb0cdc17e4a6182be0c6252cc11715b904560af81150311294e27484ca944300cc66846ef8dde1b8a500cf490b0a162c8c9883a927708f46aa8e130bc60cb2479c23d06591bbe12086ee8ee748f43b9915291c72ba419088f281430e34471831d11c606fc19080a091c7238c19281bf1276238c00d81f514023c646f985a313f128562c2919291c724ec00d81f5037e238c78c88db0b463d2249dc01b03ea288476548fb8762454a0f4c2d503d110862f584208037006c49d801b11f5275e2cc8f1680370e3400d831d064202843d98d4f0fc5006e4eb801b11dd04a626181288cb717ec107401b9e920ddc936865b0f66006c46849d78cf611b4468443386f610ca45ac52d0aa512662be8cfb245612623e9ca270cf628520f4c51d03d10d7621f835c8f2b02143ca46918b2e1a422d5cffb0fa508ce1418232851b1804146401b847a22d44eb85ab0036007c2ad8a510bda373c8394a51877e002230fc7410c3d29260fd90e2946317d45184a3d8bea12cc1c444c58b121312518c57f213d28762328a1c9447162c89f4a218f020ddc8714a1d9fe20fd41bb87e3097612fc1e78f69075125ee0fd897a8c3f0dec30f4a1b992a0e8c6f34a0f86f2280a4bbc37b0a5524fe49f8976802b1a6400a45278c2a149a4fdc5ad0c8127b689f91ef0ee716148c24467866e466472e877288433acc2b941dd8bd607721cbc42115ba17bc1cb846693cf1b8492349a1828a26824f2c02724e123ae4758a229187276419288c291d30fd447449d7916a015c07d40b5827e02d2155c1a30555275604b8d8a8d3302dc26f44998b32184428a84988c7f160431f8698936b079c7ff45a78b4e0312276c58109d925e62c383b31a9523962be910e8ca32cfc1bd8b20883f107c6e5461b87f60fdc472459b86f619422bac5750b3615da2d5c8b500a603ea2b6c58522c90cb618992850681021e30d832d010e229a2b2cc8d12f236f2196c5ab0c3615b42b280bd0659268683d905893372d342c48b4e931b26345a3837506f22c924c6c37706f22c2a4c0cb1514fa0cac5514979874636fa15ec0c3016e0af23accf3b16e116c62f485ef03721d62090c41102410cb62d888a682132dac084832d09722d924bbcb3d06ea2c6a49fc37706f22c0a171cd831c720b8c70145378c2e14642a444618a6e1182210cd0d08422b7249bc3f7127d249e1bc906c91ff12cc1bf48f5993637fc1d28e0291673a04453c5750aee022430d489f9bce0e946f4488f9c42387c1d18ca88b07160c801403ba2a24492000c03b007200023ecc0d10389085610a888f0fb232da399c7330e251abe25486ae911f39441d08cb091130de4442d1f1199121f67068eea90d73c8c310475d8c2a182237bd0bf0a321bda390c229117110be553837b156d06fe0df8721037e10bc44f86250ba61e0453d87410fc510be23b81bf085e229c21781bf0eba227c18e89d90cf6275a3aec42f037e11b408c8f3705160c744ed89df13ae279c3ae83f924762772217c1bf14d629d433d8a6d08da43e47dc41bf885e06fc8ff48459f6209b2355c5d5086510be21781bf0f6512f62568163230510be21781bf066110be0df842f097a11b455e85fd155618843c08715136a3bbc56c461f8d564802217c1bf085e2bdc57185fd0c3e1e1c32c816b108a211c3c4873b1556) (ReplayFast.packedGroup 6 0x1444374131a49238140988f9b00063a6423f813b1c061014234837e827710fc0098d4d00060f7422d8d7705560ff427483f5027636bc6858179205904ee03d80131a9a000c07a81a31e123b3c137868b092e19b46328dae8263492474c868706fd047e6808dfe81ff004c6a680f502e60104885868b1d221a0c5b5811081d7442c6bb40c99bfe000c60780c901fe326c8e28407080a38140758d0b0096027c20b86be81ff004c6a6807101a203fc33386a7023e05ac0b98d0b205e453208fc003080a139c27c81c30332381207fc0131a9a01c40018075229a101c1ad8c8b0b9a209a064c1bb002635346ca80f702da064c064811f0d461a5c0ab80ff2299047e0dd80c9193603440098d4d1b2a064c0b680030136070a064cd950026000c20284ff0192342c0258189013903fe23f8e7c81f3035c7b840eb89ce03ac2818dae81d701ec1f38067002635340018199019605cc7d681c304de1a9437d8f0b035e35dc2228ece8193004c6a684e70a0636bc14c8f5f0d45031e6bb80f501f1016e22282a080a70e9c0a58c9a807309bc062401380a6016c0a1800301d6051464d811f1a1600e4064807b00c2139c0638e030a0613fc27c8daf1c0a06640be8e0107c60d3c1e581311b2a02140b787d900261c0438286650cea04ec34040139c02004c60783b708fe03fc0d88dfb068e37dc2e582bc82df032401c81311b2a02141e5819900c2000c35286a30d42199433690fd02770e441c7826f053a031409d8df6826305bc098417d80a603ac2388f9a8287050c70181451936014c1d3805b9bfa016c21d8f288287000c0758c0f0046400a08fc0030026047a072d2491c09014e00980531bfa10ec1e24053828a452c64d4013802637f407280eb0962000c60785908027004c68581811b5e05f46ca819300a605ac07581431ea6077c76c8c9a83bf139c60780d103861a94353866503be37540398df704671f4480141df9a12303c12e825904c637dc6fa890b05f1050e00181432016326a0a1c0710026342c0c0814301d5004e0098b8d1bf9050e8b5888d11e903ce22d88f4808b381c13b8df6802703ac09a8d77028a01140b584e719360e9c70185031b5e06546448c77002637da075c0eb06fe10ec075cdfd00ba039670180c7828a02de1d38c9a80bb000c2024013848a09441008dd4800702dc02e8e03018e02a459e853d1bfa10fc22d84531712424c6bb8e0501ce03740728e010eca077c0318df71a1636bc124866b0dce1cbc0018143002609c42ac86311ee637d2063c0b700ba380c0638c0f1c0e03cc70282791bfa39ec1ac90310a5a118421f845b1aee068c1198df701c203ac6858daf09d20a946a6805b05290a960b98efb22150a5605986e0846702cc1198d0b00ae1b82119c05d1c06381c2db82771c0a018c1ef80c700f6463c11986e91bf6163c2ac830b0782452213cc0f31c0a017470183df018e0e9c64d80e701ba03946fb8d0b1b5e16dc1e6824909d2268a079c05d1c060f7c05b80c7111a49246fe8e01074e02041e38c9b0296039c06e813d1b5e37dc6858d77049209dc03181951e3d02de02e8e03018e23d46ff80e701ba039403383db074237dc6858daf1bfa01ec13c866d016e381c13b82a4816f039c6fb806700ba380c1ed80e51b5e0374685807b04f219ac45b8dfb0cea1c44373866d00a2031c07980b71c0a0a54700835105ee0ee423f85590f520bc427385b51d150a560738df701ca36bc06e8d0b00f622dc6fd80c7181e0a546fa8271054b19e40ca82a1827a35da05bc0dd1a16014402e8e0301ca36bc13c80f30cea1c441ed80c709d206641ff85b5016d0a562b7830b06ce14d48cf40f380ba03cc701427980a20924079c3c901e5092663281451a9902de02880b701e709e470040b780ba380c1ed806706a20374685805d1c060f2403d80e51b5e039c6fb80c7016e37540218c7f04a219ac33886750f1e1b9c45b86a70e220ee46fd855905e238142748e8b0542071205bc55708f23de202ec0e900ba381c2e080b7229a2dcc2ab40b780ba381c2e08b3d0a7a11cc2aa409388a62cf202ec0e900ba45340798e0509f201746fe80ef1bee09dc0748c9b00c2038c685803901da36bc05b8453216a3a3c34f8f9b0f5a14b41a5847f1c0218c41f283cb0efa0edc6ca87030e0a024c37486750722164c152901a81e703bc6fb827701d2326c03080e31a1600e403d80ed1b5e031c1f581990cf219dc33686a1117203cc6a6817318d20a8c0e040f381da36bc0cc80e31a1601ec0748c9b07d6031c0778df704ee01746fe8061229a2e2c0598c0f00b204d46bb8295087e114422c805f03ce03cc56e836104910a567478f9b0493380480c82451db5024e331866d0cc201746fe80ef1bee09dc0748c9b00c2038c685803900f603b46d780c7070622dc33b8dfb032a35dc04983cb1c02472c0b582950731024e049824907330c3c6fa438387d20f946ff918b1c0101761cc8dff07d203bc6fb827701d2326c03080e31a1601ec0768daf018e14dc48286790cda2e2c02e83831db609146348d4d171b10ec1bf4b8b80f6326c01c8827117124160768daf0332065c0c981951c0a37ec6ca8d7709f242dc19b87ac8a6f03b46d785370332065470284571aed14de1cc8dff07d203bc6fb82770b0a03a464d80e31a1600e403d80c71172))) (q (q (ReplayFast.packedGroup 6 0x1b3463089d50b9d02de0b1858902920b2c11783b1014f195418c409da326041a04dc77923250246391901680eb10443b9405d8a16030202dc3292335015e2fc886b0a61014e04c826880a332cc65d404b92822ada022c4ad170d010648c81f912dd00e63618029899a182414b8644804717e45b74013863a246a001c039000637f401180b6800700a41ac8217002635340118c9b00c200a40298e01000602a470383e50082380c06a8045111a116c7028d77027603d40d1868b1e16434c595866d04de09dc6fa8df7056e091412b85251a15011681880288083000c02884048047008c0a58dae805300a401cce030046050a014c3ed01e6008e0098d4d000603240cc80231c06010406c84e91a1600a46fe902d02d6070c3528f0b008a37fc01c80c6808b008c0208d0b005237f402b8f528073008c09e88f48053008c0208d0b1c060e9c1664023808a00e46fe80c90332014c70080131a9a012c0118d0b01960f2c63280eb0cde19ac25c8f0b0052442c0884023808a00e4064819900a638040098d4d004637fc06783e11e16016a011c04500a6380406483e3033202040018c0f0046116c09d8d771d22018c04880b08097012c0298e01007237f41a780131a9a03241f180751a16026c6ff805d0dfe0dd41db409b80a638041f180131a9a000c6078023087e116c6bb809b055501d61a783cb18ca481c1db40239d1e007c011840511560272011c0231e89017602280531c0203241f181990102019c06786788097004c6a680391bfa011c06480531c02012c6ca80f702da120403a8112809700e46fe80c90332014c70080131a9a303c02e84e701d6342c05380d101ae326c6fb804b0465029e02e80a71aee04f407240eb87960ba2072c4ff09ce011401c80531c0203241f18199096e020464d806116e205ac6b99007093e45342128e8e814f017427380450026353401c8dfd008e014c70080c907c60664040800301ea3bb40988f0902d6342c21f84451bfe385c747405ba29a04f402d80ea81230344166407588820bb2022c003008a10fc03a8c9b023e016c064407580e2011421f8039181e45341ce853d0a82381c0c6828304fa37ec1858df4808b00e40228d7700ea4534137800308b63a3c1ce802d1fce37ec29e82831c0d01d61508045802635348858045193603fc07240459d22199c78586a5014e09bc0098d4d019206640018075008a102c273816f038901162e685c1008900e60dd801300723b640a8403982ae014c70080c907c606640408c0f1db2326c03081751b2a06bc048847f1ae600e45b884e7080623fc7dd40919db2326c0ba8d9501a201840ab80531c0203241f18199010205f46ff8091072606045b8867f09ce12fc37484030b6a17042c98e0681233b640ba8d950302014c70083511db2326c068806102ae03241f1819901022dc41f086790d02139c37686ff0e620e541dd84c90b1a02442014181835e00e60428003007105f622d903082eb326c06880131a9a01840ab80531c0203241f181990102120427b82ed0d361a5405886a104de07040b7c29f1ea237da0abc0131a9a05ac0b9902f1a1504c61e584468193381406481310082039447a41319c0a000c10640e59f62342a020c0131a9a05cc02040cf819603441668d0a8193114c747801f00060834701888d1bfa000c74180b680a7014c09880e480a7033c68580531b5e004c6a6817301920102098c0531b5e06640678d0b002635340b980410196000c7cd843f08b635dc04d82a4822301846bb813d1935033e0ab8e03019e37f4098811108a60e846ff4111822204c40298013181e05bc64d86bf20f605d427981890712126c1e1417582de326c83d82450d7e05ac02581571c060f6c033813100a636bc06c80131a9a01b46ca818900fa03dc0c984ad09be0f0c0dc8dfb190637d42b790fb1c0e37dc14185b7034105be0ab8e03019e0e9c6fe413180a636bc0ab8e0301b2004c6a68e05033213a40ba86a102620444067817c82af014c6d78003181e03241b08e9924a21574202405383d6380c06780531bf904c60678dfd0d120e846ff845302763812088cf9b1bfd033e0098d4d04f6342c0988f9b019e01040b980f39b5e052c47a40cf82623e6c0ab40918b82381a028c003181e02442e380510c5d02461bf84750aad014620284af06fd010602880131a9a010407a8d7703be23d4079903080a305bc0ef404183be380c06780131a9a01040288c9b0122380486d866f0d0a044c215837e812301440ef81311f3623d2028c1df06d6380c06780131a9a01440a58daf027a35dc0c08dff07b60444700835b033a04c4048419d80820b9477640918112380c06784e709d238140368d9507ea018c0098d4d0082000c048877d033a09bc3c68dfa82230f6c03180cf008201ec1e483510122111c337866b0d0a3c2c32786e70222442c16383b90886112428991348303077c0a58daf027a35dc0ca8e030026353444681811c0a3e6c2748e0107920ba20efce030026353402080031bfa0e9c5aa8c9b0cde1a140ef8f1302220b6c6ea41df8026353407a82a08303004c6a6804108a6116c7028d77027603d4345866d0d062d540898dfd08560144794417d874237f20b7c003201504ee0098d4d087e116c9328d76826304c409d8e0302af03240a1c1eb1b5d04ee1ad83ed11ea) (ReplayFast.packedGroup 6 0x6fc58380ab16120fec50a85b8811f0404050816b03d6081c1bb83f50c4a0d5416387810f0e1e2421f87410e121be439d83710a560f3c1eb83a91ab20f8c0658043011e1bac1ca4101837e07ac17c819b1542264453683770afe17f41fa83550c462aec3c087870e1204041e7869d157d066e532819a85f310bc0cd804a85db41141768e6285ef0c7450242e996ae155a163c31d037e028401482c705d228140228a07208a2194176c15307622d42174c31d231218843bf8e6b037e028433d8a1713b2011480b8a270b461aec17440758afe011455284bb00ea17b422642e9837e18743f3819d07f219ec53b846f143d0b961c086ba85a7397c4b541bd837a156a163d1ad0cf63d020f5c323058e07ac31287890e761e1c32c8327048a187418f88d90ffe1fec7a0867b13de17d4259909709e20672166c5b91c3613aa163c2451e910af619087ae85571ddc13342a596f2082c54a42a187f60fdc30d8321154d0a7e2c086c704d90a767a3826c853335a413cc0a10e6d08ee019857f0a3a08ec13c429593ce2b72141cfa7040509e61df857884df1ec44e642639ea21f2a12eca6b01f909465e4862e835b06b406241cb83960d745b241f783f607dc4d64249a12208020d9c1fb06f60b7436986d50e8a1aaa020c1b3008228b20d9c1fb0365078e136804f03c508ce4f0810f119107fe36581fe836707dc4e040158c2a40dc19b9023195e06cc00a8642845b1b9406286430512173a10ccc71196d085e1058a7e84274774483420d98d61c620f5c3230051077e3168f32814f058c05341dda24a041a0e8caf114a907161fd915f22b9070e3eb914523d1070625f908e837b12cc88d816306b60f0429d91e081f3065c07c417d8bca05f20d8c2d31ee906be2fd8eae834303b486a419da466299a0c9c617072d00f601e87208303134c31f417d8bbe0772043c515010d05b60bf84f482cb143c890413788720dfa08fc57f02031964386874522d20ddc28389ec8147142c2c49210805324745228029020e028c5258101149e16244fa82a9026e16ec4ef87671cd6477a080c91d023e028c5258a0913ea0aa41fb8100823f028c5258a0913ea2934312891d0f0e0aa432c9244805327d44b48a09023e012c522837b0052291c28a88ad0146292c4fa9051001216141d8891d055216ec37e876903ea1c244ce80fa823f28f445640a3915a00a452380ab020e028c52681930096174c52240a38052152c52340298a5a27d40518a4f005229344e3877f1cd6047c4ef8da918c6161425b88ad037e15fc11e9051148a17ac05090630ae9047e4568165149616042968029014629344e387810eaa293c4fa816d020e047c7368585115a2034167823d20a241cc52285eb0bbe179478c81f504d625a40af80990c7905b6287858d0abe39b41178e0882cb14b401480a3149a271c3bf8e6b0f021d545278ca7023e0b3c85981068053028c527852d13ea0594525816d239e329c4ef811f059e041c85987550ed20d0c014416d8f3619640b28a4b0146293c5118a0882cb291448e80a3149e17fc4fa818108e6012c1bc81651455047e45683292271028e0d0817d149622b450480a30b32291408f8a2b1f421aea08fc11f08f2012a051c1070a1e28240d08a45033a012c05187470e36012c664816c834329342fc819d009618843c0874114120764522419d82fa292c0c9c9f5030322b4145896882fb22b45228a090a120fdc1bb846524221d1c3a085850b0e1c3c3b481070b7a15fc11e829b0aee13d41d8808b07a105d6305846682df227c64a416d88e628aa0abc4dd092a378a09bca09020616142c48a4f026e050619b8eb4826f142c5048a4d1a9e45a2081c50b242104064fa8969115a28240818caf206e29f419b86b32046466425b8153020e28dc1178100820722b448e860b0b6a277c2de87690ed61d0435b87430206291c115920b03ea041c07d83b50b5e1d42081ca09115a168c08387e3111504062c2890e81ef0acc5c140e583f614ac89582dc807307ec852402994b616ea012c4cd0052165407b802508f635a2012c0250052184489180392375009625484cd020200a424e85a90b2a04dc8bc9123028211dc84380e50946127c0d8830f0bc2031401280e302c61e94132858281cb00a426685950c2203942f085ef165d039601484cd0b2a26dc0b6402988f612a4157802902ae421c89180e50aa900a62668e330052055c323875d0c12179c90f81b11e2e42dc254849f210e0ce437d80e919a900a623d802909521334356854c8053040c25484cd020205bc01486ae82df133425485e7093e05b60b683c08053055c2668645005218240d887950b5905b623b84228207411c0ab84a9099a0404014860902da127c90f81030f2a27ec2b38fb30a9905b60b185e10c1200a426684a9094605b44fd8567115505b632486ae82af055c0b6816f224607420b6c649099a12a40b6860882df055c32484cd095219140b6c5e7004e127a0abc47b0a9903fe52080ff1465050e2d386b081ff03fc509413b83a639ca08fccc91b0a1192089c2010035044610990a71dd503fe88f810681ef32bc0df40f38b1a08b49028da881d70b3c10c40e588021b9206ac967122223f40fe8928819f32044af89d103ee295a064c44f099606f447040c78b02058c2568d55206e178c0938cc7090a)) (q (ReplayFast.packedGroup 6 0x18c40cd82630402152c17d83270c62066c1318f8b0b8a31e430583510c4e172411680e702dd0d46193863103360e7422985be864f098c19389f312e2080417d891b054614ca193c26311ed0a7e30585f322110a76313821484c7189c19340ef9f62078a059c0b31dee134c07740b388f62c0c059840481df170471940b381c603b407780b30b020a7c2e0826324de0a7475a830f205612d2193c63103360c9c2e08eb51c6606e4239869e864f18c40cd86bb078611e4239863106fe066c2a5839d042a3ec43b18b0d160246cc58b42f99b7228e2176c31d14750af61118e208337066c51f831d040d066e23c819b055f36c450c419b840e0c74103819b130e081c8fe85510b46041c8b787410ed249145034207925e11e44f98db103f622242398ac483370aa448d41918b4606fa0bfcd15032209346ee408186c20da42a4407f82e619ac350835280fb2dd44aa820b152501ee55c8ac304622aea03cc37b2112470201ad17f2239001e0038d5b0336081c01a872700f601e4003807d00520af42368045100a0bb4403407d946201ea01ac2af006a01fc040807d0e4e40ec03d885110020c9402287b680ff01e418f87f0806b00d4384817f0e4e01fc03d8079063e0c843f980450f790abe03c831d100501ee1aa87810e1200d4157885b010201ec3ee42af806a001c8258d5d0ead081e18e80788337081c03c407f80f20c7403f417f810201ec841407f80fa0204401903b100d01e63ff884f033601e44248007010201fc1aa87810efe1d5473582af109a15844239139065239b4653817e855f0d543c08755033629f4423904b107d066e3ff884f107e001c41085fd037e01f404080a10c421e043938045107240ec2448833082a11b441b407980fa020415787b505f2139c41f87ff105e0c8c3f7828b00f220cc7a1819a80f3001c31882f900f206fc15787b5096224ea03cc7ff05f20abc3da84b100f20c9c2be83230fde0e24531812709ea210c04b8332864f1ffc17c883f09ce0abc3da800700fa0204423832320961fbc3ab875b05161e0c39688331d9640ec0cd42f9864e20fc17c87fe864f0c9c4238351107d0d56312800686a34494846904a864f20f415787b5000e20fc08081eb0fde0b3c29380451086213441c832919ad0be60fd87cc857711cc00a4213a06e123c6574007800e084c3da82af864a1ffa109c007063a0af20bfca151025001e003881b000e0c7442540078426001c0bf8207863e213c3f5417f800e213c3ff4007800e01ec04082af00fe3464246830f02b605fc10384e108e63caa103c2af010201ec003807f1a3212341878c93040d0abe157823d02fe0f0a157c17f000e0aec0ad82f9055e0f0a17cc30d0be60f0c59184f50c1e182c38542af81f644dc2b589f6840f001c03d8081091a01fc68c830f1a5e056c11e817f00f213841038d3b24de1b1c17c817b1a4234141a38839097620f2103c07b010201fc68c87fd09c234f469d8633064e22420bfc00700f201f403d807f095a058c0c58cf9046e071a003c0790be605fc00382af040e00d2157c097095a0abc8da825b062e0d2e19c80c4840f01e404c8097068617cc03e808100fe0f0c6cb825b1ff20d7c1034343a0e608f416b83170676050a103c07d010201fc1e18d971b26095c6ce8349105e20e4419867d108d001e0bf807d0102001c2c0828b24320be4103885910aa20bc428906909761cac39687530f3a412c631885b10460b3c8394207806a01f4040807b040e21cc025903b06f64222103c20710720c74403420780fa020403d906909761cac396870d0ea61e741ea904b06f620cc4348c6320e60b3c4124035907e0c74407400782fe00d41038007064f01f4040888710f22184193904d08da1c1c667886c800f05fc01a8207012e0264003883d063a00a2003c07900fa01fc1a190730afe08f416b9095114e366418b80070d7a36342748d9a868702041a1885118fa216a103c07d0102220c424889110ee41a425d872b0e5a1d4c3ce8c63105a0b3c8398852806b05fc1a582071092217444883f5006a0ca4195919b105900d62569095012e026403e807f1b3236941478035058f06e43794207813212b403c8045006a135c8c184b7052a10947c982c7105e211c103884c858f0b1c040807f06a2216c4118603065633021a8d04d040e1c1c67b882a869712b40bf8099010201fc41e8883110e0d2c0228035230621fc23585890ac23e4c3a988290f3636a21a5c079094a109c2128294868701f4040807b2092081c3838ee710e9021e0438008864f01f4040807b112221e44389049209e3cf217cc84d058f0c7440f4255812e02640ad815f047a0ed404d88b282ff05fc2f983d30c5d084e1e9909a840f020403d807f20de41220cdc839109a009441e4101814206fc04785f509660e240f580a1011e04044cb89890bfa18843c3865916ae272c4d885bd0552084a080c1010a1a17f410384b7037e066c31087810f0e1e243a087090df21cec50e88a283370ddc1aa85950f7504060f580a1011e04044d5819b096e217c4d484b908da269a0cdc0a103d606fc08089831356023c2fe84b30bea3a9484b89b08203028404784b30bea0e240df40cb8bd6106c20e8a50811f023c12a804a811f09540f5808f14f6399c3c080cb140600e449e40cb94f6399c3c38659134a) (ReplayFast.packedGroup 6 0x6a0cdc245049a0aac14285f30aae170c2a985df0bba2e4c5cd8253048a17cc48685f500ba033c7658781175a03547cd8e7517562e9c0ac819b078e07dc50542858bea027c5df83a706fe2eea04fc5f30aae170c2a985df0bba027c129c549050e3cfa04fc0e101aa027c00f8e8e849b0914126808b050a094c60042858be617d4142862b1d62051c0c7837f003624344c68c02849b17d41bf824d0be617d44c6824500ba0ed2126cc03049a3072156c0591eed0aae2f982ac81ab0aac06a812724b5035616685f3061217d41008c01121a238406a805d0e16033c1958c3085570aac166c7930de10aae2f182ab05120a1c43d42aba4b6049c6368f8b1d760aac79f862b028e16ac7a442ab8bea30dc8d28ba2854f30dc1d28c34852317cc2a94035806a445213ac14502963ec40b841d38976074a12fc757048f104447341d3882244420e1d13903520ca407d81d3228d06a604b8333227106961938028828716243ab87990fed017600a805d002a18740a1829880bb06fc31287810eaa1ecc02e8736828729f47a44015802a48ca047c1bf0c3a168c2a740218106025c04c834302be056c0a14015802a06fc0cf8021011e3a4a0cfc0450d7500569198527002901ee36381a4802b18943c4873b0f0e19643c087270042064400a9023066e40dc359822f02a601ec218888b059a0fe4075caa9063a282a03dc6250f021d5401080eb00720c74083850b00f503ae07586250f021d543938029020e19ec503921321de161425b903922e903ae31287810e2a0c7430f80eb15563ae416d8e70802b067c0108014834b16044cf80c4802b031c19b80151dae097a0cfc02111b103ae8af8ad6804348cc01080eb033e168419f84b109da105c89881270d8603143ef8097035103ae30e80eb037d067e01081978a4e148a010c0211e9103ae4eb84990aa5008613c8a7d032e09e40128191066e008432185ad0a7e03aa0cbd1310b0209e42d08191067e009436380c509f6167400d9107066e03aa0c8c6110c16154a0bfcd1502fe091c68d418181ea017a0bac1a306e105060a782d0823f135420f830d0f15039614885b2811b2b2c18e8a2e80f7280c083911d143101de18e803983022afc550803900f62b0431287870cb21e043aa91fb00ae2aec55c88d100ee012c05f858501ca464c5618abd20461acc1178909207901de55c807b158218943c0874100ee2acc4f7808d03222af2046c03923f6023453e8ac2811b47ec04680451569023603d8ac10c4a1dfc73580e5218901de0c08abf007201ec56086250f0e196416f883100ee2b0c07290ad0b7239b41ab827501b60f740d2808c81cb47ec02b8abb03022afc2c28589033d01ee01c819708f6015c55d8039158647ec167818113de2afc49585f30c32012c55c81fb1522234455e85150012011475985f080af2ae401c82df03022afc28489ef01ca2b0431285f91e323df419187870cb201ec02b85bb0b72036c49982730d1d01ee03d8ac313de060455f8039064626442c38a7d1579039603d8ac3007203942c2814081cb01ec561803903022afc296892b038605d44c8407b83022afc2968631023e039403d892a823f060455f85ff0b1643dc699892a81cb060455f858b01ca047c2dc40e583022afc2c580e50b76047e3b4874113de34d449540e587ba069401c82df106209d406d808da03a0d5201cc181157e023455d8ab90a1200e4561858b067900e60468abb15720394560803914d9039655c808d157629b430386210f021d045328eea811b29b40c08abf011a2b042fe8aa107ee29dc07282a7132103960c08abf157202345608a6d0bfa2a843108787023e06fa046c92b03022afc046804b07f62ae453688d113de0b140fd8aa108060dfc5328b4522ae37bc0728585235a022c510810d23260f044678abd12123962046d1ad011a2b0c49580251572168c55e89ef03022afc69b87470e1e2a84532890923dd023655c860d0be60ee455e91fb0afe231c1dd85a5092215fc0c0863111e608f42f782d705561bc404643bb95720ee455e919323f50ee60c08abf0a16162419ed2111541067e8c98abc830324ac55c833d030100e64f78039125506060c08abb0a12067c78a8ac0833f06040cf8aba867b07ec4f74191877244920c0c54b13de2b041dd8ab9106a24ac0fd91f5132206045618ecb0f0202ac3a091251579060676b917903020cf40c843bb87763b5c19b8ab90202152c56043bb93de0eec55e80ab1c550eee56189ef1572142c2a583b919422b021dcc1fb1255065e23d8473032d067e23d819e8073142430380390db21d3475b91b72411067e0258ab908e62acc0cf8aa0832f1d7c46840f9832e09d407c86a701610ede2e086990c810e6631287810e2a0edc1cc83a9863a0ea21dbc20100361acc1dac6250f023a4c0cdc7410646066c2959143019e245c6f88914875325d44b6896f0cb625aa1ccc98f132247644c94007800e2dc201ec0070079048e0038122800b001c0024397800e22e21c8c0071df9017e003805e871f001c6ef4383800e194a1c0c00722050dc60038f0886cf001c32540b1800e02c21aec0070ced0d6e0038f1a86ab001c33f4353800e3b8a1a8cda11b3e0e8c642432787f626fa131c57f0ae906ce1bd81fb0366175c2ec85291b0a10ca116d24d14b9066e1bb8a0e82df)))) (q (q (q (ReplayFast.packedGroup 6 0x3554102400585be09e2000d25b000a012400086290b9e266407480011f623a0c026814f0c52012413680010c5630041288bb902962fbc0c79252800b00140a78000800b001c00085f5007e30dc0028c3501522cf46198453029630e449f84e917dd00fe074913a800f496c2e080010c56001461a853d216a1402002cc370bea0e8480a4001800a2e8c00280010bea17cc0038ba924aa2e9c1d08bad09f211f422b8b9724b617045d883e900922e8413b843f029a051c5cc8181172900160028007800217cc2fa800708a613e423e40078002496c02486290126173a002c001096e17cc2fa8005074e0e8c4c68c4b09f2386449f40058bea0dfc000925b009217cc06d8c271882068427c85c117e611f4624843f08ae09dc1f48bdf00be30cc07a8154800317d41bf80d900ce0534039806324b60004002800700922fb41d18bf50be617d42a981590a8a495a003c5c1074602c40cc80d10802139c030803f189e09dc1f58147007a001c5e78c0502d605cc45f8bbc807f17cc2fa898d007e01fc1f583e318aa01bc21b8c1880ff066409180b504ee09c460c807f184502d60cc84e700c2001c0b580e5003502c60cc80d109ce01840248c290b8230bc1f580b5000e02c43538321033502d60248c2f249e09f46068c1b00ff1514886400580c6496c06c806700e600040a680490c5617742f985f50bc202d423e813f087e051c00280d103322634581840501c6063c00d85c1234201fc6178c0d17b62f1c1f5924f01ea05d203fc0d1007e17d48d081590402089c1228bc517b22edc17080f502e60c747e6400580c201245f68bd71786034c2e081a31d9e2fec785827707d60d6a000c14d17e606640248c2701a617cc2fa800508fa04fc202843f028e2f7c0718bcd17760004885868900fd0016002811d07d60f8c6248c432126165c864411d829a2fcc002811d0b8231220aac147179904760cc8049184e034c13b803d1806039651084711d1d00160a68bf3033201246138061188217041f38c49000a3c2c09f8bdf088a051c7678bcc80e7019c03180d924b601cc09f8be480e7012461685f300e6089c2a98c170a8a03946264073829a2fe40ca8049185a170462d827701a617cc92a8c47007e0e8c1cb8c4d07ca314c8498f9b00de14b421f8c171f6e3f1a033c049184a019c03185f506fe30cc1d18c3508b63d6c21b800280cf019c06c806324b630e421f804917ba30940d185c1187609dc1f5806100923094069835d0cc202c4748862b0c5201cc767838f18020944156800281cb17d41d1837f188d019e92d80630bea0dfc2ee85e30be630cc1d1898d186a0e747cd8f5b05920c040df4063975e176c06c8063172e17cc2fa847d01ca2ea4222806681cb17d42f9837f174e26341f6838b01c9018e2ed8baf00c60362072c62523620eb2031c43f172e2e8c0d1806300922e8492d814d028e2e645ca8ecf1e1617045d883eb0009019e5d483e700ce01245d0925b0be617d4281837f17322e9c0cc834d0b822ec400286ed116a0e5206cc11d0092496c31485cf01b203940aa845b027e0a9a0aacbe306de02a46e6411d81b2176c5cb40e581b2496c02486290b9e18ac2f985f5167a03945cb879108f9039631585f30bea11f4282813917c60e945f040db988231141d28ba681b3047492d80490c52173c2f980d906de14f42a940d9a4b6012431485cf0b0a03640fa8fe3040228847bd8e8f01b606bc0eb815502ba1664072415d8be623b451940e5809218a42e785970bbe0ac42ee85e30be6178439c810902ba1e9c05280e5133d05562f98b5d0c5617845b0803b0762127c0aa41d7823a16142ee85e30bea01740eb8b5f1cda0ca44218305037d075e08e85850bea075c11285f722c63c64107808d0b2e2cca112c5f500ba19ec59b41d78bea01740eb8e6d1629075e2fa805d0bba178c19483051301036e024925b0c52173c06c8a211d1e08041228f7b01b606be62b8baf074a313206dc0630346111492d85b50092312c6148ba91826036c1ee8273044e0d4a06cd25b009218a42e785850be617d40eb81af01b214fc88683ef04ce0894486805d019e0d5c2228c2904522ea2112cc09088a30120d7c11d0be6154c02486290b9e16142f985970b3a167c29f81af0fb6257448f895f20f20c944aa8739113506be2f985f5035e252457b8962835f17742f185f5037e0c141948e6d129606bc4b241d7a4b6012431485cf0be617d414885970b3a14fc06c894d12a2250c4a7895306f243b206dc0491856036c5d0419b83321f62093c233150d036606c81271736089c5fe4127845215ea06cc04917422ffc1128c0c81ab03b436e409f93362d2a024c0490be6170c2ab40498be6154c04f80d50bbe17742f985f50556155c0938201033615241c58f9b049a2ec45d68b9b173a2eac1f2890d00ca0a040eb805d019e2e8c2fb813f029a051c3ea8b9717322e541a7804901ea03640ca8390849b03540738d00833717cc2ab812705560a1c2a2819b01ce0ada0cdc09f0bea2eb45d483a11b01027e15580d5049a3e6c0cd85f30bea155c2a981270592080404f837f04a60bbc48683a911c1094e0cd80d50be617d44d289b3135a26bc0d789a6849b17d4155824d06fe46aa126c2ab0bea0e945e0419b848a080412682450c5617cc2fa819b201a3ec45dd898d1342) (ReplayFast.packedGroup 6 0x142c0a180c11acd018e08f803f80fe11b401f82f7154500fe097857f00fe1b24097857f00fe040453e82cf227241cc19491c31ff2054c0099061208a238a003c07f025e00fc00380630142006c312846d03ea1e043a09125155a22bc5588aa315562a9c3c2913880c700fc556807f051604ba01fc03f000f01fc919812f0516001a01fccab00fe04bc0d7807f08da3b2c3c4873b007e2c4458f8063037500fe03f8b57007d06ee58887e9163d06be457923280ff01fc0afc0a1037e04bc0b78100828717dc0a1411f86622aaa03fd2330c4a1e043a0811f03ea06bc4bb86250f021d04892877f1cd604bc1c6815f226201fc0ee831d155506be31287810e82047c0fa9125025e1dfc7358039215623440af831d10ce01fc083411f8c4a1e0438a811f0026483401c81af009606ec18e8a02837718943c4873b0f0e1be43c087090e8228740af41af825e012400d411f825e047c00d415f80ba057c18e80390cf62ac20afc05d0fa504be7a4812f035e3d24258861d02bd06be0d791ad03d619ec16941af9e92187417441a383561b2c362419f953a2a6c8658a82833709a418781868327105418d89010f2e054c39388fb16a1057e09d855681b7036c101414fa376004a043c15f047a021c004857700a61454740411f8b02053a057c57d00be02ba010c02101f5047618e80a2817f390471e84811b3d02de20e85170239028e4f880b7159a064c0518ac912e61604551832511a6053c02f828b00262b1c01c83b30cfa2b4c25d8dd70a96023205bc0a312e6160455189f1064a234c0a7805f033e0a2c0098ac715a6284401c40a391de066c566819313e202dc53780a315a61d7c0d1892c81472b2455180a3159d02de4f88ac903362b342858acf154624b40fd811f1a6e1da439f87490e961b5c6da810d017e2b4c2c480b7098a1a3400940bf83362b345648acf1a6e1d1c387811f0ed21cd4551819303462b1c1fc80bf0b0a38cc25b84ef037646ec00983772405068e5648acf1a6e1d1c3878aa3004a004c1d984fc833725cc0c9857f118e2b1c11e8045047627c45648acf12e62a8c49682e7023e0a6c3b4845e8327064c3c08ac913e2047c49641938c4a2b4208fc741023e34d4046411f823e2b1c0fd87270e8244941918acd132608f428a85a30afe15e456987c70762175419291530126234a08fc11f15a207ec3a0912506462b344c988c711b9047e0fd8741224a0c8c5668993015608f42d1857f23262b3c5698a710b0a39b4820832905362042000c001023d063600086f683030004491417580020e220b9c001032505be000898482bb00044da41578002395a0aac00123e5053e00091b4829b0004188414780020eaa09fc001031904ee0009096824700046ed411d80020bd2089c00106bd044600090f481e700047c240eb80023552072c0011da9036e00081e681b300042f840d1800238a205ac01d003e147a054ca010b7102762018214811f186c47488f080eb0004317400580ea023c002846d159100160478a750bfa027456f86230efe1c743c08727000a01d40df8119015206f400940a9897210547318ecd0dbe0ec457582c915dd027623b8074811f0dcc03a846d063e02a4002809d00ea04640028571011e06f44e489c1139a371c00940b18b321902054c001000a06fc4c28e92813b3a4c39b837300ea11b41b681bf013a0cac90a409d8c421dfc735831d112e011452b801309863b1a03ac61d00ba06fc44982991d26011403a80130f021c5477780ea8127011400940759d961932039c163002501be77780128093000420b4015888a391a009c01315ae00541038013863a28e400a847b063a00a400a8013147e05bc4c380490a9628ec18f89710516281c50c81d90e7e1d1c735873b038211cc5144013863a246c00989dd101200540b78987009201bc76487690ece1d04735807500520c6c5148073114a01fe2bf823d038501ce083916d08da01cc5034075863a00540378049140e47f44638103020d01be00a847b002a0c740b789870b1628ec2c481070a2a161448d82a90b6a004c4ee8029038a28648c98c7b0572080417d815680270c7400988a480cf1624083401380ce0c7451f8013002a05bc4c3832b063a489403785850b120274176407386f62862037c76d1b51019e009801502de261c03380f3066247f42c0804900ce0c747fc823d1432281c131837b0b0a0442033c2ed0a960052030c1a901f50056024855700c2261c6d68b57002901860308db9147201860008dad00c206fc2ab8049020212c484b4063868a3332030c2f900c236b431287810e82155c0248b57055e49a44ca406180c22714000804900c236b42ab857d11561fd40f589c280c300042ab804900c212cc031909716d9018e000804900c211b42ab85811b5a189403188ab00ce1e2439d8dad16d22d4c40c8ccc80c700040308557009212cc84b8ad880c300046d686250aae012420b806115ae2b6401c8ad50cf601d2030cdad0c4a1e0403180671632018408340678aae012489885811b5a18943bf8e6b0bee08f40d4913904d60ca40fa813a80c70c7451c40618c3e2ce202fc001115501362c2858b0459012602483251a59012646a88b0807f006c0fa86250f021d0408987371e32449441d80ab0f65001e02e8279066e324430a8613003611dc66280010956)) (q (ReplayFast.packedGroup 6 0x3741368a211c1e08b41cf829c821311e4065c0610aa501ee3138dbe80f31904322833b0dc900061ce839b21260d94000406180c2152c0298ed680c3152c11d403b88f600ec0ec806106460772030c47b055500ee23d8079004a004c23d819f076601ec01d82710322032c32084b709061ca439e81d11eb2449403081ba819711ec0128013033e0ecc0e885850b3a0b2c06582a680c307ec060403b88f6067c0e88f1700c2161401d40cb8eae1cf4232407b88f61b242c0823a80f301e42cc89d7004a149c0c886430d260ce418582410d2208840aa82a704020a6c184854280f3009435d4061833e07d40128f1708d2004c2c2806104d21a340ec81fd03b9018678b858508d2067c2c082691b8a08bc661405380a60aac1544053855601e402b8079045a0114065807919f60a9c02981d10a12160413382b304d6104c15583290336018404c81a7065a1c2c74c85b1021101e62c080cb00a6099c135808b05660ad420982ab033e074403d81af0366004c1e1822d0132077c19a8fdd02a609f415683b300f1077e009832d0e160c2418687c10b621b841ac8269017d06ce199832d0e160c340dc89e4835f01ec2c080cb00a6099c15982b508260aac0d78333065a00342f7830d004e129a0d7c22d055601ec0658329033e074428581090632014c0ef80ea82130b0c1678109041101ee2c080cb00a6099c209833b0d8d014e065805306760ce4898807b0459015e17286b880a7032c155832900a6082467d82a703a214240fa85ff035e0c740e2805706f614a4116873f008a39ac1268638835f142413c80290a5208b439f80451cd6118c0094053845a032c2c08b3f03ea067c0e8801300a6054c13e82ad024310442cd4053845a032c02983190242026440a419b85ae2982090c2d504050426009810904a6072c88840cb8336095c11e819f061e014c0e8822d0316061c25984ad021a004c06581d9024206ea065c31d019607140d98038833708b40cd8013061e014c256828f0315066e11e82ab033608e4029858108fe08b42b8824303a2067c117825904da022c0f181ae8337066c187805304c608b4147c23d061e0a3c15580c7095a025c16387f884c74504116419b833608b20f1c50b0766202c88e419b802608f40cf81d10a160a3c11782ab00a61604131833b0516078c134809709da066c0fa810d21d21cfc3a3874b0e3644746a081ea84c715c4131425984b2080c02c819a83c70cec0f142ab8b020aaa029c1ab00a60acc15a913101890aae02f822c80a708b42c0805305550ab60d781c4855749e40e3420981f205e618e814081ef16041044053851e03dc910805302f207920f1d2790695037606e81e2855315c411641af863a07620cfc331035d0016002819e813f001404f41d1800a0742026c0050099072e00281ca81ff001407f42a7800a297214dc00512190a46002898a850b001454c4281800a2ba213ec00515d909e6002926284e700143284271800a2cea084c005021109a6002898c83e700140f94263800a3b0a129c0050ac5094600289ba849b001456d4243800a290a11dc005202508ce0029008845b00146b44225800a2072109c00516c508460028a8e841f00145ac4207800a28ca102c00515cd07ae0028b0a83cf001454141dd800a26ca0ecc0051425075e0028b12838b001455741c3800a2cb20e0c005164106fe00289fe837b00144f441bb800a28920d7c00515f106060028a7882d30014545415f800a25620a1c00516f905060028afe825f00145984123800a2d9208fc00516fd04660028a9e820300145a740f9800a29a2079c0051179035e00289248197001449c40c1800a252205dc0051699028630a83371922184c76b82cf062a03ac2b48213030205a2037d0e10189019e0028a6900ce067202ecbd1028100fe4e9801280370b3c06c400fa456087410891a8800b001430e8552800f035c07c4005800e00141679233014200fc007857d00ba080402f801a80bb186428a80d9059211ac05883b1081a18943c08727000e01bc3d5805c80df186428a80d9059211ac058857d081a18941cc806e80bb017400940a1801e145430c807f81b200247598009047a048a037c7890e761dfc73587810e4e001c00984c709060ec416490210b0a18145bb8b2711022e1202ec4c7090500fe007851501e6186406c800f0c3a155c75982c8801f00fc919800f096203ac0038e92801f06fc02e806f0c4a0b3c3bf8e6b00fe003c0098857095a058c19490770ff101fe0038af2801f1e0c00384bb001e3e8c226807f08da2c3c1d98b5a80ff2d0c1d98b0480df01740038b771d961e0438a80fd0b022c6c03a828b095a01bc0254063856a090a02ec00700ba00fc919828b1d2500fe39b80078c4a1e043a080070fca028401f807f025e032c083803f0bde01fc09780cb02be189420d80130832018c18e822f0146408c0078afa814318943c087410fc6001a031c0070c4a01fc01f841b002604bc06587810eaa1dfc20c840d00c6142c05d4063a23a041c18e82d9014617ec32b403f80c6006c03f8119014200fc03f8063003618943c08741087a0dac8b680bb926a041a050c12f00c6006c51e807e80c718943c08741000e07d43f2403f8c4a1e043a0852b06d601fc89281dd01761dec3d94007800e00fc0df8625059e1e043c1875500c6) (ReplayFast.packedGroup 6 0x41a4396831d0f3a18d430181808157008c008807f01aa056c18e81c5016e1c2c0b6407f80fe02ac393873501aa008c25d8881050102de14081752196067a055c07f0046054c06a906901ae0ec40cf857f010d01fe06a84bb0046054c03f846d03ae014474a8ebe80ff008c0a980d503a20b3c25d81eb21de1cac39687530f3a0a4430c80ab033e145403f40ab838602bc0a490b10c75008e0a980b700a603540e880d3040a008c0cf850b01ae1ca43958753223a08bc189801105160b3c13e82470301008e25d8053015619cc89b9139054e0ec42c280231b1241a206bc3b320d2417c8e0820f08da012a04dc12f02020a1404d40d58282034e18e801081970a0418e8589028100d615381f3016a143c18e8141025200d4051846d0071031e18c831703720b02053c0a71c990316208827c816f004405ac31d03890206039805f010102ce18e820481630d9c33540af8386162409740a79c9e12046d1402783a207ec013829a814308cc08f84b90245026e2088b46812b11fc272409188fe10a2009c4a100250206251801280f312940094069894e004a033c4930025018e267801280c31094009405f895a004a02bc60116cd011604181a8807b3f5404d40258a3205ca010c0d300790046010819f004e00040ce81d903a2009401483f90022004c1d9804508da36ec103404583b2067c009819d07f209e45064011804e00448dc822c802301141038025005207440ec80270002067400881bb04f2471a008c0270022015c2c28021045a106c30887ed0d660f048648081016e48ac0304057804e00040ce81d90042067c08181d0808b009c008861103b200840cf822507620ecc00981bf064203cc25e87ed095a029c2f7807504b608e40a38117119d00460138001033a0764012802907f200840cf81d10a160a9c2c3801112f2352c13c80130762446c116402583a20764010819f004e00040ce802500260ecc02282a70b0e0ddc8aa404583b200840cf802703a2142c000819d008a16149084045804e00840cf8001033a07440ec802500260ecc78b9177096e03fc395870d09f9009e022819d0042009a022c1d90b6a0744010806700c500d628785ff02ca0ecc2088757218e354c72a4009801219cc28a8329194e0a9a013c22d037e000407c858100a6017c01482a90376009c3348013006a0c5c1898153059e26f40de403580a6009c3348013000206fc2c0805f055206ec014819f03a2142c07c822f006a06f4301832b03a635441be403580a6009c33480130002160402f82a9037600a40cf81d10a1603e48cd8153006a0762013c0530b02017c12e819f03a2142c00080f907620f04013836906c212dc22a8dd7062a0c5c8cd82a70bd208fc0de8e5b0c0615b2010c225047a00840ce8053045a19cc89b83170ad6056c3638057012e4462010c22d0b6a15fc0108741008a01e41d8808716a100860df85b50d6a01a407c85a314fa008415381bd03ea094411580d680d31da42bf823d009a3b2406b4045808a004c3a0872700f203e482f8069040d01e60e885a30042456c153406988da06ec81d8d1302a600a4258853a80c70fdc07c913f0ece39ac1bb81ef033e018c0df83291b5244e40de406387ee48442e881ec80c30c5c0b1822c808b01141164051838604bc25f831b10c60a442c29193033d00ee1f68ed9007601442a58b350b82173473c8f97003a08747d880710c4e04f423c847308f601840018063011a150c1058223150a2a341bc8e1e80c7000c031854307260af2031c00100c62a5c5ba8b4117020244575406380c626e45a48a89009607e493b828c80c733241bc820c80c3087400085b500060184031896112b6251c493895680c7150c1c98e211a4a38ec725827702ce1172030c08d1206250c4a6897d06f214bc71d4057a4fa0292028c5810b9a014201dc03b1cf101467cb88448077183c2a58307027a05f401d83d9003500ee183860f027a007410d918c800301440008069018e032c898926f0b02182c47c803b0ae202cc02b8e3300f2170c0e380dd00c5015e000803b00a215c40658069018e02cc305913111f201840e3805680c3000403480cb0c1600ec898857106fe23e40308099012e025202bc001007601442b880cb00d2031c05980570c16018426080a1003e045c05a818702b611cc2148f2b061a0362050c00100a2032c0349131007615c41bf860b11f2018407b82b5012b136c741839d053901a6065860b11f200040308afd0076080407e857d0b32197405780b105d604ec0f4921908420364349851b061e01a44728f3f1d62130452c818680d3032c30588f9000200ec17983b70d8204ac08b818680a3014406585810002486401d82ba80a3065c000c0011e91002e1bf830700060d440288565111e286c11384f68003000401d80568003000430a860b0531000605088f9226203ac2c0803b021212d403480010c86135432285c10b86136424780c5062a037407882d7012a04cc08d800b02a10006075803b021212d447c91310b02018419d8053018a1b1c06e800106fe0a74898833b0d8e23e406280eb0b0201842e080e30c824464136848b061628840ae40698212018447c91310b0207fc06f818300a6068c18580d500d22884707829f0539060e2c080eb0076042425a913103fe23e4030864309aa19142e081ad0306))) (q (q (ReplayFast.packedGroup 6 0x358c6e080f5019201341bf8057008200d40368f9b002a393a01ace3f1a5239343b1813103ee499a004cde9048a002471180351a52010c65b813d028a052c6c18d631b8206541a48302808708a40464035800a11e47d88cb70452015a004c00508e600246948fb101c20984046821900060a1c03a82bf0a96086c09b80330069002600282451bd211cc02180090a960ad4159808b027a05140a5900d1d06360c6b18dc11c7e007400f80f518d2086c1cf866b0006391c1a68380811700142398479011a0864001821b006646fc01a4009800a091423c808b011a086400185510a8a0dfc004408d800a11e402b408b827a05140a5879f2452360c6b18dc105120b8c8124087897e393a03fc473000901ee1fd897e80f30014313807b1a7e0e8c6de4073864200e2037c3930895018e1ce894480c30de443e405b8bfe1804046405786fe056471f405387360852028c2011bca36f471f8a531c8101367d88cbe8093152c002404586f20ebc84286f4807f00042a84013802602fa01ec3fb126d00d61cf8214804f087c10e80c3005e04ca008c20b0021004e3ac83a3002500960518adf126229cc0858ae08047030c2714005800a08b200cc0bf074e1d6200bc0a70eb20e94009ce491b4212047224011811a130c3b040099c7e32dc1d18e46800b08ec00280010aad0016002800902de067a004c009000a01cc024801108da004c05d8411004d004e008846d03a2142c004807302a6026c2c482ad0766431c13e4011802204740098329001201cc0a9831d20c20502009c01308da00240398017082a034c0514017800a004c236800900e6054c258804903a2008c18991a90bde0b0c16781cb0032067c14180168033142c3a7801880470014236800900e6054c02481d1045e08f40cf850b00461d6c3a9872d0f3639bc0eb812f16f6070a009c00900e6001402481d10026210c189819f045e0094013c1d10a1600240398153000a0124008831d0196076c0e24025833e104408080390176027c0a487550ed23b240604013801201cc062800500120b3c03981530092004c39487990032067c2bf8087226e0ec42c2903b020200e46d4816880331e643948e6f025e02bc0e28da903cd004e00882cf03a200640cf850b063a004a00cc73d0da2001400882c30012056c258804903a2005c0fa82dd021a42ac15381cd0ede00f200bc57f0032095407d40138282239c0c04009800a12c402481d10012004c18b919b062a08bc11e80110586067c28580230eae1d4c38b879b004a11b40e68017031100960e5874f082a048c10980a323be084200bc10d04fa0c7420884330389004e0028013002e06e40048019004a17bc18c90990472034404a4025800a004c00b81b90032009401881b1090d005e0dc801909620264092812d002e073c1999098804b001402484b1002614ec0dc82f1096e0ca4004801903a20a54012802721320d042f485ed012a0a4c00888a9006a067a013c19f0a160b3c0c68319054e07cc117802311421d5c142873d1dd5009600981b9001211b404a4013800a11dc0094017859e0c2c3858264802700140e6801706520014258812d031606240868269004a426416b8471002500960458005001201240e882cf008a0c640cf822f0a16008c3ab875b0e2e1c3c6a0884103d5008e2af911d015d005e1948005003212c40e48335036a13440968017022a0a5200bc005096204b400c8049006600c400b80250a99005e018810d000a12c4096827f0027072c004801903a2094c00990730d620b0c008858502f218dc3cb86cf0e2a1dd416e85211a8209f2009c00904a6072c002804903a2067c285801305861dd4008879705020c7484e8140802707440cf850b0012094c0e5800500920c6411780110026157c65e8757024637e408c40138196067a004c0050962444c00280190962026404b80130012018c0374009800a12c400c80990026025c0044013807e004c03082948013001400884b10a761b6c00b8178800b001402f8073003201d40048317046e096c0e3818a80130024002805f00e60354194801704b60c2c0c58b250356008c7c680808047067c1d88e55054e18640ab83c0802f0ca40cf805f00e60c642f785e90bda0b3c03c8013076243240638c611caa0a4c2a482a68013024c002c009000a005c11e831700a60a0200bc00901aa07440cf801700a600441458023076602d2011c011062e08bc8cd850b01a640f40c0825f0071005e140800581aa00240e88017033e162400281c1076641ac165820f0eae11b439e871704e6012c3d08d4105b60042002c19f0b12074428584bb2196008c0eb846d03d61044002822f0496228402d81e6800b12ec2da831706320ca416182cf2222180c0024023a19616d420a860100a21e5c3aa877502ee3bfa00bc0d5001215fc11e8b5120e60c5c02685ed059e41440088547052e3184059836107e6064c8e6811c8013015c0af80d502a6008c02b80270022050c0e881c1001211b4050820f002e08c4480819f142a0a9a004c1c104e6012c524852b02421e5c39f819f0e4a479400440578046054c06a81d100fe0044055819f0a16067c25d80050c060b1402b90cb0b12476c480879703ae1c9c23690ef03d5015e0e183b31fde015c208821308da02ea055c01100fe035425d8153015619cc89b83b10b0a) (ReplayFast.packedGroup 6 0x5140238003010a00b4041808902e20e1c3b187b880070014004813d00920004005800d0542000a006d2290f3e0a24045400b800201b4510805c80073ec4066800500921f0c004814b028a04f4001800105be37746ab8db71a3635ec0f890248007001402487c31f62052c0a2813d008e0004036800d0142088c13280030a72023c005801b0ad209d2006c00105be35246ba8deb1b5603d40ca83df04ee0e0a002c07f0009002e0d2800f011e01cc0b8810f061e32b2002c04706fe003400585510b9a17041ce8005008e018c0098019002e03b43d6807902b2390470f8e4307d606640104017800a003400585510b9a018c009801d00321e8c2e0839d002e008c7de83a30085008e2a885cd0002018c199801d8f921f1200cc013001a011c0ac8cb0802f000401181b70f1a0232009c005001a002c2a885cd00c6004c413910d073a005c20280e30f5a099465c80cf099612fc0204017874608a47104013996208a470f400b800201b4005800d0023007c10a400d800a011c000806d027a052c7d8814502fa0b3c056808702aa0c0417f83d9221a3aa48be800d005e00cc07480e70122053c1328009008e46fc40b805101920e846f3400b859e0552002c04714421f3c2a880110122001410080eb00ce0792002c0470f9e288400880910bde00040368fe300ba3de41cf8215000a04e409a85510b9a1704100801d01d60ef40a78067001620ea008c001144201b47f1805d008e3de41cf82150aa2173410080db00aa01b416784f502b90016000817d010e00041ec9107046900060098049000a01fc013813d027204d400a8047003200940008011029e0252008c37f1435000601280130092001403f8027000642dc09c8135027a005402380190002273c00b8187012a35940088060804b00ec0128005027204d40a7402580fe004c0008015139e001485b8139026a04f40248019030e005e94180170429006622d839c802f09ec00b401380fe001400a90b70026009464381330812002400f82151f363a3c1b1801900d100960128005216e0412012c013000a47b40238e9d00620054747809c802704f4002400f849e100c03d8008800f00042014005800e001402480150052100c004809f07ee3892003c007000a0054024840300120c740d24007800e011c01c4007800a012400a8007001e00f43e1400f80fe028c024809b15de0de40fd8884800f00140248015013627f2002c005006a0054003800f0cbe05ac1228581051603ac1bf81591962004c0c285111a45004e658816b0a2205440898d22801f005401a8005000e003c1008a2101d6322c029805f19163f8c000801516063bdc1cd8547068200ac371805902a206840bd8012801f003c00fc04706fd003e00a8035000a001c00788270b9a00242e185c9017a085485a909307360d94040857302221b1c0ad8018801f087c10e8b0300663ed402940078806002402d800f000500160238015006a01fc0a2814b0aa20dfc00080050052012c00380b901ce10b410f800300fa053c1bc80990049001e0238015006a01fc0a2814b0aa23ec41bf8005009605ac7898e83003a00dc10e800300fa0de46bf8dbd1a4637940ca889d19110016002800900020fd40038e83003e0e7c002800900023ec40c38085029e056c0c789cf00ca1c2c0538981009e39241d08e4080cb18b400280ef0b9e0294088400780120fd41f8816b0172039c21687ad043e0e7468b80a700062604032814f009e001c6e1405b80b601bc01e83fb042e2c72037c7c31652082c540405b87ea0fdc15287c2807f100c004809702fe248201ac047002a00d403f80770076018401f88d100b60474207883b0d521cda02dc0290152016c64e8379086a1c4c735871d24b2405c25f806f13f102a652f8a3514ae082c303839321521ccc1c24061918602a44f1806113c102a6192831d118101de01a8015021a01dc01d8095800601fc2a88001012a230c0938379015202ac01489db15ea27aa055c379021e292444c88c5119a1c7c57140a993c6043c4654095841635e418e809480ef005410f821d01721dc400e8c96806b0054054803b006a1cdc03b832522c20c7416288c0806b01240148c99193a0de421a87190e8a22ec1bc916d020e0fec7a480350b463472054c015009202a40148d1f01370fec04d40a9821a005405580a9001235b47ce8150815723ac08788de81530fec46b40a79c6a0e8471b40a183e209ba04bc3f507ee25ec04b8ae50f860a8c70f409f863a2b9201ec03d0137100c00440999c6a387c1a38dbc812f0dd41fa804a8087392472586331c6d00ae019802b003a010a04ac039021e236a027c4b9065d00ee02788951225008613b8020800b00ec002400b80160012049c7bf000902360b08004811749fc00240879f26001203aceb5000901b6307800480af189c002404f863a1f82023c4790009010e377825c806b42143b480a8802b11ec0024009800a00540018065001211cc23c8f791442080471f8e8f048a391c10a834d027a05147d8814b009e360c6b18d291b82080c07a804718d207540584015800a002423c801517a215147bc8214802b09240f085508013002432f80051bd2002400a8cb708f6132c2398219008208a40018e23050e0ae415b80010f5a021c0674015800a11ec2398479027a05147d8814b1b06)) (q (ReplayFast.packedGroup 2 0x160018075000214fc17e4003802a001402484030006000403f806d059e04fa001c011000a0124000806d0006011c09e814b1f620034026808506fe002c0048539001e0c3c035814c801f099401f4009800a04f4782800080071cdc00183ed008e01c402288d08007000c09e8005000214fc78240038296) (ReplayFast.packedGroup 1 0x2b801f0002000c19b807f000600040368075167a00140038215027a022c03580e50125001e0018015000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29457 : (runProg 6 (evenMask 217) (s29457,get4 s29457 0) p29457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h108 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29457 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4271 u90 90) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5351 u90 90) u96 96),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2076,(R Z6362 u28 28),Z2076,Z2076⟩,⟨(R u57 Z3030 57),(R Z7591 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4662,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5461 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R Z5063 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5709 u102 102),Z1391,Z1391⟩,⟨Z2495,(R Z6936 u28 28),Z2495,Z2495⟩,Z3665⟩,⟨⟨Z689,(R Z5209 u96 96),Z689,Z689⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5856 u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 Z2813 126),(R Z7250 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4319 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z5378 u90 90),Z969,Z969⟩,⟨(R u121 Z2123 121),Z6474,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7690 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4927,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1191,(R (R Z5598 u96 96) u102 102),Z1191,Z1191⟩,⟨(R Z2344 u125 125),Z6813,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R Z515 u12 12),(R (R Z5084 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5736 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2570,Z6986,Z2570,Z2570⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z5245 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1819 36),Z5986,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2860,(R Z7355 u28 28),Z2860,Z2860⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4448 u96 96) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1067 93),(R Z5395 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2202,Z6602,Z2202,Z2202⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7745 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4953 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5615 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2409,Z6851,Z2409,Z2409⟩,Z3524⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1604 u96 96),(R Z5774 u114 114),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z2647 116),Z7030,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3776⟩,⟨⟨(R Z779 u12 12),(R Z5279 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6098,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u116 Z2910 116),(R Z7448 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4551 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5412 u90 90),Z1118,Z1118⟩,⟨Z2232,Z6723,Z2232,Z2232⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z4989 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5633 u96 96),Z1355,Z1355⟩,⟨(R Z2451 u103 103),Z6888,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3609⟩,⟨⟨Z632,(R Z5186 u84 84),Z632,Z632⟩,⟨(R u65 Z1698 65),Z5812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5321 u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z6206,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7517,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4284 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R (R Z5366 u90 90) u102 102),Z919,Z919⟩,⟨(R (R Z2080 u102 102) u103 103),Z6390,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z3034 57),Z7605,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4674 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6772,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u65 Z431 65),(R Z5069 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5714 u102 102),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z6954,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R Z701 u94 94),Z5215,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5866,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2827,Z7273,Z2827,Z2827⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4343,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5382 u90 90),Z982,Z982⟩,⟨Z2131,Z6506,Z2131,Z2131⟩,⟨(R u126 Z3204 126),Z7698,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4939 u90 90) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,(R (R (R Z5602 u96 96) u102 102) u114 114),Z1200,Z1200⟩,⟨(R u126 Z2377 126),(R Z6829 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u76 Z522 76),(R (R Z5096 u84 84) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,(R Z5744 u102 102),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6996 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5260 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6002,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2869,Z7378,Z2869,Z2869⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4459 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5399 u90 90),Z1079,Z1079⟩,⟨Z2209,Z6626,Z2209,Z2209⟩,⟨(R Z3263 u125 125),(R Z7751 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4960 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R Z5619 u96 96) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2427,Z6860,Z2427,Z2427⟩,Z3547⟩,⟨⟨(R u76 Z589 76),(R Z5155 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u30 Z1620 30),Z5782,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2665,(R Z7085 u28 28),Z2665,Z2665⟩,Z3783⟩,⟨⟨Z788,(R Z5292 u114 114),Z788,Z788⟩,⟨Z1928,(R Z6130 u28 28),Z1928,Z1928⟩,⟨(R u116 Z2917 116),Z7461,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5417 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2269 108),Z6733,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3357⟩,⟨⟨(R u71 Z367 71),(R Z5009 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z5637 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,Z3627⟩,⟨⟨Z647,(R (R Z5195 u90 90) u96 96),Z647,Z647⟩,⟨(R u65 Z1704 65),Z5819,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2755,Z7145,Z2755,Z2755⟩,Z3827⟩,⟨⟨(R u65 Z849 65),(R Z5325 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z6298,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7526 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4189 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4292 u90 90) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5370 u90 90) u102 102),Z940,Z940⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7615,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z269,Z4727,Z269,Z269⟩,⟨(R u71 Z1171 71),Z5480,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2326,Z6786,Z2326,Z2326⟩,Z3428⟩,⟨⟨(R Z461 u12 12),(R (R Z5073 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5722 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2524 57),Z6965,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3696⟩,⟨⟨Z705,(R Z5237 u96 96),Z705,Z705⟩,⟨(R u36 Z1770 36),Z5872,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2849,Z7300,Z2849,Z2849⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4429 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R Z5386 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6534 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,Z7713,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),(R Z4944 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,(R (R Z5607 u96 96) u102 102),Z1207,Z1207⟩,⟨(R u126 Z2390 126),(R Z6840 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩,⟨⟨Z531,(R (R Z5120 u84 84) u96 96),Z531,Z531⟩,⟨Z1578,(R Z5752 u102 102),Z1578,Z1578⟩,⟨(R Z2635 u52 52),Z7004,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5265 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨(R Z2876 u103 103),Z7415,(R Z2876 u103 103),(R Z2876 u103 103)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4523 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5404 u90 90) u114 114),Z1088,Z1088⟩,⟨(R u108 Z2217 108),Z6654,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3323,(R Z7767 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z339 7),(R Z4981 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5623 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2433,Z6866,Z2433,Z2433⟩,Z3566⟩,⟨⟨(R u76 Z593 76),(R Z5163 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1672 1),(R Z5790 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),Z7100,(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩,Z3789⟩,⟨⟨(R u76 Z802 76),(R Z5302 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1947 u54 54),Z6146,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),Z7469,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨⟨Z141,Z4619,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5435 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6739,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3376⟩,⟨⟨Z386,Z5039,Z386,Z386⟩,⟨Z1375,(R (R Z5641 u96 96) u114 114),Z1375,Z1375⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6896,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3649⟩,⟨⟨Z657,(R Z5200 u90 90),Z657,Z657⟩,⟨(R u36 Z1715 36),(R Z5827 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2764,Z7155,Z2764,Z2764⟩,Z3831⟩,⟨⟨(R u65 Z856 65),(R (R Z5343 u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z2035 36),Z6314,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7547,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4303 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5374 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2112 121),Z6446,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7645 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,(R Z4914 u84 84),Z290,Z290⟩,⟨Z1177,(R Z5498 u114 114),Z1177,Z1177⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,Z3445⟩,⟨⟨(R u76 Z479 76),(R (R Z5079 u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5728 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u7 Z714 7),(R (R Z5241 u96 96) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5970,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2853,Z7338,Z2853,Z2853⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4439 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1054 93),(R (R Z5391 u90 90) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 Z2173 108),(R Z6558 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7736 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4948 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5611 u96 96) u114 114),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2402,(R Z6845 u28 28),Z2402,Z2402⟩,Z3512⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5125 u84 84) u96 96),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u93 Z1594 93),Z5764,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2643 116),Z7019,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3761⟩,⟨⟨(R u71 Z751 71),Z5272,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z6062 u28 28),Z1894,Z1894⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7436,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4531 u102 102) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5408 u90 90),Z1108,Z1108⟩,⟨(R u108 Z2223 108),Z6686,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4985 u96 96) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1293 30),(R Z5628 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2443,Z6884,Z2443,Z2443⟩,Z3574⟩,⟨⟨(R Z625 u29 29),(R Z5176 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z7120,Z2719,Z2719⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5317 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z6182,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨Z194,Z4647,Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5441 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6745,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3384⟩,⟨⟨(R u1 Z395 1),Z5052,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1381,(R Z5648 u96 96),Z1381,Z1381⟩,⟨(R u108 Z2485 108),Z6920,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3656⟩,⟨⟨Z680,(R Z5204 u90 90),Z680,Z680⟩,⟨(R u36 Z1726 36),Z5844,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2770 u125 125),Z7220,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3839⟩,⟨⟨Z877,(R (R Z5347 u90 90) u96 96),Z877,Z877⟩,⟨Z2044,Z6338,Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z7583,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4275 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5363 u90 90) u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6370,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u57 Z3031 57),(R Z7592 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4663,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5462 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6759,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R Z5064 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5710 u102 102),Z1392,Z1392⟩,⟨(R u108 Z2498 108),Z6939,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3668⟩,⟨⟨Z693,(R Z5211 u102 102),Z693,Z693⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5857 u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7252 u28 28),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4327 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5379 u90 90),Z971,Z971⟩,⟨(R u121 Z2125 121),Z6490,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7692 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4931 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1193,(R (R Z5599 u96 96) u102 102),Z1193,Z1193⟩,⟨(R Z2345 u125 125),Z6821,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩,⟨⟨(R Z518 u12 12),(R (R Z5085 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5740 u102 102) u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6993 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u7 Z723 7),(R Z5246 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),(R Z5990 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2862,(R Z7357 u28 28),Z2862,Z2862⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4451 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,(R Z5396 u90 90),Z1072,Z1072⟩,⟨Z2204,Z6606,Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7747 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4956,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5616 u96 96),Z1235,Z1235⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,Z3525⟩,⟨⟨(R u76 Z586 76),(R Z5148 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u30 Z1608 30),(R Z5775 u114 114),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 Z2648 116),Z7045,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3778⟩,⟨⟨(R Z780 u12 12),(R Z5286 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1921 u102 102) u103 103),Z6110,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u116 Z2911 116),(R Z7450 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4566 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5413 u90 90),Z1121,Z1121⟩,⟨Z2233,Z6724,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u71 Z364 71),(R Z4990 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5634 u96 96),Z1358,Z1358⟩,⟨(R Z2452 u103 103),Z6889,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3611⟩,⟨⟨(R u93 Z635 93),(R Z5188 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1700 65),Z5814,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R Z5322 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z6214,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7519,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4286 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R (R (R Z5367 u90 90) u102 102) u114 114),Z926,Z926⟩,⟨(R (R Z2081 u100 100) u103 103),Z6402,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3045 121),Z7607,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,(R Z4683 u114 114),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2322,Z6774,Z2322,Z2322⟩,Z3424⟩,⟨⟨Z436,(R Z5070 u84 84),Z436,Z436⟩,⟨(R u93 Z1484 93),(R Z5715 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3674⟩,⟨⟨(R Z702 u94 94),(R Z5216 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨Z2830,Z7275,Z2830,Z2830⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4355,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5383 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2136,Z6514,Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z7705,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4941 u90 90) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R (R Z5604 u96 96) u102 102),Z1203,Z1203⟩,⟨(R u126 Z2380 126),Z6831,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨(R u76 Z523 76),(R (R Z5117 u84 84) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1560,(R Z5745 u102 102),Z1560,Z1560⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7000 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u71 Z739 71),(R Z5261 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6006,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R Z2872 u103 103),(R Z7401 u28 28),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4463 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1081 30),(R Z5400 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2210 u44 44),Z6634,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4961,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5620 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2428,Z6862,Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5156 u84 84),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1659,Z5784,Z1659,Z1659⟩,⟨(R u116 Z2697 116),Z7090,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3784⟩,⟨⟨(R u76 Z795 76),Z5295,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨Z2920,Z7463,Z2920,Z2920⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4576,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5432 u96 96) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2271 108),Z6735,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3372⟩,⟨⟨(R u71 Z368 71),Z5018,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5638 u96 96) u114 114),Z1369,Z1369⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6893,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z652,(R (R Z5197 u90 90) u102 102),Z652,Z652⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨Z2757,Z7147,Z2757,Z2757⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R Z5326 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z6302,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7530 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4295 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R Z5371 u90 90) u102 102),Z942,Z942⟩,⟨(R u57 Z2093 57),Z6422,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3056 121),(R Z7633 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z270,(R Z4904 u84 84),Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5488 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2328,Z6788,Z2328,Z2328⟩,Z3430⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5723 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z6966,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3707⟩,⟨⟨(R u7 Z707 7),(R Z5238 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z5954,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2850,Z7301,Z2850,Z2850⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4431 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5388 u90 90),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6538 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z7715,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R Z4945 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5608 u96 96),Z1212,Z1212⟩,⟨(R u126 Z2393 126),(R Z6841 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨Z545,(R (R (R Z5121 u84 84) u96 96) u114 114),Z545,Z545⟩,⟨(R u93 Z1590 93),Z5757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2637 u52 52),Z7009,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R Z5266 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,Z6030,Z1879,Z1879⟩,⟨(R Z2877 u103 103),Z7416,(R Z2877 u103 103),(R Z2877 u103 103)⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4526 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1093 30),(R (R Z5405 u90 90) u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u108 Z2220 108),Z6662,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3324,Z7769,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z340 7),(R Z4982 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5624 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2437,Z6868,Z2437,Z2437⟩,Z3568⟩,⟨⟨Z599,(R Z5164 u84 84),Z599,Z599⟩,⟨(R u1 Z1674 1),Z5792,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z7102,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,Z3801⟩,⟨⟨(R Z808 u96 96),Z5309,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6150,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7471,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4623,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1135 7),(R Z5436 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6740,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3378⟩,⟨⟨Z387,Z5041,Z387,Z387⟩,⟨Z1376,(R (R Z5642 u96 96) u114 114),Z1376,Z1376⟩,⟨(R u108 Z2481 108),Z6898,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3651⟩,⟨⟨Z663,(R Z5201 u90 90),Z663,Z663⟩,⟨Z1720,Z5837,Z1720,Z1720⟩,⟨(R Z2766 u125 125),Z7195,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3833⟩,⟨⟨Z859,(R (R Z5344 u90 90) u96 96),Z859,Z859⟩,⟨(R u36 Z2036 36),Z6318,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7549,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4307 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5375 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),Z6450,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7668,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z294,(R (R Z4915 u84 84) u114 114),Z294,Z294⟩,⟨Z1182,Z5504,Z1182,Z1182⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,Z3446⟩,⟨⟨(R Z491 u90 90),(R (R Z5080 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5732 u102 102) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5242 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5974,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2855,Z7340,Z2855,Z2855⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4442 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z5392 u90 90),Z1056,Z1056⟩,⟨(R u108 Z2177 108),(R Z6566 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7741 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4949 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R Z5612 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2404,(R Z6847 u28 28),Z2404,Z2404⟩,Z3517⟩,⟨⟨(R u76 Z580 76),(R (R Z5126 u84 84) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1595 93),Z5766,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2644 116),Z7024,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3762⟩,⟨⟨Z758,Z5273,Z758,Z758⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7437,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4539 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5409 u90 90),Z1112,Z1112⟩,⟨(R u108 Z2224 108),Z6706,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z344 7),(R Z4986 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1305 30),(R Z5630 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2446,Z6885,Z2446,Z2446⟩,Z3575⟩,⟨⟨(R u93 Z628 93),(R (R Z5178 u84 84) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1692 65),(R Z5803 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7121,Z2735,Z2735⟩,Z3808⟩,⟨⟨(R u1 Z823 1),(R Z5318 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6190,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7502 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5454 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6747,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z5057 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5649 u96 96),Z1388,Z1388⟩,⟨(R u108 Z2487 108),(R Z6922 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3658⟩,⟨⟨Z682,(R Z5205 u90 90),Z682,Z682⟩,⟨Z1729,Z5846,Z1729,Z1729⟩,⟨(R Z2771 u125 125),(R Z7238 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3840⟩,⟨⟨Z879,(R (R Z5348 u90 90) u96 96),Z879,Z879⟩,⟨(R u36 Z2047 36),Z6346,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3021 57),(R Z7588 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4261 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4279 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5364 u90 90) u102 102),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6374,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u57 Z3032 57),(R Z7594 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6769 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R Z5065 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5711 u102 102) u114 114),Z1393,Z1393⟩,⟨(R Z2504 u128 128),Z6940,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3670⟩,⟨⟨Z696,Z5212,Z696,Z696⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5861 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2825,Z7265,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5380 u90 90),Z973,Z973⟩,⟨(R u121 Z2126 121),(R Z6494 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7694 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4933,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,(R (R Z5600 u96 96) u102 102),Z1195,Z1195⟩,⟨(R Z2346 u125 125),Z6822,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩,⟨⟨Z519,(R (R Z5086 u84 84) u90 90),Z519,Z519⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5741 u102 102) u114 114),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6994 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u7 Z725 7),(R Z5258 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1825 36),Z5994,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2864,Z7365,Z2864,Z2864⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4453 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5397 u90 90) u114 114),Z1076,Z1076⟩,⟨Z2207,Z6610,Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4957,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5617 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,Z6857,Z2423,Z2423⟩,Z3545⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5151 u84 84) u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u30 Z1609 30),(R Z5776 u114 114),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2649 116),(R Z7058 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3780⟩,⟨⟨(R Z783 u12 12),Z5288,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1923 u103 103),Z6118,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2914,Z7453,Z2914,Z2914⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4570,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5414 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2234,Z6726,Z2234,Z2234⟩,Z3353⟩,⟨⟨(R u71 Z365 71),(R Z5005 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,(R Z5635 u96 96),Z1361,Z1361⟩,⟨(R Z2453 u103 103),Z6890,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3613⟩,⟨⟨(R u93 Z641 93),(R Z5189 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1701 65),Z5816,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2746,(R Z7134 u28 28),Z2746,Z2746⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R Z5323 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6222,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7523 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4288 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z930,(R (R Z5368 u90 90) u102 102),Z930,Z930⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7609,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z267,(R Z4686 u114 114),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5475 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,(R Z6783 u28 28),Z2323,Z2323⟩,Z3425⟩,⟨⟨Z440,(R Z5071 u84 84),Z440,Z440⟩,⟨(R u93 Z1485 93),(R Z5717 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2515 57),Z6963,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩,⟨⟨(R Z703 u94 94),Z5221,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1767 36),Z5869,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2836,Z7295,Z2836,Z2836⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4359,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5384 u90 90) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2145,Z6522,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z7707,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4942 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R (R Z5605 u96 96) u102 102),Z1205,Z1205⟩,⟨(R u126 Z2384 126),Z6832,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨(R u76 Z525 76),(R (R Z5118 u84 84) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1563,(R Z5750 u102 102),Z1563,Z1563⟩,⟨Z2613,Z7002,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R (R Z5262 u102 102) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6010,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2874 u103 103),Z7404,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4467 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5401 u90 90),Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z6642,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R Z7754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),Z4965,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1256 u29 29),(R Z5621 u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2430,Z6863,Z2430,Z2430⟩,Z3560⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5159 u84 84) u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u1 Z1663 1),Z5786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),(R Z7097 u28 28),(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,Z3786⟩,⟨⟨(R u76 Z797 76),(R Z5300 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨(R u116 Z2923 116),Z7465,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4587,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5433 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6737,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3373⟩,⟨⟨(R u71 Z369 71),Z5027,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R (R Z5639 u96 96) u114 114),Z1372,Z1372⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6894,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3645⟩,⟨⟨Z653,(R Z5198 u90 90),Z653,Z653⟩,⟨(R u36 Z1713 36),(R Z5824 u114 114),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2758,Z7149,Z2758,Z2758⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7539,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4297 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5372 u90 90) u102 102),Z943,Z943⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),Z7636,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z285,(R (R Z4905 u84 84) u90 90),Z285,Z285⟩,⟨(R u71 Z1174 71),Z5491,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,(R Z6796 u28 28),Z2330,Z2330⟩,Z3441⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5724 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩,⟨⟨(R u7 Z710 7),(R Z5239 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z5958,Z1791,Z1791⟩,⟨Z2851,(R Z7322 u28 28),Z2851,Z2851⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4432 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R Z5389 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6542 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7733 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4946 u90 90) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z5609 u96 96),Z1224,Z1224⟩,⟨(R Z2396 u102 102),(R Z6842 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3509⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5123 u84 84) u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u93 Z1591 93),Z5759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2640 116),Z7011,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R Z5267 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1883,Z6046,Z1883,Z1883⟩,⟨Z2878,Z7427,Z2878,Z2878⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4527 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5406 u90 90) u114 114),Z1103,Z1103⟩,⟨(R u108 Z2221 108),Z6670,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z7773,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z4983 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5625 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2439,Z6875,Z2439,Z2439⟩,Z3569⟩,⟨⟨(R Z620 u29 29),(R (R Z5172 u84 84) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),Z5794,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7106,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3803⟩,⟨⟨Z811,(R (R Z5314 u90 90) u96 96),Z811,Z811⟩,⟨(R (R Z1949 u46 46) u54 54),Z6166,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7491 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4635,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z5437 u96 96) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2280 108),Z6741,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3380⟩,⟨⟨(R u1 Z389 1),(R Z5043 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5645 u96 96),Z1378,Z1378⟩,⟨Z2482,Z6900,Z2482,Z2482⟩,Z3653⟩,⟨⟨(R u30 Z664 30),(R (R Z5202 u90 90) u114 114),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1723 36),(R Z5838 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2767 u125 125),(R Z7205 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3835⟩,⟨⟨Z864,(R (R Z5345 u90 90) u96 96),Z864,Z864⟩,⟨(R u36 Z2041 36),Z6322,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4308 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5376 u90 90) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7672,Z3071,Z3071⟩⟩,⟨⟨(R Z295 u102 102),(R Z4921 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1183,Z5506,Z1183,Z1183⟩,⟨Z2339,Z6810,Z2339,Z2339⟩,Z3447⟩,⟨⟨Z493,(R (R Z5081 u84 84) u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5733 u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2551 121),Z6984,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R Z5243 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5978,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2856,Z7347,Z2856,Z2856⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4443 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1058 93),(R Z5393 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2187,Z6574,Z2187,Z2187⟩,⟨Z3256,(R Z7742 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z325 71),(R Z4950 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u96 96),(R Z5613 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2406,Z6848,Z2406,Z2406⟩,Z3519⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5138 u84 84) u102 102),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1597,(R Z5768 u114 114),Z1597,Z1597⟩,⟨(R u116 Z2645 116),Z7026,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3763⟩,⟨⟨Z774,Z5276,Z774,Z774⟩,⟨Z1914,Z6074,Z1914,Z1914⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7445 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4543 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5410 u90 90),Z1114,Z1114⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨Z3339,Z7811,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z361 71),(R Z4987 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5631 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2448 u103 103),Z6886,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3577⟩,⟨⟨Z629,(R (R Z5181 u84 84) u114 114),Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z5805 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3818⟩,⟨⟨(R u1 Z825 1),(R Z5319 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4654,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5455 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6754 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3386⟩,⟨⟨(R u1 Z404 1),(R Z5058 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R Z5650 u96 96),Z1389,Z1389⟩,⟨Z2489,Z6925,Z2489,Z2489⟩,Z3661⟩,⟨⟨Z683,(R Z5206 u90 90),Z683,Z683⟩,⟨Z1732,Z5850,Z1732,Z1732⟩,⟨(R u126 Z2800 126),Z7241,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩,⟨⟨Z882,(R (R Z5349 u90 90) u96 96),Z882,Z882⟩,⟨(R u36 Z2048 36),Z6350,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4283 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5365 u90 90) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z6382,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u57 Z3033 57),(R Z7596 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4671,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5467 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6771,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R u65 Z430 65),(R Z5066 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1430 76),(R Z5712 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3671⟩,⟨⟨(R Z699 u94 94),Z5214,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5864,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2826,Z7267,Z2826,Z2826⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5381 u90 90),Z976,Z976⟩,⟨(R u121 Z2128 121),Z6502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7696 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4937 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R Z5601 u96 96) u102 102),Z1197,Z1197⟩,⟨(R Z2347 u125 125),Z6824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u76 Z520 76),(R (R Z5087 u84 84) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5742 u102 102) u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6995 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5259 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1831 36),Z5998,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2866,Z7372,Z2866,Z2866⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4455 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5398 u90 90),Z1077,Z1077⟩,⟨Z2208,Z6618,Z2208,Z2208⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7749 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5618 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2426,Z6858,Z2426,Z2426⟩,Z3546⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5152 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1614,(R Z5777 u114 114),Z1614,Z1614⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩,Z3782⟩,⟨⟨(R u76 Z785 76),Z5291,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1925,Z6126,Z1925,Z1925⟩,⟨(R u116 Z2916 116),Z7454,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4572,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5415 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u71 Z366 71),(R Z5008 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5636 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u93 Z644 93),(R Z5193 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1703 65),(R Z5817 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2748,(R Z7136 u28 28),Z2748,Z2748⟩,Z3826⟩,⟨⟨(R u65 Z847 65),(R Z5324 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z6242,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7524 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4291 u90 90) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5369 u90 90) u102 102),Z938,Z938⟩,⟨(R u57 Z2086 57),(R Z6410 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7613,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,Z4711,Z268,Z268⟩,⟨(R u71 Z1169 71),Z5479,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,Z6785,Z2325,Z2325⟩,Z3427⟩,⟨⟨Z459,(R Z5072 u84 84),Z459,Z459⟩,⟨(R u93 Z1487 93),(R (R Z5719 u102 102) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),Z6964,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨(R Z704 u94 94),(R (R Z5236 u96 96) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1768 36),Z5871,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2848,(R Z7297 u28 28),Z2848,Z2848⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4427 u96 96) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5385 u90 90),Z1023,Z1023⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6530,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7709,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4943 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R (R Z5606 u96 96) u102 102),Z1206,Z1206⟩,⟨(R u126 Z2386 126),Z6834,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R u76 Z529 76),(R (R Z5119 u84 84) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1574 u29 29),(R Z5751 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2632,Z7003,Z2632,Z2632⟩,Z3750⟩,⟨⟨(R u71 Z742 71),(R Z5264 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6018,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R Z2875 u103 103),(R Z7413 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4514 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1084 30),(R Z5402 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2213 u44 44),Z6650,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R Z7760 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4980 u96 96) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5622 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2431,Z6864,Z2431,Z2431⟩,Z3564⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5161 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u1 Z1666 1),Z5788,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z7099,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,Z3787⟩,⟨⟨Z799,(R Z5301 u114 114),Z799,Z799⟩,⟨(R (R Z1945 u46 46) u54 54),Z6142,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2928 u128 128),Z7467,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5434 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2274 108),(R Z6738 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3375⟩,⟨⟨(R u71 Z370 71),Z5037,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R (R Z5640 u96 96) u114 114),Z1373,Z1373⟩,⟨(R (R Z2478 u46 46) u64 64),Z6895,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3647⟩,⟨⟨Z654,(R Z5199 u90 90),Z654,Z654⟩,⟨(R u36 Z1714 36),(R Z5825 u114 114),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2761,Z7153,Z2761,Z2761⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R (R Z5342 u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z2031 36),(R Z6310 u28 28),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2963 121),Z7541,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4299 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z5373 u90 90),Z958,Z958⟩,⟨(R u57 Z2097 57),Z6438,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),(R Z7644 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z287,(R (R Z4908 u84 84) u96 96),Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5494 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,Z6799,Z2332,Z2332⟩,Z3443⟩,⟨⟨(R u76 Z477 76),(R (R Z5078 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5727 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u7 Z713 7),(R Z5240 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨Z2852,Z7337,Z2852,Z2852⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4435 u96 96),Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z5390 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 Z2164 108),(R Z6550 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7734 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4947 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5610 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R Z6843 u28 28),Z2401,Z2401⟩,Z3510⟩,⟨⟨(R u76 Z578 76),(R (R Z5124 u84 84) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1592 93),Z5760,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2642 116),Z7017,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3760⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨Z2888,(R Z7434 u28 28),Z2888,Z2888⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4530 u102 102) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5407 u90 90) u114 114),Z1105,Z1105⟩,⟨(R u108 Z2222 108),Z6678,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z7777,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z342 7),(R Z4984 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5626 u96 96) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2440,Z6877,Z2440,Z2440⟩,Z3570⟩,⟨⟨Z621,(R Z5173 u84 84),Z621,Z621⟩,⟨Z1680,(R Z5796 u114 114),Z1680,Z1680⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R Z7118 u28 28),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R (R Z5316 u90 90) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6174,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7496,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4639,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5439 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6743,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),Z5047,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5647 u96 96),Z1379,Z1379⟩,⟨Z2484,Z6910,Z2484,Z2484⟩,Z3654⟩,⟨⟨(R u30 Z669 30),(R Z5203 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1724 36),(R Z5842 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2769 u125 125),(R Z7217 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3837⟩,⟨⟨Z875,(R (R (R Z5346 u90 90) u96 96) u114 114),Z875,Z875⟩,⟨(R u36 Z2042 36),Z6330,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3019 57),(R Z7578 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4311 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5377 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2121 121),Z6466,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7689 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4924 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,Z5508,Z1187,Z1187⟩,⟨(R Z2342 u125 125),Z6811,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5735 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2556 u114 114),Z6985,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3718⟩,⟨⟨(R u7 Z720 7),(R Z5244 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u103 103),Z5982,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2858,(R Z7354 u28 28),Z2858,Z2858⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4447 u96 96) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1064 93),(R Z5394 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨Z3257,(R Z7743 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z327 71),(R Z4951 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5614 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2407,Z6849,Z2407,Z2407⟩,Z3521⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5141 u84 84) u102 102),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1598,Z5772,Z1598,Z1598⟩,⟨(R u116 Z2646 116),Z7028,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3775⟩,⟨⟨Z778,Z5277,Z778,Z778⟩,⟨(R (R Z1919 u102 102) u103 103),Z6082,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2908,(R Z7446 u28 28),Z2908,Z2908⟩,Z4086⟩⟩,⟨⟨⟨Z88,(R Z4546 u102 102),Z88,Z88⟩,⟨Z1115,(R Z5411 u90 90),Z1115,Z1115⟩,⟨Z2230,(R Z6721 u28 28),Z2230,Z2230⟩,⟨Z3341,Z7826,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z362 71),(R Z4988 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5632 u96 96) u114 114),Z1341,Z1341⟩,⟨(R Z2449 u103 103),Z6887,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3579⟩,⟨⟨(R u93 Z631 93),(R (R Z5182 u84 84) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1695 65),(R Z5806 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3821⟩,⟨⟨(R u1 Z827 1),(R Z5320 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),Z6202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7516,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4659,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5457 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z5060 u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5652 u96 96),Z1390,Z1390⟩,⟨(R u108 Z2491 108),Z6926,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3663⟩,⟨⟨Z687,(R Z5207 u90 90),Z687,Z687⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5852,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2807 126),(R Z7249 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3858⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5350 u90 90) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2054,Z6358,Z2054,Z2054⟩,⟨(R u57 Z3029 57),(R Z7590 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29457 ok29457)
