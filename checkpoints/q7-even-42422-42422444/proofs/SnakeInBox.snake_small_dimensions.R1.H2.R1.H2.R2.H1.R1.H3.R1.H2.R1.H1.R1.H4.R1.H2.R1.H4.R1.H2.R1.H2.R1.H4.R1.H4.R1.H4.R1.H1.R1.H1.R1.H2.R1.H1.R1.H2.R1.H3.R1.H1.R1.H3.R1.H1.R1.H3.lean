import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 6494019617145101828134) (lf 57349)) (node (lf 11476967587) (lf 918834384642424856) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 918834385313693750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 8191291192222633558024) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 79790579942186610048679940) (lf 100064618266648) (lf 891817192172601406) (lf 79790579942186610048679940)) (node (lf 95668988559498) (lf 774704902110019612) (lf 95668988559498) (lf 95668988559498)) (node (lf 112713566560397) (lf 1035944469373550656) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7305766414088694906892) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 900819985864507432) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400518164) (lf 792710508083281932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3514795) (lf 936836693490270230) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262868) (lf 1035940071326973963) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1441187619047702576) (lf 918828887084318764) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 936836692550746120) (lf 6241820749) (lf 6241820749)) (node (lf 3522861) (lf 972868789715271718) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597573) (lf 3309929) (lf 999900283486847014) (lf 1597573)) (node (lf 125905692565667) (lf 112155286831128) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1035927976967716918) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 7010429357724455305228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 614411) (lf 136348502523928) (lf 972888582535184458) (lf 614411)) (node (lf 95119232770189) (lf 900805692213379100) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 9150503904843137646664) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 720660612706942996) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 100059853537291) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 109955995140136) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 6493884492663606050824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 101165136936982) (lf 3211535) (lf 3211535))) (node (node (lf 10478164980977407000588) (lf 1035953265466703883) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 7822320301741961707564) (lf 15235375299) (lf 15235375299)) (node (lf 6376104025) (lf 828753600028393480) (lf 6376104025) (lf 6376104025)) (node (lf 3309887) (lf 12349341800) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8191291208715307974694) (lf 4630585349)) (node (lf 100617059360931) (lf 1026932871938015256) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502109321) (lf 1026932871938015290) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693645) (lf 828747003226963980) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 85771235803164) (lf 972881980096708670) (lf 112711552835717)) (node (lf 7449468971) (lf 900805693153017884) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8412670172889455689804) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 747678908983590932) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190542357) (lf 5771837451) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 112155958018088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 7674512142180183867400) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 765699907918315546) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489035404) (lf 954848888546885656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 1026915279752052780) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 7674638242969750470664) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 972891879459455056) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 7305766430581369323562) (lf 13221798021)) (node (lf 57727112224777) (lf 1117019159478976536) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 136347495776314) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960209) (lf 7010510422517748121612) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302673) (lf 9328607272) (lf 8191327255104513048646) (lf 1302673)) (node (lf 35737416605737) (lf 1035913683047989276) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 1117009263874195540) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17181802716) (lf 891794097059708948) (lf 17181802716) (lf 17181802716))) (node (node (lf 47830836387863) (lf 125353654517824) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356244527) (lf 1117018059967332392) (lf 35738356244527) (lf 35738356244527)) (node (lf 136354006204616) (lf 675614717875765256) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 909828290133966874) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 7113867288) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1116992771199549494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757741613220) (lf 7969849198544423469064) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178833) (lf 7010555471708161441828) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3539297) (lf 828759099599880230) (lf 548869)) (node (lf 12013854883) (lf 1035927976698888216) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 9150503894947532996662) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 972852293282758664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 79791760605869320014209030) (lf 9060220952) (lf 999903583229689918) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 8412490002516081475612) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 126450683002944) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 8781505939988143390732) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 94567328596012) (lf 9731940489) (lf 9731940489)) (node (lf 101167016476820) (lf 1035927976698888232) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510599237829) (lf 101166210785318) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1026937272601968724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1035922479140782124) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 972870988738527274) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3441003) (lf 7453340380972290916390) (lf 1597575)) (node (lf 125905692565637) (lf 126450682822680) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 5771886650) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 7674512144379207122956) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 819740903148535836) (lf 118759604682840) (lf 1663115)) (node (lf 792728653582860428) (lf 1026906483658801180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 9150539933640156676168) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 101165808386068) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 100064618528822) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 125351036977192) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 7453115184498247565320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 8191210135125922136086) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 126453166194790) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 900814490588217388) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520355475536) (lf 7674593206973476683784) (lf 193520355475536) (lf 193520355475536)) (node (lf 3440961) (lf 936853186835775550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 972868785957175334) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1026937269984591896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1026937269984591930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941709) (lf 882793497290637324) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 1035913685262712860) (lf 7969903274725300846660) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 7822338307344378200092) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1026932871938097228) (lf 1712209) (lf 1712209)) (node (lf 140754200477912) (lf 891813891221798932) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10182981044251920580612) (lf 126450682773515) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584834534455804051498) (lf 1117004865827602472) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865689) (lf 720658412878348296) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 972865490777735194) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 85769020735512) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 1026915280154820652) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162274341) (lf 855785093397463048) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457353) (lf 1071975469308297304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 3441023) (lf 972870984980430890) (lf 319495)) (node (lf 10920940892388331913224) (lf 85765799608348) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 1026930672914726976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 828755799320117260) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433739) (lf 109960223064104) (lf 972888577166475338) (lf 1433739)) (node (lf 11879702701) (lf 94561892663336) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 1117009263874359380) (lf 1745107) (lf 1745107)) (node (lf 210014640521278) (lf 936830093333495828) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84023517546404981246148614) (lf 136347495432199) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592303) (lf 819749694074175532) (lf 4362592303) (lf 4362592303)) (node (lf 14967005387) (lf 6493947543058389352456) (lf 14967005387) (lf 14967005387)) (node (lf 3375401) (lf 7674701303260138422298) (lf 3375401) (lf 3375401))) (node (node (lf 88521290514576) (lf 94562295316504) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687899719) (lf 100061330014262) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 855785095276511268) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 792724800862027814) (lf 286739)) (node (lf 8338730055520019054755) (lf 112155286781976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 954863183674900534) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 5534689831825006821388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900799099506311300) (lf 112159246352408) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 26941055082509) (lf 819740897981153308) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 125351439925312) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8781541968785162420236) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 900814492802809900) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 109955995090984) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 972881980969123902) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3326217) (lf 747680008495218710) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 1117009265149542484) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 918828887084367916) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 7010501413119470108680) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 972874287273410608) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3244399) (lf 855775195645329446) (lf 1335443)) (node (lf 30239321546787) (lf 954873077803057176) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614661) (lf 136347495432250) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535475754) (lf 8781316788803793485836) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42333143932933) (lf 85770967187484) (lf 7969876249829001691198) (lf 42333143932933)) (node (lf 1062946280693858444) (lf 918820090991345692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 1117002666804428872) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 936836693356052500) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 100064887128118) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 918844280247222312) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 5534689829625983565832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 7969876227838769135638) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 8412634126500250615852) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 6494019600652427411464) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1071961175657136190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 7010555475006696325162) (lf 10000343173)) (node (lf 26940786663461) (lf 125351037157400) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 125351037157434) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 972865489838211084) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 1116978478555529244) (lf 972885278631592004) (lf 647185)) (node (lf 11745452199) (lf 918820093004709916) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 8486529206778466173004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200232120) (lf 7674701299961603538964) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10537312389) (lf 136347495383051) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 116555346772008) (lf 4362575931) (lf 4362575931)) (node (lf 66526426767385) (lf 828744803935240200) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391773) (lf 7010510430214329516058) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 3892641816) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 100059853570102) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 936849886690279432) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260747) (lf 828753601907441700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 9059893259) (lf 101166881767472) (lf 1368199)) (node (lf 58827831861283) (lf 954848888546983964) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947084) (lf 954875276826345536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753462198448) (lf 8191120057635816423436) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695879) (lf 9060401192) (lf 1071971067906293840) (lf 1695879)) (node (lf 3959873587) (lf 954857684640038952) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 126450951569494) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 6272586621870053474326) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 954873081225707592) (lf 86871553228934) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 7822239236948668891180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060556353690) (lf 7674539163777948139528) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195179) (lf 972862188887408666) (lf 3195179) (lf 3195179))) (node (node (lf 10805805200) (lf 94563771711512) (lf 10805805200) (lf 10805805200)) (node (lf 98531217821735768226848774) (lf 1116992771199598646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 882780300735184904) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 7969885242734605287460) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 891813892429758502) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 126450682773528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 100062672371766) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738601) (lf 6124985642184786214924) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1138699) (lf 125353654517784) (lf 972886383511928902) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 8412535038512355262492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 7822338331533634011208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135255098540210) (lf 8781650055176219508748) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027071633) (lf 94567328989228) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503480342) (lf 125351036928040) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573102740) (lf 720652915320127496) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 855785094336987158) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 126453166162006) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 1035922479140831276) (lf 13624729795) (lf 13624729795)) (node (lf 778319) (lf 738665112659066888) (lf 778319) (lf 778319)) (node (lf 3473723) (lf 108864000491590) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7969885243834116915238) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 109958276907032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 109958276907066) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 891817186803892286) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 85769021030428) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1035937872572366920) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 828753600833699860) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 109960223064122) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1035937872303685672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 828743704423596040) (lf 5973401625) (lf 5973401625)) (node (lf 3277079) (lf 7969930271034297679894) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 85765799510040) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904068) (lf 954857684774584364) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 7453250292487068925960) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 936857584882286662) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 792726999885283370) (lf 11074117765)) (node (lf 57727649128487) (lf 1035953265466703896) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1035953265466703930) (lf 13893214411) (lf 13893214411)) (node (lf 13503516619794991923246) (lf 738667311682322444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 100059182333963) (lf 7969930297422576746566) (lf 647215)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 9150621000632472748108) (lf 14027432137) (lf 14027432137)) (node (lf 1711431637323710524) (lf 7674728321559367811092) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 954848892909928580) (lf 116557292929088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575901) (lf 7114244136) (lf 4362575901) (lf 4362575901)) (node (lf 14564360392) (lf 7453160220494521352200) (lf 14564360392) (lf 14564360392)) (node (lf 3195173) (lf 7010528444612839030810) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 116553870016536) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 100061329965110) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741859012) (lf 7231979435594699227144) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391821) (lf 7010528450110397169700) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 85771235328024) (lf 7969885249331675054128) (lf 22541666230281)) (node (lf 783720904639398026) (lf 85769020833820) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301387) (lf 112157300195392) (lf 121510062301387) (lf 121510062301387)) (node (lf 140753327751344) (lf 792710507210866700) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 7600842271574581133446) (lf 9060565032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 94565113888808) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 9150621013826612281444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3318163) (lf 792721505414152214) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819218590) (lf 819749697295401004) (lf 12819218590) (lf 12819218590)) (node (lf 1810525) (lf 101165808287752) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 90170691747876) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 1116987273641295896) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8486403093894271664182) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941351) (lf 891787499989942280) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277145) (lf 8191327236412815376420) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 828755801064947750) (lf 90117)) (node (lf 12013838499) (lf 954863182198259736) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 8412634131997808754742) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 936823496263729160) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 79791760533807327459983364) (lf 100064886702104) (lf 909831590682116158) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 116555346772032) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 819749699509993516) (lf 3288473609) (lf 3288473609)) (node (lf 12416491669) (lf 954863182198259752) (lf 12416491669) (lf 12416491669)) (node (lf 119311307530437) (lf 96767761621040) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 972865490509299734) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853262856) (lf 112159515033676) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028284) (lf 954857684640153644) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241820701) (lf 972865489569775624) (lf 6241820701) (lf 6241820701)) (node (lf 3178801) (lf 999890387479543846) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3342697) (lf 101166210678822) (lf 1138823)) (node (lf 15369281699) (lf 116553870213144) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 109955995140154) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 7231790286609372577804) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155211) (lf 136348770959384) (lf 111063023288394) (lf 1155211)) (node (lf 130303739125901) (lf 918820090991296540) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 954873077937373256) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 747685509006147604) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 100064886784054) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 112155286831144) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 828739306377019400) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606868) (lf 1117018060974129252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8338874188302428700867) (lf 900814489246040108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376071249) (lf 7010510420318724866056) (lf 6376071249) (lf 6376071249)) (node (lf 3350935) (lf 882809991307231294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 936839988938145830) (lf 1409392645)) (node (lf 127005875298467) (lf 112157300195352) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 112157300195386) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693613) (lf 7010456379322219577356) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 1026906486007955484) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 4228243495) (lf 8486403079600620503068) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8486457149184428113996) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988130267224) (lf 7674638249566820237332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46730922074117) (lf 9328836666) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622839) (lf 1026932871938015272) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 7969660047360073564168) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 855771900465889306) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 85767678558232) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1035922479141011500) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 114359947558992) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3359103) (lf 855777394668585002) (lf 1105927)) (node (lf 57727649128457) (lf 136347495776280) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 918844280247222336) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960177) (lf 8191102043237306908684) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433745) (lf 9060220968) (lf 972886378143219782) (lf 1433745)) (node (lf 35737416572945) (lf 8486529180390187106332) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 1026937270387376212) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 8781541973183208931348) (lf 7449862207) (lf 7449862207))) (node (node (lf 47832447000599) (lf 126450682822667) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244511) (lf 126450951569448) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967087307) (lf 8781325793804024987656) (lf 14967087307) (lf 14967087307)) (node (lf 3260711) (lf 101165405372442) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 136347495235608) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 900819985864589366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8191210127429340741640) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7969786163542802956324) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 7010555472807673069606) (lf 155659)) (node (lf 15235080355) (lf 100062672109592) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 954863182332723254) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 8781623031379431981064) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 110510650499205) (lf 4295163915) (lf 104465953521726) (lf 110510650499205)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 7114244160) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 7969876222341210996748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 94562295316491) (lf 10805715085) (lf 10805715085)) (node (lf 11946721428) (lf 100062672109608) (lf 11946721428) (lf 11946721428)) (node (lf 121510599237781) (lf 855777395541000234) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 10404098780955983101962) (lf 1035944471588290644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 94565114003500) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 6272631650169745866760) (lf 1810589) (lf 1810589)) (node (lf 3326257) (lf 999892586502799402) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204363) (lf 3457387) (lf 7674701309857208188966) (lf 1204363)) (node (lf 15369281669) (lf 7114063896) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 125351036977210) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564976683) (lf 7969660049559096819724) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 819740903416971292) (lf 130854232637544) (lf 1155085)) (node (lf 1062946280693907620) (lf 85769020981276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1026930672914841672) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 855771900063236116) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 1026920779927552054) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 126450682822696) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7674476113383164837896) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 855766399552307222) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 9150485875051465343020) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520355442768) (lf 7969741112153366380552) (lf 193520355442768) (lf 193520355442768)) (node (lf 3473729) (lf 972881983854805054) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 999890383721447462) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1035944469373550616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1035944469373550650) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941677) (lf 891800696545394700) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980976582794) (lf 1035913683047514123) (lf 7969930296323065118788) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 918820091662532636) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 1035940071327055948) (lf 5436465229) (lf 5436465229)) (node (lf 140754200477880) (lf 972878684514615316) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312403) (lf 126453166161978) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455804051482) (lf 116554004594728) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901705) (lf 6124994647185017716744) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 87971265839130) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1116978477548142616) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 1035922479409578028) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280644) (lf 882806691161735176) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162443) (lf 122056528953438) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 3473791) (lf 855785096081817648) (lf 581639)) (node (lf 1400875) (lf 85766202261532) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1035937872303685696) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906513073) (lf 7010528436916257636364) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695883) (lf 112159246352424) (lf 8191327260602071187536) (lf 1695883)) (node (lf 11879686289) (lf 94562295316520) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 1035953265466703958) (lf 14295916739) (lf 14295916739)) (node (lf 210014103650366) (lf 972858890352525332) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84023517546408279781031942) (lf 136348502523968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592287) (lf 819749694476828716) (lf 4362592287) (lf 4362592287)) (node (lf 14966939803) (lf 7010456377123196321800) (lf 14966939803) (lf 14966939803)) (node (lf 3424553) (lf 8191210137324945391642) (lf 3424553) (lf 3424553))) (node (node (lf 10805821596) (lf 900814488306286616) (lf 10805821596) (lf 10805821596)) (node (lf 98530627489893313900199942) (lf 1026920777310011446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 101166076461092) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 8781442903887011250214) (lf 548883)) (node (lf 1351717) (lf 116553870163992) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 9150539923744552026166) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 5682263784414951669772) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 109960357789828) (lf 116557292929048) (lf 972885284000301124) (lf 109960357789828)) (node (lf 33538124849165) (lf 819740898383806492) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1117018059967332416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 7969903243938975268876) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 918828891043889196) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 112155286781992) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217428) (lf 5460866824533992112136) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 10671595675) (lf 125353386082390) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 954857684640202796) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 7453223270889304653832) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 96767761514544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3285391) (lf 882796793409601574) (lf 1597587)) (node (lf 30239724216359) (lf 109956934729752) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 954873077803057210) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535279146) (lf 720658413146783756) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 42334217805837) (lf 85766202163211) (lf 882809987549134910) (lf 42334217805837)) (node (lf 1433647) (lf 954848888547180572) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 972865490375082004) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1116992772475125814) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 954873077803057192) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 720657313366704136) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682645) (lf 85764591550488) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 8486421102795223040044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 828755799051681800) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 891820489096872004) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 7305703380186586021930) (lf 11074084997)) (node (lf 22542605918217) (lf 126450683002904) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 126450683002938) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 87970326315020) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 1116978478823964700) (lf 8781623064364780814404) (lf 253963)) (node (lf 12819226795) (lf 9150503880653881835548) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 1026932872340865100) (lf 114912858317001) (lf 114912858317001)) (node (lf 893021) (lf 7969849205141493235732) (lf 893021) (lf 893021))) (node (node (lf 117108525670533) (lf 136348770959418) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124077) (lf 1117009263874179112) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 7010438362724686807048) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3473693) (lf 8191102050933888303130) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 4295295000) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 900819985864540214) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 972878683709308936) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293515) (lf 7969741127546529169444) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 7674701315354766327856) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 85767678656540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 112155958018112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723101360) (lf 765688909446594572) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433759) (lf 125353386082344) (lf 999917871512141912) (lf 1433759)) (node (lf 1499315) (lf 94563771711528) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 1117019159478976598) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7010456384819777716246) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 954873081494143048) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015575691422) (lf 819749695953223724) (lf 105015575691422) (lf 105015575691422)) (node (lf 122060556288154) (lf 738678308946083848) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244331) (lf 8781650062872800903194) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1026915279751708696) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 7822320307239519846454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 7674737322161552801800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 7969903257133114802212) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 909828290939273254) (lf 1138821)) (node (lf 10773348921001831055364) (lf 7114014744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 1116992771199778870) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 6272559594774731063308) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 106507) (lf 126452897726488) (lf 999907981276201030) (lf 106507)) (node (lf 90673421238059478307602444) (lf 8486322014807327686684) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 8412634141893413404744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 720658413683654676) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 126450682773544) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 6051162634893771505672) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 136348502523990) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 94565114052652) (lf 14161600707) (lf 14161600707)) (node (lf 778271) (lf 8781388844198808289288) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 114361558630480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3359091) (lf 8191246172719034187814) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1117002666804314136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 1117002666804314170) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742821) (lf 7674521151578461880332) (lf 7315742821) (lf 7315742821))) (node (node (lf 112709673787525) (lf 954848891969896476) (lf 7969930293024530235454) (lf 112709673787525)) (node (lf 7449485359) (lf 1116978477548437532) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150620998433449492552) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 7010510426915794632724) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 112155286781963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 109958276907048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 7010429355525432049672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 936831192845123606) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084564) (lf 85766202163224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342723) (lf 8412670155297269645356) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 8191120055436793167880) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 972886381901316166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 855785095679164458) (lf 13221601413)) (node (lf 57727112241161) (lf 125351439925272) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980291) (lf 125351439925306) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 6272640659568023879692) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 100064886702120) (lf 8191291226307494019142) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 954848890023739420) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1117004865827848268) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 7969876226739257507860) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 9060401216) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 136347495612456) (lf 4094009373) (lf 4094009373)) (node (lf 16644776148) (lf 7674521149379438624776) (lf 16644776148) (lf 16644776148)) (node (lf 3227941) (lf 8191120065332397817882) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 5771690008) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1026920777309962294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741858980) (lf 7305766411889671651336) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440973) (lf 7969759141945038684196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 40133852274697) (lf 9060024344) (lf 972874283515314224) (lf 40133852274697)) (node (lf 783720904639398026) (lf 1116978477548240924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 1117004865827602496) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 909828289194442764) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 136347495235591) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1116987273641295912) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1117018059967381604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326211) (lf 101165808402454) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 1035937872303685643) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015575691422) (lf 9150404810258172526636) (lf 105015575691422) (lf 105015575691422)) (node (lf 761941) (lf 855771899257929736) (lf 761941) (lf 761941)) (node (lf 3391789) (lf 792724804620124198) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 100059450884120) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 900819988146356278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 972867686445547556) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7010528451209908797478) (lf 155653)) (node (lf 15235063971) (lf 100061329932312) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8486421108292781178934) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 8781587002582412951560) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 79791760605864921497911300) (lf 9060171800) (lf 936853188446388286) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1117009263874179136) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 94561892663303) (lf 5435957257) (lf 5435957257)) (node (lf 12349489316) (lf 100061329932328) (lf 12349489316) (lf 12349489316)) (node (lf 119311307530389) (lf 104464343015486) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 999887088273571862) (lf 3383707) (lf 3383707))) (node (node (lf 1261056275853246472) (lf 1117004867103031372) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 94563771826220) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241755165) (lf 999887087334047752) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 91270203375654) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1071957877524906022) (lf 1204359)) (node (lf 11611185285) (lf 5771886616) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 112155286831162) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196222757367775272) (lf 7305577262904345001996) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1269899) (lf 85770966990876) (lf 972891881070067792) (lf 1269899)) (node (lf 97318390243469) (lf 954848888547131420) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8412670170690432434248) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 765699907515662356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 900819990092513334) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 116553870213160) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 7010393326728413020168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 7674701301061115166742) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020038606860) (lf 1117018061242564708) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 8412616112101741101100) (lf 1613893) (lf 1613893)) (node (lf 1585318752055656528) (lf 7305658325498614562824) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3375425) (lf 891817190561988670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 8781587019075087368230) (lf 2483134469)) (node (lf 127005875364007) (lf 1117004865827602456) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 1117004865827602490) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315497005) (lf 765699906978791436) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 1026906483658555403) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 900805694495195164) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 954875278302806092) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 7969786154746709934100) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182728842672787832836) (lf 125351036928011) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644513974) (lf 1035940071326973992) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865737) (lf 666607518621007880) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 891800697484918810) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1116987273641639980) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971941) (lf 792708308187611144) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342663) (lf 999917875270238296) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3383707) (lf 7969876238833885413418) (lf 73735)) (node (lf 10920688686960707141640) (lf 774704900767809564) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 42336231399437) (lf 954873077803057216) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 747674510937079820) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695889) (lf 4295294987) (lf 999907975907491910) (lf 1695889)) (node (lf 11215841098488869093392) (lf 1026906484061798428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652382) (lf 7674755343157132083220) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84022336846697872777953286) (lf 7114063883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592315) (lf 1117019159478976552) (lf 4362592315) (lf 4362592315)) (node (lf 14832787611) (lf 720660611901636616) (lf 14832787611) (lf 14832787611)) (node (lf 3309863) (lf 7305766421785276301338) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 819749693805658136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 918834384642506806) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616135) (lf 855758702970912776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 792723701350400036) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 7305703377987562766374) (lf 286731)) (node (lf 12013887651) (lf 4295442456) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8412670160794827784246) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 999873891047030792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 79174032212100) (lf 109960223064088) (lf 1071961177267748926) (lf 79174032212100)) (node (lf 59926403964965) (lf 774704904928591900) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 136347495612480) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 7969885229540465754124) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 94567328645164) (lf 11879456909) (lf 11879456909)) (node (lf 12349374612) (lf 1116992771199516712) (lf 12349374612) (lf 12349374612)) (node (lf 119311307415701) (lf 909831586185822270) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7010510428015306260502) (lf 3260681) (lf 3260681))) (node (node (lf 10404224882845128286218) (lf 1035944469373550603) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 891809493980594224) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7969849215037097885734) (lf 1335435)) (node (lf 1026915284114751620) (lf 136347495432216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 126450682822714) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 85765799510027) (lf 7305793463174249873470) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 1116978477548388380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1035937872303800392) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 891800697082265620) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 7114063912) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 7969624018563054534664) (lf 5973401685) (lf 5973401685)) (node (lf 3195157) (lf 7453367393773962166294) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1117019159478976523) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 7822338316140471222316) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520221225040) (lf 747672311913824264) (lf 193520221225040) (lf 193520221225040)) (node (lf 3506497) (lf 999903581619077182) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 8781650069469870669862) (lf 4630814725)) (node (lf 1035927981531652230) (lf 116555346771992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819656) (lf 116555346772026) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906676941) (lf 909815095054909452) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 1035913685531148316) (lf 936856481612562500) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 8412634117704157593628) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 112157300277324) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315055288) (lf 999900282278887444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670547) (lf 7114014731) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455803985946) (lf 1026937269984591912) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973286937) (lf 6272568599774962565128) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 6272640667264605274138) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 94560953106456) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 9150620983040286703660) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 891813890416492552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195211) (lf 130852622024808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 3506559) (lf 891813893100847152) (lf 1122439)) (node (lf 58827831877675) (lf 900805692213231644) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 109958276907072) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248690353) (lf 7305676342096147333132) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302663) (lf 116557292929064) (lf 972891875701358672) (lf 1302663)) (node (lf 97318457409680) (lf 900814488306286632) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 125351439925334) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 999880488116797460) (lf 2105593) (lf 2105593))) (node (node (lf 100615985488019) (lf 136347495432203) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148527) (lf 7379517379178834346028) (lf 34638576148527) (lf 34638576148527)) (node (lf 14161633435) (lf 7305604282303086018568) (lf 14161633435) (lf 14161633435)) (node (lf 3457321) (lf 8781505947684724785178) (lf 3457321) (lf 3457321))) (node (node (lf 88521290514576) (lf 918828887084204056) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 1035927976698970166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 7674728314962298044424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 7674701308757696561188) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 855785095410728998) (lf 548899)) (node (lf 55528088969251) (lf 5771837464) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166964745) (lf 1026920777310191670) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 720657313635139596) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 109960827576454) (lf 9060401176) (lf 107764488405060) (lf 109960827576454)) (node (lf 90673421238059478307651620) (lf 7379517370382741323804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1117019159478976576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 936825695286984716) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 918828891312324652) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 116553870164008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 972894631594852500) (lf 5534653800828964536328) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 7969786155846221561878) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 126452897726550) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 94563771875372) (lf 14161584323) (lf 14161584323)) (node (lf 778327) (lf 7674584199774221926408) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 104465953980478) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3309935) (lf 7453376409769309945894) (lf 1597603)) (node (lf 56628540153895) (lf 1026930672914726936) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 109956934729786) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355929156955920744490) (lf 6272568601973985820684) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 85771235622940) (lf 7969885257028256448574) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 85767678853148) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1026930673317609544) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 87970863185940) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 4295442443) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 109956934729768) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 6124985639985762959368) (lf 5973401673) (lf 5973401673)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 774704900767711256) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 918828889097732140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7010528434717234380808) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 972885282389688388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 7453277332776530870314) (lf 13221568645)) (node (lf 57727112241189) (lf 7114244120) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 7114244154) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 7010501415318493364236) (lf 7449960551) (lf 7449960551))) (node (node (lf 385035) (lf 94567328481320) (lf 7969903275824812474438) (lf 385035)) (node (lf 16040452267) (lf 954848888681562140) (lf 16040452267) (lf 16040452267)) (node (lf 14027448525) (lf 9150611993433217990732) (lf 14027448525) (lf 14027448525)) (node (lf 892989) (lf 7305793440084505690132) (lf 892989) (lf 892989))) (node (node (lf 14295474325) (lf 109960223064128) (lf 14295474325) (lf 14295474325)) (node (lf 4094124061) (lf 125351037157416) (lf 4094124061) (lf 4094124061)) (node (lf 136903762026697) (lf 7231799291609604079624) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 6494019610548032061466) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 109955994943512) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 918834384642457654) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 999900281473581064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 747687705076613156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 136348770959367) (lf 855780693203468336) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1026906483658653724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 1026932871938015296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153052362329948336) (lf 7010555458514021908492) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1695903) (lf 126452897726504) (lf 1071975465952804952) (lf 1695903)) (node (lf 1466531) (lf 1026915279751708712) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 136347495776342) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 8191048005539336503318) (lf 3252619) (lf 3252619))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819284142) (lf 8412535047308448284716) (lf 12819284142) (lf 12819284142)) (node (lf 120960373571738) (lf 747685508200841224) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260715) (lf 747687708834709540) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1035922479140667416) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 900819986804178998) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 7969885227341442498568) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7969930278730879074340) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 936849888703545382) (lf 1204357)) (node (lf 10773348923201055662084) (lf 136347495383064) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 6493920523659648335884) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 221195) (lf 126450682494987) (lf 108864000032838) (lf 221195)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 8486421118188385828936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958565) (lf 828744804740546580) (lf 958565) (lf 958565))) (node (node (lf 7674638256168252833928) (lf 100059450884107) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 7114014760) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 6124949611188743929864) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1116987273641459756) (lf 15235342531) (lf 15235342531)) (node (lf 6376054863) (lf 6272640657369000624136) (lf 6376054863) (lf 6376054863)) (node (lf 3522875) (lf 118759605141592) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 8781559997477323096102) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 954875276826345496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013061) (lf 954875276826345530) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742797) (lf 8781325796003048243212) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479126669) (lf 954848892238331932) (lf 936853183077679166) (lf 112710479126669)) (node (lf 3154468903) (lf 7527172387765978988572) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1117002666804592712) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543863466164312) (lf 7305658332095684329492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 112159514787898) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1117002666804314152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 7305577260705321746440) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 972859989864153110) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084556) (lf 900805692213133336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 954857686116761644) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 108862389420102) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 972878685991010346) (lf 11074183301)) (node (lf 26940786647049) (lf 1117018059967332376) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 1117018059967332410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 6494001588452941152268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187979) (lf 9060171816) (lf 936857581124190278) (lf 1187979)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1026937269984608340) (lf 14027432081) (lf 14027432081)) (node (lf 2105565) (lf 7674737328758622568468) (lf 2105565) (lf 2105565))) (node (node (lf 30238247673875) (lf 5771886603) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 1035953265466703912) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 7969669054559328321544) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162407) (lf 765696606027989018) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 125351036780568) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1035927976698921014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 7453340364479616499720) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457357) (lf 765702103586127908) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926016521) (lf 9328459800) (lf 1071953475720249392) (lf 40134926016521)) (node (lf 95669055742090) (lf 6715389547731715719196) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082829) (lf 116554004594752) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 972878683977744396) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 136348502523944) (lf 1140957193) (lf 1140957193)) (node (lf 12416606373) (lf 100059450884136) (lf 12416606373) (lf 12416606373)) (node (lf 102762974708232082422267924) (lf 666609718516678668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3350935) (lf 855771900197453846) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 1117002667811340360) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015575691422) (lf 94562295431212) (lf 105015575691422) (lf 105015575691422)) (node (lf 761933) (lf 882793497022201864) (lf 761933) (lf 761933)) (node (lf 3440941) (lf 101166211137574) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 100059853537304) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 9150485880549023481910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 7969903241739952013320) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 8781623046772594769956) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 8191120071929467584550) (lf 286725)) (node (lf 11476983971) (lf 1026920777309929496) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 918834386655871030) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 8191327221019652587528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 79791760605869319544422404) (lf 9328607256) (lf 972881985465417790) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 125351037157440) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 855760901994168332) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 94561892663307) (lf 5436219409) (lf 5436219409)) (node (lf 12349489300) (lf 1026920777309929512) (lf 12349489300) (lf 12349489300)) (node (lf 117112149942421) (lf 118757994176600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 87970997403670) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 116557292945492) (lf 1269787) (lf 1269787)) (node (lf 175926223011888) (lf 1026915279751823404) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810645) (lf 87970057879560) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 792727003643379754) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3391851) (lf 7305766428382346068006) (lf 1335431)) (node (lf 15369347237) (lf 125351036977176) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 116553870213178) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757233557544) (lf 7453151215494289850380) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1400971) (lf 85771235426332) (lf 114361558171728) (lf 1400971)) (node (lf 130304007577741) (lf 85767678803996) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 8486457146985404858440) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 792721505279934484) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 954863185621057590) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 5771886632) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7969849206241004863510) (lf 3293455) (lf 3293455))) (node (node (lf 10478164998020038557708) (lf 126450951569419) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55531042021443) (lf 8486403088396713525292) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520355475544) (lf 7453232278088559411208) (lf 193520355475544) (lf 193520355475544)) (node (lf 3408193) (lf 909831589071503422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 8191327237512327004198) (lf 4630618117)) (node (lf 819750800901554310) (lf 116554004594712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7969930299079227113608) (lf 116554004594746) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941733) (lf 855771899526365196) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 891820485338775620) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9150485866255372320796) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9150539935839179931724) (lf 16040845519) (lf 16040845519)) (node (lf 141303956054201) (lf 792714905257377812) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980732527781374738436) (lf 125353654517818) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 112157300195368) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 5682272789415183171592) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 936836693758705690) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1035913683047514136) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 8486529189186280128556) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 8781442887394336833544) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424585) (lf 118757994070104) (lf 3424585) (lf 3424585)))) (node (node (node (lf 188423) (lf 3408255) (lf 909820590197129258) (lf 188423)) (node (lf 10920940892388331929636) (lf 819740897712603164) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162629) (lf 109956934729792) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936113) (lf 6494019602851450667020) (lf 17248936113) (lf 17248936113))) (node (node (lf 1302667) (lf 9328656424) (lf 8781650087062056714310) (lf 1302667)) (node (lf 11215908654132681310224) (lf 819749693805658152) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704933395) (lf 9150621005030519259220) (lf 5704933395) (lf 5704933395)) (node (lf 210014640652350) (lf 7969930269934786052116) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517438318590189256710) (lf 9329000512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592311) (lf 136347495776296) (lf 4362592311) (lf 4362592311)) (node (lf 14832722075) (lf 6272586614173472079880) (lf 14832722075) (lf 14832722075)) (node (lf 3326247) (lf 7453340374375221149722) (lf 3326247) (lf 3326247))) (node (node (lf 88521290514576) (lf 94561892663320) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 954863182198341686) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 8781505937789120135176) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 8781442902787499622436) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7969786164642314584102) (lf 548875)) (node (lf 15235113123) (lf 109955995090968) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 8486457137089800208438) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 1071931485487693832) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900799099506311300) (lf 109960491499544) (lf 891820490707484740) (lf 900799099506311300)) (node (lf 59926403964941) (lf 9150359765465805717532) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 1035953265466703936) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 4295442472) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 936853183950094398) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 7969741119849947774998) (lf 3293449) (lf 3293449))) (node (node (lf 10404224882845061103626) (lf 1035944471856726100) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 900814488306450476) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 828752500516749320) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 936845490254381104) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3539307) (lf 8191210143922015158310) (lf 1597579)) (node (lf 1368103) (lf 918844280247222296) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7114063930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13355938164705535475786) (lf 666609717644263436) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42333143965709) (lf 85771235573788) (lf 7674728344649111994430) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 900805692213428252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 109958277021768) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 909815095591780372) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 1035927979182309430) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 136347495432232) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 630578721601978376) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 918828887755554860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 8781397851398063046664) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 104464342908990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 1071947978162110502) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1117009263874179096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211803272) (lf 1117009263874179130) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906676909) (lf 936836692819181580) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 85769020735499) (lf 8191327254005001420868) (lf 253969)) (node (lf 16040468655) (lf 8486421093999130017820) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 1117004865827684428) (lf 5436448785) (lf 5436448785)) (node (lf 136905708208312) (lf 101165002719252) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14295408787) (lf 9329000506) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 1035944469373550632) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901657) (lf 6493929528659879837704) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 828753601236353050) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 100059182333976) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1116987273641803820) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 909828288926007304) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244363) (lf 6494001601647080685604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 3539327) (lf 972878686393663536) (lf 1237127)) (node (lf 58827831894059) (lf 918820090991149084) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344237589254090412032012) (lf 1117002666804314176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462198480) (lf 7969759128750899150860) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1433735) (lf 116557561364520) (lf 999913473465630800) (lf 1433735)) (node (lf 1466419) (lf 918828887084204072) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1117018059967332438) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 720660612841160726) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 136348770959424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341815) (lf 7527091331768779194412) (lf 4228341815) (lf 4228341815)) (node (lf 122060556353738) (lf 7453178234893030866952) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522857) (lf 8191246166121964421146) (lf 3522857) (lf 3522857))) (node (node (lf 10805821584) (lf 954857684640038936) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821732469624815622) (lf 100062672191542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 7969876220142187741192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 7969849213937586257956) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 125351036928024) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 1035927976699150390) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 6051198665889813790732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 109960827576452) (lf 125353386082328) (lf 936857586492899398) (lf 109960827576452)) (node (lf 90673421238059478307651596) (lf 7822239228152575868956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 136347495776320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 972854492306014220) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1035922479140667403) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 5771837480) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 5682227753418909384712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 792716004769005590) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 126450683002891) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 1026915279751872556) (lf 15235326147) (lf 15235326147)) (node (lf 6376054815) (lf 7969732104954111623176) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 107764488863812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7674737338654227218470) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1035937872303685656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 1026930672914726970) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355938164155175485482) (lf 7231799293808627335180) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000833945388945089052676) (lf 900805696441352220) (lf 8191246185913173721150) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1026906483658850332) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 9150611991234194735176) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 6494001592850987663380) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 9328656442) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1026930672914726952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 6493920521460625080328) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 7674755344256643710998) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 819740897712504856) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 9150503889449974857772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 7305676339897124077576) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 107762877792324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 7969786166841337839658) (lf 10000375941)) (node (lf 26940786663433) (lf 136347495612440) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 136347495612474) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 7969732107153134878732) (lf 7449960527) (lf 7449960527))) (node (node (lf 647199) (lf 100064618266664) (lf 8781560015069509140550) (lf 647199)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 1035940071595622476) (lf 14027448521) (lf 14027448521)) (node (lf 761917) (lf 7453367392674450538516) (lf 761917) (lf 761917))) (node (node (lf 14295408773) (lf 112159246352448) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 126450683002920) (lf 4362575917) (lf 4362575917)) (node (lf 136354006204616) (lf 7305586267904576503816) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 828755800259641370) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 112155286634520) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 954863182198292534) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 101164197412872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375437) (lf 8781397866791225835556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852209157) (lf 85770966892568) (lf 7674737344151785357360) (lf 40133852209157)) (node (lf 90068884532267569981440010) (lf 1035913683047612444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1035940071326974016) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753461969072) (lf 7969786150348663422988) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695919) (lf 126450682626059) (lf 1071978764487688286) (lf 1695919)) (node (lf 1466515) (lf 1035922479140667432) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 1035953265735155812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 747685509140365334) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 109960491614280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819284126) (lf 8486322023603420708908) (lf 12819284126) (lf 12819284126)) (node (lf 122059885199514) (lf 792721504474628104) (lf 122059885199514) (lf 122059885199514)) (node (lf 3309867) (lf 972867690203643940) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 94565113888792) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 8412616117599299239990) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 936838889426518052) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 972878685722574886) (lf 1335429)) (node (lf 11611185315) (lf 109955995140120) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 1026920777712959542) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 828743704692031500) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 352267) (lf 9329000472) (lf 1071965575314260038) (lf 352267)) (node (lf 97318390292621) (lf 85766202408988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 918844282260521032) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 7010438369321756573716) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 100064886734902) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 136347495383080) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 1035953267681312868) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161633475) (lf 7527172396562072010796) (lf 14161633475) (lf 14161633475)) (node (lf 14966964382) (lf 6494001586253917896712) (lf 14966964382) (lf 14966964382)) (node (lf 3244351) (lf 122058140024926) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 7969930279830390702118) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 112155958018072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 112155958018106) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 6272586616372495335436) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 85770967367708) (lf 8191327250706466537534) (lf 112710479093893)) (node (lf 4228243499) (lf 7822320292945868685340) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 954875276960628812) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 7969741118750436147220) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15944596496403) (lf 116557561364538) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 954875276826345512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 7453151213295266594824) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 747685509408800794) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 918820090991050776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 9150539918246993887276) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7010555456314998652936) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 972888580924571722) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 101166479114282) (lf 13221666949)) (node (lf 57727649128485) (lf 126450951569432) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1117019159478976570) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 828753600296828940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 3892641803) (lf 8781587036667273412678) (lf 1187975)) (node (lf 35737416622121) (lf 1026906483659030556) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027399313) (lf 1035944469373567060) (lf 14027399313) (lf 14027399313)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 125351036977163) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 125351439925288) (lf 35738356244535) (lf 35738356244535)) (node (lf 16644776136) (lf 8191029983444245594120) (lf 16644776136) (lf 16644776136)) (node (lf 3211559) (lf 8781415875692177211418) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 126450682626072) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 100062672142390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 7674701293364533772296) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539277) (lf 828759099465662500) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40134926082057) (lf 94567328481304) (lf 882809992917844030) (lf 40134926082057)) (node (lf 94569476931722) (lf 774704901707366428) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871749) (lf 1026937269984591936) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 101164465848332) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 136348770959400) (lf 3288473613) (lf 3288473613)) (node (lf 12416606357) (lf 100059853537320) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726246480931749908) (lf 87970326421516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3449251) (lf 891800697216483350) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 1035940073541779532) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356260913) (lf 900814488306401324) (lf 35738356260913) (lf 35738356260913)) (node (lf 761885) (lf 891800696276959240) (lf 761885) (lf 761885)) (node (lf 3457325) (lf 891803996422455334) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 900819985864507416) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 7822338321638029361206) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846534) (lf 7969930263337716285448) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 1071946878650482724) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91a938c70b0fc91bd603286f4a4df1c7c06d526da38a08e2935c1550a2d20f642c883d0d1549a61b28afca4cf0d9c5ec526580ca094c01f8080a4c71c2c3c35261891213828fdc0650082108c04151b581e603b48da51d380ca47ec3fd8765046e004400391d2a3f70194387873b23f547c68f8823ca4bf0dbc49a51dd802e036c8ee86f08eef1fec3bb51df814e477a92ec2cf0cbd494e10092528f6f21043db47c58f461f1292dc7fb0e991c8639080daa4b30b3c3375237814e48da92bd23d070d495608682eca4a7029c14e827ea4a3281c1b78a16a3d307fc8f4524f8e161c5a139c34704e548be038922e8edb027c1394267a456099c3b6884aa4571a6c915524d86ae0b841c3524b85960bb2924c351248f0d941c0524590ce1e5e42c8796a3cb076c8f2524380da014488a522780da489a920c7e70f461c7238dc7770ff61c6a91fc10d054a0bb28ffc0a3021a0a948ff523d908e1ea291dc11703dd48e6109830aa46f081c1688280a46b0b2c12352338d7e48c636c884510b2215a3b6c8390ed91c0638087eca45f0b2c8da522da2da169a915c6a30d7d468e8fa87728f2b48743ca88652345211e42488468e4f1c9c06d52298fea201c43647e990b21fa2913c11323f14896617836f06ca2fba8c7c381231e1e52911c6ad0b2a1ba2910c1db06f9487e305911ea43b0bc41b7834aa43708b4185472d8e5a214c384521983b60de23aec1090eb946e607080e72371471e03781df238d485e08881e6a42b07e42f5823e8ec321043b0470b90821c2a905c06904ae482a8ebc1d523ae038c0f7408d82120232909c06701b647cc0b5521190ca1e52907c11903dd483607a837c8f0b07540f747158e2a1e14172520b807a0202904c8530e291e0e3c182e4a40f218c37451238d36467c431c6d92246218a8ffc05901891dc64298770a3e347c43b051ed80d247fa3aec0a3009e031237ec04f00a206fa37cc7c501b61bf439446ef8eba1d9437786f90e0e1f0c8f647bf8e46036a37ac0db0e3e1c8c37786f50e0e1efc8f6d1ed0109481606d83ed0e46480e42087bea4031d943fd87c2a3ff07e411c51fd871e14841f951fb810200140b2478590a61e128fcc051011947de25a80f8a3df47bc06d51f590821cda8f9c73723e3210439151ef8e4a45540b247898df21e228f6c00907d91cce4288732a3d702048ddc0db23761c1a8f4c2d700e20c7c123474b90661d2a8f3c2d306f1479616b8378a39f473c3ae51e3838a05928f0c8510eb91d1e4298746a35f03848d751df84020a023ddc8510f7547764298720a3b707548ecc2cd06f1475e0ea8378a3ab04a40b747398e7220cc3b151d382ca02048e8c733239f214438351cd90a61cb28e1c0a72385472e37c8764a393219c413c859104d471e190816ea38b1d9406d86f90e4d470e169827ca3830c841ba51bf8882024a8dec1f9046d1e0e06d87832377214438f51b980ae03128dbc0e101c60df28dac1ff048d024e0368092a3670d0c36551b180e20b5c0ff8248a35f038c1bc512f80aa44ba88ac11101190dde351911486eb0ddc0798374a35b03d41bc51ab878e1e4e2c685108e071c0c3c951a98412082c34c51a78aaa1b22380c701109946962bf85a6a3471e941c151a1817a1272382c8430e0a218c8cfc6a30dd145d68ba8794a33b0bcc183518383c6461c1bc45a98db216a48c188568d9b1adc366519b8d6e1bb4366c3430d99466640287010f5a0e0a8cbc0f706f1465643187050ffa169a8c9c6ed0d9146461018036a31f1c143d2518d8f4a1c144319188a317080402c822ca3131abc374478d8f4a21943c6518781ee167a8c2c7e9230721643ff5181899219ba360c69b0d8145fe2c486e0a2fb058c18b517b8b2245e632486e0907f20fc34547eb90921faa8bbc1850e831c043a0517590ca210a8b9c11705d91bfe37f8791062d1fc643287f08b831a6401880330b8145c610782d504f509e61698278a2df0b4413d516d908e2124400516b8bb21b7c28851698d5e0d9c18a51678d3e14bc27284f8a2cb007401983dca2c701b4089808ca2c32cfc66386191981457e8af8dff081e37d28afd1591c06104c6f9515d85ca1d744288782a2b7039407a81e8a2b310942068df8811f01b4088808e8003002400280010946103428f83eb02ce455e3e0915590661ce28a9c0eb01e200da8a8c69d0ba6081636c880f1092216a101c203040a1a628a7c073097a0fe28a6c06d0232110c047514b8cde19e41679149898e03e28a3c6b50d9d4516088914383a607a28a0c111227f01b4046513d822201b4220808ea27704a40ac41f181be03b40f641eb83e203840f551398ca21b8289bc0f303d944d60368113012144ce0eb81e8a26312dc039843107220fea897c06d022a10fc047512d896e10e41fc512b8db20e0442b88590f4d44a61158223006d449e354854f0d8144962c886e0a247219442a512185aa09f288fc69b0d7e173488ec845101b2164406511b8db21dfc41c885ca2331a5c0a88306a22f17ec87f51158d7e444e37391119086443e4328862a21b1a6c353853d0d81442e349868f0c0a17fc16c8246a2131a6c30e854b0d85441e34d86a90d81441627584ed006d440e178835f22030d441a450ff840e0b4412750fd8a6e152c63350fb991a14d463750f9846a099a35ec69b0d79) (ReplayFast.packedGroup 6 0xe741cd8698a647473c11c5321a3f20f7297ac1b525e94c7e25b83faa59310dc1ff42a7854e4b2298ec2cd22e54c6e8e78236a403480411d531985e60c1298bc43b01214c5616682eca62700ec20e84692623020c987d24f016d4c3632486670dc14c2e3c68380a613007489f5307803644fa982c2cf05d94abe03792aea60719b433586e0a6030b043df52ff81ee138297ec58d0dc14bee1a381c703114be617692f78c960aba97ac66d0dc145260f19148a5e705640968304a5e30e2c1f552efa3f20f82199c5810db10cb6199832d0d314bb615b85e70cb1452616d9148a40348041f852eb89860fe2974c469016d4b9e2c68512a5cb12dc1fc52e38f4e0e02970c2fd0d311bde0b391550ded4b7e25b84e08917043c0db848b018d4b7601a83dea2bb1f2c39487070f8a457296dc20304594576042800907d5188e15b85e722ba08e21f7c2390ebe1d9c3da87c510460edc1f785310c454b66290816aa5af13dc0a352d58722100213ac287007609d2969c5e308014b463858084a59f014c89f52cd87160fb2965c4b708014b2624680c8a58f1ebc36c52c185b6131407c529f83aa079a941c4d90cf14a0621c92a6a4eb08142e8526f82660c1a936c30f06e548560878489019109d613a9281010147f636c87af070547e61cb83950d3147c60e487caa2b3129c26850fd85b60dea87dc6ed0da12196028913e90c3216c40285a490bf0464270433f86064b0219bc3370d220cfa42ec23d24020fb2391c0710e452166034926c90af01a48f846f989521be2377c06b0ddd09ce04f827290a7028493a485180d64852424c4ab23f9210687e90fa907f01cc94f483981364a0a41bc42722b10216032808481030194040408780ca021a041c0650105022603280888b9f1a742e745d18d3a17420c4c09d031108de03482368173026c05c4275813e09d20c5c09d0315063e04e818e87df01ac1f743ed80d60fb205ac09b01691156050845487d701ac1f543f380d60fca1f8c06b07e1063604e818c847701a411d423f80d208fa11cc069047108f6034823c82d7019c0b5416780ce059a0b4c06702d10596033816488a7028422940b7813602da27ec69f09f9140634f850089ff1a7c27f44fb8d3e13ea13bc09f04ed115e05084568d7f1a6c35f46c38d361b0a27cc69f09f1174e34e85d28b971a742e545cd8d3a173241ac06f23f120ce424883e9037212440d47f390921fca3e3c8490f8d1e4642487908ed721243b5473f90921cfa407c849101d207e42c88568fb321643ec477b90b21dea3a8c8590ea11bce42086f2900f210440f475b90821d6a397c8410e5d1f2e428926e8f6321443e547af8f621eba3cec7b10f391e063d887808edf1ec43b747578f621d5a3a1c7b10e85201640388048feb201c3fa47ed900e1fb23aac8070ea920ae41c882a903b20e440e47dd90721f723e4c8390f91204641c88108d172194345482590ca209240bc865102d1e8e3d1883690471e8c41147e78f461f9a3dcc7a30f711fee3fd883490431fec41047f990661fe2378c8530de11ed642987b48eb3214c3ac46d990c21b6242dc85f0db1215e42b86d890ab215436c483b90ba1b6237dc85b0db11a2e41d868a802f1bec00b46f78dee005a379c6f3002d1bc63788016a58b0d1c0e382bf06e146f603491bca3c7049403391e2a46b01c491a51a78d6a469a8b8c0a722e145be053916e84f3029c13c512d80e644b2066c0a30199032605180c8a22f01c488b424780e2091a22ec0a908b9093e038824e849701c4125424980e20922126c07104990a06053828084f7029c13d427d814e09f213fc0a704fd0fee03983fa82eb01bc0ba417780de05da04ac06d0129031e05180c6818b028c06240cb8146032a0b9c06f02e505c60378170812301b40484199814a06621fec07307f90ffe03983fe87f301cc1fc52c38d6a464a8a7c399229d44d60299134a27b015489e50ff80e243fa88ac06f22294b0669f819d1a514afe0e991d580de47523bfc8390efd482e081920aa57b042c0f7416f80de074c0b74eaf8ca20aaa726ce4d033a3aba39bc06f03a61cda88ac04f2229496e0d881ea880301cc20047a18ff61e823b2d25b0ec91f563d187d4a5771364249474590a21d1295cc09b01fe0a4402280b4a56f00cc1f152b5825600da959c07103a60c940b752b18a260f8a957c1d301f14ab60ff822ca557103c9025121814e4482954c2d50cbd4a9e036805301214a9608881ee8e4b074c0f740db8e4a036a046c04f00da0232951c05322814a860299162a4d349a457f529f823612dc07c529d823649fe25c80f8a4e72a441b38a9e8e6f05bc00e9114812f015404b472380ca036c032872310821cdc93981648fc31eec383471f81b61f8438f46f980ca028437c927ea5371d1c3de5275871e49d21bbc69b06ed47c68f880daa37b0af48de52998f7a1f3642987cca52f029c16480f8a52b019406d871f10a21c1c042800724d94a4e17580f8a523045c0f4528f81ca07ba8f9c0db23e6059a946c33106f94a2e086928980e20b2c07c5287899219e28e9c31123a54a162e1822ca50700ec05c52818e161dca93fc4a100ca0e3c20883eca4fb49f406d47e190a21f84268527d8e461c2c04247298e52036a93dc50d0ab149e62868560a4ef038407982eca4eb18b422b5273861e)) (q (ReplayFast.packedGroup 6 0x2a941ac8c26930316c42e6497b89ca14b427d4817902e202a4b1c595232a488a465c80510d920b63f588688fb31bb43654467825606621f2c46711964dd41f2896310590f963ec83e512c7258c3aa897a87cb258c1f2898d0d3e26043ec885a93030f944c686d513021d5c40484671196265c2ca852d234926064b1897b88ce4efc46543e592c6119c465809d013625ec36a83e50a56265c2ca91a5034a20be3a887fe87cb25ec1f2858d277a26021f2c3e5105e26824bdc9630fb2216c050809f0cfa4e424b1c4670afe232a1f2c3e50c8e0f3448bc51111ef1a4c2ec482f8c76269a3edc7ff0b4d11ce27491aa88cf162c23389ad08e620bc9e744738b16119c4d686ed0dc218e4325864726ce245c4d0882b27861a7441d446f86a24dda1f2c467135a1bb44bd83e52732161c4c643e587ca1f7c48b43e588de0f94239898c87cb4f0c1f2813d12f64f043ed83ad0dc2191c4d047df8c961b82239c4e90a2111be23787df131a0f942878473122e19449e8489d901e20a23efc46f08e6245c32893d312f511ce1f2846f08e626349e093c312f60e941f2813d0fb71a7c2bd853f0faf4e8c280447387a61f5c4d0869d0c86055446589630afe4eac9b5446f87ca260423784730b0a4e8223fc6470cf111ce1d2809b014226041f2846f277a11cc3ef875708fd1f5e1ad93a088ff258c9b593a088df26041f283a5027a25ec050809b131a16049dc87db0fd6227428043e5a6f211bc23f93d50c8e19441edc3db00420f92248c647279d11fe4bd9379131a4e6423f83ad1342191c9e8447f92f64de44c6846f0a7e4e6423389ad0136027c745906505464f3a237c97b26f2263429f857b2732119c4d680a10136245c9eb89a1075a190c23f90c91d164f3c050809b090626044d384cd08de1f5c9b7447fa7ae25ec9bc898d0a7e028404d88f727aa01841f2847f09223a4a47bd3d7134225ec9bc898d122e14fc47b80a10136395c7f9805b09020f929ebc64727ab25ec9bc898d27a74e649e8c467135a4f3e37686e0a79b043c06453cb80b612049e4c39307b94f1e364868d0bb54f1634a85dea7471fb442d53818c8e4e0244ec54711394e662bc80a1013614fc2c588cb0b12260426683a908de1f6c3f58501028222729c0c5d90d1a1b229bcc58709d2144a233c467108a4e8a4a4c63b26dd119e23386d50f2e027404f938112c5119e3cb880d08ce26849cc809d013e4de49e286d70afa15ec4c0898d09d2145c1d283c7129225ec1a786170d0e172a9e2c69b0fb2207a9bcc69b0af24de440f53b78fd220342e5868509f14e3e32386e0a71b13a428b538192924dde1b2834c8fb3258c1a8894888e3089c1854467a746211441387d927324edc4c6938d26ee26049de83a50af6191c050809b08e217642d78466a6ef4e341d293a3108a4e643ec93b7131a15ec3238541109a20142c4938f2786245c9bb80c327014f0e1a98948a71f4e8c42293990fb24edc4c6857b0d36207c9c78917278318fc4d3538fa746211404e93990fb24edc4c685890af6191c42688050fd21e5c3a8809f2782232c061938f27054f062bd93bf813a026c0d2538d81424e8c422809d27321f649db898d0af6150441387e90f2e027c27c86850d12269c31a86d527194ef631e89a6a777089c2ed53b78142026c9db84e90b0e145c1d283cd07a625ec4c093b9899a11ba9dbc5790afa260427483d30a2d4e8e35193a30d814ed62ca85370b4d4ece41d882b0c694ec634985db0bb201841ca83dca75b20943bc5399a7324eb42bd898ca75b05549d688caa75f0f4c2ef53ad8afe4e629d5c75510b54ea62dc85d88faf20943eb53a78fd216549d2c7ff0b494e669cc93a38a9e22728b5c3cd22d54e860aa88caa73f16ec01b539da45a1b029cdc4e90b0e14429ccc89d132e1654916910ca72f1fb49cac84d0d814e4e3f584fa88cf028404f8467272318d44d3538f8d124e361a78948a7171a8c3605389876a1f8e3da87e2a70f054c28b53858b7616e401b536b8afe4daa9c1c54109f20e949c0c49d099216b29bfc4e90add4a4e1749292a6fb48f41c1537b82aa0c2a9b3c63926cd4de62c5937791964dd61ac8962a46348c435e53738aaa464a9b8c20104f54dbe050809f26c920be31c80a10136027c36b857d130219443268917134e26842d98635105e1e0414c88f7842e23da9b6c84710514dae04e809b06b206929b4c8470d814d9e050809f0c8e26844d393658b6618d2910c2d324414d8e03487c32406472c3df800d04714d86051810b01f14d762c485749ed70e4421983f89deb016c0634ef39de607149ae4ef39dea3bcc0e68f6a9deb072c0e381cf1de94d7e08c81eca6bb07240e38f28a6b70fb43f08084a4ff075c08c927ea6b3019c290884922ae05aa9abc0410206098c2118084a6ab010420583ed0fc2020a9a9c04f018d4d460ec813103314d3e328849aa69b179432c534b826e06629a4c1d902ed4d1e0e5831102c909d60818257057a07e413a5345825607440d48198a68708b417a8306a5d70e4497553418202011c23480b8a67f066409c856ea67b198c370533b822e1c9299cc44301294cde28e816aa64f10dc0b9932725c94cd60f1859ea66700fc0425331806604b40978401265f17c42fb8698a65b028c0df532b81e607ba994c58f0dc14c9e18e8329264b) (q (ReplayFast.packedGroup 6 0x14b429f8974a96f09441298dc2a4c7498c17248899e3e2222a5ac0711f0140ee81d85390a9a25d281dc88d0a6a2252444c889207603b406f81ef1f89528612d90f2a07740eca5054378f6a0eca81dd4370a3e2224a5a817d10f601c4039903b04b64392a5ac07300de01b47038d5f0a3e37daa1bd43701da037c03694b383de3612a1bd437294303b406f806f03de3c12a1bc88901da037c0f7889502fa3f1287bc59f1ba9439e037904100da35e2820cea902f23bea7c1c23f0e7205aa464d12511913c7e07880ed0b3d3b3607880df0c921382496c0ed11c7037c0f7488981e203b406f859f111207bc03790f71e092226376888901da03c42cf8f8300e652d484d892d2082439c3308ecd2942238a766c06d01da037c03781e90dc206cc6ea8f1f02f23b32496c0ed01e2167c037892d286e265287bc0ed01be07bca50834329353e0e07680df00e207bc7c1504da1ce412c81d85e52099439e87b90e50bce439a87bc5e90bd643da820c07300e243bc86d85e92081426e35a87d8a11301cc84d4889a96652d444080f101de03b4444837b06ce167c84454b581de03b4038806f06f20cdaa59c52b0d8e52cc1a18880a96722241b3918910da20142d285790afa1b84a58c649112152be1b39189295b0e04a55c7af10dd52a61288dc4a94f0c447d754a5890a1b82a51cd7504b235da7bdc25b04c63deaa50c07100da3e0c6c2825b1f95527e2c586e0a82f01c403694169a6f3b1c69b825b1d6d52760398f98a93721ec478816311ad526612b82531fbd4f163278227278a0c12a4bc07100de0bcc19e549580e601c4a24c5b70c0941b6039806d1b9a095c83648e391c623c407880ef01da1b2c35b88d706f6167c1b39448a92744fca48c01f048d523e38687c108220fac0048082a91b0adc9b1548b856e2162377c6ef047152263c68382a90f1a4c34b8210a90b0e2c20383eaa90707d4a40c2c504714b4696887e4a8d7013ca3551bf80aa46faa3fc4a108c2114c1d9947d8f6e1f3aa3dc4c507f551e67c982571f094a3e07a928ea51b0b5c946471b81ca038c32f4719a352091a0c4c347050e1c640c4800500221c6a38cc74d0e961ddc38c8273000e02d238dc2b50e3551de0e2812502d551d603381cd0e4d51ce1d08698a8e30af411f467780be0f7c1f1850d089919ce33986db0ced51be0d68466a8db072c0b5546b82120242a34d37d0d85519e0378171005603e2a32c071049200b407c546393ca02cc4db5461908a20342e5545f8d4a1af2965c44b2596113aa2ec051012546ae2aa91aaa8b70eb4a2cc5b30b95515e0ea9366a8ab0eb49db44f58d0a13d42e847dd86b61f72a29c5b70bb14f262ed85d900c24f223eec645016611d641d87dd08e9514617b814f0615513e32880c3055951361df83d1006d4ade00e92b6a8970d9c9e154498b2a4222a23cda1202e102c80c54458caa17baa21d003203618b48125323a6460212a20c69b0a9615fc9b4543fa0be39fc1439070a87b058c71b53ef8af61a7c9f74f2f8bb61a541824e3b815202942c585729c6f3cbc71d84611c6d3cbe23184651e5d50ee35a86caa8730e3c8ee543782c63c7aa1ac0e9286700b4123543181d6039c05480a50d1e167c2bb542f8d2e0c1aa16d36f0b4d50ae07480e706f94fbe178836f27dd50a63f684f8a84f164424c49838c8a260aa12c81f2847211436149198c7a2462a10c0a3014e501e3279406a83f39147a183471ddd507605180a50b1e05540df530781ba4c1a777c0a51dde3d0a9b4d3690df539d614582851ce9503607580e7015202942cf85729cab39541438fe09d4b16cc2e64e45814e5034722819d1d49391605180a71c89506e37d917d908e4e2a4c1c63f13053cfe05480a50b0e3cfa359c6b322f95066272853309f5505e7518d3304b63ad2a0ac30303713cfe27485749ddf3cfc1888eee9e7f029479f54138c960ab2a08c82b0f31503e41d88110b95503605380a51e81502e4158630a8130dbc1b28922a80f089c157486390c61b9a9f7c35327dd501634a830a9e87028c0528eab9e863aac0ce8e46a8071e5c3c746ff8dfe21a2a00c02b01ce05da419c83310d14e4e9c986faa7474e8c27c52318d3648c29ffc19d1ca14ff6168820704914fee21182610b8e2cda9fcd1fb23a205929fbc2cb27d54fd602d80c8a7e72d3459f83ab16654fc631f8655103e219c9ef53ef8c7e09b442a921106910836106820f0d314fb604f82b50e4d4fae0ff824888af12a41c783f32532115a9f4c0a109561f2a9f3c26320454f9616181cf0f7d4f8e07f8d18a7c3043414f80c8a7bf1aac37353dd822e4f6e0ea80f8a7b3045c9ebc1d701f14f5626283fea50b0a0c94253d380663a2c8828158a7a3447435f53c386ae0e0a9e0c5b30ba14efe03092eea77b118c2308e22a77316c42da8c1e8e5b38ac0be8e108d0705143968082802f1f5400b43198232042c714431386261a0c18c53a18076118c05b471b850e02d438d876ca73317ec1275391838a04940c45377859a0dea938d27109a14dd692780b4a6df201442d52d780964b5a9b3c0a705a603e2864c42109ee432404151f38242049470950c98e5a051a246c48d0c960322832c06723e53fce03080369d2707dc145876c9d1716f44d6c6b90d31269e25885e507d9268608680c8932f164406181c0931b) (ReplayFast.packedGroup 6 0x7d411b4f1b9a86261c2018029003214346ae83dc9d1b09b48814dfb8806350c4c380f101be13846ae8073125a3ab26d2c6c70ac1357693c86c71bf5350e201807300e201b46ae8d4329a236946e690e10dc21bb4332909d11fa180ca7a4da59a86100c6d286071d1a01b4014801907ba11dc6e7845f1bae0e3c036806f1aa201c46d084af00c63b262f494cf10913a362018029003236941ee898729ca37ec6fec6ed0ac13696036898700e61434a738d389a8701b46d28dfd1a8637426fecda5082224926d2c06d00e6373484b842921393576201898700e61b742848da51aba53bc7644da580da142436e94ef1a71357620180290032261c28483dd090a10446a1c417214d34f669e8dcd0842423a69ec415080e372a696c6a70d81261e4c38d2d080603c406f84e1090a34f481d807300da350c76f840b1db534f669686df0806261c07880df09c21b74a7449879a5a181c03990a51a7a35746d295011f76100c039806f2972108421390c31e66143c28e89869b4b3574201806d1b4a52e420a840d0a36101c4c3850f1bd93696038806f2a06104481f8f39060614847fa825311e1357607680df036607a2696c6072a1234b46ae94ff00e601b4a834d5d80e601bca7e8da51aba109c79990770a3a37f26aec073125a3eea696c6072a1234b47468d5c90e712bc03181cd0a4221cc002c10304ae0adc3e590650e0e00140404e8da9b201c40378e8d082e41ec8248f1b1e793a36a6c840301e2037c270807300e201bc0318edf20f23cd481c8ee10206073412b82b708ee122486a8e8d014212ac3c182911fe1357669680732a12181c038806f1aba426478e901f20de3c6e2908dfd84ae23c26aec0730c0e01c403784151e364064836851d11e134b6a848607080640ec20180f101be1384039807100de01b40318dc31bea35746d584af039a382420485e904b237bc23b84891bfa34b442480ff291953de209841f1bd15366201903a9a7b01cc69e94d91dbe109c76e54d9882a10447734d3d80e601b4a6c8d3ca14b01cca7b950b082a1044852550ba132109c84b550980e601b498194ff0d16541e8af8df8a9ff01cc03694fd22be53fc2068e029dc33b84862842b218d3b862108ee0aa0b102c20b841521a153f620a94fcaa0701b46c1550180e601b46bf54ff80e601b48af8e08a9fb104420b90eca9f707e442c51ed857a47b27f8c3031fe153e6382922aa9df00a400c94eea9ef01cc0368dcd1ba610346e854f58c2223d2a79cdf9080e37c2892c251291537ee28691250a1a53c2695cdfb08ca34aaa78c02900320f8432683dca9df0f841ee864d224953b66eb84091b953b8621190e29b4b01cc03890391b4a40da345c68b084e10a4871468ba1b210ac86e41fd9a7a10a477041fb83fa07ec34554d99a8610346a05109881237b2448c5b30c761732303c607112213f4a6c85ab1002211c39f818510f6442445054eb8b6e176a4cfc6110c2e267aa74c58d224952a6a548daca24b009400c912502b152962d885ca9ddb0b0c8e94ebd8cca5292303c607080603b406f80731d7a3b5421584231dda07bc7dd4eed89fa01cc93c8ee3925a3eca76ac073125a3ef275ec40b082e3af4766c92d1f6d3af620a84170c0e100c27e80ed01be49e40f78fc68c0f181c20b8f1f1dd9181e448840301e2037c03980711dba3af477084e11d9a108c12d8ed5090a181c77186650dc1181e0398ee100e23af432985e711ea180e303868d0c05539e76494e5882e3b3aa71d4e30846102c84e54e3a11e105c84a54e188164242870c07300e2406412d909c8467026c01d80b70e2e1c4c38591f50f96020411981649e8b3d140ce8e4a91232244213840309fa03c4076855f0b3e4382a6fc07300de3bfca6ec1791d59536e35186e4a9b3152c2a688a0a9af03b406f94d583de35faa69c65101861272448c0ed01be07bc44854d180520064324864707bd533e94c8452a9930d948cf54b1871e114aa50c5870dc1411e6998d659a3206746b24f0581da037c0f790e69b0b192422e4927a97a3732444c0ed01be07bc444492580e601b46e6840f1bad1f6e039806d0fb52226a5888908fb735142078d3c89fb1f6c82394a11e0a53240b184fd0aaa249227ecf050fb653240b18d8502f2411c2958889099201cc036855908920e9427e94bb124d13f627284fd299b1fa43ff94cb8af6169aa64cd850fb63c140bc94a1208e14ac44484c900e601b44ba85550892261c1d2857b0b4e4614280535b802a001c9ad54a181da2224078859f294152c60398429211310447de489180e601b46c3840f1afd1f6e82390890d8e22243ed94b1099a45fc4485089a1121f6e823852b11121324039806d111a1554224889511260e94272857b09f21fa43ed54c78c8e1762a62c0410106530e1da94bf8f6a1c22492d4bb124952c626694b082bb057c0ae91dca97b104420e908ea94301cc0368e0d21ca10a46fb5089911201b478f90891c1b10442078e0ca08f530c44484c900e601b4a5f8f1f1b0a52f403894a1208d530ea5e88891e3e4386039806d1c0e104487054c189ca13e2a5fc44d11d152f66c28889084e1324039806d1e0a05f4226888ca9771adc1a194969e0b03b406f81ef00de3c7c7824d8581da037c03681ef1e3e36129aac38b26a93696039807100da10342138da4a973)))) (q (q (ReplayFast.packedGroup 6 0x1272a78c82b10d61b9aa77d37d220d53b626c83c9089153a60e880f8a9cf207c422922aa8bf4db4a2f54e58d46447a4b8c02712e152e634e94b8a9c710dc30154df8a7e15042968cb0a9b314fc2968a32a9af14dc52354d383a207b2a68d2450dcd52e631d85b32765523e29b936883130ae40c447dd8b0a1f72a3fc54f28d1052602581489a83182c6a05479820a523a7bdc38d28fd39d67bd94789cab39d472a5493820e0b9a9f2c06927c94d660e69358a69b12c49a65331898a4cc2311c2590c451be608286f8a1c318ec87050c78992431a764c1231d9134fe0228d3ea91b0b2ca494987882e261a770d5051dc152060e4818ea8b718eca2d5337839a4cda246c10f09194ba608092e8a7bb0b349ee547183ae167a941c64925054c4e080931284e70afc13948538952214a428c2c110a121260358848a4c308249304f1f89423c7aa30c59129a54ffe0e98170a78318ec9e0528d83be4a329f1c10327c54e6616c9398a6eb0d9c8c4535f83c643f24bdc57b12f54d260989348a24f075c9af42a7821e0a9a41cc0fd1071246634d91268917191448c42a380ae122a13dc48305464dd413d80c8a72b117427483930a2d09ee00f802104f603dc22e46ef8bd61bba9bac0e301ca09ec01a845ca21b14b427c47018e0244329b7c1ff048d4d6e30782170c8626029a9c2cb0499052627b8148a4c30c6c125520b83fe092a8e3c0fd016e493c042516f82061bba8afc10f01951bbe9ad86eea24b07e4a38498d931a0d441aa8ab2a2130d441aa8ab4a1ef428c855862d20bd43861d793c09e934ffc7a450d58d720ff2863c4111a61429635c85b70bfd1a2e345915e906f1a2c70188371c111a2ea7e868aa11f0ebc1d68b309d9b00ec766410982124d4a83cc201045941de2748570a0db0774233503b8d3247e481cc5bf006d3dfe1c892e49e3f0e3423084529e0b081c8b74ecd81fa4dd40404e4b809a106c2e383b49bab04c48e34dcf8c960bb26d2c2cb0491357604a809301ca00841fc4d438c82172a6a0c6a50b62518435f499f8b621ffc3fe880d221e172c2f286e4932b190488f498b8bd65202013c06f00da009c6ae898b125a35224c5c41700de24b4783475b8b22070210cc7170eb60862444c2f30615009e49688891aba105c20580271f6d23262c68516911335740138d4283fb06ac063406382ce1cd48e68148804f22242018063004e35740fe80f101be01c40368dcf02f235044648995131624b46ba8d810bd226ac4cf83d309c1262e0bc840300e601c43018da529a2262a6d2c06d125a19946c0498b82f2100c46485090dc12326014801907c20f74a788da511925254362855c919301c40368d41119217a44968d749193262c0a088c8932b1b1420184fd0a4226544c98d410c3623c26a0c06d1a81265607880df00e201b41e9949509c2265470185e91b51373e6ae8dcf207213f26e7c0630806157a6d9c6e522221b02691c1f5224908ce9b785ac80fb102c866406383fa01f40bc8d5d2072018c03e81fd02f213f44504063880603c406f8d2309c2117c6ae807d082a07f40bc84170822048409e807100c61b0c42688052a0a41247bf8e4b21d23a5c25480fd0b5616b40e6857f0465348ea7f8d5c80fb07f403e8d5d02f6147c44a4925870e16b405cc8050f5901f6036892d1b05009e01381fd027a3c12013c06d00fa009c4928dd0804f3574036802700fa53b2013c1fd00da01bc03e8d51024235742018e4b1a46010c81d845f08ee373c1c780270e6a41b40e68f1f1ba9009e04d807100da36840778063004e48243788ecd03ea36cc6c7827b05060a7405c80ff1b7941b603e806d03fa01bc6a88d5d024203c407681670a4243da81dc40301e2037c2704e4b81e2037c930407d9c9601f443d4e4b9aba105c20890a71aba105c81d81fd00e2408c905907108063e8407880df09c2392c981503b9aba105c20881fd007a100c07880ef01be01cc038806f00c6009c384920929c6408c79090a70242138422f84770912428c73f838f01723b34141827b20bd40e629088949f1b073429081669eff00a400c8f3988ee3cd69bc83dc9abb24b46ae4d319a62107421190dc9c9703b406f859103d935766ae81fd00e63cd47c68e4b1e723ef4039840301e2037c21484e11f713ce60398f391f79392e039803d1c9603f481c8f7f0e2e02d41418ff181de037c1764f7f80e6392c07e80711efe04f4a6f803d1fe140e603980ed004a066c0cc8f449fe31c2c040825b1f793cd60fe8d5d00e604f40388f7f04ae3cd279cc42908463ee42448fb29e6b537c43d4f1b8b121262771c36529f13b7635385250fea4e5276ad20901693b3604f81f90de13b26021819d028d37ee2ec86078d26145a0fec1fd0c0e350c6aec06d00e6535a6a1c06d1a8624b46be4d4380da10246a0c92d1b0d261e20791088c0f261c21186071da934fe14880b89a63430c21490c6930f01cc0fe86071dc51f6e32394528c0f105c2058ecd03fb261c20180f101be00a400c81fd0c0e0f7428687db0822105c2708ee88fb701b4201802900320f7428680f101be1f6c2708d408c0f350c4c384031aba37ec30381fd1a62105c4968eb49a6301b422f84af00e201bc0318d411a6234d423b8d3f071e3b246a24dfb83fa01b4208840f1a8907f6039806d1bf63c6c0fe8edc9e67) (ReplayFast.packedGroup 6 0x599e135966588a218d2b31c39107f918be2d9862eacc30554b1a563d8d4658f2a0dc63b0d3a506ab2fc6b90c0159661d79658acbb1ab429386e4acb70d141824c1b8d5a1abc60d5659875a3282b2bc58f0a2559562da8630aca714dc2a78a50aca314dc66e548f8d36523a81cc5bd20714aee32483c72575593eadc8036ac9b1aa488f564b8782145ab24c06107be591e01a822ca4531ab40b193750a4f48a4293563d8c76085cb1e511f8b6618ec88f47058d461c12aa1d5430b9945f6911917d10d152be1ab94aeac7318ecb1c511f8c32447ab22c6490939590e3bd87a6ac830ebcaa090e0ac7f18645814ea5842e3a94361563d8c3258e2aaac69d2aa958ee321863b177958e635e8ea5a23a3a92b1bcd8302f23c0ab1ac345060d4b1e1ab92c7278558cea8b90e0ac570d0cb15563186ce0e023ecc3430fb158be05f875aac5b4654374562b82aa0c1a8d9c6ed0d6e46cab14c5912c49589e1d2849a9e2b05e478a54f1a9e2588ab12c649279d588e2d9863090130814a2c47438e862022a8ec1110381502e41d85b3281517be11a85ee89a7134ca8e555789fe545ca2c5555aaae1bea669d55519a5588633c92a1089154be34e952e90270ebc4094ca385b21c62523ca47194614e4518561f81ca167a889d1130d8158763f6884d2715586e07a84e0ac3304d40b955678ffe219cab3561786ae5856aba86d8ac2747343de561186864672523c5350a9a291a9d3c15104560c2a8b3c53f274e459ab07c5590da1559e35685952acd574e26695d2ac1b51342ec560ba64a1812b04c6ab1959581e1e885dcac0b1a3c2ba54af85c252bab01c1ff0c09580625f845cabff0b6412355fd8db61782afdc5b70bb957e632394eaabef191c2f055f5abea191431e8bbcabeb331431f8bacabe706ec0df810b019157c600f803507b957be2db89ac993315f464c4b4f969e18443098b32abcf150caf34b4f994e18745a755ed85c20e02af5d23f0ce557a62a58c64abcf28ec29f8a4eaa1312fc2cf488d804e2232a6fd4df2a125782a81c57b2a05579626e8498abc704648d055e199c214d465455df8d364da2935c58f0c8e1764349926aabbb27e429c8bc4abb7153c29b854b14653eb67d685a31f514cb6052932cabb307bc0de52bd83764af40df55d787a657561c9845caba7153411955d1aba218f431f8bb6aba32f3c3228cdaab9f1a3c28186c8a95b52b437355cd8c0a1804ae5c4c507f154463269510ab93207c3d38386a99b14b4a6655c787421762ae2cd411795570e2ca91a4ab83194c33855bf8afe068a572cae50c862a32133c2e104cd56f61b39222ab771bb432e8603059619c2417c82f034d56e635c85bf0d3156de03f8184ab631a4c34795b0ab6b13342d255b38c2e2c82ad8c2430c1156be1d28516ab5b447435e55ab8b0e13a42889379072656a602f83deab4f15fc46855a58afe2aeaad1c69b2835568631d863f1511561e31d9586ab3f15fc2be8ad2a31b46341c1559d8afa15fc566559b8afa15fc55855998b0e13a4030805d0a2d565e1b3912aab2b0b84895555f8c8e557aac9c66f1b9e19ca9e8c63b27a25162a2fc63b2ab6182ca2f51c9aab64724ac654298c86207a409d4592852204a8d0c5912341559e37295670b49564640787a8ab1f01841f0558d8caa1aac372558b875e4eda88fc217223d562626c9460ab0f18fc5cb5585898219baac1c6530ce556062908e2ca91b044ca46557f90421f0aaa0d541102555f62ca86e4aaf7160441d556185da19ca90fc5b10d4a487aa20c63f28814e7e2f085db07ae4e7a92ec6532ac1496692c8678906f497433c47f5900a1fd43f686ad106d55e62ca9206906f13942ca8836aaef1ae419e55758f5e4932ab9c5590d9153d62ca94f4aae3045c89b82eca7471a7c9d1556f821a19caab6c0ab034d55ae3f787430309516e30b945aaad31364337556789925596329866eaa731a94a9c5553aaa61172ab1c0590199558616e8672a8e70e7ca39555f8dda19baaaed4eb0c0619cc852922eaaab18ecaaa555381ee0394aa9555b8b6a1954317555982360bb2aabc80f21c14a1e16e928699a7334c32186411769334e5e4864519a5555631f863d1761554e176953eaaa3446c14c4ac98af615fc2be8ac8aa9f0164063554d86ce0e0aaa5c2dd0555552601080c6aa8f18f431d8cd4aa8b043c0635543a23a1b0aaa0c7ed0a0154fe25a84c10ce954f625a845caa7702ac15855398c161afaa66c595299a25eaa9bc595285954d61cc84bd08b954ce2228055089954c63a887a6aa5f16cc31d952d840a17325aec61d0c222d72a95c14d006d54a646585a4a2db169c8b686bca56b02a4288851307264ad29c3c58d07aa4e1aa93c35f29dd25f6013897c92ab009c4aa552586ce53baa47c6a7291d548e1699218aa4302e41c3551f87925182a8ec4db01f1495e92b86c0a6cb18ec9b2551b89925182a8cc6af06ce1b9a9c1c591108a21343f488052705545e3f68812aa2b0e841c985d8aa27083c10085daaa230f24a29550f908a1afaa86c5b72a154eae9d581a6aa171ad42ff54d98a865362a84c5370a96328a41bc4f90a4a10142d2468b8d1620daa83d13f08915416083871eaa0715042805501a2da1b0aa7fd16d0b591c1638286c0a9fb16d432a8636a9f316542d354f5a446232ca6543cb8796)) (q (ReplayFast.packedGroup 6 0x454a7edc0a92dd139be73785da9cef43bc98693689cdf16ec13f8e579cae415c73b828b1fc5395e72b8285052239ba72bce57050e3f6ab86c36706ca2da27fcc6e31ff15c2e2bd8b92ad2712e42cf50d38af616b2638c57b0afa31c27f8c58b017a191cb778ff121a64c0c93b849927625bbcb49570981ba03a417657078bb6178434a93a707b9434e32390d32e0b5c142dc83c30bb15c16054970322524e7ab81c14b2e0306540df50d388ba16e49e450cfa19e1b8c86956ff8d1e5732b3dc1952cf55bf6164827caddf03dcb7756fb84da0d22b7cc0550125586e070961aadef07640b856f5a35e4c52982c71b26095bce03085d8ade3191c2ed56ef81ca0bb2974c04725d15bb6100827eadd30e4c01b56d38a825b4a1fdc12102cd02f61fd80bd0b1e05542af8518adab0cf419c81df02e157b6b3496bd12aa54261ab95eca7530b5c124477baa1215d205ed4df27525b541fd87db0c8e17842c580a30156084c02c82230ef644a4b62814b2d5e065427896e9037602f40f7477b8ef62552b75c2db0cbd5ba60c896e903751deeb3480272d7a0b843bd56e983a604eab73c69b28495b961a8836507054ea61fd864727515b861a8921cadbf116c24956d587f65b1e32396b7844e1782b59c4091be95abe2c584f1032a5584b4ad6010ae955862c596830ae211740ca9152a797064c2b85369a1de2bb2986c613174d0fee1fd864729d6016c051930d050655849b493cb07f65a5407680f1292a167c3479682ad2b028c02d83fb2d5e191ca7591292d8a13c4b594ed3ad2a3b4ab59c14b060e57bc1a256afa7964c34141921507f6191c1c883c3072a55749fa865b01c25a4e2cf9682a61b0fec32394eb00b6028cab096af261a4da61e983c527ea037c111969a987344a4b628c38a61b5584b5783fb0c8e53ac90a805b28d64da41ee96b30b2248fc98680f72d255aceab096af2cd2191c1fd94eb014651ac90a93cb26d244a40a5805b07ba02f433986790cba196c36e80f903225a142b9536987220f0c3458b8f17422ea45cf8bab16fe1a7c2a0857b0c7a1a8c1a89368ad270fe4aae55618ac20f4cb5793f501ca0434aeb96c72da9526635c96a50d3151ee323822729d5491e5f096b29873052c18343fbad260a0c051805b242a5584b6f8561042651ac055947b05ba043417680c901ee0f0c1fd868b29be1deeb70877b27165ada3bdd6e1108a213c3bd87af053618fc6369247187151eeb4982830146016c90a956104465b7c9e58561074a51ac33986530e365aec064845f078651ec34594df29315b8e1b28bd2969f15045a75499a9325b861a9835718455b7e90a83d327ea5b7608696db8e3619ca9f7d3ef1909558632396cb01be03bc078865f2ac15b662ca8c56adaf00f40415499a9325ade65e8ca918de32ec61d857b0d3e5adaa4cd46b0d4636cc3608593108a210c3f4910f0dce073ca4c8b4f0af613e42719682a93343a470490ed209241ec05084a100ca040c161871ea4d35afc93453ef97e230c49f78c969b7b36f46c794991fa15b562749682ada7152c61956d1990a0d9462756cf867a5b3609a8698ad6f0d949f8569380b651ac05186472d5e4854b5b810d01920bb42c883d3078603bc07980f707f65b2cb499128a1df5b3430e96cea1cb439470690eead27052c2b081ef257a1a2c098969313d5373620784291b995b3e3088af6ad6f191cb5792150cf21b74339805b014659a4b65871b01920f0cb5b9128ad9b2f3430a8afaad6f052c0ca96b6ad97176c34a85b90b760c2cb64c14b006d5b1617a82f7006d5ad61e296b4ad4b0be4b62521580b648526ded6a51b795b1e27496b8ad8b0bec01b56c389721382b57c2272d5d5b0683a8de504ae40c2b5fc36706de2c3ab5bc1bb257a4a3cb5b56bd804e23a2b5dc2d90491444e3519112ad73162c2ba81930b3e131c25c8672ad6f03cc32f46eb8dca1bac3558c5f06ca32526d9c6a31b6500160348004ad6b0554b5456afad5e157c0aa858f0c8e144c34985daad6315f4b585685ad0a4af2b59cc3106de2fc2b58c4cd0b595abe02d80c30c8e0f742dc85daabcf164cb4155e1abce5782b56c1950ae95aae1b283510dd249141a656a9a8a20c2c17a8036ad4f2fbc32a8becad4b09741288da0ad470d7c1a894eead430554186569faa260a02b3ac53d2ce95a766eb907104ae408ab4dc58f220a00dc0a68512ad330c3418582f306895a5e5f09086a84f030ca134ecd9ba63b3473e54d186ca0d44a68834ca4cf0d9493355e98a822f5a29fd5e918de14fc64255e98a8257a2b4ad6951e4d44061b29100ad2b05e46f05693948e5366b1b8eb2948f53645234dbda01252646de568b80be5a2c1ee5691836a1b82b47cc2706de2f9a5f0c36706ca2f82b46c58b032615d2b45c2f323f124e61b28938825b04b4097869898371a8c60d56898d6a1812b43c2fb067159e6b3c900904b636f2b42c1d703754d3e2c8934ead07162c2b7568183de06e2b3fc58b279d59f61789169846a45a2b3dc4f10ae159e612c82631b4159d6b3a8c848a7b14f4298853d0a922892b3bc4c3089914f663e853d144559d66468533145959ceb3985450a9227aab39cba10aa227bab38c357240d59beb3785310a9227c2b37cbb90a7a27ba23dc47b0dc159b65df8bc50a6627e2b35c44d2a6644fab34c027121d) (q (ReplayFast.packedGroup 6 0x10f42198679245e181241ecaef2eb22dbc48989151766184c30a860f0d6208d45db8b9f1762191c3768baf2eb627b40b1975d26e6464c5d6852b0d3e13942bd975f0d2616bcba19761099216b43ff883d05e22e02bb0c67924b249dc8b981751ded5d7e32385db298e482c11182fd289a10f433c92590d3245cc09a8ef6aebb2ebc4f6816317221a34a6383a5079a0d9c2488bad062615e429997170f1d5d6e5d786ed0c8e1b2c368868d0a561554a638bad13da165421e84e502c65594b2e5759aeb246cc5db575995de184c5d986b915de2ebc3ec8bb72eaf186430e8bb1173e1f6c1d283cd175a15ecb8c575582aa4672943c6a50caa1b921d0c6930ae215d41d09600906720cc37447ef8fde1fa43d787ff070e4a1c2d6556baad61402aa6c3592a995d4e0aa9378acdb59bcb36562b85e658aaba8c58d09395d3e882851090d72074435574d86aa207aa12c69b0b0a0d64a12574b80c23f6aa05c69d28155d261aa8232ae3314c4b8c938aa2df0adc8b74cfb99f6190466d51f783a2029408c91f6ae8f0e3c254806b0142071439487d508a55d1608384d0a4fb019493e46638cce198c16a84c1050200d48bf845cae8746a412548d5814e028c15488d49c9711847255741839a14741fd573f895e5212b9ec4a9071e0faa975c43125d54c4621084652621432601e90c8ae7707140b352d9839a4b62b9cc38b080e13dc1d950778b0e41dab9bc10301095cd63db83b48dff1ab437f9222ae671e5c3d396e4ae6313f42ca895aae5f15f440f4127824e048427d49958b622652b96c2f106295cae2728524ae53194c6d957278b2a2252b92c3cd298d5c8e2ca8928840b08146a1539d8af615049ce5721a0321484810571f82f2361ab8ec2f106be0c52b8dc6990a0a0c2ab8cc8452e2f1fa4a6056898b6e01cc0389688ae2b191cb89c3cd28a55c46325866705615c3e16a9707841a0a02b82c5fb2d7556fe1ac95bea8f3128ca3c54938576524ab81c58b2e054d3e061934e8c5f18ec31756238c76588a95dc58d25755ba63769282a8b318eca2c53af8c9a4eba69fc0ff1a7d59ee2c5967a8443193c11053d382524ffa8f7c03527a50576033815c933f1aac4cf449780ce47ba24ac4970dbe1252b69c41d0082020aa14c69d2851232e2d288cb0dd15ae602f916502b15ad60288090ad67017c1ee56978426174ab40d37d0d7d59c616793d8906f20dc33756699d96374c0bc8f1ca61b0294051930cabdb028c054849aabc302940548574abb33b846f796b31c11574e05280a301ba039cb4055138cba19caa4ac68f0d2204eaa47c5b9078a17620c4c0ff031117e62fc8698a65b0d944fd4c998af6326229fc6b90c0902f605e853f044e4cb27fec3d92d693fe67f78ff91ff94fbe2be948e837b479c0ea81db03794e961b3947e844316ec11085daa6d348dc300865d05014cae071932aa65b191c15795131ced459e2dd96f0a1df3fec70482532091433e38d86749cef0abc15882e9050121862ca88608c5708ac61c453f8b16191c315852b0a7e1f6ca7580611cee088c0aa8513265a1a3ca4a91049cef537c3154bcd838206f40a58bcc92eb0bcc745453f8c5614fc73b897d004e14dc4ba453f8c565784315853f169e48ac42787af2dca5b4a837c26d08dd415e1948698a08309b414a503b8c2631aa766d0411af1238e33793050cf118ae315858b017a05540df81c103a2238c73bc6470b1605549968e7707a634447664e778a2e1a4c73b4ecd87b25ad411196af225139de68885170bbe13b48944d11878a13ac28b4be18c8a18fc6214939adde19ca3adc6450c7e31e2315c62b12fa162c05e86470eb61f6ca7583a50456088cb768be1078639dc24c84c91a221584981893906064cb4b8191289a232efc5d5857b22ce2f125f0c22b0b6e25f4ae88e7d22ca4ec49e483dd005e3b34b4185930ac22f8417982fd06ea5a5c9f74be1abde40ec1ba93ef17c21a8468896709d9b39f45c68bbf173a2eac5db869f06a21334b41881f0b264e923adc62b12fa162c05e86470eb63b34b82849a9d9b1d6c315897d0b1602f432385d90bc24ec42dc85bb0456415cb818575179b029401b475b8c5625f42c580bd0c8e2f3483783d7219e088cb768e770932158426e930312720c0c0df8ecd0eb5433eb6580a72e12433a837c62b12fa162c323906f27625a0c2ba81dd2d725bbc2cf50cf8ac2395a837d16501520e4c8949706979b2e345ce8bcf179a0d94355865520bb1b9c7f8c86f1fb31ebcb724e7d8af615f46634e6fa19e42c249cd05d20de0a1c73e462b817a162c7f88e6f0456088c9c5884f0f5e24e473b86470c56126c24c83c309ba3f640a59129014a43ba7ecc1bf03823b360e881ee8c5702f42c585611fe239bc11582232716213c3d789391cee5bb434d819b1fb20c0ca2e90a9214241748378e7d1ba60a1c1318af915de2ba47668aeb15da18ac2be83512ba53f6632393b1017a162c7f88e6f0456088c9c5884f0f5e24e473b932d037e07040e88fd922ca1f6c94781ef10be5b6a7ecd6b91fb139de32397051ced24e64aa8027127257b273bd3c90b72415a737c64729d6176c34a85b90b764e9c2b0830b1cde052ca2e96691cee00dc704887f11aa01fc4884fd9a25213bcb414e559caa414473582911fb14c3606e90ef81ce576282bc45d2e06) (ReplayFast.packedGroup 6 0x9bc13880ff09520e3c0e281252e8e036c8ee874b0162062a497c57f0465212600880eb01d2212432f86ed0c8e19c2424c0e90c8e2122495c0a7014a36dcbf08d6c909316dc35a860526de53aa3ecc0a3014e39523e9c0a3014a06e449588c7283e251a3e8ce170b8e388a008d307002108666e7866e8023086400887d1236626ba3e8c219002253542f487d10c1e46cc47f47d181d2039c016894706f225841b282491b450866008821929a9115e1a38937067f0d9c48f421981d200b412780e706fa086449889a9129e17a41b78da284335004074802d049e03ac053865f04320cfc22b85e9125e0dbc4a544579b3a18b46d7433f9b6a18b46f3421981d200b412780a91bba35646d38219062224ba008c011031b03a4073837882bb0e3c254840908ca533c1f640ad8a1a0f82008c5e329aa01ac05480a3013200bc00d80a7014a36ec3ec94011bc6115c779815d1a8e34546a68d5f1ab20afc257838f067e356c008885308a6358c22f84652fbe355421e83de80230afc1a387d30fa21f543bb874b0e5252040c680ad002209ca19fc06b02024aaa0aec7d9213650046f1815d01ce0374a59415d8bc602a4017801b014e0294257852102ba35bc6dc8347057e0cfc1f983f10716100c6f58f3f07c10cfe05280a91ade029c6dc80a31a521ef43b887471d264e4419f8d9282bb178c05180a510921ef43a38d6702ba345c1a381252901359e42487c122aa148405380a51ace0494a3b836f1b1505762f18849240612bc0e5806b0132029415f815d0f7e03fc0808d691ae250d433486029bc7178c05480a30132029c0528d251bba35ac6da84571aa605746f1445781d6039c2cf415d838a04941c784a90a424d6442484570f7a1f043a387cd22aa52040c5845302ce09bc13880af016205723ecc6b50fb136ee4a980e701ba07bc4b783651af5362e05380a51ace35346dd88492536520268fcd1f1b160a446d857e1868e376aa6ac0e701ba5352befc0eb01d24b0c32f539f8c9a4e7abeec69106095f6e32685d8afb3192c9e746078b1a0f4c30393aeafaf18f42c2881e954b15fc2bd8aa4afab00cc277935d2eeb5dd42b74ab38afe2aca458c57f116156b6ad69458afa715ec56e57d18afe15ec56b57cf855e0434063505d86ca4172be6c35b0afe207abe5c3af28b1447688e85ceaf934a2430057c7824205a211dc1f504a608ea3fbc7bb0fed1f863f0973caf8b1c1c04057c38fc2021abe0c7bb0f655efe2448ef4af7b072c1fd56d3820a5b4a404c63b10115a063549680af77153c52557b989be19e2b9cc04b2e715ede35c83408bdf1ac42f757b598724d4c33857b3aa2a1172bd8d0231e420c4484557af86a20d7c881838104d6552abd6c217112141b69ae906d0add41061a99040a5bb007c96e57ab85ea0c12bd4c64f0bb559c62c683d30a2152a626396709fab08d4b964d999faa52a46cc4fd59faa095c1298fe49fab3f5412e9010af4f191cb654d5780ca355abd2c103020e36026abc06700d6355abd1c25f04a236b2293c6ad0a4e1ba2ba7c58f2e9d51f61c6845528fa0ed29e6c05927995e8602f8510af3f0dbc1788348af3b19342f0579b825604bc2b857998b1e145a840d0810bd240521d1c45b07455e5e15b85e92eb121762f482c310b93d7604f809d1eb95e56616836f17d91bbe25886eea98701041c6846529865e4e07e8084a8970b5414050d7896e0ffa838d10306be463a7efcfdf1fd641c412890229fbf3f7c12f825520113f7e7ef82591fa140f6a8c94ab289540d634f8583103d086610c90350bca40f210cc5e90bce435a022c0450522086469f5433a86603e2bc8c2571cc95e0601f9780af1f098c044578d849a092419391a8af1700bc1ef5789807602d2bc3c03b008a3662bc2c12502cd5e0e092818aaf0309740404f7f88623dfabbfc38f09520fb2bbec03b01055dee25a95d4aef311442b7577783325dc600e977086970bc41a5577583ba0662bb9c1e102e938fe04f809d1c7d5dc601983deaedf0ad4173576da0320c44840471d8f721c7299cc11526715dae32785d8aed3044439257679f5a3eaabb2c20705a2091abb1d36f00a65d86071913eaebf1ad412680f302e94af695e81d303755bde09896f6aebb12f41cc8400a907179ca41876710461882bacd36307da5d5e007801510b1587631f8658a4c70e4cb00517d825205ca61cc2d904992ece081926301092ec625084d095df15fca1649138a6e45f241ec7af07091f1e2c181410a0110b6489891515de20f421687c7176e186430e8bb1173e57e43ed822b074a0efc1e696c518722eb45428583060e04f44f685492c3a14023e3c42d213620f2216c83d15de10b435a8bb72eae2eba216c83d15de5d645b7842d176e186430e8bb1173e16dcafc87db079a0bf41d28bad13da15242bd8919108a1fa427c84e30d3110b641e8aef2eb24b0c5c8852b085a2ec434e861b173e4dcc5d78bad0af61f1c31c953706a22e023e3c9ed16de2ebc0b18b910dda1f1c33c925924ee45cc1bd817506ce3bf23e3cb91175e4b0c29584c90b5a1ff488795bc885b4b0c29589ed17221bb45778b6f0b6e57e43ed8647074a2ecc5cf807f2eba19c433c86530cba13249b786af06ce1b9c302886907ce1f1c216575dadde48bc302975b87220fe25d9c6470fb657e42db92c30dda))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c2f2840f0e161d844038085047218846898e190b8601549568e17050a3c1470d478b8bca103c25187870f16480c3f389a707e25d141c4838f0b2a117c71396011c59363e70a816f0262384c0e383751c41363671782552542385a6c5c6e31c5936266c48def0822432a6c4c405081637fa6b9c9c10a82272a6b8c305233a35be02e81589adb150463f4d6b84c609747fd4d6998fe0d946244d679ace2fac1b78c2a9acf0d9c1b28bda916b5e541b388b49acb5c345b5836f16f9358e7ce8d7902fa3bea6afd2471ab7356c1b283672bd1356e2a0968e9ab305f40bf8e9a9aab09cc8d194769a9b162c9e54d478b22124a6a2d3bd1db134de69b8ee508ca38a269bc46908c2389a69ac10525a23472698c46128f934961c589a69a431314b8285fb006a100268fc06107c534762308bb09a370b1412d92949a2f33cc30c8b569a2b49042684aa188fa54d2492c3590afe2492497c359125d26be00983ea9353263c7f5902304a6375a4c7c98f04b609546c7498f9fa209846d049899312263c69082591a39263e12d82631cb9262673c97911a5d25ceb3c969c928f4cb44fe49439cea528c6c3493f84aa096c6cd49379f0a094c6c34931926224364868f7504b635ca498cf07294e3e12486c26104aa35d2473c57b0afe29c23e9cd370fa6351412b8ec08fa71f4c12c8d3484df3664486826f11ce3664486826f1b1924ae08a96b4923f0d9cb71490d9b32097c13082551b3d239e12c8d8891c30d641a88aa091a71ab4b0448cd8c822e7a463d5210b4d22f61ab8359150522d61b28bdc915f10442028df091574f241ed48a79c02105c86d489988621762138c69b225506e6272853109f5008e32689428023239c05180a50022008c0dc401191ce008c4b08011116a231c45388ab04e221f430c88992842227c136887e84e322ac00888e704e226a479f869b01ba028c00d80a5115e22f489f88ef1aca186430e861304c626244b9898f070e5084a88892a917b239c0118f3f01ba028c00d80a51d523a841a3913f11de3aac699825b063e3a8a457c02301d2039c05180a502823a841a383791d5522ae00888e700463cfc07480dd003624fc4438141227e2384699861904c6251c4988ea684e3008c07480e706e609c47a148a78022239c01188b51e7e258443c88af117a0d442a488a72a4e22aa463c01111ce008c45a8f3f12c2391443c88af117a0d442a488a7115622e688391752205229e79f88bd114e0bcc00886190c3a184c46388b9119a191ca1095ef28a6544427183a5123e4e8a45ac8b51c8a24dc469942112ce09b448648d391a600423ecc4d90fb126a61ac8355126d26967a48eb292c3028c0528f3f004606e44a5c57f0af622f24a1c58d07a657b2499c0a3014e4bda495c7a7103e247e4c1848b0859239e07380dd03dd234e4b0861911cd23067ec86d88023039c06e8011123e23040f4858b281923064518f3f1322150c46980239e7e008c051802f0056006c01688c102b1234e05180a503723acc0a088d2923f3cfc2ad48c18b162f323ecc0a901460f2424a44578c9255a2008c01101d600bc200845701d600bc1fc80108fa7096c1318eb688af004435a80eb01d2037405180a7005a4b0c21b85551ed6503436f86dd0d960d0c12384572ba60c0c15782ed0cf1115e07480e706e6028c01580dd03de006c052815908ae3aac3e99409123d1f4e05480a3092a039c01581711dde507c7268943110e50f449e445781d2039c1b9802b02e203740f78879116a230445788ab06be058c77e436381d203746e793ce867f1a4434a85fe84e30d9419f40b1882e34c2008c011016246cc1b188e106c609c43e988a711b6239c07480e706be0dcc22b87d906063d0a3ecc0e701ba079a22bc0e901ce0dcc1b188e711b60d7c06e80a3014e115a3e9c8db11ce03a407380dd0146029cae9830306e623841af8457a5f21f6446a436381ce03ac2cf826304b609c401180e701d603740749433015200b405283631c7615dc2b9869722161b7c32f84570c1e1f4c80985e520191f4e07380dd03da5004074837b004603aca1980a3005a0bb473b830308e21f4a22bc59513310d8e07480e706f6029c0529007205e115c7a942718dda50c4365426f84b6098c1308fce816323fc4d8801104b6019407580e901ce008c06e80a90146026405380a512de02c4a19893312a650041b9835f200a3d4473090291e1a409c138826f01fa00ec0e28125095250e21b0c26d12a502c64b780b111fe26c4008826304b6019407480dd0152028c04c80a7005a06344a9892b05da246c136900120aa414c73390510492105c254838f01fa0d8c1b085e3240924ae4b7895306a223fc4d8826101d2039c06e80a3005a02944958dcf1cee50844a5923b2829252e4d2863b233a4c340aa85790b222644aaa89849257028c05394128163254c46988ff0022098c05889b101d2039c06e80a703da5084176891b04da3e1a058c8ff1362004413189a50d3a18ec4b7857f06aa5722008c011016224ac9839421014e46cc4d888ff12a6246c1368db105c225ba498d42105d902c6058892bae12508400848759e8a3ab2058d42b0161212668f88491a360a146904849850e0a2c6c640b18152028c04c80a7014a4c1c4248875126626c44b7940112a624ac1af8d6b1b6a34946ee8dbf1aa6) (ReplayFast.packedGroup 6 0x494c70d429d853a384407080f31dde344c89f801f1b76091a777c29d1c2203cc70f8eef064a4dba14ec0f31e860c3c3e18d13053a3ab403f8e311c2a3bbc0e881d703fe4fac8f98e2d2e0a178c71292d90a4212bc39e87c507e13d0e07080f3048e007c0ff913f1dde344a14ece2f1a26070c079826104c6385c70f8e1d26de0c9418f830f1c22388470a81d122e6384c8f9829d23c6386c39a83471e1b1d1c0c74ef383ae3852777ce1704c238ba772c72d03a6385276cc4b1094e12b47128e291c4e3ade21b914e9d5b38540ea8e2103ae362a726c52107e108260798209048d379e2e38b549bbb5d9404f8e1a8f4719a470e4767861e091a11ec065058a179c42c87cb000e5f120e7c073002203e49b382b305ae0b3470d8e191c3a027c0fc8eb70472040ca458767039e1e8c21492ed1c5218b411e8e269b7344fc6894d55898a10023e8ce751c391f0e0048e148c3f045c957404d871e0fb2004c61f009a389401c8e2f001238ac6f38e29225e388c1c58e1f254645043e8801f003a4acc708851f0f865aec6dc8e308f8757ec5aa461f809a389401c8ead1c4238bc008806d2546385c12f87c31c3a38a4165866924fe023e6c58e30809b38bc01c806d0222013471681d70022130c07c82d92512025421c8672809b013401c82092e09013671880391d5a1b8c71040399c3238bc088804d1c6200e470e92a1012a44fc70b840300aa09540474039807238947178259022202549518403086a0fbe70b808f8fa2520a026ce191c5e044430f8e1d007238940478095254610d43e895f7009900e67178259001238ac6f38e29225e388c1c584130bd20adc088913f254600e470b87d103ea0fba004ce2f02224ce404a92a31c5210ec70b80091c49187e71781111aaa4ce404a8e290876187c7124d559c3237741878e2b00da38bc00894a91c5a0b3c08891730cd20a0c714861f1c4a131404793dd1c9a4abc70d8e2103a238440fc8e130a3a35526eece2b00da38bc00894a91c5a0b3c39b8e110a3a45cc33482831c52187c71284c5011e4f747268e1b1c4207440fc83111aaa384a004c0091bce3772756ce1f05ae0c7ca489140811f1314088806d014e515c16a8e2101f24abc16181d703a23844716831123e6023c39d91cb1d5a07d411b82551c5d023e99b8e2b0876023c01095ca9d6f00442f485e71c4a4b047184eada546385a754c2d91c6203dc07986e31ccd3a86005800d1f05198e75086631a253a862fd8e251c5e03ec01f841704c202143878e750f12387415a828505c93a4e8e780849ceb045c70a4e678b3e38b272ec7bb1b6a445c87f8e250bc60fc420b8e2e9cab387c8f48e169c9b01b408980f89c97027c15f87be9c8b128c2528e250f1638b26f1c399225937568fc8ff29b6f101471180550806024a3f1c5e91c5d1bc608883191a26378c12e803f134d08260ff82090615013670d8e171c3a0aa4142804c8cc7044470a404d84be2bd2004c38b1bc6128c00880090c3e171c70e81070cc617a470c82d9009a0fac37884c11c4e34743f18e4a8de3044403692af01f238440eb9580809b171c026838b0f7a1ed472586f11c4d1f0e130825f1a26187c70e46f18f8a1c443e188211bc6269c68980090c3e130470e86f10c41269e08280848de3179471885e91c320b6403887c50e22480c00884a300d6041c9ab8dd51a26044407c81c303aa1efc15c8e208cc736dc1f6461f9bce38ac89e8e232542385c026800900da0044a548e2d0716378c251806b247607440e98e131c220274092852107d61ef43da86f11c9607dc71386631c3500266f38e2b227a388c1c58de31c6200242f289a71c3a1f0c95088210fa2187c71dc6bb2d31379e08883e7099214ac6f384450129379e02a91409bc7104420684051a263776715913d1c4537562f180a11c4e027c70d80091c620b54260865e9b770c9470f4db98bca388c3e88409134e36deabf86209b6b0c7c70f4db1886a025a6d3c09f29f5367e12c8e2e9b3b041c162825708221bba6ccc4772ef5208e70a862383ae38b20e7c0cf0bce09648f687670f46188c31681cf1c4d188e1ae801125da12c425384b31c4a38a471680730c4607e470d82d30c4b49fc70a46238bce096415b862304721d9c4118625233e21bc3d787610f0e4f0c1734d1b8bce20c468d41cf84b2070c0e784c9047a364e18c8e14847b12f403985e704b24d9c70d81f923da188c8f082850e0e385ca9a84771c464d5c9408d12839f073c11e8e20839f073c0e38e2d0ad6384a11ece29001238941cc80730bce035c0e18011056e364c70981c50392384471685690ac65d740b88175003a0c3ca4c823d0ece0e843f3845f2e89364e2b58e2d039a38446ea8e1e9063000c00693228f17130ca3845979c221cb48e940098f1600242cb9492801300242cbc26304be344c007ce1725463852004c78b0bca103c15d8107094601ac67e82e506ae00241f687c3240620843fd87e50c4218949a6961d2e8a15f4a14885510ce20944a487bf06d6166c8cf40098576041c3c582e506ae179420784a300d6003c00483f10f86480c41087fb0fca1efc312961d2e8a0dac2cd857d2245002600782bb020e1e2c17283570bca103c251806b19fa00243f288310f7e5d14b0e857d0b2e1ab41b5920680130e2c711801500120aec083878b05ca)) (q (ReplayFast.packedGroup 6 0x449206dc0691c22072c08f818f00d238440e5809f00ce0af43a4874b0e16036c03c8e1904e6073a198cd13057f4d5c717427385b238c42538e291db2127c03480331c5e44b41fc8d1308061cb4bc741cf893e00cc012802b007203e420085fb1c62129c6c940798e9a1e843bb87490ec207e41888273046e0b849624069806601a47188079039e355471241cf857e01a471882d91c32073c16a8e1b03f20af400e80e3059e387419887e304710cc612b8db8839f0afc0348e310262384c16d8e2105aa386c1a381cf023e04ce786875e80f30afc0348e3105b2386416a8e1b03f20b3c70e82db1c4204c470982bd0bc638bc12c88230eca08e2034c2bf0266387416482cb1c363864198875f00d2178c8f68d8d0b2e344a034c3310ebe0afc0998e1d0596386403481311c260b3471082c91c360d1c0fc81cf013a0af42fe8721096638942f5898b1b1a344c03c8a1889670afc07b83ef80661002198c1311c260afc0998e1d059a38841648e1b068e073c08f8f0c82670afc07b8135026600cc1f78e1906623894256c33508010cc61f78e191e8612b468984b31c3e04c47098133026a0af401883250662092a259c2631c5d12b615f80e326110fbe6cf8f4307de38b425986ee801f3d0c2f58d23001d0fbe7a182bd006600740188d8b094e12c425685fd1c52389471385e325ca4bac6f184031c46344c717935707de1c3c3c4882105ca4a143104d8b9e861bbe3b881cf0262384c04e82bd057e03dc01980390dde38942f58857061e05d2377c40107f2178c2019294839f0afc07b80e30262384c09a82bd004a00ac06780d70392071c7168e151c42452400493dd05ae38c46898e1d1c32095c0e78e250dde3674201840b1c52388cb61847726b9073e01c81cf1c5d0afe15f8ee51c410afe15f874b0262384c01886631047071c08f8347031d134e22e85890ae10afe26986f50262384c0e382bf1c3201a404e813502660af406d8823094612847128e27265e5d72411c4d30262384c0e3809d057a0afc70c80690dea036c01580250072127c3bacd9301f11bd6012802b007203ec16280f9097638a2269c025005600e471884d301f60b1407c8e290972362a331c2811c3517f625884ad1e923892269ce310262384c0e382bf1c3201a404e82bd023e00c41408e1b03f20d1c33182770c5a389c26985fd01b5134e0198025005600e424f84a7096211747148e2509a64b92331c11f0eea17f63a5818e857f36ec15f43358bea17f434c43318bf238c425885e3013a38bc20b8d8f0de90b1e0188248857f00c412342bd857a0acc0188247057a0afc71882c70c4505ae19a816a857f0af4159811f0062198c25d84c5098e13047148e251c5a389c15f824f061e36dc1988e110a424b6419ad1572e790cc601882bd05660afc1278135066a0cc4710970f104536de2088db71a250afe33185e30982389c2638e2d098a389415e82b3023e00c401c82811c360afc710837d251a0c3c9ac8e108cc70af41598025005600c401c80f90502386c15f8e210492198c72a45f98be617e215ece1900720b0c71082bd23ce386a772d1c11c3d3ab601c817090bb39d407c485985f256c4adc483f894e12c42568e291c4a389c054883e90470afc70d47a384ae5cda14ec2fb026a415a0f9c03906e5020608a8094807302046898039080607ca040c039010238a4104c4291c5d00e60408e290072129441140399c2a020471482c5053a082470c81c3007207440ea8d131c26388404e82c3252a165e12d8e2e858b04143b8429d8ee2178c1048e19038603d40798e2f058a197c718423d880a4bc2040c0810ee107ce0708094810338bc04081031c3a3ab43348e3083b30c4412d85e9082e148442e8015240102060f982091c32096c0e180811c4a17a420b975905863e1a040c2091c32096c0f981c303b2389c05087a301023ab47728e31053a388411e8e112b9600cc9938e1e847b0b0c18888570bc64f52040c1d91c4e02841048e1904b63bcc71681f3038608f4718859723f649940408e231c2e001c89885e310b2522c15e8eee8b2f082470c806903861c1c2cb93e89a370d4483847a383b2389c05082091c32096c7798e2d03e6100c21b8e2b1dca0224383870b0e664f9471081df03b63844709851d23e65cea0ecc2091c32096c0f981c3229e100c21b84311c4601041628e3103b2165e15b87a283b33b941048e1900d2070c8f5809d1c2607640ed8596858b096c1628d1a83e7082470c825b1de638b42558e2703e6100c2118f7483e703447798e2d095e38940f987070956389c04480851dca010421b8f759c4611dcb0d45978b2e38820f9d1e101b2082470c8f750bc647b411c8e1b03e63e0a7c3c29d1c413e0e07982809eeb208c2558f49aeba389a7a2c6df0cf13d0e08187719c2a0024689429d83aa3852104c29d1b760822311cdb51c410a7614e8ead1c610a7670880f3053a091cb82830f1c4a1f0c6898e1503a2075c0ea8e1323e638b4710877125b10a76070801f227e344c70a862303fe385c01f82071c36027c14e81c31c2a07440ea8e131c420d1c15f8f430cd238bc7148429020a129493e4f439c36385c70e82a9050a2ba23b8c7350e7a1dc43e28f4303e607fc1038e171c3609cc141828522e638727a1c2492e0a178c7128e2f095e105c7264eef9c3a) (q (ReplayFast.packedGroup 6 0x1e471680db057a047c01881f90e46072c7108031047107ee263947083f301e4716800f1c2602840f9c56b1c4d04de03c8e2d004a00ac3128e2881b70094015803901f60b1407c84b91c5101e601880791c32036c16b876700f2386406d82d700d238440e6808f1c4a148415e811f026e484c04f92371c3504de01881f281b701e470c80311c4204dc06d8f431c3a0b2c0f9c1f902bf178c12440db9c42023c712811f00d2384409b92d923ea01e470c81cd0a42019c15e92131c96386c16880da826f01e470c830f00623aa4123407980d2384403c831103e6388203cc0791c3a023c712815f1c6217ac09b80691c22073429082bd023e07e4750921283e701e470e808f1c4a057c71885eb026e00e49364137811e38940348e11023e0b241668e1b1c420c4409b92d882bf01e470e80691c2207340478e250a420af408f8039059e1bd406d9213061e09a206dc031013e198a03cc7711e8601a470881cd011e389429082bd04ae1f8c9b1975707e5003e03c800f1c6200940158039059e1bd442e800f1c6201a470881c5013a023c7128067057a127c26084c709761ca47138e2d1c521f141c785211b6e0faa03cc0691c22036c70c815f062238841878e1d00f207ca0afce1d00f2023c7128025005600e40af8e1d1e86003c71880691c22071404e808f1c4a0af408f8039242614847168133898e167a03cc00f1c62036c70c80691c22071415e811f05b60b547108e1b068e01e40c7400f81b638640348e11038a02740478e25057a17ac25881fb026638747a1800f047e344c18882d31c4104ce0fd808f1c4a036c70c80691c22071408f82c9059a386c7108347062204cc42841fb811e389406d8e190bd601a4708803903f6093c0fc826986220dcc710424f80d2384406d8e19047e0c4471081fb03e508fe0478e25096201a470881c5057a027403387290f8a1c9c8e580db1c3217ac08f849710ae08fc6cf801503ea38741f68e17080601fc89a8d1283f7023c71284b101b638642f58069030e38440e2809d00ce0af408f8025005600e467e830f05f604ec27181f90e4e1ca424b921310ae472c3e285210a46367c11f8e2d1c3a00540fa81fb253a0fb43b48e2900fe103c13441f9811e38940348e11023e0094015803901f60b1407c8e29097212d471693591c4d036e01880db03f23d0c6d28e1c83f3061c06d824f04ee0b4416b8e1b03f2388213bc0db058d093e0478e2500d200c42588e3105b2093c17d827389e204ea11ccdb5048d07e60348e11013a071408f82bd00ce1c843a392fb033607ac70a415f893e128c3ba40db80d2023c0c380db05b217cc019801d004a00ac01884f12932091a06dd495067e17fc349813a811f1f0c68982770bc6036c18780691c220af401980250056023c70c83111c4209cc06781cd038a057c7168e151c26130c91093dd1c3638740fc82570472478438384ac84e701a470880db011e38641888e210f86344c13982770bc60c3c15e803906e60b4e16682d31c3a386c7a182571b4d023e3e18d1304e6036c18780691c22019c01892352eca091c7178e1d1c360b5c7a182631c42072c04793ed06be1e24bb742738ee2036c18780691c2200c401c83ef04e61cb476c8e312732386418890fd1c410fbe24f80db061e00ac018803907de038c717826304b638749448e1887df091c1f7427384e6034424f8033095b022420183f884e7036c18780691c2212b471484a1094e12947138e311c5a09cc70c831126be3882256c033093e047c06b80691c221c1c399816707f200e421b8e2b0a3a399a13bc03304ee10021f7c5971c3109de06d830f00d2384401880f701ca093c70c83111c421e1470a40db81b6130c71680691c22127c0e684b71c520b1408f82bd097a389c05085952425073e7148039241e385206dc03307f201a420181cf22aa1c343e18d1304ee386406d8e1d07de1cb421982bf857e388a1f7cf432f1e38ba139c0690062129c2528e311c5a4e6417d856b0ad204ea06dc0310072036c165827284ef1f0c68981cf22aa1c3439d91cb08060af41b882771c3a034406d427788060af42cb827701090dc612b87a304ef001c11b41cf80d238440e781cd1c5a00e42cf41cf84ee388420180691c220af408f8033004a00ac0b287c30802344c2f1872d086e38547148e2f27ba0b1472281ce84ef100c0348e11057a047c01981cb02ca10042f187c31a261cb421b8e151c5238bc72282c501b6073e0e78e190bf619ca0e7c25b1062215a06dc0691c22019c15e811f0066036c16782cb059a0b247188e191c42386c0e5809f039e1efc1628e2907f210dc71785e7224a472c21c873b1a261cb49a341378e72449206dc025005600e442e408f805600e406d8e1d026e38640478e75251109ce41f8e310bf6092209bc08f00d2384418881f901b638740e5809f00ce0af40198025005600e40e787730f7e09dc32b8e31059e217206dc0691c22072c04f8067057a00cc06d8e1304e6389c09b8e190622023c0e787bf094212ac70a8e291c5a06548934137826e023e26184c5011d04de06d8e13026e04e419a83ee84e7036c7098139026e00cc25e8273095a3862139c4bd01b6384c0348e110396027c03382bd023e00cc0fc8311039e1dcc3cf87bf0eda0dc4170856b237a38b43b1859d22aa51b20e7c76125a6) (ReplayFast.packedGroup 6 0x27ac5b686ed25861b24126975f05ae2e8c1b3853302c63c9a54fc6ed153d348e2bc96249a270dd48434cfd86864c62366c6cd171d2a7e18286910d951b3667e863902aa2a0c54f88bd0d9a14ac5d1857f2a6d1b3667e8aed0db61b345b689eb0c8e19249618ba5174e183c5d1917d046a058c9cd92dd04963c4267ec6ed29412a7e34f8ba10b0e1a745d2869b09222eaa543c57f150d206e40d85ee89a3128c2684a7f8a5a53d238ec04707661c7405b4a4fa7163f64427498b8a9e4e2a4a3c6552ca924fe3439664926f14dc696485d83c2167a42bc52d03e5214e1b2922290a315f4ada483f8cce4cf2418c69505f60be4a2694c690470f24bce482190422a041a88a7e90430d5c1a98a9e8fc70d6c1aa8b8c8faf1a7c3eb47d59bda118c6f547a19c6e3cb23bbc7770f422d0a3e8d32507f11f0e00f803102b11e8e07191368f434fcc3bb83a9166d1e7e0a8814b20711e2602f92ee8eef423c9f947758216032a3b9c58909390ede13085c7010e52fc1db4771824643223b6c05d00b206fa3b4c3af2aad1d9e318941106911d9617989752c9d1d8e9c2976a8ec3089cb54475f80ae55123a6c10b0e97015c0634749a64a0ff239dd2e10d951ce627884ef22511cbe9338be88e5b1504918472980620074116472780a6024a391c3552bbd1c867bb85c71f691c3e2c696248e1b18eca0546f98df2413c7ff82531c1d1be649f8daf04c23f5a37ac90d126e3de2378d6c506151bbea0285dc8cc70ebc6a1465787aa2322312c5b72c0d188e36e849c8c4308942fec151061516761c187af0b0a1b622cbc6810b064e4a291d57510291316845905f068e3d8a259c58302824e4a1f7c54f07dd12b62a097ba87e702a425f93d68013002473c8e59050a39ca1f7c5390a8633821f6c1d1242d0dc618c8a4f0a5a295a198d66906623a740bf8d50866305f40bd8d3886331504a6b4317947a150452242e581e60922169ce071c161b8c6f042d19b1210746fa42c799fe4eaa162c071047d0afe27486a326f2145c29583a52b590af61e685150d26531a15bc64f0bbd0ad6397814685170c5c28e918884ef09b4178836f06a60d22134c3672a11093e348868f02aa5e6411dc30b04730e94b4b4237874a5622104c35d2225081e2c78513087a5e620fdd511017907ce27283af0b0213e20e7c3c70abd047600e814b2be5036e1128157061503662bf97d2810b037caf181192e96126203cc651284d01de34a868d067100e616d93da801b251c1b3836f1419002e02893168013002482c828b1fc9002614882871fb9001e36e81c0800738540018239022e387415c8e21056a386c15d8e31056e386406c80791c221f0c68980071c4a00243838e5d0a4207ec71640098472045c70e80071c4a000c15c8e21056e38643788e54800f000c15c8e21056a386c15d8e31056e38646da9116800708e473a8003039e132411c87c31c8a0472001c0030472038c01c8378800708e43e880030f86344c003825d04ae036c70b81ff1c31001e11c80fb0f86344c03280791c2238840e580070f7e1d843e5870701ca002c71180091c320c44776885706e2073c2f1807703e64b54712400980061f0c6898009007e385c0ff823901c6091a004c00300f2384471081cb0f86344c032823901f6001c3e5870701c6385418c936f010a385a003c0031c4201e4708823901c6037c004809f0142003470d8e27000e385c100974b1c46036c005870723c2081c9b78e18840f0c4411b40db8472038c3e18d1304ae091c70c400b84721f0c689823b1b25001e00180791c2238843e18d1304ba001c70c831111b1001e6ee80039c4208e40038e19049e09a47118d930012027c70d82070142389c11c80df2e96385c04e8e130016000c18780791c22072c07d80e50f86344c06d8e1d04ee1cb404287070e663dac71292d90ad638b2042c7c31a26097411c80fb0412021213bc16523a25e02134c2390fa2093c04f8e1b047203ec3e18d1304d21c3c3c48e2f04c60b941418f0484d31f0c198424f80f238440e5823901f61f0c68980650f961c1c0e780db049e0afc70e424f80f238440e587c31a2608e407d80df01ba002406d8e1d1c3e0c6c193823f1c2e00fc12e820924f908fe0ff8dd4800f01e47088e21039608e407d87c31a26001c2cb8eec800f0c3c03c8e111c42072c11c80fb01ca1f0c689872d1c2a0c6408b8e1d04ae08fc7118f6b1c4a10440038003001a4c6c3d1423f808208ec20e927d0e0e00348f082368477010420e89a6811312e4a38400780ca1f2c3df927d22ba1c1c3b080070112058c11b4239807207bc70a41f98082107469a41f38822269a0afc23b007e3a4a09bd1a90491036e01c923b1c29023e02a913e80f30024756406989461014966400f88462752004c08f1c4a003c7098009095e12a40f98e2c8013023c71280691c3201e471680250056385400481fb1a2638c406d927f1c52367470e928f27b1036e07b947080d301e471680691c22019c15e80db05a20b5c16582d91c36388470e8e31013e072c7a187290faa003c709808f1c4a15ac4298e2681b7036c09b808f1c4a01a4708811f00621f0c6898411058e178c1f887c122aa091c187946d0c45036e09b80791c5a003c709808f1c4a01a470882bd0062036c0b087c31a2615ac713815f0df1036e3b880691c22)))) (q (q (ReplayFast.packedGroup 6 0x136bb191b300990c061cf8974847f38dc3d083011c710136bb18053227e038c9f5811501ba01340ff806d047e17ec22282f30bf244142ad430188d23cda11fc053227e04549508672809b014c89f80e327d64a848978301009a5d8c029913f01c601b400882f327d61ae411f84f10d310c062f9867282d30d9c1ac91fc809b0134180816905b24dbc9518e4d2339394e76a87bc82d3014c0ff8169060201349058e53086a0cfc1834e53a54639368d58f0682d3394c0b4404daec644bc02692a31f8501360ff8053009a05a6bb08248809b1104201806d0bc609147a584a302d21cf43e2804d1c9a0fc428f8fc721e604441f94169861e0c0422092a31d6a3f1c090817b0a3e05a27a5c43525463ef2026c4a30099394e35c8301088210d402990a5237a17fc95686df0ca21a4c2de92b0809b0fc4026851f21d10c0621a92431f7a44bc7e184a308823f1c02981ff00da4a84bb1913f011a3e4c18780dd01c603ec72993eb01361ae4180811f05f604a4095812f1e0e3d2c2fc851f038a3f3415d921286030c046ea51bda37a07fc02992ad048a4a840468281055946f6852843528a546ae1929762a3530fa443a51a38d3648ca8cfc4c108b9464604e91f0a223441c8889518a31b01541f1518b894e54128c0c3bb1c5d45e62059178a2ff576c29c8a3aa2f34bc402097c29cdb027c04d8e6ca2bb3d0c94c973ca18b193c8628221289944de2c083af2a82198a89ad5db14ae1534658512d8a36147479151278d221a5430046098fa21822891c35f261659f2829d053280659f2404c69d10111e561af8794a2371534adb511780365e2a881c6a50c261afa87fc36521b543f612f92489d3f2b0c3098a6c9a7734ec0be8e9ea1b70e0c86cd23d2455431686285d8a193432430c861d18d14326ad98b28a18b4e1411485e0a1870884b06508f86ce4632838d07124e506260ce8188a0e30d941b78a92a0b315fc8fe50578afe2a8a682cd0523f941562bf8aaca0a70d7c1a5504195660d9455250339d6a40beb8f8f068b834d2c2e08198956715ec55950298d2a0becb065013a27e112a640cc810caa320a806cb190c762c7262ccc591c2a323a803c3650e09401634886972e0d400634a86910d2e08349b44ff3aeea15d27f2c36f24453f761b791889b1f16348bc4d8b8b0e362a488c6411b1d1fd635589108a5f14bc3fa43198a9e0c62726c4af1c993f66356957c915f103c4574fd788b65f527eac63f20813f3e12e97a29f0f040cbc74f8383ae07ba7bac4a72e8939160188e449c631a4c7184189838e06227a4c25727cd3d0e25494b09c4f10dc713423d894608f2796c65122fd3c36150918a9de7074c9074eef8b1a592a776c0a325153b9607e977c9db700ecbc94ed982f65d02756c51b2e7d38ae3248e2a9d53161c9bf474d83621d3274ec443125538fe04d8e3e821f043cbdf4e93805e47ba375d4db0dd539e617d96ce9ceb192c73b4e738c7653c2733cd852cfd204e31d88129cbb1904aaa4e558d6a1802722c01d2d5d38c627796fe9c5f1624b6f4e2d85f256e2715c6ed2ad12d7630b8b5c9c530e441cd85169c4f12dc42f4e2582163bd2711c43125bd07f608581fc9c4301748c84e1f838a5e1270ec2872f110b5616a93708e2b10dc96f40ff81fe1c5405a4d25881234926c4c4d70c8e196c1fb955c85a30b446c48415081a101c6f642d185a2387421084191be5387686184271bd10b4616890c4924f249c84b4e1ba472174a70cc54f2a02469270bcb510c32338a70ad6e51c2748f44c548cb8b2a232a708c64b2651382e8d5868f26e5381e32683d3291e531c34985bb2f324e1ca954df58f220c526f5c5951a69378e42a921106951ac63588fd49bbb09249fb85bb0bb536ee32397b89b730504ab54db78b2a0dbc9034da582c63692401d22d1a591f263e488029b6b1ad4a86944929d60b649b74daf8d4e4e726d3c44f25aa11326d2c36f05e21bfa3fac57b0fe9367e31c91808a47148c9ad4d9d8a86532a108c24304211ace17886b29b271ab41b2924929561ba26c7c5812b1512ce34f84b29b1b1a6ca734d8ba73636649bf45ef8b6217ba6a8c3db1db51c062c181410e0206e269cc3d30fb534d69ba94ab2a990b4616890d8953f13a4acc92da926318ec3218b9a922316d4a22429b86b602cc2c2911b0535243e11396988fdf1914be647698792531a056c05f01591b3667e86cc826f0cec19e82d7026d1b363668ba115da2a7c4f5945d0ed21fbc34686b50d8a5bc45d18ba7174a14cc30790ee8fdf1b3457689eb171e1bb4364852b0fde1a4cb788d3917511fbe37686c90a5604f43668b8f1742244448789310c8e12442f08579074a017c28097a7117a1fba498cba5153e1b345b68aed28ba1da4137927705fe2e843c4869912622e9c11a860f20660ebc7c28b9f2c524a42498caed28ba09bc93b91d516da2444487879f1a6a45cc17691b7126134d613782cd0f4624c23b4c13d0d9a2a7c5c786ed174234d436287692bf204f45d086ed171e34d43628769175214ac4f582ff15da24444878d390d320cd438c879f01e656ec23386df0c920e8269ccba50dda2e8409e84e31a722e7cb1286492c5215e445e87ef09f534e631d8581075e590440982612ad51da65768ba72f6a18e432386492e862e945cf8ba909c6183c2c087689a6b) (q (ReplayFast.packedGroup 6 0x116403c48778486597a439c11b2511200e09481708fab1f5469344fd87160eca078c2270c9e3cba077c877061503b60aa937b0d2e5e6206fc15526f61a5c289407384ae3c42038d15528f101be80a8dc904b6422a036c60f294900a629994c0804f161c9c640258f5e542200ccf151d89001607780df000a0bb427e4005800a009427e80ed247601c4113880301e221cc44b82dd1162006446189a306b2495c3538992803303c427e802501da48ec0388873282e0064401889711620b7430c88d12b4e0d644cd8595118d0066037806d205d001632586ed294200141a180f109fa0094076923b00e221cc44b86ed044e200ca0b80df00e600a400c802710f6541c79683e290f722c416e84c9124a22a445d8145117d200e01284fd01da48ec03888730c9659fc401487386060012038c07100da1bd2401c0ef09fa03b491d864b2d3248fc003949e804f03c401388b7028225c227ec02501da037c038806d02c307bc4a140f1916203c445088952e4e14dc803888481e35c9c27e402590f6058444686bb004a5af4078855b113613a4103416181da037c0f78873111a1aec01280f10a56226c4788937109a2014401852102c216aa401c07300da53746bf4161911a22c407880250d76226c4788937109e1ebc439816101da037c0f788a50a56009c03684a30a42200c36b83872f4a5e5cb8f8eb491af0714bc148a590e6223435d802501e203b406f807100da07bc6ba81791d46226e0aa855a90e701c4037887301da037c0f78ef690e721cc47a80ed01be01cc037889b03de3bfa44dc0ed01be17a40f7806f1e0d223643988f511fa5af4078855501da037c0f780f1000a01cc038806f0ab60d0ca4d8ef71dfe17a47834025914a009400c888d02b203b406f81e701e20014037855b0686526c43d88ed02823a6a446c0f12d7a155429588f111fa22942bf90c690ef1a5c28b4873804e23a447c887710e65a24479487780e201cc00286030ca622c443b886710e60d0ca8c88d690e721cc47e48778c761a7443980f110ee207c2bd88fd0aaa23b243bc8b106a22372439c0050d76255c03880730c06194c078852b222507660b18f0281e321dc439802701da037c039807100de01b40f780f112fa22344bc854f0c0652d47e38f031b063eec3298db3222612bc0ec40f190e603c4039807100da00a422684c909b2226c301845d0cd221ec07680df03de21cc01388eb0a9e14e44cd48eb80e601b4a5a8d831f763efc7c884a922dd226e44d89ab12fe153c4c5857d29fd21ce43b887311f9225e037806d112735646a4817b1a6521de27e859511e121ce43986a500e601b443b88450d825af422585410a9e225c1e6889290ef009c3f4887711d201cc036844a90ef21cc43d96bd11e60f3447683a50a9203b406f806f00da07bcb1b950290e754e4426880510f621cc43b488182aa46aa43bc07300da5af422384c909b223ac2a7857d0b5921ce30585b1000a54e4422880d10f61fa435d83a50b9e35046a182130da60d14b5e88eb05e60f1c18588ed027a1524280487184ba09446d1437b9c6e3ca2102c0c30ca20ac20a2c36714fd01a60a2961300d102e605c838483e3033c04141bb8c8216c4102400581da037c0f78929000a224c1bd88a11162225449b884510e21e5c44081f10b1e05540dd81872dc222120f8c37b1252228444a8937109a201429b86a710ee07c48d2400592520dec4508929000a21c60378071066e0d74489889483e301cc0f88f9900de3bec2908929116201cc038806f00da07c445f8efb1f323df46bc835910e6495a002c92d0a8222c449480ed01be01cc038806f00da21c40f788811df63e647be8d790d52441c188939d109e12bc0e687af000a0e12496c54109e624a41bd80ef01da01bc440855b1e3a0dcc4ac4929925a01bc0368d6312520dec2ad492981da037c0f7837b116203c4076806f21ce52740aa8efb1252266c290859f1f3d24a60378efb00da358c295949d00e23df4078896b12520cdca4b835d0d421b0499a884f1f3e1ebc290838306b222fa494cca30d8221344028929115214848d2496b82c60c4445f835929dd256e0aa942f2f3125664ac807300e25db4188851f203d256603789591e32147c843437ba9760dea4acc07300e201bc4ac437b81de03b406f807100de0dec27e972303de3df47ca83111df52566bb68f2292af0d74038806f068a0bccbdb495584ba36aa464ce371e4d22c6458973112d6256c4aa85951b5e25640aa91bd0afa255c27483c7119146f629b90c78b2a200a458c95b1162165427e896b19f314dc4014ca38d4e1aa44944b6186a60d5454748af915e2d8467c861b19752d8630a860f196d22be59e8b610c1a2d9203ec8af1c0601f486e46058d2a1a4434b860519460cfa6fcc06126850df607b837c915f431c4578df89bf719341e9858d1bf5245e1e685550d921b6c36e8916a1f3183c87c45ddabfa1b2434685dca357163c28c516b8d1a1a3c2aa916aa17f16ec0ff85daa16f118c41c4fcda8b222743174e4f9c9e06747584f4b814a53a23c0c2170f023f5279bc3e107ba1934a75404d809a1c9a76ac469008e10141c580692f820ed20b5c52102d5393634e869f19c938e6882851686e30fbc1b84e379c6e148428e90b49c6f42dc28f90be88f711e423d47a18d320e7e27884ef006d) (ReplayFast.packedGroup 6 0x5bdc2bb4957844a0c2c47ec0571ce923760468448918713242958873a9fe4e2a3bbc02112ad1db63b687770c323b7464347779dba2c9a3b6cedd0eda18648038c508edb401c58b4557964e18646434085810a1aec2af95db0eee164cb9486b90022155c12282430eda039407a84b9098619cc2ff8dcf01761b7447e47778d76157c04284e920ee3aa42c38e2d23e225e23b6c2430d72004443980bb118617fa05dc6930b7a02ea2abc0110c02481434985bf0b7a1b7405dd1cf0a25021604286a30cb6194c65282f3271636cc88988450b260d743f487770bf2138c05d85790b12162c88c88e1241d02ee17980850cb61ae44618ca50ca643246d9859322260d743bb85f909c64e2c42287e906ca1aec2ab8c3323da02ec0f591f720823eec19284fb1e0605042908aa6817702143298ca522260bcc35d85570cb6197435c88c30d4636cc2c9835d0eee090c2fc84f109de00442f987a1110a5a6439382250eda0b142b695d90176226c64c91f28eef0bcc35c8e3112ea0d04b7b82d389a615da042c0850b263294864938b0e0a401c4268c3323da20146ce4085994a1ae404286dd240a162c86140858d76155c65282f30d72004491882450486430c04280e501ea4a3c04a837905a6135433996ef00f2265c180888485a700441ed877705a64c9425b95eb1ff1021665292312186090c12286bb0aae0bcc35c8011118617fc34985bd0f3e5a648ce8727063e48cc36d8777010a237411292ee810b1ca404292ac8eef1a8c1ed95d91cde326447487772bbe186477f52338dc236142b752318d72180c300914f0d2615ba8e7c157239d48b62cf921783ba15d2907c8eb23e7577c474d1f311d232d255ec6930b3e07840ee8abd074121ce00886df0dba16348f7866f2c3621ca78dca690c322aa205dc5890c9215cc0c980f909ba162478d856f01760e7a652c545241e186465585311949483e59a85311665481630191270c0216f43e892e501ee0394ac952018c2e2c628fdc359104147de0f58f9c810b22142c880bf2c5e5a643b680851d45430e35d856103d63e747e48fc5063e430a88cc61d0c2e1ddc27c8b4ca01b2a9480695a29ae344646b84ff9910a0702169ce6f05a64fec7fc51f391d218f464d51f1af42144a2a2c61d0c2e15145a651ef8dbe1b743384c339ad2185c61951ed941e185c50b51eb9c42145a8eec65b07ee180a8eac35915dd474e25b87d0a3a35d742244daf8b2a36ba14dc6450535473e0a78036a3970b8492449759c6225d2294c6b909c61a4c34b853f06820f9c0ad8528a38305443cf88770f4146ae121853e84e70654139519989d238b4bcc83cf078e0ef47228036a31305340024cc18afa15ec660517f8ca6444a8bbc54f0d46262c92b884d04c645da8b7cdd50f41452e1cf8764a29304a419e51359cf25b52894c5952c59442e2ca85371b6544161ac9034a1f304ac0ac488d91ea2232873c57b0afe2afa862cac306b62e9a861c6e31f55421e2c888dc995340a46378c3b196e2ff48438ca918de30ec1a8879517f9421e34e857b210e18ec65e508786a21abc6db8cb0a0730d6ca14502f87824e6a814d029207240bc84390c3143e262c1a58842a187225c5275087a05e3ff484350399ffa40bc81c94df149d421e1a890399226319a817cffd122630d2814cbd317c638544ff434b86de443c908834b23111bfe0b186fe8697164c814834a8f2b423c3ca85932053061c83b4ec59d8a144a7fec91f17c6247c1b78c229fb7083413f4fbf8d3a503a7a5c6432c2d3cbe2bf91a29e53184c6594f2384da588a78cc5b318d93c5647a8512957b04ec32b803691d715fc2be8abc81df145c07784ed09d6089410f803691c323844758c229a575dc46ba4d2983a605d23eac7d51a5611842348d288d670d7ca4486b29dff30dc1a88c689df756ac7544ef7adee4af244dc89b18460d5c5bf4ec582aa3b12304c6930d2e18220b5c1cd024205aa762c6972c6938e63e1830a902b0434065476f842e4d6c17088150ede43e2002c0051c713a8e0028f4a8f4300143d0439f800a0e7a710c0051c413a6e00290c49d2700148614e37800a40a2703c0051c0d1d8600287609063001441846f1800a1bc239cc0050e711d8e002876287e700141f94dd5800a40e23cfc0050f3d1d9600287649aeb00146ea4d59800a5d2a01cc0050071352600294989a8700149c24d41800a5d3a699c00523ed349e00294a899470014b654bcd800a3f6a4d5c005179918ae002862a93470014b4d499b800a5b124c9c0051ff925fe00296a492fb00149cf4979800a4ad24b8c005289925ae002945692b3001494b4957800a3a4a49bc00527b924b60029292925300149b04925800a452247ec005229523e6002912881f3001407c4037800a00da47ac005220923ce002910a91e30d641c348ed875e28ba2cec3590b3922f645e8aaf06b62e3a475c35106aa2aba466c643119923a6320863b193d237600280c3132e51849a791f7037d23469d186812bbd230e17987d0917f0e94a8d85ac9177152445048b78c8618ec5d448b18ca2030c15748a98d52468a452c6190c162ce2450c9112845226e1a98351171d198e6549659196d07ce331951703e5225e8bf9134912b46642d6488d87821e4a442c00502a25b2243dc0050186081417482eb0b22265c0df8f4b09aa))) (q (ReplayFast.packedGroup 6 0xca43828303044e088c1158d8b006604d41fe86990baa576454189a5018a47fc26e96da95072abc541924d14d9362e0088d431aea531a382c12b0d76021432380bd1ae2576c8fb831d1b1604a41854279ae3229ca095c0850c8e39bc0b58e170d7602f40f58d7111ee576c6b194d90f860bfc9c58303109e17842ed8d8b0f5e0f0c1eb86930d1a04ac765835d27521c14889865304f23b742448e749dbb164c33786dd2f3509e61ae96f5104246bc13c826f018a395c1c18aea9d970d04bc696bb01e603dc16591ef0b3e134c2b74e6f8e4e5be42f04e179c2e184c30e8a369c2f275430889de91ef0f4c47b9670957f2afc30e8a709b1700442f083c312f935c635d80850c8e00442b0948f07a637ec2ec88ab8b76473a197c4dd09aa03e20b5c0850c8e004435c87db2bf216dc030816b291e5734121852882d71aec0428647017a1f6cafc8d712bb6157c03085b70d720c3c45583dd27624594049839102b2512485295ef0ca60c6c19790992142374c7658f1d1b66105c0b54d71810a1f6cafc80610b6e1ae400883c32b9a25fc12187a09ad312149c74cd182e20cea661c35706b22a22652cb9706a630aa62cc57b0afa330a616cb9906a630b24c5c54114911d061de89a285bf1904b97413f9316213c3d7884d100a1d041ac91a511e245dc2cd85990b2a098c16f82e3027e484c0c14085810a2a9e6528aa719a2184c62c4cd1963238545944ca58c16186458d89df1c2a2caa64ccc990c1618642a789de9933153c5534c33986616544bc4c338b2a24b25aecc8f0c262ca2410c82123f60d541ad8b7c968700d4010822c962f182c30c864116892af63058619125a4fbc5a24aa793ba184c52c497996aa184c6754975a0ee12fc391495799a2184c5a1492d8d76182c68b48a5895a184c305854f13b92176289843d0a2d21665ae88a516ba3ca459b47f1a4022c423b6c0272eee41da391c4e90b0e17ce7f9812b0ae9111631d8af883cb0384b0f40bb9b9209847f4408b8d720ce419d824502da519a042c2f301161ae4008844505e6022c04280bb0d7217c434981e5087a4de205dc2f301161ae42f8808b010a1a4c0f283c7017507962c3851681770044179808b010a0e9405d85bd0b7e16bc35d858726f2466455e852b0d46196c0f240bb811602ec35c82f3002211160ab814f1baa17c205dc085011602ec27490771d52161c28b81db078e465c9ca40bb85e6022c35c85f10116021405d86a30a56111417986bb00221a4c2d785bf0b7a473c83b858723325bdc28b97b7074a0f1c2f981e58ce65a6416e82130d82211440681e5109e1ebc426880529f2155c92483870ba30d6455341e58da61744ace40bb8d72022c17984450be20bcc04580850d721aec00885bf03ca02ec8ee83410dbe1b7449686788be313a434c44458be214ac391865322161112391c08509b2022c35c85f1086e17fc2de953d1d5117c66c5808a8acb1b9c43787af0702442c2ab452991ea352219fc4d709be03e2169d71710cd082636e849283bb15040c986192ca1064e29b8b4a8117021435c81930b26022c07b80e509ae196c1fb91dd097e19cc42c85ff067e373c2de81e50cde14ac36e80f701ca373cb7784d7059a454c89f8449074a4adc24c8079247e0b4a045c1930d7608241b8855b0116167c0eb831b1f39022e35d855b0412090c12280850d72004404586bb0ab60dc41048243048a064c2c980850d72004426c84df01f2077429489792e5217fc2b28dd512ae0bb22b2d1ef074217fa294c3e7066a138c3b642d3861604f43829041271621143f485011c2e2634a0d8d688413064c99a82f30d7221741a04193810a1ae435d855b0326135c32d83f723ba07942ff41938d76156c04286b90022064c1798209048a090c045c1e501163484a9987a081171ae404282f30ce617fc1fa808b00221c8a045c01105da022c01b822d025a0c2a166c01f12ad082635d8371059a194c042855b03260bcc16982090a51022e008801f003a022c2b2844e8a530bcc35186b90d321b0442187f10a5211162ab911306ca314430c8b1685a7197434985bd0be211342229533011a463489f8649022619e436e849909a65bdc90c97b6859b1ae417981930d76004430086730d2616f449697b7059a4864169492d8b7e0bcc496927702da255c6ea492d82e224b409487292d3115966ba805f061507962fa85f3089a54cc8b1867283270bcc04284df09b21aec2ad86b9002225d46198245048603e40c98d2112f2079434c8c991ae200da0f2c08509b2137c61989750022091407c81930cc2199412182f30d720c7c19287a10d320084a9e856503ca15cc2c581ea8acb15943704c99804232620c9c6b905e617fca9a8243048a1a8c35d83710022064c391c9570f41064e66982ed23de15cc0c98ac92bbe20841ac835b0e462df264cc395202530ce4ba808509b2132435c86010a7e194ca9a86bb06e20bcc10486a30d760dc4360884d100a1ae41a096f70ae615e42d649758022021426c84df0b7a54f42df869305e61aec2ad8975048a17d42f989791baa255c1768c3292f3007495b901292eb021426c85bd2a7a0bcc35d837112f2194c4ba82092f6d25d6349897492f3021426c85bd2a7a1a4c4bc8c9903b615da64cd1d9186747bc2b74979810a13642de953d0d260bcc35c834112eb) (q (ReplayFast.packedGroup 6 0x2de21a5c63f0c86307a146cc2704ee320a144c0850d760d14144428b9262561c648428985122b942b28e170d52021434d882120e23c6c1ba95df103e41ac178878f10ce0c54145825914e50a26144856510421114042837504f23a7c7fc905b051a0d2c66984d908e619cc295917e8acb02141ba882105ba1a8c74f86290ca61592314d6fd20b60a3441092772dde0b741448279211a18a41a5863919a613642c683c7093a47fc776912706090d2e34d834b10a918a634d8ca71dfe44ac321862918b50a361468b4e851334444108289088b5bb4800830485133a7c042837504f238e4835905b201a334c471828909b2111433986190a822342806c6a303ba577a7fcc69b194e3bfc835905b05124162146c28d04da184274fc0851d3e49a277fcb0f0c3230aa688c821010a0dd40f58d111c720dbc7ca4d119042021468882f5246a449c0ee86531dfd34461828d11060d3bfe042900d22263a7e30c8d669c730a34308846b0c7e2c6a572d5a115c9385e0428a670c322a62688c7291add329e5748619170d2f2e17a8e38974f580c4794b638ab6113a5a7c08515fa18645ed4b1b8a82568a471d63b177618fc67148c391c6160c4614af788e65f4257ac0850afe2a62557c47311cd11162228af48fdf2e5c352c61915d518460428b750c322b9a235c0852c7e3032146c085183e1864585427984f21aec7fc8611051a09e45b1869b1d3e344423586a50c262bb43f788451232385a352c2790c223444146846b1d3e2d8c34d8ba70fde211448c8a36851b021413c8b630c223bfc57b828d0d4a184c8738aed1d3e2c6c5a7835b155d0a368738bf9051a431465386a90a82577a308c27916c6184435d8ff896c7021435d885901e30d140784af78b1a19241e98dfb2bee04ae0a7812a8c3b191431e8bca8c23184430e827916c62bdc1ad8a7696c72d8c354827921852d8e308861d04f2425a58dc2791676184c65c48b996c62c2457b8b1b11722caa066c69b0d82033442250c38c2218745b18af7288229da84bc08516113fe605e88589dff09e442c4d11810a2c043098bf881bf163c0aa8d1101be144c27688f89be71c8c9bc4c9f993e2e7c31e8ba8993f18fc3228c9e9bd30d9c8fe427984f23fe245bc8b7174a18fc65a4dcd8ca24bf23f8c3c505ea473a13cc27928f6185c30e8eff21921fc42a596a2930f1634af240b18162261c6f4841b1be52fce6e68dd1082e425a32dd099082e374a13cc01117e609e43ed83d92bf2021411188f5218603dc32d96ef048e19cc25b8602a187161caeb922d0add40a65f58a071c2a2f6a809cb97192209dc6154c6586b62e5a5f9c54b0c2e187477f910722ea40a255fc57d188123463298b8706de444a2a2c3450c5509e62a2947b0d76537c2a282790d7602f455f86a30d82213c3d788d1117a187485048d1810a234430e8c6517e62e84170963091a32c945819527162909e635d94df0a8a1f6c1d286bb017a234436b88bd0c3a428413c48d18a8a1a8c3ed83a50d7602f446886c10c3a211487390130fd253045d1863f195d23462a2857b0fb60e94351939711a25304579863f16b142861ad835915d5423e338922f0cde3dfc301503b86a20d5c5c3502995ea2d7c13b87f0917309b445c5013a1ce577a2a2c54521913fe60428f298d7640a278ec5a1211d3bfe0428b070c3a2fda2a2c0850d7640a430e85450fe25a8c0428b010c2e2c1a76ec5b70022523c2ec95cd04861d8209fc5d5027d3b2e1e197da90634ff44184e93825a0562703c2e104e1362e2db944907225732216c75b085a18f45cd4d718c8e0f243b94761878a1d826aac3d32fb532761cf856e955f18fcaef4a71aab6164cbbc48e3967e161453848c38b0229ba0efc5b9115504de3278e9280ef1a3434a8693026e04a40b880f303be01da418c24905960aaa3b0c5b707b214a226ed1cf0ec112b68e7851688d72cc43098c9c851b32e431f8ba68257523c00885d90d261a348f540cd903e5f5c31f842c810b04ac0428647002220c406683cd2e4a523cafb86930b76089c8e785170dba238c042864702560334b9285bb079a1a4c008948f239e145c2bc88c30a290336042812b0d761374146822b04460334323875f051f00cc72240cd810a0a3411582270d7604ac26e80cd106207ac2ad86a3095a355441096ed2bbe21cc7c48e51051e11aa3afc0111ae10a3600880850c8e04ac2f083d119460efc35d84dd22ce20c414686f11cea1d7c557428d8d76021409588310ab61a8c00886470bc20f4465181eb09ba459c2568d55019a208413f95df1f1239447bb8873051a11ae235842c9ae325c46a185d89aab31642bd857d0c262cfa5a2c7e9103e1404afa4acf9aaa19ba256c4ad0c26064e2a0819280ef16ec1248076955f5b7477a4831810a04ac00888310c8e514c35c95f90b6e0f4411187a0951714dc623465d8d7219741228600950710d402694488e0b1504afa44dd8792136441195110022191c11582270ee6023418e844f1c0e156a18ec0c523fe5b6a0b5ca8b0c8a2b3a09fc5030d3104ae095816b0d76021405e830f0d46385c2a786c1109a201426e831d0e0a184c1f2813f1585269618195f68e0b29b4ae18b3489bb187430896b116890c7681d8b208257576c6b8816b0d76021405e864703d639bc09596f72716213c3d791f7063a) (ReplayFast.packedGroup 6 0x1d8ea288763056e1a5406d44dda842193ca4782210bc20f6426e4cc381fa330a32bc6970cad261e32489868d670d4435948af86a2414a450c5411141216642c88ae81ab03f470e40d381aa034a4becd1112f9264e4c9926a97ff50745ff40dfa83a037a43bc5bf10ed344e2c48fd69a2316e47654cf98d36393267bc57b270519ee2bf9748876f00fc1db45978cf6165a396c57b0e59335e15d918a9987011c98842cb859637723b8c17f0ee1034e0698ea082bf094c0af4ca78b1241b2409c581102532962c08e5c8ec750843b1462b8c56226264cc8b12cce4d3a5aec05f25e5174688485d116b932061ab835113cd2e4e6408b9306a6309a640c35706a22e0a58bc351162e5164b588c40962f5ac458b4c2d985a0d641a889b898cb26ec1ad89e898672a4c1ad8b6a95eb2e541ad8ab4917f0d4436b86d5019a2bd445093b7117e310a616c9bb06aa28325aed1091851264ea0e8992968f2a6c5cd8353185d2a6e1ab8351171515462a88a9a967f19342ed4a85950a2ac41ad8b90950b0d5c1ac8a8495172a2c5cd835b15712a2e1ab8359151914c654585310a92285258bcc7906a2310a57acc4d06a2320a551caa3184a0d545584ae595ca30bc1aa8ab88c131a3c3044ae586b20d445554aa386b20d445514975a172379420590b28e471c8c22e80f508ce25d256cc37121512af602f83e2954f0eb41d58a3c8edb03d43b64a9b8a76289253cc55f2151258606e80e703de258211cc23912b529bea0e80ed169e4dea4d0c1791e7925e62bf8ada92af084c18195af0ba524b634b8eef0cad23de2bd8c0c8caf0bd48e78657133523ce2c18ab491bb2fb41ac8a9a917322e45548359185522e61a88355156d22ae1359486914b15fc4e244ef87ce5caa1d1c5bd07ea0eec27783a290e715ec2be8b3e8fdf0f1c0774625854a268230ec035073623ca2b2c6c124ae211416e87512ada0ac228bc0110a2d151611586248a2f18141fa899a88d7193447b42798af615fc56c41dd8d4e1aa460a40cd84f203340ee861d0c96145c3f7854508d5145e13c861d019a151426c846b8aca145c36b846a8fdf16341e392bb093a5d7446e446b88d630cc67c4705879a57da30ec1dd04f2021435d8011194e1872314c1eb1f2918760ee80cd04f2021432597130d760d140f58e9f06ea3e52309d1cf2d31182e34b86910e32449a2b2cb1712ae18f45af861319ed151604286bb01e1077606680850d7603c404286bb068a07742ad80851d3e344a28bc46b157a4fbc4ab446b925a25e215ecc2d06ae0d445c4428da07632920b5c57b18fd03360b580cd0c8e021413c86bb00220a249d38ca304461d7c019854485131a5417a82f704e325c4a63416b85122a9a095ccc318ca2ada066c271051209e4066852b193200443239725291e22ac15e40cd84e20a24351827902d6191cb9283cd0d2657dc146812b0af22084066412b8256145a0b5c2890d4609e40b58b5d198611ac26c8db3019911ae66180850c522bd4572442da14229ac1ab8a64851b136466b416b810a182c30c88b8819b568c0b58613051a03345a3864515f10a36537863d14f109c64108085051209e434d842d114a11ac66b8ac90e0a1b64138879d0aca1504146446b810a10b435d82891abe208435182790d3613645648705103e219c373846b20b23442235c541190110b6410828904f211ac4398cd715920a2404295a3085a18a43f786130c3a301266bcd71063a208a439c2790992136456488728fdf1a6c45c926916164fc4573446b904202143518cd708d61fba66bc82104f213645648cd32b450c7602c831c9317153c4c5416b82d618740668cd68aaf05547624289810a155c14482790d760044653c34517ff05544ad8307169f0f3c1de899a95ef055401345578aae57e413c87db077e0a24a8880111c8a23e22abc1dd0aad111622289fc955f16045f246118afa15ec5ff45578c221b5c74f938b109e1ebc1c189130aad238e1a989e891330c14186815113351d76442830a8d4b22144cd83068c231d7404286110e0a14f40c9966f06ae356a308c75d051209e404286bb002218443ed95f9077e1512308ccd30c221aa436095df108a22643cb8eff20260d4c35248c391860d5c1a88b6891872f441a98b6a8fdf577c572828a84e31a6c42a910f0d761a8cad18d5f04e24974373475d84f254443ae88991dfe0d4c3f7489986ae0d44653475d810a09e4a8884d9201a0a2c471854115c918463088b4f06a638e2144c2890af209e444c97151b66004432484d9078e12743ae844907ea13a4013815713360314997956e91330a2413c88992a222b2244cc2890d762abc461861911312abe144827909b22abc295846b8dae2acc314846a955f09e4557861915ed11ae2bd846a9b67567430c8ad78afa15fc5374899913245842c28ad69133160c2c08acc8513208414482792a225c546d982891132021413c8d892a221f6c1df845d2bf2191c847859f0dba4cfc2b94899810a09e4afc82232a225c540799277048e22646d9c653010a36cc0c9966f0a7a1c146adcd5b1c0d36ce04295a3222636cc216859524cd226632385b70c0622643394d11903e1e9c838838295cb18a41a595a2851b0a345c948d1a8c62802314d107109e1ebc888925d2c61159658d8be6888b28ac4f4827714190d2e1a58b750c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c6ea8d488593081445882c92e0d262e369955b2b1a1144af341cfa6f2073c013497daeba124a4bcc57b16e1248e2bd897891b715ec66244ff901a1fa42e5868509fd1fc605380a3055d1aa62d993d11abe224232bc69505ee0bd42ef83c307ae00da2abc63d170115462be8c3c8a775d742234531843e1bc2222cd1111f225f211cc4e92d2a41da114c229088a08e42a78a0a847311141148557047215045264239888a155c114852b0d7608e451589c90d52033475086be888b11142ab82290a6e2812222c4450d52033435f88450f2e14ec32b82290d7659b47468530888b155c32b80cd245621143cb84448a77195c11485570fe2236c29d85508fb318fc31e89ec8a771aa406686bf108a22a4295869b12461f64beb846b0a75248e2958902921f14dc4f845518fe2155c114852b0aa2287c481c3cd2735236e3f882290a56037a454c35906ae26d23f8c2290aae1fc445480cd0d52240a454c2290a561aec11c47f18aae195c4f48a272c9a274a32bc6bb0cae22a41a287f09153236c2ab86570452033435d8d73131618ec48783590afe22a2487c5411445236e35d88db044e50843b183c507b2266cb2d48db8aae195c3548229019a236c481d6530c7623dc1ac8f2e91ef14dc4e148db9376289c2bf863b0d5230b48d148bf844e0f343b1453b947e14ec51747d9938614ec4de46578d7608a4295823906e1155e2a782288473163c2ab423786be5a02114c229046e2fbc5ef8e15141508de114823714565a8c50d4237819a3a6c114823704722a6c32b4239846e033435486bd109e1ebc42287e90f2e08a435d83450472193ca10895b044e243c9e2862b2f5e04f41d283c3189a310c2c08500847308dc11c95248caf03349d242eb9c2a310a11cc229046e033435486bd109a201442286d506a222fc06686a90d7a211440686bb068a08e458942378d5208a435d8345046e2d1c1a58c8317361aec1758e1d0fb21d6a175cc9105160baa1a5c95b0cad08de11486bb046e03c4648423784521aec1a282370c9608a44b380cd0d521af435d834505d6190463c80c30696320c67b84e519150d2e0aa892d2cc10bae06686bd108a203411c872d190508de06686a90d7a211440686d50dae08e4641891128aa4edc63c823718d908e611c96a084530334175834b13fa273c361884f0f5e08a492689e484530334175834b13fa1aec1a28229136e0d6446d87f1140d236e4db863b1c9908a6175834b11061aec1a280cd11b623dc50382291d965b9c31e8e45140123de3618845104e203431d85b32a86516410983a52d42326450189111401236e175834b13fa0d444fd434b819a236c361884f0f5e0bac557834b120623dc170950911e241c247bc0cd05d62abc1a588f711b5240e0668a7d15ce18fc53348f794fa3594a3448db819a0bac557834b152630cc5b5863f1c990d2e55782eb0d760d14066892311b61aec47b863f069618f45b787d98fb202f247bc0cd0d7623dc4ad88c32dce02f43ec861091ef033432b890306ae3a9447b96e6920703343618845101a240c5ba8b710b66550ca2c8d7128b6084c1d286491e5238bc44c48db8d76236c57383570c7e5b9c776862b017a00d401985b904e13bb632b857b1605248e55782eb0d760d1457f8b6b124603347528beb0c5600d413f8bd104da417a752c63f1d49299e7268a66955f1aec1a280cd11fa1aec0788aae9d971844722c0bd09b2547a557c0cd155e0bac35d83450d8621144068e451d961b5431d8d6728fd3b2e76588f72dce0d445ed4ecb8d862114413880d0b66550ca2c8213074a326430896e706a22f5c4888bd49c8b5a84109889120512abe17586bb068a033449186c31c8a21145f587e912b6243c9e2862b17ce04f41d283c3155e1402722c5b30c761aec1a286c32a862114109880d104e5a64b509459027a2f9c1d291371c89256e4ad941d078a18aa762c09528d65174a8e4ea1909e1ebcaa64e9f846a1fd274dc6bb068a23f2175c6bb068a0bac06688fd83d63e823f8d421044e243c9e283050fe223f272ec3c513350bae17586bb017a1aec1a28bff019a39723eccd110fb218aa6fcc35106ae2ba20a6c153029a350a114c58f017a1c1474d83cd044208a48c448fdad322f2c47e92f2962f51845e680789627033435486bb0d7a213c3d7884d100a21144068345283a5a84b30895b17fe08944cd83a507823ca46b38b170705195eb5081551bf2256a175c2eb0d760d1406683751ace422a175c0cd0c763a7c1758ea1104222a432b96a31549195e31d8ea1019a3a7c17586bb0d5258e4109882111522584b518b131a26195cb2d4b138afa2c4c10b8b809d430bac74f863b0d52033435e8845101a22444108e4d1502085c53542eb9d3e1aa435d8345019a1af4422880d1122084cb4c830505ea0bdc73a80a300ae00dc1758d13018d0bae32580e305d640141554e2f89b238ba74fc6bb019a1aa41a295ad074a256c72ec55b215139362bf96e69c8b32645f24e39a8fe27da662c57d19893876066857b168e468a45fc8bf18b52e4631e8b909c2f0d441ab8b809c0f2e441a98c249bbb508432785db0d2a356a6d9c7a3125135c65ba891116dd357e10983a51931356e9d38ca295230d641a88a9094fb0d641ab8a7c83bf18fcbe64023a75e008c0ef460797c22e2a0efc1df0c0d) (ReplayFast.packedGroup 6 0x2f36019814b0de12e6e1d785d2819720548af96db01952e465e68c9c9537015c54d475b8eb62e445cd49ed81ee46b20a6c693029a5e62108c2f9042107860f09076850b044c1584023850a508435e86bb00460bcc14294210d2a0adc70b89ec97c318f42ce4023850a0c2c1668be1004605645e58e750c9e17840978481194d2f86142830b0c9e0b341108e7515372a6c3a58b4581c60a0235ec5f32de10a16afc82848be71a542dc85bb0eb90a1614286bb04520bcc9d3830b029602f4b78916704e25c240758d42850b57e4afb8be10d760dc414280cd17c20f24b788693077e0e94410869b0d4638ec09e86bd108a17cc5a24d5fadde19d2142d5f70d762f846af83d71c761f0c87c815904fe04bc2c485710ef6079407982490509357e35d96b92d312f8611482f317c20c2c0ab814f1abe3cfc6a14be1878a008c35d87232d31181ea288d428aaf181c5f08556a01b14e4ae15005a346577cb2986191e1d17ce2bc85f29ff315f482b4fe385c241427c8c14b05e6087c4428d7506024d3a46ac25b201d04fe9bd813f153d03ae07380a701ba03a40759465227e23527c4caeb0c7e2cb27bbc0a711ab004405188d492ab1b741d042858ab60bb44328284921f490c22648d5801209bc46a4701921e5772142c37103d625543808f771f120a147c84a65811a4a84156470195e2299457989cd0e022bea55ed1f915790c461888de49e1f3c3c4f1853916b53f5e1d490929fa70d6482c429586ae0a54b219508802f0e3c00b8f429f8750740aa80ef079e0ef42988036975b15f42bd8bac9a3f03249fa8d1e8c4b01643124d1f80b203b24c9cd1f165104fe4c9895b01be49ac17e813e9a3f2c8c4508b2499f7551c67d4abd957a347c1854d738a9e35ca128c2510629319610b8c6490271394296881293db0d144f64f718496482cbd548f78a9e23da0ddc3af03752abe06d8305043e2aba794c54f0a6e285278dc22304e1243e2a7890e9e1f153c29b89da9dff41247fd90ef04a2489c83d419383262d6c2968b529dfb046c27042719a8609c2753cea715760d546184ef99baa5c6a777c9c514b246a4528432f865e19ca728c2dd2a75198eb3b8da68be717cc22e960101ea119c2b843a98752198a441c69d24e921e64418879283e221a663cbbf198e02cc56e4e33a1ae2e9a68cc0b31c663464724817d0a1a3942753c35906a22ab26bbcea71aee05e477c4eed878a473a446c157111a473a225c55b08952b662ad8ad88a7714ec24949b58afe26d2775c2dd2b813b8632086d89daf02cc67f4ecb8c1a40ca75fc64909b23a6e1e397509a6f0d4440f86d90f4e1e74bd747d59af605f477e423f9a6e1f540bc823e9cbb0ef48e74df58a1a38326edd3951d51342e6fa8d0a94634f5486b866e92eb28c44ba4197832e04ea6eccd75061128c65188dd9082e42b2518c4230812376a476ca3111da28d2706cc33198937c672e8e0d1be139768568dd9082a42c270bc3d91cb9383621084071bb52f565ea8c2586de0d9c6124bd597aa0d945f24e078ac2537c860476da4c61db49ca4df79af23a6c7cb4df586a60d5c6184c5998b2195446d4d0b971a0d445ce4ce399d2195467347d78bce179481344f590761f5c9d1881109e906de15781b70dc1245634e891499ab385c7034c9b8d5e1b9c6fa88688e5f1cbc1b792671851229e45384291c1a37da466c8cd193619145d24a9baf9e0aaa1d4cebf075233924c1d68f06ca0d9c5eb49158d3e342c54d8ce28917260c245891487530ea41d68cd49d7f0eac1d68cc686c30d8448d4ea58d3a1a7c5244ea18ae215dc36f84792b0a134a74dc40b1f31319634e952c915322a46324df19bc2102c85a4ded8b2a33d23bdc77b0ae12d8644c821f044a1a923f1cb610fc62ab24d0ceeb13423822316d0e90c5a41a26a2c471044e1a54bd44c3dad660c2a215c2171755109e0308c3c883f42247e1441b884e106c215841f084a37b25d3d5d91dc253dc5d34189a0f63dc483490c11dd6062474b40638242018a69bcd371a8a3b5a213c41b084e108420c8e02884f37c421390cc9093002421588489d2759cc5df854713f1391601983e09abf191c2ef40778b6e01da20dcd5f1c8a106c20e8e089c8b37fc21190ec9c5f163c2c883da9c3b05541ed4dd39b1e0f7a6e8c35b1b190c466b083111b5935c644b90a8977735c46d048979776225a557c99b155d2eeeaed8bba9a7b407c0be8f0a949b34f45264dcb9b96179c2f4909e9b9740642f290249b2f2bec8858af29ae34064208901c9abf434486584291bdd25564aa94b71b2e095c7f14955a01e25547e94cf780be3a4a662c05f07c1006666282570031331675f81791e1d11e623c953c987b591c1f0462d8c5a43d2619c03300420562058d32522a61f42001c03d0076000a03ec0b100f92fce02f806106192e9e77094f296bb1a4c3478ba6940328045ae84290836372a5aecdd7083a425253ecbf316b9249e4938a7d29c237425ddc54d0a6a295a5bad45d0e4e0c325b7c30b0d2e14525aecdd7214e104484e4b138d2a16f42df8aafa39e0c1a526ca4d21252a6e624826d177529f6a5e84051b95299e07b920c86fb078c1be9334949b374c20590989403429c6e88423212127b69e2822716ba0c323a1c743030923ce4798c7c847313a411c83930ae92796689897e936f)) (q (ReplayFast.packedGroup 6 0x142438797712c3606643bd45478b8201f41a281eb0d9a151c09d870f21ae586c0ba837512ea003445a8ecb1acd170603e8345134a1b1436682ff0a16141434c870f2c36119c1d0407d868a269436281eb0d9a151c376813b0e9228c403e83a50a12140c3ef97430eda192433c866f24b249dc32982ed24aa05d44c384510b8221d45198f011dde27247278fcc8edb1bb4518876c946707ac8198cd914ea183453b476d80fa5dc43b68ff294630ff451886df1c511d2617f8df50e9201f24d2c9a50d9a0d1409d870f2c365a4c77d49a58a8e106cb31868a8d9b151c1a2813b0d9a58a47f183db0ab238ca366c6cd068a156448646cd8a8e04eca2e8e0d18660ff436648ffa8ba2e9a366c559174d151e1a286ed0a8e1f7c366858b06ea3ff40f58a470ab23eaa142c64b050923364668ed28d9b0d1437685470b0e1f7a2a3c13b068a151cb7c86cd11fe58a4717830b07b64984238826f24ee5bbc2cf8dda91ff1b342a3813b11fe39140b9855906ea3ff4b3196f903d6291c44990b51e4e28cc29089a508e123fe09d86cd0a8e5be41a286ed2b9e11c49bc86c52e8609bc93b88fe919b34ec0bf817b1aa51b362a3813b068a1b34b148e1c8d9b151c09d83451c1a1c3c96e88cd04961b3459b8a6d16022c84598869d06ce1672366d6f904de55c437a45478a8e411c1a285470d8a04ec36680ed0ab11b36a2e81eb0ab21c3c28288cd11d65d0c37a8d4e8a8f1b340768fe30276151a366c6cd068a2436376830b0d221b22366c13b068a5174366939b1796092c52390e7121a2cdc3218d4e921b07ac48690ee9a9f2cdc5368b0116421a740b441bf8382415c0df4d4b8b1e03ba00cc7d31ac200640bd817f1a9e09646a54019803236ac12c8dc29ac326840bd817f1ac1151e52385590a8d0aa6bb2935305513f8ea2e858b1fc5391600e8e448b0726cc2c189d8850b023414280949c6738cc20d454786ea3ff486090b11fde4fec6f0413b868a191cb3f813a890b4a3c42f413b868a151c24286c524f615646a286ed0c8e142470b83c507b20f4c28186991a8637c4aa9961b02ea5a4c99f813a890b0d1437686470a8e4f1c1818484934b27ac4ff94af143d121632393cf0dda4f1c11386c90d1e37c46cc848526f24594b0d81992d2615da2a3c9a50a8e411e01385589dbf038c97f4df1aabe4c1423f4547868a1bb49c043e986ea37c4838800d116a260c39783e90282151c76f4fe3811a547404a44719fc6275215bc471044e1a5415b489391265362780c9d513b6277c8d489b29d633ac46c081791e013f8e5808b2116221acc59a4e4f83d6243266cc1eb121a40ca43ad0471c9e104443a49b18dba001c0df81d125491466347851892a740642579020923702141bb48ff89d233621b0d709014e23fc4b7895312360d841b28fe286c30d844d85059814e43dc4d842ada3ce47641564d5fa1ae0ffc9ea8d5ea04f0b8414d4f47844e4c62172c2f30d6e0b948ce814f204e4c620a6c3cd029a1762727ce4f1e8d415e0e8923aa0a71aacb1648a7914e4392297c52f10d90f0e1e183d712fd4146597835914f540ee4f18a7b201a2d6a16fc69d05bd33a62bd8ce8980715ec5a943398d6e300a172c2f306724674172821f263140a64bd91852019404e2bd8b2489eb1a7427a433985e6404c19c83090e52409eb6a91b127d60cec0798170a0270bcc98c919d02a2052c95696d490070d9458843398f860b9617293a922925b52172c33b06720b94401500f93ae0ebc4ec50058062007401985290ab13546a6f85610752354266cc5c11dd5268e2be8cd88a331a4c34b913483c35bdc0f08eea83771a742c081ba82a740bc4d183d502a6146228ad2e707be14527fcc57b19090b4e1698fd89dd7161c3bdc4e90ef52a1e2bd8a869ca34c0c24c4d41af8213f2668c0a701460ab2601c2f30056039c0c68cd095a3052c58b4acd81e603d432f47418e823502551d1d11a8d0f2e1a28b60817f164405f83ca953710f485447ef8b2250740aa87ee89b7136c8d043178d76153c18b49138c86319245cd0b90bd640c2391c57f1b191b0632984568d4f34549a0456580461c8c0ee8c75159a0d642b28c03010a43fc620456586b254942a78a4083bb008c39185650d4e567478e872300461a9cace856503ba1aec80246a780461c8c45c45658c8a1b0439180230da61a9c17986390daa1a8c489830b2ca604f4527856515511a9e0428c870d4e14dc2ca916c92271b4c3918023237a2f02360c91300461c8c6b381dd1536594c3604a9b8daa4df2373c6390daa210c427910f0f5e1b9c77583809227008c3918c871ace244a45dc8f11ca2069a391cad115462b4411482f3061622ec410864b131a00d4391498d953639da45dcad10452021461688bb13192b465688229010a3634acd90ff1ff12b4611482f3201e008c31c86d30c76334c63c8ad114861a8c2a7830b027a1592807c57d0452190478ec0851b192a9e10b8f1c91db2a9c4764f1d8166396227fc13d09fd17be30785ee8473161c11c4531803e14c228bc2f30a2d08462df82109bbb089c6ee4763844e1d8a26ec22709b9245e8b5891681170bec0454eddae263b726dbc6ad1b6d0afe2c382be9ceb1b5c78e4e379e7e4662465c6ad11950be617c8e36876f108c1db40eb803603aa71dc52b2735327629b854f14a9) (q (ReplayFast.packedGroup 6 0x36473e8ddd1ff200443fa835f1806183c30d87ef19520e8c1e547f58af6313a2a8c39f2d5a00da108c2790aa20844b8586d706ca18244bc8631810a436a304c30f045115462bd8bbe89ab15ec2a843d783ae48ea13cc5790dda5f6406c917b175908462bd8b8281b3084413c822901b109e66918ac884232b242bc962501b20214915884f0f5e08445438aa51566472c473421187ae5f4449185b3159215e4b1280d9010a192436986a3050a4f4410983a50422246c06082b126065912108c3d72fa22b242bc962501b2021435193d1074a48ac421910f1096207442288270b661b4c10882790fea1954538822f115618c2108c0310b6619242bc86d30486084413593650c62114432984931fe6136426a860892372b244a589e50af2589406c80852456210c8878845104e1a8c1cf8a7104f2246c6ea8b910b2641043744b918af25e6c1854a718af21b4c538928692372b244a589e50d721e821ebcac91296248c48d82790fb616dc688822107ae0e7c6a4491b959215e4b1280d90caa410448d4b658d6e55ca530c6b50d91005e03580a1002d22ee1ac87af0eae22ea4d1c58f02aa03ba4cbc99718bd1fbe4d1857b0fde339a4cbcc9511a633ca3f7c59116ca05543f78997197621645308ec523ae01fc6f2414d829a02f259ad29119fd2b9e1b28294959f08a492348c9aa225eca17fc2ff11912b062ca95291fb129de28183e0883f027c980440f883e29dc20b840f1b0129de7dc84291afd28ce6a197da91e3118c73f478d82fa0c4c3c6838491a73fc44294607844e008a133c267195a29dc59a8267195a23c41ae837511a632ac307860706ee0b9465848f1986a2cd41338cad11a632ac307860718ce0d9484548d38c0e319c59a8267195a234c7a38f7117ea08d41b383752029234e6338b3504ce32b45d1835705c2234c5fa91231869234e4788c67166a099c65695090f5246cc4238a328c0f099c4698c6700fa0d0c65880850d7e210c8878cad1582181c9ef4ac184ce32b453bc655195d29b61a1807c9467440c658476786de1d9a133c2670ca61a5465880cd06ee23c63038c668d2b1ad48d98954850b0334a72426784ce25dc1148cb084cf32bc17986b918ce2cd48d98cb1019a48ac3518845109e20343d782671956447c4488ba30426192c185828511e21a52133c6b918ce2cd42db947b004618045d18213045e099a4bbc6b512ab1bb403e86ca91e330d491b954b24911a564bb86011f9e1e7c4788ac08c0f0d9461a44118822000a176cc6f06ca30ea0cbc6472a2a065c176919f0ce5000e0018082883f107c6c342ed8c8e5454176845d044e5bba1ecc5951b250bb632380a92de2178417683d90c0d0bb632396f12a2a11742dd86950bc20bb42b6856b187a03942f083d12ac23bd473b96ee85db0bb432395150d2658044aa8ea085db0bb43239515233d0bb63239515298e065c054866f08ba1b7407b80e5097e08e42b893c909e204dc17641978c8e28ca0b6c16d032d28cea9e8d992b8d28c6b608a3104c6096c8054a319b7e09646d149af965e0d9458f49a59976195465e4987aa6a531c2dc953d089117e62308d1d071a4e2218dc2d92f1a17e418d86048c471b6c311497584be41ca43cc3572b2921d6066822910071ae40aa85c30d765a6454f86bb02aa08a4b4c821305e6507410f8d4b01b623d41d296570a561a642d7911d0d85126605180a909311f5656784488fa305f46c3477b88364c7c5d3437f9f260dfc7d741c1838210242118d7e8eeb09b47ea93ad2c451db62bd8c128e930f2405e473b9a061dd4680470f903e097c97146cd8a5a16542bd86b3a32a3f6230ec69f2af517061e6926a8b7b16f459e80cd1f4116f64ea85c10a5616f4536857f166a1654356962d10062c822dec5bd1666275459a85951f3e079404a81e102aa3b322e0cf9d0a722cd22dec4f309a31bb4b0744af880a13421edc7b11e3d0dee39987bb0a4212bc4d78f8c86c71f547d542ffa25a0dea049c3db1b7e09847f0407d868a01f435a80930d8e18741b186930b6e16f42e082ff00c20f7c6e692da85ff0bfc01385c086c70bf435a873b06c62d749b780f70fa118762e0834501260bfc03e86b506161a5c34a8605004e0e447b595cd01ee1c622e0c559012511c620d91d3174d0a56170829485ff0bfc04981550ab10f6e12f82631b210d8e34c861d2b990bfea2e830300fa0d1417f802d003600ac0748159048e4b0c28583631eed0bfe18182ff068a01f435a80930ab251440ab8ef883833ecc20b8d7c81270d14961807d80fa024cae98303027703ac4999708812701f4016824b0036024c79f80dd01ce079c0748373005605cc008801b02b240cc43c407d868a04ec376807d06060704b1483db1c22592401343db8ab201f41a281c12c5204ec1ed87271c6601f4393920b1ffa0dd452384711bc240b412d90c087d33ed47dd840b1b05070603e830305fa04ec1a281c10d8a411c03091f925de1c3c1ef41c180fa0c0c09d81c126f2563c68983da838301f4181937900fa0c0c3938a470382106c86b83e8838307ac7fe83751f5501f61a286ed02761b3403e962901da3844a2892dd0381151e5798ae715d61acc57441c18b1e05542a381c11a3e016c0f28b908a8f4a3ca388dda80fb1b3403e945d2df2009a03ec6cd068a04ec4d2807d0a8e) (ReplayFast.packedGroup 6 0x40946939008801f163400784770112141c2b7400f9256368400d90172606408c4b9800e80373df41a38da1003603ec3928d3c80373df40f5801b203a0d1c6d090230072108c20b90171efe406201cc03903363df400d901d04f2397c1a38da1007603f414383771c4e117c2c880b70e2e1c2c1e5930320110dde8129023068e006c80e8f7d0c06372c59c897323b64054371829181124082143c2791cbe0d1c6d0803b01fa006c80e8f7d0cd212ec804885f0796117c987403984f2397c1a38da10076006c80e8f7d01f6100c21b843d2046004426b83770cd200e48048973202a0ae45d98283050e0a4480196ed1fa10dde00d901d09b2405c80c90230806066c13c8e5f068e368401d80fd204a34943de87c524121c4405b80b51db61194141898f2036261c5a1953c868f006c80e93391efa0d1c9218eb8868f407c7be817b2ed23c2a13ccf7d04f206c475c83471b4205e4785801b1de640721a3cf7d04f206ac0d88eb9036a006c80e946b0886407c0bd92bd1e1509e67be80fb03d202346d08f7d03a63c2c0bc925b1d71006e7be81eb00363df407d81b11d7209e46d081790e4a3c2a13cc08d0035014e49b86728037006c80b8279068e03d41f68da11a7a3dac72f8f7d068e07440eb902120320fb42648bbb04f23c2c29083b52036006c80b8da11a7a05e475c850d00be075480a805301ea0ddc2128429836620fa212c159186604bc26943ed8036405c07d808e876b118c8ae43778dc640921a3c05324763df213ccf7d2676014e07d801b202e023c6d08053040310a4811405380a6066c72f80fb0036405c0478da1007640241008fd11b7a4ae492789a68403014c0cd8e5f01f6006c80b808f1b4240240308279203602a41c983cb0e12482406a8201200509e6029819b1cbe03ec00d9017011e368401d846309420112100c2010d49014e0f58f7c808b040468a80b6803703ec00d8403083a02546d0401b9cbe11a41d284c91efa006c02991db0089014e7be84d508d2040402982830d4d014e7be84d508d20404029819b1a2a4ba2029d5711ef9011680a80a5014e02a47a79003092a0d1c49e401b803636848048e5f084a11a438b87e5107234fc7ba8283050e3f4413c90248037397c234804706ee006c00e805300a23f4475c90230b8e03fc1da90091fbe34fc0228717002a5cd21dac469008e0ed41f690190f6e10ec1dc84f7203d0fb67be871725d2066c0ce83ed1e9d0ed623480471efa0f9c1c58ed5076a372c3d98d270f76408411e85210a634ffc78544d5894e12948128d2720410dde07d913e85ab11a438e4111811a397a07fc09501f7079407f901d01ca03840719021094a3df40888929022e368472f900905aa0ddc07f901d01f649c41e542d585aa406407080e301ca03fc80e8f7d1252397c22f84632a6a406a16ac0e101c603948108f7d1252397c298901b09aa038407180e501fe40747be89291cbe026c0888da100ca045c80483770c220a0c14882871fa2400c16a90250b36335a308c0e101c6039407f901d1efa24a472f81111b4212941bb80fb1a2a20e2298c0ff203a3df408b900901c2038c07289291cbe04446d084a5071e118c29890b70e2616ee3d884528a63038c1418291050e3f449b8900289ab03fc80e80e508be11a4aea9016884b1c2c1e5cf491db50e8e212902286ef03fc80e9023085236840888f7c852b1b8c80a416b82d63682140c423204509e616a9002846f15ac7a7416ba032054620b902281ff04647be40d9a17e57fa012c0ff004a0c3c114828101b258a47fc40ff82a203fc0b5826d004a346c1708237004a0c3c1148c02846f0a04324967f01b105ae012830f04520a0406c962919d1054606c8025061e08a414096290fe9009601282810af25894114876c804b46cc06c828101fe009404283770fea15e405f8c03052a09b46744025850203642bc8025017f503432480bd1a221d2426c8769017e16ec5198885032a5a14b3d402584f2009407f823719d248ac2bd884f0746320a012c0ff004a0ddc351922b223e213c0b5815107471ebc8e543778fea0d947fc402581fe00943fa826d0529009607f86a32456447c427802502d50a5607f86d31ff20e8c10b829484f31b5c601827921fe404a1afd59126b50a066388873050239f407f82e106be1844042922b109e1ebc92484d486bf0a043048e7c850303fc43985790502085c2488cc0850303fc638887305c2236c26a8fd50efe1eac92442798af62c5211bc57b1899084626c8ad082a315ec62440ff84f208441af80ff02a231c473e80d90af21354147940d06ca0ddc3298c5905e60b3443b914a82a303fc63882791cfa08441af86d70c2208dc26a40ff8a6215ec13c828118263fe406c821101861b5cb818f2d248e1fd40a882f10796087c07f453184520a0606c821102a2030cb81857904f24c343288ddd0fbe03fc01a821f0a620814b8892271ca24c0c22c946110ee156c6d383e082a30544112887a81ff036410880c304f20d7c0cd8b170cda1364a2782050e4e537c2b09237050238248248e9720f60acc01d825701fd0f2e458820504d60b748c7834886bf03640668ddd06be0e8e2bd8ce486bf03640668e7d018600442bc835f0fbe0bccb818c030c1e265c35c83a3044a087c8b743a38d720bcc061887b2e2247021afc0cd0eda)))) (q (q (ReplayFast.packedGroup 6 0x3df40d4823701f600ec100c0a900363b942b5803980723d3a0d4c097203e4074080800b1d72010c055801b20321034251804508be118c80d80a91efa06a42b1856b0ad23d3c28982011b4200e420842018726065c8c641a9a03a003c80f40b789460f2a04bc1a9203a04040058eb90086080480c843b229e406c23180b70e261ec404b843b229e406c80e8f1f202d080680e800b1d72010c2518201202e0f2e2348405008908060d4809781f6110404b41a9a03a002c75c804300363684989901704023b9410d870708c6406c0548377203206a4810856b1e9e00e47be41a980360dec7be8f0b27fe04c40d443778866453a100d01d040236821b9c0fb09023bd4054839316c24fd21b6c47710be3df2151c56b20410a1e04d800b1d72006c07d8121039a41941598376846f100c8a7403980163ae40ce8123007108760058eb91e9e06746d080fd0246006c07d901726261dc480e901f0e2a511c77280398e0e1c243a292090316002c75c819d01f607240e39021202a12fc4b58937007106a623490170202002c75c8f4f033a048c021801b01f6133404786831b41052607d92df2d865c8202ac39300aa10fc79c40d59d5a584c96b40d188760252038cda12da61c248e68148807736c46d04039a00603548044015838a006c39987450f96478c9c882b306da0c3c1b990148017006c07d8423080600ec0389017007200540cd800b08be11f472f80470436368474e8439106a407c80c8f0b0a3e034405b87170e2647d41bd8e1f046e4082068c4230076006c20180150336002c22f803908fa397c0389017008e086c6d0843920323a7480f80fb106a3c2c28f80d1290a3df43e081a922aa0a1a10dcee501fa4c3a005c03b0072005403890170846002c00d8f7d0366086c92190fb203e4c0c4b9819284374c0c74e898712e6086a00ac039007603ec00a847d0e95005607d801507950176644860f190d005602e80148437403c4ee405d884600cc01d8039096a136422e401580ea002c00a8d6f135100568118e5f0846100c00d8ee50e121d6407e8071202e011c005815900ba3f444d985c7043a086c0598015298900e603890170846100c00580fb203600e409488351b42408c151815900ae01741f58e5e854701c480b80fb007220d46d080412036108c201801b0336109472f8ee501fa119498740399e16406c03890170846100c8118039203e0a8c02b805100ba397c6d083eb9fa226a42e394c2807301c480b803b0846100c00d8e9d086e368480c84a909ae00e4b9e91791cbe1f044b989a922aa0fac8ff44d78076108c21b90190a42408425cc4b928e23df2151cf0b0076108c00584d70a3a147c8109019097210e4151852b18660dc48a3840085473684295901b00e2405c01d800b0036066c6618e5f054606b41b896050d9d135e785901b0076108c201801b09ae10e480c973d0f82455470f8f4f0a0a06a47be45058036108c201803b08724064b9e87c122aa387c7a7800b21f1135e785901b00e2405c21184030016006c6d0804109ae13f438387331c3e43e47a744fd9b42006c0438ee512e626a48ff8e5e89af01c480b801b0336330c72f842583623df2038c03b0846100c00d843d087e10c480f8da1203201c4785851f1b32406c01c973d1cbe1f04087915507d706b4143407181f61c947be403b807601c4211890f1ef901c67be80710f1640820b3c7bb0e660fac009816683d3407c092c5a3203901c680e803b0b46407a01dcf7d203a108c201800b003603ec092901700be11042198da1203200ec89981592276408408f8f0b0a4201c47c6403ba046004480e8da1020a006c0cd81b11cbe00ec7728709241202dc9d0845f20360e4c3158676824b04949218da0824b006c07d8065020a5b4c38387330e8a109489981e92042070c0e981d103aa12947858f4f202a04948f184d1a3220db40c744258036066c0d884248847002c2688422884b4c4c72f44238846002c2b04423a03e002c523441788be4b7a0a8c1510071003e2d190208017002c80f800f203a03ec2d18f7d1f0640821a3c23d008e11a46a0400b801e407427980fb0a1a141480b834708be002c1e5c8651b41002e005801b020a0104b6987090e221ed43f384fd07660ee480c8389071a406c81180a92eba45642e390251fa24cc42fb8e20801703ec202841d2032002c6d04347801e40741a385550a1a405c811841708d20f2a20bc01b019a29121a3c50d202e003c80e84f3003603ec1a390190016453c6d0901b083a01041f6d6d308c20e341f643478a1a405c285800f203a10141a343eda86e1c221a3c01b01f628bc2af84691cbe015cbec80c8801f0d1c9cd800f0a0a142c1f68ea8801f105c80f8e9d00360d1c00780fb096a138481189870aaa11440668cfb148a298c2be8a570aaa13242ca8ac12392194ca718996882f38ec1a3cd99068d0dde7518f7c868f0ddc21f8da1001e03ec71190190a1a407c287850720360d1c81083eda42e5a4a1a3c01b0a360d1c1e5cf7d0e9a397a1dac7f70aa50dde00780fb1c46143427084bb204643ec3018dcb019a265a1a3c41500710a1e70f8f4e84f3105428f80398fc23b92007cd8f1efa1b6c2c6845f09e6006c0078403078e405caf693d31e1611cc22184371b42408c80c804109fa1ecc3dc87bb06f61c4469290211f0e) (ReplayFast.packedGroup 6 0x406c00d83fb0e7a1f14b9e841320450196001901b0036019413c901e80cb000c80d801b087a05240a840539e16000480e845f0006406c80c84a91efa002c75c801b021e48540d581b51e9e07140299009225e368401e810300ca407c21e885f09765f643019023017a2162032c4150a3e020c0b3870680a7043c02d8015854e4bd2000c45f00163ae40908003203640641c7806b1efa028400d80fb08c6118472f901700b638949fa81fd03363d3c0e28015020a041c6d09009227a0a7c152901f20063f4428f800103ee1bda00ac1c500163ae409080150e6a1d1c0c54015838a13240058eb90242000c80d9019095201ac7be80a100360fec7c6851f2042407c0eb913d1b422eec01e8083002a1c1a01dcdfd0dc100e60918f4e801f1c443f38d1c80073df40058eb90006405c025800f003603ec0338e5f007612d423e8e2710be4064201844300d6368481180390566019481294e31b96349425883e526aa033c029406588fa12d433286612d22552422e40539b42006c90187c50f7e1c440818087201218944c74039801e00ec25a80671cbe11f442f84031c4e406400190170152002c75c801b01f60fcc69992af2042254c7a78f0b0a42048c01c8f8c8077000c80b80a9003603ec80e80711b42019408296d30e0e1d14048803b203212f4bae902301163c2c02980f907e63a8c0e181d520423d3c9fc9015094a1342029c0fb003602a480e80710076406425e975d01163c2c00190171b425b4c38580f3203a3684082806501f6014c80a81cb2a2613544ac8e4b2005014e16d805281174ffc0e9817523ae022a01dc01b0006405c0388da12da61c443f3870b020a01940338e5f012e3c2c9ff803b03a600747a7809d018a072481084bf28e103162518003202e02a407d87bf056603e42609025083e0aec80184af2012117c9f040978946024400d8003202e01c46d096d30e0e1ccc385810500ca03ec7c690210ad60fcc7a782b3013a07143df409180163ae408f81210a6101c608880678006003c0058eb900ce3d3c0ce8013267201c4201914f288d01c6005800f00063ae40338f4f033a004c99c8da1202e012c054801b0436117c10e40678006405c0058eb9003600ec78581210ad6408403380712032254c7c685210e7a1f149788409204501c675b800e80cf003c01d8f0b0ad640840e6800b1d720484033809b0006405c025801b01f640740098101033601c42529019097a453c751840308760acc8dd84fc80e3101425180559f1a148401cc73d0f8a4bc2001c00f00163ae400d83731cbe0ddc80c8039203a004c080819d1efa3d3c89e8da11776000c383803b1e160dec151403b82624ffa01cc00f096a10f41b6400f8016003c72f8055009e025c01c9017090210d401d4039818a066c02a80391e9e01c4810800b1d72048c0078e5f203e006c96b872b0e663b640488f0a818b003c72f8055009e01c4810901f01f6031c23e8124812f003c72f8055009e01c4810901f00163ae407d90190a36025c063845f08fa120480e9017047a5f04b9c409780e2408480f901900163ae401c8f4f0246003c72f801b033603541b9901680ab01c4810800f1cbe407c2288da1012e0154081901d20123df423e8aa10c4a406420a80c5036a4c0a062c51b00163ae400d810f0aca405c27b83b51d59024688a8f7c80e3003c72f809100e2030c07d8f7d0f460fca038c00b1d72407c0078e5f0122120480b84f7009611f480e841908be00e47a78123003603ec03880c503364b5c39887b90772170c9a1800b001e397c0488481202e03ec75c80391e9e048c22f847d203a01c4062819b0036407c96b804b083213dc39887b907660e24054889880e3002c75c901f0036013c038409181220084b0040918122405c2b4800b1d7200e47a78123001e397c80f801b01f6031c0cd92d70e561d147be81b5051e0e840c581c5038e3c2c80a832d02dd024600783731cbd00e6151803903d101566d08105012d00e607d80390336534c7be40398ace002c9bc80fb001e397c23e901f1d7200e48af810f2a9e405c2b284f72fb22b7201cc00f1cbe06ac7be400f9efa407c054801b001e368402a9019082a3b9401c8451001e06a4151405588a2003c0d490211b4208dc100400f801e0154031c43901fd015600784bd203e002c75c901d0026066c0ce8f4f228a3c2c1518101094a1474143404381f636c2007c00b0086405c02a800e8087406480f806301223c2c28f800b1d7213dc20383470085024607d81d3012200740b84063a032407c0058eb90036100c00784c900aa405c81184f700863c2c04490210a363ab43de87c1239a1fe476485531e9e02149a44043a0320e2c0058eb909ee010c00d8d090242147c15a819f290a035c031419f89ee010c3de87b5239a0ecc96b857d08da067c2d442b59db2455c756400fa03e002c75c901d002606747a7856b001d06a66d080fd012f407c80d8125203e002c75c8da1007a006c07d84b5012e138420180830e0e1eec6cc901f202e3ab4a9a9018812f002c75c803d003603ec22f847d08ee397c80b84210436066c0ce8f7d29a63d3a01dc3931e69004e80e810100163ae4021801b012e407c01d9017083213dc97482d50e2e004c15a403b812e407c80e800b1d72010c01d901b08c612841d180448077025c80f901d001e)) (q (ReplayFast.packedGroup 6 0x674b1581b4833b2c841a8819f029a06a4598819d04262ccc6528b3a836b1bb4708807d069506a60b5962902dd06760b7816b2c52067c0b7816b19fa2c04590814d033a2cc4320857d167659fc3258aed06ae1b643ce8e8d1621067e0b5816f0dda191ca4f419d82de05ac34e869f029a2ccc0c5ca6d12b505be0b58a6d03d616f20b5c9d5167a2c8470a8b1082cf18ec3544157842622ea0a8c0852455053661b8c6906ca0d440a68cb70c6232a20a6c69518d20d940a691b317ee192c3768351166e32ccb3e91230e060b7443795c127bd05366348b37174a472c3d38797029a46cc5fb414d9d1a32d20a4c1791e75041e0838822828f191c0a6413187a6163447a84ac824b3c5c6e281791d8d048e51a821713d5048635b937281070d6c041411186861adc1798bf325dd041e37683c92a2213640314103835636ca07dcfbd1f6e102c6c3405981f62bdc02c85550206041c4fc863f14c5041e081855500b222fc52e863b14c5040e02c85551396295c2ca88a30a56041c0848a5d0d3a040a084c14f02ae3c6c3824107804e03ee2aa805914ae165429583c7079a291452e86410d3a03ec4e58103a3aa28b207fc5b3110503ee02c8555079a297434e83c7148a19042be88a3169e14342848a570b2a14ac0f08273143a3f0c4fc83532859034622f81dc80b303340688705079a08a402c80f98606009a068c0d114a214ac3618843221e289c4298a1681af15541a28bfe81a3035c06892bb08a214ac361884d100a03e407d8a552b86272207dc6c3108a209c40688910c764d941098c2d04d6393475789c3137626e416e83d881f31b0c421910f108a22a407c863b1c9a270c4dd8853137103e64e489f70afe40e206bc0d10aaa03560aa81ce81a314ac3618845101a034443a8a6f0d46084c4488a43132a297a068c6c3108a20342b282131122290c4e48641284a28aa067ce2d239d031e2f788172949031632a8e9f10d65462054d6f30bb5025eaac866e812309b4573408b8c7e3632043c5b90bbd020e2c286450df501de22283e080e3043486740678a5e56f2032c5b70bb23dac6da406388fe4a8432394c72c420e743ea405b831a0d8202cd72500ee467202acdd32b1d014e2198db4809316d432a8048809f0d5c17083672959012e8c986470fb610cc8d98db4809318fc13682f10ecd010e0e38e4a807b352438c4039807200f4707825d1ffd00f6131825f1b3500e683e8dc704c23f9a00dd04321e217ac86e4015a08a17a486f4013a102422a007d2471f29002e4c185430019000e07182cf2f91000607d801b00163ae4001901b1efa00040098da1007a010c201800f202e10c41c8901d2046041400880830e12473400a845f08c6397c9fa8e25033606d402d81fd1e9e048c0a384f307c608842a840158036004c6d080430806002c75c803d0002003c80b8431203a041404187110fce000c5d8901a801f003c80f80430806002c75c80131b4200f47be80032036006c1c684f707da407481183b71fa200e43848ee5010e13f472f897300b2005201cc00b1d72003c80f84f70036004c6d0800320360e34021803d0806408c1db8fd11efa03ec3da91cd0766117c2328e5f2a9e066c0d5803925ad003e02184030026368400080032036006c21b8433203a003c80b40439efa012480e804300960a42021c043202e004c1408da08097012480e800100960fe4010800b1d72004c6d0803d1efa006c02796d71dca040c72f9009091a4bd427e404f8006406c255804f0086405c1c685bb0e0d013e024901d000203ec20b40498006406c02190170026368400d80488097010c80b80131b420004001901b003612dc80e8049ada60f6c383404380020e441fc84c32b96598c7be80030122010cb7b8d290a3215da021c001098640840098da11efe40740829025093e178c001901b0142006c78581cd0092010c80482bb0dc6125c80a830f14cd01260098da1020a4094001901b0142400ca2182c128ea1fec32c4043a04a000426190211efa03ec14a80f501ee4c746e7829f0559004e00080430092407c009901d0006406c0058eb9202e012c20c84f71ef5012600080fb01a1004e03180019efa0004005926f27fd000680c8f7d01f63c2c02780010a42147c810901f2266066c0468e5f2672004a000c0010006406c80c80490e6a1f347a140498006406c80c8f0b00020154b9e8403071e12a4027800b1d72048403580a1003603ecbe38f8d1c3e5ef418790211e9e40549538fd10092014c22a87cf0de607dc910900280a703ec05289250006014a02ac00b1d720484001901b071e12a400d80fb0f7a1f043e6915508aa5f1c7c68e1f2f7a0c3c8108f4f202a02944928053a442510a027cf0b2032000c80d800b1d72006c6d0803d009e05ac032973c809f36840008f0b20323df4290902103ae013cb498bba809f002c75c803d0006406c80c84a9003612e480e810524e2020a007d6d3020a003a000c00b1d723c2c0908003203640642548f7d0036117c000901d00a6405c2328e5f009e511c02a829080cb1f043e291550e2207c41fd404f80163ae40908003203612a47be801b009e04240fe914d03363d3c80f81c5080e147c96b81670e55014e7858001203a117c80c80fb00a6397c0328da1087e5b0c81081cd1efa01946d0913d203e147c0058eb90006) (q (ReplayFast.packedGroup 6 0x77c295821d099213340019373142a284c16983a5075e285c03195f6843b15f40ef852b158228520efc05902a6077c0f5919b001a0dd47d741df83be279c032805902a6466c506800d06ea0b8483a927724763eba0efc58b2fb2054a02cc1df02a6019410e891700b2285c30792c31431087603281530006185434a8a1883bf285450981df142e14b40128a1b02a6019410e8003020e284431e804b1432165432a91c905a61184560404b82a61ad4025421d82a61bb4201861516ca25dc50c41df80ca284c30d860f0006286450a802502a61654961852b0b4e1ab40a985950dda1ffc3fe87e9221e215c37286c11421054e50e80bf1435051e320880d0b020ebc27f8e1a81db021435f40bf817e06740a980cd01da279c10e8ee313d103b6076863b019a181c50b922b109e1ebcb728a26817f03b431d86d5019a02fc6ee81df142d02fe0ce815301da18ec0a385910d7602fc4f941478c7a18ec3ec8607148103b60ce8147101a033411b823b1122084c49985b30b960e9407689a3004903b60ce8827028e203435180cd046e08ec3548891042616cc2e583a50d36207c076823d1142284c1a88a22847b28441a88a20847703340a3819d101a16cc2e583a50d3608ec11e8c2d103d08f62bf89b884771a8c616872d1e5e27044dd8e3b149d08de0ce880d019a051c44882130b66172c1d281530d3608ec35d89e701da27a4b368a4e828f06740a986bb0d3608dc43f89f3047a051c012881f190227a211ec19d02a608dc34d823b936a22a440f42378c0e285c303819d019a1a6c11b881f06a2289a11bc6070dae077e87f8a26833b1a8c066950e82a708a434d823703be0a0c0a88843221e054c10e94c91375054e0a8869b0c7e08dc1a9881f1086443c2be80250af2209c3cb940d09d2262c11d84e90c7e1aec0a38a59148238b40a98a270a56067211dc0cd02aa0afa11bc69b03be209c31f86a3019a1aec11481511086443c44389b9046e1cb440f8a1309d2262c0a38a191006285a11bc3571419087635180cd2a1e16542c980cd104e087411b88a90d46468c79780250afa26d44dc89c71d5226fc13684511a724d94452421d915216542c980cd043a08de31f89f0843b1a8caad91a308a23aa4012421b86be5422001c003147108061a890fe8247089c67e400384021bb409186530006192c10d814d0d3a18ec32a8a37258619bc2958a1f099224bcb3f89bc8437000c091865528f628da001c1230ca60804376888f043605343238002843727ac0328217143e283c048c63f0121000eaaf86710caa28dcaac92772dde1ad42db80028247086c50f8a0f06ca053431d869d02463f4c4de41238246192cb3f82008247019410d812313d6053450f82e10eea283a10dc20100ca086c4f58a1f009e46cc4ff421ba8f628dc3558a1f20ba283a100c2011476033444780652456211405e880d104e0534a2c97ad0c7616cc14283a513d6084c64c89a311d908064de8a3b019a080450f922b0d46213c3d7821b2492283a10dca1f06b2033417089eb0c0e053431d8f2e84071a8c8b641c18ac243ca032c9d300ca278c1148085038243fc4e8406580ca1bb48bd820080cb274c0e0806513ba275c16f88672366273cade89da840301944ee869d136604842c182012366273c4e989e10c7605a2100c1210b06070403289dd13c608a40428d8d0c762782090c20102d6048403289dd0c2e48ac42787af13a65b944e8412180ca278c09089e3139e08044e9816b13661a544ed89df06ce15fc2ca853520a50806100820313c60d0c4e989cf136601944ee869d1c16275c32083671fa5080e10186bb04520214915884d100a276c78794f88403086c4f18229010a080210dc05921f50806101805904520bcc100420380b226cc2c2847313ad080691588450d46070403289dd10fa468ca148641139a275c8178aae83fb29bc5ff888102aa0bf411d41f78dae165429685a68383274c1a889d080cb276c0fb859500ca1ad44ef81c113c101960fb8065232507de78789e32716211434d81f7017a26cc30389cd03be27820fbc9db13c63c3c0fb8025218d07de02c89028383191c37680650d921a34ac685d910ce21b41d287e9100a0704b92846b02d6275c29a88508383276401284e522190486090869506860b92029c6470fb6014c4bb418b83d603ee0e080fa80cb191c376859503161f6cafc86b50b6e01840329715291e34e4281850902d625dc7378d8b03ee07f4690866e80cb062c3ed83a50c8e14ac37680252ace1fa4a60806516ca25da032c8ef0fb657e403085b70d6a191c6c4843300ca072417c87a0831746cc0c541fd8c8e1bb433788a72c02131c91641f78d32080c17d897f22a60374270418b8c8e14ac37681f70aaa1374737816b1abe062c4aa81eb0d1a103c6aa84c915ae07f20fbc6ad0b2a191c29586ed004a559c3f481f712f6530409e83a5056e37c426481fda4d2232a0fbc52b16062c941b3962c8207074408141f18c9a195a027c6af009d05b6278816c820304049d041e9872a29da0eed20b0551054e2c7815283ab00ac5e641d38b1e3f0a0e7c54d2d6107262df91aa838f1ae476e41c386a21e520d4c22b1e3502de2018e92808f011c05b419d86ae401c1b2826d20de164cb7d8187127e15ca0b7c6ff0d1248a2024c353009105ae0b7816b1622) (ReplayFast.packedGroup 6 0x88c11596ed04e206547ae410b8216222a0bbc891113a252204dc0d302ee257c01186070426242c1ad857f0356034c34d809b013e55420bbc0d3013a026c11482f302a221143a881e302ee084c185813d0afe06820f1c0d3045205444228751013a026c36a86d3034905de069822902a221143cb880d11ca186404e809f0b9a1a1c49a8355069d042e069854f12321b0c042892081a7027404d817701a6042c485835b0afe06943a9875710560b944b241ab8c7e2592085c1770216034c04e809f26d61d3c908846f120d042e069936b0eaa1eb40d5810b11b2553406941ab81a60d6404e809b013e0b840d582970da606943aa87ad249906ae3bf87ab2499034e06981ab1165042e8d9810a835f1a7477041ab915a5ccc0d54177813a027c0d78177129a2594237879b0eaa4daa0bbc1af0216027404f81e30dda05dc49a8355069a5e7c8d982d482ef15fc04e809f08de05dc31e8f2d1275078e0d780a1013e1e643cd882b0eaa2524a7e83e528f64dac4af41af81a6028404f88cf03561e64415894929fa2314a3d83e4835b11bc4a641ab81a6027404f88ad08de22ca0bbc0a1013e0d649b587530eae20ac16d40d381a6042e4b6809d013e09fc4a840d382160d0c08580d3013a028404d8e7b035a3d82085c0d300c60274050809b06ea042c0bb8907123a0d5c1b38f671d0634340d780a1013e1bb49c79629128a334c49d894d0b6615f49d9417780c6034c0858375013a028404d83651ece3a0c0d58fa682170274485893512420d4c90e879d10de3f944ae40d380c60274085859302ee034c485893512420d4c90e92451fb9034e0bb837501a6042c2b5859300c6027404d81e305820d94721827b2cfd078e04e809f059e241a0bbc0d3021615ac35b8099013a026cb08814b06860bcc67e8e4128e623e478640d3821615ac04e809f01a605dc1a18f5682ef24d404e809f06ea24841b78f5881a7042c2b5806301a6241c04e809f11be0b847a083d71ea9034e2c9809d013e5aac1b286ab0d5e1ab47ac837503c60de416b8f571e9a0c840698ef08217027c0bb820f0216026c73881ab1f15083e031809d013e083c485890704ff5ccc237420f841e16544a0420f841e0f9413f809d013e0d4c1a687970f4e1e64415879d06a61ad4050809f05f618fc31a82e50c6616bc01286532a164dcc8a742fbadca2592172c0a1013e18fc16dc6350cfa1b6213fc17702160b6c13f82d5035b06b4b08427f85b609fc16a42db86ce497a16ac92106ca247213fc09b013e0d0c734420f841e027404f85950d562504a68895c841f178cbae8177041e1b8c04f90610bca418a107c1770216178cbae820f035a58441ba420f8136027c73685eb1cb6083c8f28e6a841f026c04f82e50a425bdc71a41778216018c04d8f052242548c13e80f3032a15b47ed86b70d6a05dcbae83e5041e0b6c13f86e31cc217ac740427f9d123a4471e85210e5d083e03181ad05a9042e031810b2242018c0858f05013a09fc1078e5507ca5d7417d8319238602747b6859505c90c668e18f05013a0c642f586e31ea10c668e1809d0dc63d9217dcf731ea617ac7b7410b813a027c7ad810b013e02747af86e31eb246cc1ba410b8dda018c2608e3f013a027c7a0810b2d22120c064802108b90b964ae836512810b6e7318e990bd63a3a16ad6ed04fe0bd418542cf92021abcb5542c1926a2474a5788de857f46cc4cb975503d602147d042bb81be42a215bc02b00662abc39442ada366265a14dc1550abe4de2095c2ad02a221144068085053604ac321828305e6093c09f42ad82560a6c14186bb068a0d2a06bc15501ae4de2095c2290c861a8c04282831042468c09582ad14d6447c55c42ad84520544421910f02560ab453482b5949e1684a6442ad8452054442787af0d4604ac8e5911f15550a6e114829b06ae14f4114829b06a60d5c587822905360a0cb1e8b468537021401286431b1904ae114864306b6021439140d181a208a404286410d4615f441091a281a304ac0688a89172e0a6cb728b8685371a6c3d397d717910346322845f2b3a04ac06882130d36216c36c881f0eaa1ebc42282ad01660a6c16e82b5056e0b8458d8b4c856f35b4ad142b582561594ab182b5027a069a15ad599255a009c9bc9649088214ac4c48d2d16a90ab655b8a7504d2054454c400f86ea003a154c49926063342153cb2f1fa629ea151cfc70fa23c1a14fc0110146029c05284c5287e242214ac5b10c1e244a148c8f52cad0a1ebb2935305550a062f5903e83fb14e446540df850214ac06686bb063207f464e965301be181c47b87010c7e37420fecc9d0c760c6429580cd2bb60a1c9158845101a07f2143c63b050203346c688f706aa3ca2140c0250a56153c2be854b0a6e099c2398a3e84f309bc032423d844e0c1211dc55514d9076629c81d8846f0d0c9b9807c843b14d44304189a83a268a081c1030356456a02cc0a5014e028c0c697090311012e02c81df02a6012c35a86b70d8a28644fd8a150b2a019411a8f7120960df4bb997b080c7192cb3f404b80c6192c0258a17143618ec506869d02a646cc0068fd32cfe26e2031ca0d13ce019403189fb295e165450a4063a366054a025c06302a6426c1a1804b12a9018e0318a110c92054c2c493ce80c7286403186551435018e2be81530dda))))) (q (q (q (ReplayFast.packedGroup 6 0xac6ec82b7277d00b601780310abe00bc00e8009064a180c329853f072e00c40e486b92df20bcc34586690cca00b4019826f22e2485416780b71cae365a02ad09d1bae105485480ad060d00c635c82f3068604448a383390a062c4c34c402f805e017cb7c8009003a0bcc8d9803110b201540aa92ef06522b6202ac01d00125be48d980311bea0bcc02a83291ae1015670696f91bea1a2c8fc95a908ee37ca018c12900be02f493c81590d160f4cb0d8170805f5be4004801d05e646cc01780bd00620c1c19482230baa0bcc14e8d7501ce05c2018c1eb05e60c240118321064a4d4420786f5021e26bc7558a7a805f0024179919d065247e4017958f061500be00491b3003a5bdc017858f257900be42c96f90abe1a2c0cb88971f8d00b60308054805747e48e78788801300bc0158343003a0bcc01686b9039200c48fc803306165be402f8f3726f614348e780a701460374073970903ce0024151887e806747e4a3d96990f1256a48e786510fe100c601686b9005e0bcc018937b0bfa47e479b4031802200c402f802d005e0bccafc8e0d029e141c4db402d805e0bcc01680330a1a0c2a019c02d052e00aa016c02f00560d0cb7c801d05e61a2c016818d06460c7c01994df00ee008cb7880a91b321a4c2f9807b00be5a2c87c935c80f7475c4494077adf2216487780650f122682019c5f126f6063434983970616017c0a791cf041a350c1cb810f2df22164ad48487055e07ac15196f504f100b600e802f00560d0c179830f006200cc1a0868d005a0264b7c868b1aae01dca6f813b011222141c996f110b2412487790c121c6382479e8ffb21d20b0c032807b03963ccc25491c48113383459f96b880ef4dec2878077260603aa03bd6f91dda223442c8565015207ac151402d805a00d403b937b2de25be442c81eb013900ce01582f3064e00cc124802d006a082c2f88076806700ac018832700be0074b7c868b05e603a4079824123f222148e7803708ce4c840d0812f26b900c6444802f80560d0c00e802f0d1e1ae4018855f10b25be404e868b011204640f58d4d03dd00c6015834306065be405e855f003a07ac449809d010a02a2017c0310baa01841798223005e06343d0402f805e00c411185d500c20bcc1a093eb01d21e82018c02b06860184b7c801d05e647e41ef803108ee157c345403185e600bc0158343277e01848fc83df10b20c0cb7c801d00624ab483c92db03d21a2c244848725fa19942c69303112e41ec4d090690c5a382482482751d2d00c617993bf00c247e41ef858d0062087c2af8f14805f0184179802f25de00bc00e803300c207241164033805600bc018830305e6087c69582f301b60d0c2af92e6806301840169117045a163432882a8805f0bcc2ea85f10baa089c030802b06060d0c018802f00220f74069855f00b100c62ea801d0bfe088c1798d7522ca007401585d706865be42ae8ebd0d1500ae179802b0d7255dc19d8243031a0c141628033006239142ea9005228d00ce12186b92df2007417982c50062537c2ae865b215100c61798761056d00aeb7c801d05e6025419d83370d6e5f7403093eb03fe29f407480e301ee00c4956802b00661a943d1855f1ac602a404282ba812b0bcc04a86b7067a46c467e409585e60c1417991b100c25be400e8a7d031a46bc4f680312dea25cc0328095044600ac01986a5253e358c93c8ecc812b21642138fa12eaa4a7a018d6f9047a216484e8dd7082a29e2015c44509c1007604a803105aa00741c890d505e602c4030827e803b0e4486a82f300560074bad96632b9603dc07280f513da0d042fa852907c20f74a3d924b065d0b5604a839121aa0bcc16b96cd05a90b5e349809507224354179975b2cc60b544f683350b6e007409496871c8a0b0428a42cf8c265c247bb4031812a00c416782d5aeb603d40b842cfaeb60e4486a82f313da0d0412183fc80ef00c400f80772be109fe02f8888812b09fc01982f3005e0e6c01089b707fe039404a90d7264a1adc2af841a84ff43541798d5d08e209fc160c3430abd0a5e1a18560816f212405b427fa5ca280404a80e507f109ee27285951065031e31d8655018d09c634e869f1819083eb19885683c70884323969f28960ba433840db81b623d20d6c23b213506ae0d5825704c641220d5c8d520f5068623b96b2832f04648a1417784b63c22085cb0916ae058c37f85950d12149a076cf3f02120f3401340d38ed2537a054c04b145a234c52b40a18d3e0cca04fc357052902761518fc71f7a000c20a8d86813718fc4a340998132034c114810b013a027c04d80d3014208a204cc0d3013608a404c809d013e02860a888450f2e06b204cc0d304520264414884702a10266069809b045205dc1f2809d013e0264050815103562112050c0d3045216dcafc865d01a60334050809f23be065c833409981a608a40bb83e5013219240d085af0cfe1a1c07688450f2e078cafc80a91a221ce46a441e38136027c88089448343034c114817707ca028404f86370ca606840f1884502a1078e04d809d013e06ae3cb846f1289068632480d304521ae404c85b70fb602a443b83c30f4105de050809f29f9042e0a8936d1291026e04d821301a625940858845104e2524011895e8137026c45980d30d7602644b280cd02ee257c0118607017a) (ReplayFast.packedGroup 6 0x20345e1804d19d65eb46784043932e01346758bc30086345c86c404d9786294c02689971c26010a026ca5319122f0c1ab8b5705c21bb432383870f521eb43d7873f100a01341338e6f0a9a01fc88d81cf030604f4665815b1bf615645b2837524ce2332026cc8906ae245c0838cdf19961914050404396ae32248e58c5280831f5c45c4017802e17b201ec03d144646cc5f38c7d1b4a309a01ecc85004a46f463e403b98aa306464588af19e100ce04b867080630f14043402f8c4a04349fa85e0801316dc0049725000500262db86b9010a1aec011800305e6181c111854500120c0c2ad837100b21e82016c21704261a745b68be3005e0bbc48f8bd306a2192cbec8579005a09ac1a4879d0db218ec5fd402d8d560aac16e802c805f2f8c10b8b6d0426178c48f8bd306a2192c1438213061651744388be30d5600b6a56865517f500ae04c871e803b0264379401981321e0a004c5b7298e00641df800900220f444bf86b90b6e072498c85d7003a1d7a00cc6b926322a0c1df800900220f444bf95ef010a16dc2199147003223e2004d3190b6e00c429f909d005e0024a8884030bc601346eb802d09761f6c1e6843d153657548a390a32efe1f14388802b014626744c88e7f0a663b92015c031213a100c2f1802f005a12eca8887db2baa428cbbf87c122aa0f441df85b70a7e01346eb81c90d7225c40158d48805b16dc018853f009a42740e4802f089a00b422440318b6e00c421994c68063002401795112a6a428c01890a70d7216dc2fd8e79228e00cc09b80a311e22612019c7db0bc610d46eb8403005e17ec000830f0062429c082815f1fd60f3485491470b6e19741f7819326e225cc82f923f224a39fc8f087071dc900c62db8030805f00242db86b90c02429443b8245005e00c621894c6805f429c1fa85b70c025444a9a8031086610d40174031a14654442db976b0bb2425478286db08c243dca1d8cda805f16dc3009147089e0f4482c803d12e2006609a812d066202a2004c019001216dc01181c90a7e427406f90a9298e00b60268dd7087a175c853802d21461304464402d820a128c03584030bc65dfc1c787bd0f82480c3e6920922aa00b417c90010656029482f908b00863d8a016c5b70d7257bc0158971014639fc22990b701660402015c30f023e04d409c812d1e423d8c76781c502f2059200ec12d060d0026a8883f707ea002485380df0806170c8548433087642546eb845d008204142fc90a2803316dc01195110806170c35c90ab0c02429402683f707ea00246eb90a7094e037c85484332ed64254782845d008243dc69890a2801310dc15d4003801200740158227029a1a7400c91b30e4e000c0f5855f005a02146378ac7197a0d642bf863b05da47f2016cfa11b0e3f1c181817f1d6900ae0048019117a46cc00e821302d607ac0159563193e23ac78e8c6f158e32845d58ed7204d00ae0048019005607ac00e8223045646cc0b58d11005a0044042813118de2eac65e856129be009431f8d072c2d00b60f588fd060637ec2b094df1f8d00ae8d9801d042600240a688b700560a1478c800902d60544142884f0b661ebc9268ba8805700bc0b54019a3660074393802d006246cc0158085003a00240b5872712e60c0c001855f00320bb41908a30806346cc05e88590d7200ac0428011001205ac00e814d05e638c42c58e2d0062017c15281be805700248d980bd029a00ec00e8727005a00442af81ff044a00ac0aa829080570074393802d10b2091435c80850022157c004800305e64efca6f802b060e421c6a88325075237bc0bc8f3080571ae417993bf06063e447eb401d801205ac179803319fa0c2ca2e80550c9600ac9bd80bd0ac2537c42c8eff003a4ff487a82ab0cce06da015c0330c960154179830b28ba33f4004816b00c220c411087c310b200aa030c1eb0de90156019864b0fe20024a3d814d05e60c2ca2e8cfd2632000c0b5806103d61bd43bb83250486473c662856129be0152030c2f306165174004816b00c2090c43b826f107e06cc37a406180660bcc185864b0fe2052c2fe914a80bf1e7cb05888480ab1c84151403b8012000c01d816a806700cc004816b19fa000c02a95f9029a00ee018808500750156004816b05e60c2ca2e826f19fa000c98286f9134a0214011803b029900ce179830b28ba33f498c800902d60c7c02a8c6f17560b8417680330062053432395f9059501560048023029a0214001803b913604ac5c78b7f06ca51fa019c09320e900c6215802f98de32f45d58091187500b6004800302d6157c44b8e0921520c0cae989a11f8e0c94995928f0c3e06aa00ec2f3060a33f4185801d0057002400182f3061633f4182816b02aa157c44b81eb1dfe0c94151401d8012000c0b5856129be382477f8d6b064a0c7c83d82a31c0e045c0f781d70dc60702004c009003a00b40158727174d00ae0168009003a00ac7f18ba6805700ac1a1802f29be00b40f58009003a0fa47da8fbb010210147e0402f805a002400e88ff16dd00b6160802b801200740158927149a46746fb928f03d6217c3248155036600ea015c72726310026004801d005e1ae4015802d064a5122016c5b70d720bccaf7919d05e647e47a3850719ee18ac0c69709053d00ae01786b92df2007417981c9005a47e402a8011060a)) (q (ReplayFast.packedGroup 6 0x1aec04196752716211401e814111e61fa427d8b2709c61f1c3048c8717d240e41d7861905e62e54639858903d6156c70c8eb30b260b3487c85708107019c55a800f0aca31cc1148151108a2034423808504261a6c0418b950c0e321c067c8911915015e34e8f4a801f382c95d8459078e009c02b80cf20ee51c400740cfa68a003e114800e80af136402b86511d3602341e3858d019e035429d40d38daa069a067c0570ca216341e395ed004e13a48c080ce80af036495d8459078e009c75f80571e7e163408481550606078495680d3066d036675f83c7004e29bc8dc946f1dd5035622483c70b1a10dc4be40d389d2460c06990772f360662069d33503b615c2062c1550aaa074c2769656816f488c416885681630214100407d800601f2056c857105a3f92053c52d1195028e1d6802c80ef207c43388631fb21cba00ec69d0db21d5c37d87eb0f221cfc2a180770282068c57787c7096606140c08597034e07341d883a70d12139c41c87170e2647d400e874528ee08c40c7836f0629027e34e8641035e44ac7df91510e061a1c128409d8c8e208c26c951107920c743b9408b819a0d4c045409981a22a1204bc0ed0005010e0018043165d02560bc806481270ebc27a408983ea094c98d9332810f129c022408186a2230203dc58b0ca2030c22d83bb093501de0a0902880d725bc0358ea71576569403d8c7b0b1a0f1c6468ebf015601dc5ce80ef027a02a4417900c80ef32340358abb01da324c34e86432f9a1ffc03b407b81da324c0358ea705be1ffc55d8c8d00ef4034054406b97fe29bc17e81550b1e01ac0e98ef704e501ae06a8c7b0afa05540768c93165e342c5ce80d7052a38dc4cb405faa9a54c4adf402d8006017c34a802d17f231ac1b38077029a1a74035802d0c7632e2035c02d00d6017c7e9967f158501ce34e864310f100b6040805f000601ec40c803b029a05ac30780731d3e00b454a835917c501ce03d87a7000602045fd8ac52a9a31b2016c05f0076053403d886702d6183c40c800300e61954a978e9f27be0d74016407b8102238402f803b029a1a74376807b00e6207c79688e8810301acb3f805e80571664015407b80be00ec0b58073029a01ec04f800316da183c0628ba880f701dc0a68b8f00e605ac44d829480ef00ec02f40738af201ac9e7805e80d701ac02f86df2fb101c610b809080d71b7c02f962502d601c40a6869d113618e48d98ffd06ea01dc41d8073102201ec035808105c22e7c5d497cb04be4382040cb8f18c631b410b90e080f7017c8d981b514da18a203bc05f236623ac0da802480e701c40a6869d113618e489586d9171e31b43c08c2280e31b7c248805e80d72e84170803c80cf000c114405f800608a402f8bab000603c4654405f800605ac6378bfd04d21e9c3cb8c3b04ee32f202cc9f30c7e296a029c7d302f201cc092401b8292380a00ac01500350126012881e8083012434f864728f60104b898b53177e52bc2ca8ce08093191c0298049004a5c4c69c80bd2b3d014ea3d95d12a2234e4029863f17562efc0338bc480a751ec5e78b671bda52ba024c05306ae012436c8b670f5e09a2029d47b1a162e346db8bc480930d5c42a86d924221ebc7468269163d010e078899715f62c3481e865516cd010605e800303d6003e1a2800e807700ec02080430266557a021c0412d2600ea020d1b300a6010c376864701e62b34019403ba3660164021927726ee5bbc3768647247600ec2f087db0bb248bc34685b9260a20dc364849108f201240838437005e010439788b50b2a4132020cfa51c8e3ec47d38faf1f4601040ae40498c8e00ec02c80432dde1bb43ed88370922162477e403b80b2010cb7786ed0c8e014c035803b278e017c024403b80d6016402196ef0dda00ec024cd691df900ee376805900865c24035807124ee4ddc0299131225e48ec0d4843d02ea1b2444981df292a0194006818705fe00c401d89f100922812038c22306063bb4368843d2c1d01ae029805900864c14aaf4061a51e4aba02fc6ed0c8e178421e883680b3191c37686790ce212ec02c93c725861b24368868d0d6e176406c830300fa44bc6dd96eb159a05d40f7889300ca003451840598dda4e3c32386ed0ce246cc06c86792672014c02c897300fa36ec566816080b3010c37686470ce246cc02985790cf24ce429584c909761aec2e1806500b2100c6dd9283087a17842ec93cd0d1a2b3432f86cb02ea07bc15992690a8e0c0c8198d770c4e4f8c403878705ce0d5c44a4059a366014c99c8559036a435c0cf85090315014e02992c28087193c9dd86ed0c9e16dc0f180592842089c35e96b70086501a02cc6ed03c6193cb5b87df091e501a00ac0150bce179481b405588f619d2026c1f91b91010e08780711de900c6021804d19d6193c4cc82270c0e265c02a8763117e00c470b8a6d155d015666f869f1912013467580430c0e265c0918c1706ce01546658ddd15c22f846784055809a33ac0218999044e181c0f88997047a208c536404d809a18ec678404d99121a7402a91b3009a265c6298843108e0d4488782b50df501566448c1706ce010c325869d04523f4c4cb967f15c101360a882ac8087010c5e1804d19d6190c34e8c8906ae46cc5ab8c1705c209a402795970f4e194c02a861b04ce38ac2be8cca80ab) (q (ReplayFast.packedGroup 6 0x16600b807b00b23854145407b98b618fc5c34077802e1a6c669881f005715f455f82b518e9009e03b802b0c0e03742168067001e037456b80cd079a181c6c6848b0212009a03bc01700ed00ae00b802b00ef2c6400b8077165100ae012860700562c54574854100f6568c31f8b1c80f700ac3038ae906ae2c3a015c60700560d441a98aea80ef3854032402b805615049c5884f0f5e5b942a080252b46181c7c4402b804a005c5a6860715e2022c5a84005804a04241e68004804308ac0114017802e13a4114802b0c82005c010808502a22114406806705e601dc2b282130b9a26042d7807b135a0afa03dc017005619040428151108a203403380770042159410985d3074a03e203bc58f14de255cbaa402b8056005c010807710ea03346398c772456210c8878595250e31e203bc229004200ac0a8884d100a2ac4639900d144100ae066922b1086443c422880d0042005c0158077199a214c6214077a8b222441d282130312159200bc01704510156179875c802f02140a88845101a005c109805501b622440108c7905d6290a00bc02b004215944998151108a1fa404282f3061617f40ea813d004a01540a3831709f6138c3b2802502a221143f48021062e14041d884fb09ce1a0434281b9002e01dc61f401782a2212c40e8845101a02142e1899318ee31e4448945f0caa085400b40779c2a28fa02ac02102a2211401e805506a20b7c70a8a3c80ab00940a8884d100a4ed46234049a44e02341584021845200ac32886bb00ce003c03b83bb004201ec26c805514ca018c24a849323fe0122031c3990ab6018a010c021006a003c179830b042230ca03bc229005602140a88845101a01dc4488213104e18ec2d99459074a3264033800f1796194473b808d0d7613645b140778056019c00786bb045202140a88843221e0264043807701c6030401b82f301a60224240830b025e329a069c0670452026435d802b010a05444228843221e021c071800f00ee030401b84d9004a02ac1798751108e194434d858909e2124c57284590df6034c0b6859f09a6061c0d28aab21fe2ae2069c02502a2213440288450ea21aec09e979b01a6164c6b994cb15b5038e0158067001e1aec114808502a2210c8878099010e01dc3288e770112162432884d9093902261098151109e1ebc42287e9101a02141d285cf0ba6037c34286d309f23134b728c82810f2d84022c2f30c4203441029163010e22c406186511cee48dc2c881bd040a066c201830f08be20fc26c88770112011425384a50dd5022674a8e0320865e1c12991c6808b0224bc3804481133a1c6978e65058604140444087840a030c2c8819b0806117c41f84d91cb23ffc7fb9787010d03460618591043e0c0c4d581bf2656477ca27409980560544422880d010a19443f882131122227c4a78e1512cd015632892530542188c24a80552a7e0c0495440498dba4a0a015c0990b8601241148151109a213c09588050f5e019c068840301c624145be8ae917021a8c007838707062e0c15c82e306d61504869802b2739038e02482290256021404c80e321fe2a02071c22902a2213c3d788450d3615fcba696e512610126071819d01321a6c07289310091039609580e3033a026434d8025103e18ec5c58e1513ed038e0718875045202140ce880d0b86334c09580e5074a2bda072d4592b89038e00780668133038c0a8884505e6021403380990dae1b5435d88211726051c66a80e70a9203949db82bd074a192426c8d4708a2517c5a340e581322e4c35d80e70a9220840718151108a0bcc042814719aa16443f4880d0dae039418585fd027a052c27d84e32bc21d92073c1531902238a072c21311222d1a071c6091185026636a85c300ce003c114808502a22114406809914de093c54f40db8c822e6a06ac3c50b6e5bc4113975b25ca572c49c40cf992631744698cee80ef087c5e5406385a2111c016405d80ba174406c806301c6017606c80e900ba033c0728c870d3a036418786af01aa00c434a8c8b1c5618ec329807681ab2c9c06780e5190e16c430780d5172a190c07340d580ba03643768f2c80bb03545ca864b01ca321c6398641019e1a7406c91b3164e2fa441d86fb103a1fac645805d0d6a426c96180eb0a5608dc51280db00790176018805d1d3d035663980e5190e036406a86b52136322c11b8b27007a085c65240eb875e0eac01e9373005903a68d98be881ab039464380310b6203540728c8718e6190406780e798ca2c9a067c0cf0afa31ca067c0e7019e00b2073c00f0049033e2bc80d90dda0394643840323661a54593872f17d200c461486b122721e3c0678b9481cb00ec06c40db8f8e59fc55a40d9991a2894041c6bb010608a40a88085108a203441380d9190e036c01e96750d4624446398b27019e2e540b38c8a819f203410b935b019e00c206dc0d901b6321a06cc2290d76020c06e96750c0e2e54042802501ca0364b7340e58c0e038e5ca8353185103762e0806681b7020c0338a6f164e003c0668213245631cc4228641019e487c01840d580ba2c9a067c80d019e209c406869d0c3618640168c8d0d6a4dcc01e8025191618ec9e090e1103e0e9463984d91c561924329862f08a2351c2e84083956a1aec041803d2cea4e2c42280d50c0e2e5457a903501b318fc64540d5956a) (ReplayFast.packedGroup 6 0x10c40088043087a0f3c28b80cf03920e9400c912f068a02ea067c3cf1cba486a05dcacf06ea02ec0ff806e8033001401384f3019e132400c80c580221d04537818303922d72057c043000a00440a980af000a0164320857d004e1a74001802306ce366403383511bc613a42c381870ae902be01380050d3a0e942c683c108ee0f54045863b1336000c01180af04264f04405910f26ea164c9bf40af804e008c1b3937b0261010e00380430c8e009c0e380410045010e003971507a63b7cb0d95f9225e004408c804301aa180c33489428087001c00881ff0ec24dba003c00700860f340578007016304bc002860f004d02be003812f09920e942798043087a0f34002860f019e5d4c00cc6410afa02c434e80db026204ac3ee836b06d211d416f85a9015e1e9c2cc8019070d010e097885902b2010a003d131074a031437695cf000e10f40b78189031637ac0b5818300ca183c4e3418b8b2a13640c181eb02c6183c0328b2314d614e4320818b2019058e0f5830f145214e40b18f032ee63f120c5c99f1f7506260b780070dda573c062803100ba183c26c83670d3a2d043208fd3030629ca0b7c0c50dda573c003803b02de29445138deb138a060e0aa820682df001c06286ed2b9e136421f803b061e0e940b68cc90b0e21743ef917d02aa48545e081eb1a322b7a0b6cda5185605ae29c859506ce05ba003c0c5099205ac0c18007006205442ca816d1655060e01d8b5502a22ca45aa859502db56f443688050b5505ae376803b02b2054c0188595191e37aca578ae31c222f1a062d1b30dda573c01d80c5226205940b3843d21f605b40b58171aea607aa0b6ca070c1e01920b5c5391f7617942f48fc906363e020b3cb050c1e3052062c4c902ce00ec60e803102ca136460286410afa2fb4584869d141214e402b886116ee031446e4167a3361554001416582ca001c0ac8b0682cb2c240a98c1c82c3100c1f8402d885e00b20afc40500590576205802c82b71074016407f80fe00b20acc6150059054e30d802c82a314d40164061a6560182063c60f018d053e1a89122828f15fc0a3413b8a5a04ea0a6c4b72591052e01d80bc80b7508402d41499cea37a20a3c359034d04ee2bd82d2824714b4560411180062b3a07cc1410151008607c8025001e048c0018111038615fc0104115a182147c7954051822a44fc99c92cf00a2243209cc3ab005903ee07d802c80574b2c0154137899a00b208cc119067e02f40f640cf802e003c02c40cd843a00b2064d00d0151022e066808b11a60322002c005019d010e002804280d700140354041800a010209ac0052db104ce0028cc6815300140544131800a0a9a02dc00500b504be0028996825b001481d412b800a4142094c00519f5048e0029054823f00147534111800a5692086c00519c504260028d0a820f00143f14105800a5b42080c0052ba103e6002959e81ef00144c840f5800a25a2075c00512dd03a60028c5681cf001461840e5800a3022071c005176d037e0028cce81bb001463d40db800a29ea069c00515a503460028a8e819b001464b40c9800a33d2060c00517e102fe0028c128163001447d4099800a2efa049c0051739022e0028c60811300146224087800a2e32042c005189d020e0028b7a80f7001455d4077800a2ab2033c005163d01660028b48806f00145e2402f800a2d6a013c005165d008e0028b0c8043001454e4017800a2d4a004c57d0a86024a003c60d0059001600b86470452005c30380050dba15e400380091e3a181c2c58820801308a40a8875b0d461b9c1b28556800f181c03385910139001600b860700ce001c04e8007002e008c11180210c0e019c01380051042181c1148151109e1ebc78e875b0aae01dc70a87d8800b25840024007800e4c3401b8229002e008c30380670352137c0a580090e3619cc01781be800f4c3401b80170c0e008c0108067019206a49c7811d0296001c0c881ee806f005c0118067004e0f2426d92cf09b208a40a888450c0e1a6c06e8025104e019ca8883c91a8e114401b881f109e1ebc02c8077007a36bc02e407780ee49345c54077819a472c1b28e3880b31a8c03395110452181c0a8884b103a033431f8059173227d470a8b8880b316d432a85ed07ce53b201bc6d5168e556c15e402b8ef600b200bc02b019a48ac42787af109a201400b86bb006e3144b7280d8806f15fc9da402b819a00ac00b8aa92456210c8878017156e214c56f402b80ce016400b80cd006e00ac00780c310f6164426c9645027a08a41d28151108a1fa4a818c7f04023122015c037002e03341148151108621348878805005601dc62d8c410d4618f48d18a6f189207dc62840778452005c0588c9114de00f405f8daf010500ae00b802a806f016401b80638312074c0078195047100de02c864b043e08a403b858b281a08941cf82f30d7600dc031968d0aa25a0c745855b2d26198a031c225043e35641c992b701a22d8201bc02500b2192c10f822900ee037c2c5940d044a0e7c0a8884d100a1aec03184c909b216941478593006e5a0c1cc844a80c7009402c864b043e01dc06f858b281a08941cf86bb019a5184147803700c65a0c2c9820280ef4b3c5a28a6480b308a4033801702a22114421910f00b2003c146807680b301640a88845002e1a6c012828d103d)))) (q (q (ReplayFast.packedGroup 6 0x375c9518fa080431cbc0108155130604f4a664021800623f4008c011213622d200ec07d16e9005e2c3917d2c32144a008cd670c1e49a2002c03b0007004400184dd0006001400880ed012e0d1444b8040800b004400180ed00ed000e0228043000a000c32080df11a60222001c0050d3a0114001811f0042207c3ff808100b5000e00b800300c6004200bc043000a1a74084801d0e02008c00b942c803b00bc01b80430052009c02283650006001410d801d025d00de08480050d3a1b643d78045000a1a74040924d00cd00be002869d020e008440f87ff005e00dc06480d0805f0114002869d020e008440f87ff00e604b2001c11100860124010800301be1ab40a89128800701240108003000a190409c811f015d000e001800502a6010c02c8049000a000c2e281530d3a008408f8079005d008e2be80e280070124001811f0042011402180050046190406f80d31bd60392011c043000a1a7441d8023102204e4a2c808a80930a6c00840458086037402e857d008a210409b81111195011603580108087001434e807b0042047c045863b107620442d98011001e0444274858d000604c460d804902a601149039459014a164c00b83a51d5203bc3c9914f008501ee008800f283a0554496807d060d01e609b80cc80ef01f41a5401d802229bc06b87290d72007202dc0e9019201da02ad22300b901260a98912808b004434e90770b26033c90340418abe47da014c57d0111009e2be80588047037c0728db7011100760088a6f03a62ffc17e813e803303cc8c340178b2a00da008c0830022005c0028cf900320214073801d0042047c03b885b0eaa008c1d280a3075e022407c84d90b1202ecb22402381061b64042864b01f2055c057401d802200640428017000a009400e8089075e008c054401d803a2b3c00184d9015251841d2802381d204d401491851b39007653f80e88033004400b8cf9000a020c0128019010200f200bc0f11bba005c04e80028033006434f8011004a020c01183a501460104040828301ba03d401384d928c201ec00e80a88083047c1a8958901b9008e04580190d3e0044012808300462b3c022881f015e20243c787a704260104b2d86970d220b2402c870f01b90116567808b0b661a7c1a880c10d5e0bc413d80d88047170c00c8011004a020c0018023023e0d442c5930d01ba02a426c80c30a8601e4a30845b16c201249db8867008901265b0864b0dc20bcc05886b90092087c6ba83032e01012602a971110ed008e179869f004a020c42d80af0fda084c0114041959e04c412a825f24920304357972c8033022c22f8011002e001400c804104260312020c0110032117c00b800500920104062404988be005c002881301b101060088019004e117c00b8005075e02c41308041018202b406c4041802e192c17986b9061602a40248abd0a86156c6f740198022117c00b8005075e160434f864b01060d4430e80a110b620443d787ed194a5f2c1098d3700320bcc011c30b015204f42a18500803343f401140178c960352008c0190212020c012801101321a7c40f87a7010d004601280190106010400b869f0022019a020c05b0032022c01280832c2e1a7c67c8041017e000c411821301220212020c04f0082043200cc05b0212020c049803d0d3e0064002802510aa209404f87db025e022c04d826d01cd027e34f810910aa48441e4800301ee030200cc027007a024c02d81090c92020c10b80e7011616cc04f826d015602f4010801901661c3405186dd0d8102f602d81090116027c055809301ce09b401382170c92020c2c880250167022ca5c80af08a2589a04fc5b30126009c10b803d00b6192404180e704da0a643be8779101e20949e086351e460e9405184510ca61364104845680b7016c08380db0106027c04c803d02660b84039873b102a49dc59a409f80b6036c041809f01ba024c03d80b300f60084083869f10b61d5407c81a6813f0084083869f103e1e9c0398087adca021a039c0212c29016e2c580730c8e016c05e828901fd01ce06d800500e633e4002808301d60c3c56786af0212036c012881f0db21e3c3d3879d01ee542489580e3010e0ebcb8e8259013d03de073809304ee022a075c0eb01b61a7c67c80f70132021401e80bf0c8e0bcc6ad808b04260242075c10901b604040028073004a03aa039c099007a041401280728203042406d864700b602f401282891ab6022c075821301320214048803c81d7020c06d881f0f4e03ac043924d01cd03ae041881f0f4e03ac040809281d7020c2c580db2396037407580c100060bcc0548009000a191c07fd3a701fe328a004c2170011036e0418027002e016434f85810102019a041c08301b6040207fc1a9032a047206dc0830c7204a406ac221044e37744c68d448107020c00280cf8c76022a041c639011618fc067809d000603c40418099006e0514049409d87925b1c04e40cf829616443a481fb09b259140468aa2818b00f402e820f01b902ee0558146815f03fc0454043868a07ac7cb8f9902be05740218e9d1af1010e1a281eb1f350066010888280230d9496340078022001c35a81ad232500460038011074a010c00280af001e10f41e783bd0862031401080190176084c04581290b66047c44140bb8c96043c37882b10a1e4c0a00cc007015e) (q (ReplayFast.packedGroup 6 0x19545968235061e30bc91282f100a901ce039865500f201940b58b5880f309a43d2910f0ede56f40028cec80e719540398351009605ac62a407380e60d9c18786550bc6194c02080790c965ed433882dd07021e94887807b046a183c021903080f756f45ac40798ca62be434e830f0bc608d430780790c7219245da859d03762a345de8155005e4de203cc0412f6a19c4337903102364c52039c0050caa2f24020800506ce0c3c32a85e30ca6192cbda867105ba0e043d387a90fd21dac3c88b5f046a053c0398313042600dc1ba82651d7605e402540738082192c33780030ce20b7418785e32f6a0d9c11a814f22d21a2417786e1061615e42c3813d061e0dd4624804b1b461e3427d40558d560c54381886f00a900068f48000807f00a4000807300b207ac03c932b007e0044330949e802310dc024801129c501e6035848480e7000402c803f265602148b98f4500524cac0f58079048e4dbc01a82f506164d14947947100e615ca03cc00100b201ec03c932b010a45cc9478005007e09f40168d29010e4d140e88103254a1b84030807d07ea0222029c7d300a605e4131817680fb000431c8079004a01846c280890866020c48a8a3100ca08fc66a807c810f0164016928f28e207ac995808522e6001404386fd2281021e000806100f202241fa8086811301243028abd0891021e000803f0dc236142b94085800201640f5803f0b161f7a041c495001a08fc5ea407da3fa2c8a03bc58b00ed01ee8db878480a3130c2c3840125aa13ac288400380a2000a03cc23b000501debec800280e7399c001406fa6e6000a035d6290005019eadd800280c738ac0014061add2000a02dd1a7000501669618002809b1b2400140498d6a000a022c555000501063768002807f1b1c00140378606000200dc027152d006601389c0802b00040148043002a0c0c00d801900ca00dc0068044806f00a40068dde8033000c00c8001060604f402180250b5a1ffc40087e90e7e06040c280372176343c7f68fa90d8e00fc0f59345033606cc0d88f690dc23a1431c80fd04660a4c05a87130e8a235a01bc13d0052260ca0c872e8037006409e8043004a01d400d87430b59006e000830300520194006804c8033018400083030086010402480010606016200ac0030086006c00a852b008201846878ed100323fb401b80630bba016c8574063811e42f4089897480b713dc01e80290096280c52483510b92052200cd2a3259e07947d640158036010c01280152176232c8df801925463ea200cd0af217a01347f686ef1bcd005600d801d005200944c1801908761cbc366865300b65234301801511690066014801900bf16543974019800600a4046800d1dce050483889b114c222d435585a510021ff43f9910f0dca43ac01488b50e5e00642728525049a0a0202dc0290e5e560c366401b808600a402d805f24d2003400d8e031b82097c12c8d951b524dbc16c932b1c0a3ac437197731c01006e014801b1d8605e47898d291f1d006e131825d04ae00a47fb90431dd246d40ba801a80bf3b448398ddf217a098c03281791e4a34a47d4405b8086017c0308ed11bbe05fc0208029008a48bc02d40618052002a02fc0430052017ca0080611f52018c7e04061822e0182031c003000200a43638983005205d439780f301c21b346e7956480bf000c01480430002017c03186c700ce01347688f25012a377a033c0290e5e260c00686cd1d62194c99581170431018e7fa90bb1bfe43b4130926880bf00a4917804300b63ac4995923f1d6207ac2c581be80b700a4032800d00b501360268fed2056095485e404d80520dd47f68049291a013202dd02b1bbe096c85e40599fda489c026d07304be42f2024cddf008b3fb413090bc808700a41ba404180ca00a41ba9269006f3ea401b8f2500521cdc95f8ddf02fe3b4201bc17b02fa3b446ef92431f5100be0018555005b01f40004017805200b4001805d0aaa161c48b800f002e00bc376937325861a3c28887df074a0a2cacd8037007601040b68a2680831a7403680c710222a2c41d403b80ba16540b1403783d601740ec8120805f000c0078be515fe245c5f580010aaa161c376937325861a3c5f685130fbe183c18180cb154e2daa016c02d000607ac2bf83590aaa161c48b800f0dda4dcc961868f0a261f7c09e80cb0dc218e416388d1005e1a746838539182900be2bf83591fa6207c3ff900d24cd00b600185551a6a164c83b9379030e04f402f4027807a009c0148deb00061654012803d06b22c0c5018539201a231c3fe82dd05c2443c5b88fd90c961bb4ae04027804a009c0028cdc805346cc00140278006009c8d986ed007a1a7460581690c823cb465f4027800646cc01e869d2c7605a40408bd680471aac3568030802716943e4802c8023000c12687190d26542a000c00323660dd40118027049a0004008802f004e004c0088065006214e40854013804600442f1824d006e00741ba8dc90026598c86b802920fd004e0088012806f000c87d80230bc6093400883750002178c009802f2eba10cc0a6843b210641fc026908480470dd49958022805f422c117825504b201bc7f492a120d500a60ad9084804f426c001402380223e52010c5950061004600191b3000600ec001802100223b3c006830d060e0bdc0b98f2102f2) (ReplayFast.packedGroup 6 0x44038805c802700140078065003a183c01d8a51002300942968044801f001401480190026003c3078167009600ca007c0110052003c0218d292ee63ebc02f8fca801f001c009801d0072007c129800f206600dc7bc400f802600e400e81eb2656003c0378124801f07ac09e80370366003c41f86f8803f413c808801f1e2205e47c28ec1085207aa00fc029003d00e6014800705ba098c12b800f027a014c00fcd291f09006600e8007004a004c00f803d0032011402e401f803a54641b3802110de098c41e401380d6007401e86cd00b90046014801d26a6482c61c803900d9001e0168005002214ac02c802900a2010c0308013003e482c0038a30806b00a401e8041004200d2009c02900ca150c009405180520dd4008852b00b200a49a98073000f00140038029002214ac02c805100ca494402d860f06222814296803480a314e42a1801906ce0142039cd7b265607ac037c07722e5001e02180290022001c6948d7a80b700a4514836714110046002805b000a002c039806d004a00a400b8057002205ac017c01b00ee00ba008c005004a002c039806d0052005c02b801100a201bc1b3803f008635ea039c00500da012c0398029002201e660a804f2a322f0443780770f5e553456f4073800a012c036802500ae00a4008806f007e010c9338d7a80df01b4018860f00de361c5b9807703d5012e002804a8017002c036406f80da178c30782351c1e30e46d6400b800a0094005803d00de0172038c00500522944502860f0041002e005800c80df011402ac0290021002e002802500520044005804514a1002e01280050052004402a8045140a29541b386af0c76002a022c02d0d5a165409d81231fb20e94264886908921fcc277400d800a00340148011006a013c03b804480db018c035c00500520194009801100cf1b345829519207a21bc57980770f5e55345394063800a016e01e805d009700a400886cc8017012c1a88862800f001c005401b800e006a013c007004d00560038014804b001c0124055800e3a92028c007181501360038bb8807b001c01e4049800e2b52022c00713dd01060038a4a8077001c5244035800e280a019c007181900be0038b708057001c5eb4023800e312a010c01d046a0d9ca8c8c9b10d21a1c40d401f800e09bc125801f006a0f8c0154019800e00f4299805c802f001c01e8c0d02d63372009c007007a2c0c0b58b4a801f1f4c01b826e801b0064003c029002e010401680ed00b60114007858709d214441d2800d000e359c45a8bd50c8200747ec8867101a01b49344007805a01141ba937922fa0034010802d000e0114020805b00a20794009400d805a0114003937922fa010402d81e50b26003c07683750e5e008c3748867001a01740258a51147e0d4416f400d808a161c2748511011e0d8a003c02d008a0dd4003805f005a0dd4017800d005a0dd4022802f0e5e14e47e2402f808a001ebb38587008201347d7868f000e1442010c0450b0e0104026868f0a2210c400381152171005e0178170802759ac016401180120074008802100261b7c0088009003a1a740168031006600bc037868f0a26055400b803b02d6271a019c033003a22d2019c01d0062009432586390d5e007415e95788027194c00e8011002500866478a5902d600c2009c013004a010445a866f0062132405381fd1495004e02094a080230104004865300b214ac0178025009200441b3802106ce1a7401286390c96004c6fc91fc80270d9c34e88790026012c0b58b8480271a74040401180b200bc01e8049004a14ac32980410012015437196bf001a489403186710cde13242d287ff101a00cc17480110146054c03f80128023004402c4033808219bc02c8d6500665eb4033843702a5018e01e86490c9630946b28217041e017202ac059005e00f401286af00aa18e4324864b00ba1a742ca80b719aa481a02ac059005e009429580410cde1324031404980b200bc1ba852b007e00246b38049144e30ac6d2805c8093194c012804100920154146864b004101560128d048093010431c80218ce219bc16e84c900e5002600e86530082002460e8beb00b214ac0178d6717b609c401283510102367c44a40098d3a0074329802100b200bc012800915fe49a457e8b0b06a218ec8fe40098ca600740108059005e14ac34e804100aa1b8c006898300922fbc31d80090ce201ac33740098c92192c5ea88c3001101ae5e88041099219ac33d949f1525012602a8059005e260c0068025007e012434e804106ca367402b8bdf16d21ffc31d864b103e19c43378a9102360ba4001860b059a01ac00892ef25be03ea02ac059005e0094295804100aa19c433782dd099201c4039c0b90b5901c60208059005e015433784c9004a14ac031c8cb00b9015601286390c92192c461805513fa00f45f2800980122daa02ac69d23f900865848bed17ba22d4010864b184201c45bb402197da0104338866f05ba132492487a50f5a443c40280210a5600bc8698c0e8043010402686a100421ba200ec02900aa19545858653003a018c32a805500e600140208c1f277230645058c070c1e01ec29c86e103e6161c608401d800a01cc02a86550bc605941ba801d1616282c5ef807f00f101ee0028c1f0c96148c5bc407986ca3792039c0550bc600a4b53405580e6))) (q (ReplayFast.packedGroup 4 0x1dc565400d80020014005800f00ba004c006813b011a0ebc0088a20801f0004014800500ca004c046800f140a29543578367009e39cc4f8826b0c9629941574011800200b402c844100061624b22400f8002000c00a80130012001400580250d5a16542728fd902765974433886910da0ec43f487f3100a25ec093972b234a01a2006c009004a00c402d89628013002c29585430a5a0164018805d00e20192002c029000a003400580090d9a3052006c011000a289c002802506ce003402c852b12c62942006c00500020d9c357800b001a00740329519009e000c00a808d14a208d443489f303ba14b42ca8deb02761fccb95804700863982006c00514b1002e00280290016005c01d400b80da0034014803d0016009c00d816b0091002e0368025007a015c00580770099002e014803d00da002c006c00d0079002e469816b0055001e03a800180da00a400c802500c6001c02b8001005d001e031802900321a74012804b0002306431d808117b100060058063001e004c036803f000e0d9ca8c886f0f5e0e0c1c282dd04c6097401c837f00023de2005c00f00b214ac0054019801e0164295800b0023001401480170052004c002804b16aa01e402e400f801e00c402580108027001402a4011807a234c011400f803a003c0328013006a) (q (ReplayFast.packedGroup 2 0x74014800500ba01ac82e860f00422f62000c001000e00b40048029000a002c012800d0096004c018805d00060234033803f00b2015c00a84410876003c1d784cf099636e4ab58fb31c92050c7298160801f000404680250016012c0188029002201740098067000a015c6008ccd175e546431d8867220a) (ReplayFast.packedGroup 0 0x250012000400e80030b2a1aca001c0010d56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35720 : (runProg 6 (evenMask 217) (s35720,get4 s35720 0) p35720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h107 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7567,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4802 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5455 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2661 u116 116),Z6875,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z162,(R Z3990 u76 76),(R Z7734 u28 28),Z162⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4924 u96 96),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1957,(R Z5612 u96 96),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7002,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4195,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1322 90),(R Z5090 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2162,Z6057,Z2162,Z2162⟩,⟨Z3337,(R Z7197 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4535,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5224 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z6788 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3534,(R Z7419 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4827 u76 76) u96 96),Z897,Z897⟩,⟨Z1833,(R Z5499 u117 117),Z1833,Z1833⟩,⟨(R Z2689 u56 56),Z6892,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R Z7755 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4967 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5661,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z7053 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4319 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R (R Z5115 u84 84) u96 96),Z1373,Z1373⟩,⟨Z2207,Z6720,Z2207,Z2207⟩,⟨Z3384,(R (R Z7255 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z674 u16 16),Z4675,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u65 Z1704 65),Z5248,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 Z2455 48),(R Z6808 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3611,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7624,(R u1 Z39 1)⟩,⟨Z954,(R Z4853 u76 76),Z954,Z954⟩,⟨Z1859,(R Z5536 u93 93),Z1859,Z1859⟩,⟨(R u62 Z2789 62),(R Z6922 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R Z4088 u107 107),(R Z7792 u116 116),Z292⟩,⟨(R u7 Z1145 7),(R Z4993 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5711,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7105 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4387 u93 93) u107 107),Z453,Z453⟩,⟨Z1393,(R (R Z5139 u84 84) u107 107),Z1393,Z1393⟩,⟨(R u48 Z2254 48),Z6743,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3437,(R Z7295 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R Z704 u94 94),(R Z4741 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z5279 u107 107),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6834,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R Z7479 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7653,(R u65 Z71 65)⟩,⟨Z986,(R Z4896 u76 76),Z986,Z986⟩,⟨Z1925,(R (R Z5582 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u120 Z2907 120),Z6962,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4136 u84 84) u93 93),Z7827,(R u71 Z320 71)⟩,⟨Z1193,(R Z5024 u107 107),Z1193,Z1193⟩,⟨(R Z2078 u112 112),(R Z5759 u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7156 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z500,(R Z4448 u96 96),Z500,Z500⟩,⟨Z1555,(R Z5181 u84 84),Z1555,Z1555⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6762 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3501,(R Z7356 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R Z5429 u93 93),Z1762,Z1762⟩,⟨(R (R Z2612 u116 116) u122 122),Z6852,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3689,Z7513,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7578 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4808 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨Z2665,(R Z6879 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z166,(R (R Z3998 u76 76) u96 96),(R Z7738 u28 28),Z166⟩,⟨Z1080,Z4931,Z1080,Z1080⟩,⟨Z1963,(R (R Z5620 u96 96) u107 107),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4200 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5097 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2173,(R Z6409 u28 28),Z2173,Z2173⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨Z620,Z4568,Z620,Z620⟩,⟨Z1659,(R Z5230 u93 93),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6793,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3550,(R Z7430 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,Z7599,(R u65 Z27 65)⟩,⟨Z909,(R (R Z4833 u76 76) u96 96),Z909,Z909⟩,⟨Z1837,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1837,Z1837⟩,⟨Z2723,Z6896,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4062,(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4973 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5670,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R Z7072 u16 16) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4334 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R (R Z5121 u84 84) u96 96),Z1377,Z1377⟩,⟨Z2213,Z6725,Z2213,Z2213⟩,⟨Z3390,Z7262,Z3390,Z3390⟩⟩,⟨⟨Z679,(R Z4696 u117 117),Z679,Z679⟩,⟨Z1723,(R Z5254 u117 117),Z1723,Z1723⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),Z6813,(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3616,(R Z7456 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7628 u116 116),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z4862 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),(R Z5545 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6938 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z296,Z4102,Z7804,Z296⟩,⟨(R u71 Z1158 71),Z5002,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5719 u107 107),Z2030,Z2030⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7130 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4403 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1469 u61 61),(R Z5146 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2258,(R Z6749 u16 16),Z2258,Z2258⟩,⟨Z3445,(R Z7303 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4747 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z5299 u117 117),Z1750,Z1750⟩,⟨Z2579,(R Z6839 u28 28),Z2579,Z2579⟩,⟨Z3656,(R Z7485 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R Z7683 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z4907 u84 84) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,(R Z5592 u96 96),Z1937,Z1937⟩,⟨(R u120 Z2914 120),(R Z6972 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),(R Z7838 u116 116),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5784 u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7165 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z517,(R Z4461 u96 96),Z517,Z517⟩,⟨(R u63 Z1562 63),(R Z5208 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u109 Z2332 109),Z6768,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3508,Z7365,Z3508,Z3508⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4771 u76 76) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1773,(R (R Z5434 u96 96) u107 107),Z1773,Z1773⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,⟨Z3708,(R Z7522 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7586 u116 116),(R u1 Z15 1)⟩,⟨Z859,(R (R Z4815 u76 76) u93 93),Z859,Z859⟩,⟨Z1825,(R Z5469 u117 117),Z1825,Z1825⟩,⟨Z2674,Z6884,Z2674,Z2674⟩⟩,⟨⟨(R Z190 u84 84),(R Z4006 u76 76),(R Z7743 u28 28),(R Z190 u84 84)⟩,⟨Z1088,(R Z4952 u93 93),Z1088,Z1088⟩,⟨Z1969,(R (R Z5639 u96 96) u117 117),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7021,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4208,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5103 u84 84) u93 93),Z1358,Z1358⟩,⟨(R Z2183 u122 122),Z6585,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3359,(R Z7225 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z626,Z4584,Z626,Z626⟩,⟨(R u65 Z1689 65),(R Z5236 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z6797,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,(R Z7440 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7603 u116 116),(R u65 Z31 65)⟩,⟨Z919,(R Z4839 u76 76),Z919,Z919⟩,⟨Z1845,(R (R Z5519 u93 93) u96 96),Z1845,Z1845⟩,⟨(R Z2741 u61 61),Z6900,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z265,(R Z4070 u96 96),Z7772,Z265⟩,⟨(R Z1128 u94 94),(R Z4980 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5678 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7077 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5127 u84 84),Z1384,Z1384⟩,⟨Z2245,Z6731,Z2245,Z2245⟩,⟨Z3420,Z7268,Z3420,Z3420⟩⟩,⟨⟨Z689,(R Z4716 u117 117),Z689,Z689⟩,⟨Z1732,Z5262,Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6818,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7460 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7634,(R u65 Z63 65)⟩,⟨Z971,(R (R Z4870 u76 76) u107 107),Z971,Z971⟩,⟨Z1871,(R (R Z5553 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6942 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4114,(R Z7813 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5008 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z5738,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7140,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4415 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1504 62),(R (R Z5153 u84 84) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2262,(R Z6754 u28 28),Z2262,Z2262⟩,⟨Z3452,Z7323,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R (R Z5418 u93 93) u96 96),Z1754,Z1754⟩,⟨Z2585,(R Z6843 u28 28),Z2585,Z2585⟩,⟨Z3666,(R Z7491 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3895 u76 76),(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z4911 u84 84),Z1041,Z1041⟩,⟨Z1948,(R Z5598 u96 96),Z1948,Z1948⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6979,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4154 u84 84) u107 107),(R Z7848 u116 116),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5063 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5807 u107 107) u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4474,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1574,Z5212,Z1574,Z1574⟩,⟨(R (R u109 Z2344 109) u125 125),Z6774,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3519,(R Z7393 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4775 u76 76) u107 107),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1790,(R Z5441 u96 96),Z1790,Z1790⟩,⟨Z2651,(R Z6861 u116 116),Z2651,Z2651⟩,⟨Z3716,Z7548,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R Z7590 u28 28),(R u65 Z19 65)⟩,⟨Z887,(R (R Z4821 u76 76) u93 93),Z887,Z887⟩,⟨Z1829,(R (R Z5477 u107 107) u117 117),Z1829,Z1829⟩,⟨Z2681,Z6888,Z2681,Z2681⟩⟩,⟨⟨Z194,(R Z4028 u76 76),(R Z7750 u28 28),Z194⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨Z1974,Z5653,Z1974,Z1974⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7035,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4240 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1366 u28 28),(R (R Z5109 u84 84) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2188 u122 122),(R Z6716 u16 16),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,(R Z7248 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z646 u93 93),(R Z4604 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R Z5242 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6804 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3594,(R (R Z7446 u16 16) u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7614,Z35⟩,⟨Z940,(R (R Z4845 u76 76) u117 117),Z940,Z940⟩,⟨Z1851,(R (R Z5528 u93 93) u117 117),Z1851,Z1851⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨Z270,Z4076,(R Z7780 u116 116),Z270⟩,⟨(R u7 Z1137 7),(R (R Z4987 u96 96) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5698 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z7097 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4374 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5133 u84 84),Z1389,Z1389⟩,⟨(R u48 Z2249 48),(R Z6738 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3427,Z7283,Z3427,Z3427⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4737 u76 76) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1738,(R Z5268 u107 107),Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6823,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z7469 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7641 u116 116),(R u65 Z67 65)⟩,⟨Z977,(R Z4889 u76 76),Z977,Z977⟩,⟨(R u109 Z1899 109),(R Z5572 u93 93),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2848 u56 56),(R Z6957 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4131 u84 84),Z7823,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2068 120),Z5745,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7147,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4430 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6758,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4758 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R Z5422 u93 93) u107 107),Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u122 122),Z6848,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3672,Z7503,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u76 76),Z7714,Z158⟩,⟨(R Z1070 u93 93),(R (R Z4917 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1952,(R (R Z5604 u96 96) u117 117),Z1952,Z1952⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z6990 u116 116),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4174 u84 84) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R (R Z5069 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨Z3326,(R Z7191 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5218 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2348,(R (R Z6783 u16 16) u28 28),Z2348,Z2348⟩,⟨Z3527,(R (R Z7409 u16 16) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z4782 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5449,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2657,(R Z6867 u116 116),Z2657,Z2657⟩,⟨Z3729,Z7561,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4803 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R Z2662 u116 116),(R Z6876 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z163,(R Z3992 u76 76),(R Z7735 u28 28),Z163⟩,⟨Z1076,Z4925,Z1076,Z1076⟩,⟨Z1960,(R (R Z5613 u96 96) u117 117),Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4196,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1328 90),(R Z5092 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2164,(R Z6305 u16 16),Z2164,Z2164⟩,⟨Z3339,(R Z7198 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4540 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5225 u93 93),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2367 62),(R Z6789 u16 16),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3545,(R Z7420 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3800,(R (R Z7595 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u90 Z899 90),(R (R Z4828 u76 76) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1834,(R (R Z5509 u93 93) u96 96),Z1834,Z1834⟩,⟨Z2690,Z6893,Z2690,Z2690⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4044 u76 76),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z4968 u93 93),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5663 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7069 u16 16),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4320 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R (R Z5116 u84 84) u96 96),Z1374,Z1374⟩,⟨Z2209,(R Z6721 u28 28),Z2209,Z2209⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩,⟨⟨(R Z675 u16 16),Z4686,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1706,(R Z5249 u107 107),Z1706,Z1706⟩,⟨(R u48 Z2459 48),Z6809,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3613,(R Z7453 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7625 u116 116),(R u1 Z40 1)⟩,⟨Z958,(R (R Z4855 u76 76) u117 117),Z958,Z958⟩,⟨Z1862,(R (R Z5538 u93 93) u117 117),Z1862,Z1862⟩,⟨(R u62 Z2790 62),Z6923,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,Z4098,Z7798,Z293⟩,⟨(R u7 Z1146 7),Z4997,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5712,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7123,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4388 u93 93) u107 107),Z455,Z455⟩,⟨(R u90 Z1424 90),(R Z5142 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2255 48),Z6744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3439,(R Z7298 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z705,(R (R Z4742 u76 76) u107 107),Z705,Z705⟩,⟨Z1744,(R Z5280 u107 107),Z1744,Z1744⟩,⟨Z2560,Z6835,Z2560,Z2560⟩,⟨Z3649,(R (R Z7481 u16 16) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7658 u116 116),Z88⟩,⟨Z989,(R (R Z4899 u76 76) u117 117),Z989,Z989⟩,⟨Z1928,(R Z5587 u96 96),Z1928,Z1928⟩,⟨(R u120 Z2908 120),Z6968,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4138 u84 84) u96 96),(R Z7828 u116 116),(R u71 Z321 71)⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨Z2083,(R Z5775 u117 117),Z2083,Z2083⟩,⟨(R u63 Z3231 63),Z7157,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z503,(R Z4451 u96 96),Z503,Z503⟩,⟨Z1556,(R (R Z5183 u84 84) u117 117),Z1556,Z1556⟩,⟨(R u109 Z2323 109),Z6763,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R (R Z7360 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4766 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z5431 u96 96),Z1763,Z1763⟩,⟨Z2613,Z6853,Z2613,Z2613⟩,⟨Z3690,Z7518,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,Z7579,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4809 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5464 u107 107),Z1822,Z1822⟩,⟨Z2668,Z6880,Z2668,Z2668⟩⟩,⟨⟨Z180,(R (R Z3999 u76 76) u96 96),(R (R Z7739 u28 28) u116 116),Z180⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z1965,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),Z7012,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4203 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5098 u84 84) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2175,Z6457,Z2175,Z2175⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z621 u45 45),Z4570,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1663 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6794,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3551,(R Z7431 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,Z7600,(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1838,(R (R Z5515 u93 93) u96 96),Z1838,Z1838⟩,⟨Z2729,Z6897,Z2729,Z2729⟩⟩,⟨⟨Z247,Z4064,(R (R Z7768 u28 28) u116 116),Z247⟩,⟨(R Z1124 u94 94),(R (R Z4975 u93 93) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5674 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7073 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4348,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5122 u84 84) u96 96),Z1378,Z1378⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3412,(R Z7263 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨Z1724,Z5256,Z1724,Z1724⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6814,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3617,(R Z7457 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z7630 u116 116),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4863 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u116 116),(R Z5546 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6939 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z297,Z4103,Z7808,Z297⟩,⟨(R u71 Z1161 71),(R Z5003 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2032 48),(R Z5720 u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7133 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4404 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1470 u61 61),(R (R Z5148 u84 84) u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u48 Z2259 48),Z6751,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3446,(R (R Z7305 u16 16) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4749 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,(R Z5303 u117 117),Z1751,Z1751⟩,⟨Z2581,(R Z6840 u28 28),Z2581,Z2581⟩,⟨Z3661,(R (R Z7486 u16 16) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R Z7688 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4908 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1940,(R Z5593 u96 96),Z1940,Z1940⟩,⟨(R u120 Z2920 120),Z6973,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4146 u84 84),Z7843,(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R Z5060 u84 84) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),(R Z5802 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7168 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R Z4462 u96 96),Z519,Z519⟩,⟨(R u63 Z1563 63),(R Z5209 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u109 Z2336 109),Z6770,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3510,Z7367,Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4772 u76 76),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1787,(R Z5437 u96 96),Z1787,Z1787⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,⟨Z3710,(R (R Z7529 u28 28) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z7587,(R u1 Z16 1)⟩,⟨Z864,(R (R Z4816 u76 76) u93 93),Z864,Z864⟩,⟨Z1826,Z5471,Z1826,Z1826⟩,⟨Z2675,Z6885,Z2675,Z2675⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4010 u76 76),(R Z7744 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1093,(R Z4953 u96 96),Z1093,Z1093⟩,⟨Z1971,(R Z5641 u96 96),Z1971,Z1971⟩,⟨(R u121 Z2961 121),Z7023,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4210,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),(R (R Z5104 u84 84) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2185 u122 122),Z6713,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R u109 Z629 109),(R Z4598 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1692 65),(R Z5237 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,⟨Z3579,(R (R Z7442 u16 16) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7610 u116 116),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4840 u76 76) u107 107),Z922,Z922⟩,⟨Z1846,(R Z5522 u93 93),Z1846,Z1846⟩,⟨(R Z2743 u61 61),(R Z6902 u16 16),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z267,(R Z4071 u96 96),(R Z7774 u116 116),Z267⟩,⟨Z1129,(R Z4981 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z7078 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4364,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5128 u84 84),Z1386,Z1386⟩,⟨Z2246,(R Z6733 u16 16),Z2246,Z2246⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨Z691,(R (R Z4733 u76 76) u84 84),Z691,Z691⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z6819 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z7461 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7636,(R u65 Z64 65)⟩,⟨Z973,(R (R Z4871 u76 76) u107 107),Z973,Z973⟩,⟨(R Z1893 u45 45),(R (R Z5554 u93 93) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,(R (R Z6944 u16 16) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),Z4116,Z7814,(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),Z5010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R Z5739 u117 117),Z2057,Z2057⟩,⟨(R u62 Z3191 62),Z7141,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z484,(R Z4416 u93 93),Z484,Z484⟩,⟨(R u62 Z1509 62),(R Z5155 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2266,Z6755,Z2266,Z2266⟩,⟨Z3455,Z7329,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z5419 u93 93),Z1755,Z1755⟩,⟨Z2586,(R Z6844 u28 28),Z2586,Z2586⟩,⟨Z3668,Z7497,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),Z7700,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z4912 u84 84) u107 107),Z1044,Z1044⟩,⟨Z1949,(R (R Z5599 u96 96) u107 107),Z1949,Z1949⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z6980 u116 116),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4166 u84 84),(R Z7849 u116 116),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5064 u84 84) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,(R Z5809 u107 107),Z2136,Z2136⟩,⟨Z3321,Z7179,Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4476,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5213 u107 107),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6779 u16 16),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4778 u76 76),Z811,Z811⟩,⟨Z1791,Z5444,Z1791,Z1791⟩,⟨Z2652,Z6864,Z2652,Z2652⟩,⟨Z3719,Z7553,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1830,(R Z5479 u107 107),Z1830,Z1830⟩,⟨Z2682,Z6889,Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4030 u76 76),(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,Z4961,Z1102,Z1102⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7038 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R (R Z5110 u84 84) u93 93),Z1369,Z1369⟩,⟨Z2194,Z6717,Z2194,Z2194⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z4614 u107 107),Z652,Z652⟩,⟨(R u65 Z1700 65),(R (R Z5243 u96 96) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6805,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3595,(R (R Z7448 u16 16) u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,Z7615,(R u1 Z36 1)⟩,⟨Z941,(R Z4847 u76 76),Z941,Z941⟩,⟨Z1853,(R Z5530 u93 93),Z1853,Z1853⟩,⟨(R u62 Z2777 62),Z6912,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z286,Z4082,Z7787,Z286⟩,⟨(R u7 Z1139 7),(R Z4989 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5700,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4379 u93 93),Z436,Z436⟩,⟨Z1390,(R (R Z5134 u84 84) u117 117),Z1390,Z1390⟩,⟨Z2250,Z6739,Z2250,Z2250⟩,⟨Z3428,(R Z7285 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4738 u76 76) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1739,Z5271,Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7470 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7643 u28 28),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4890 u76 76) u117 117),Z980,Z980⟩,⟨(R u109 Z1902 109),(R (R Z5573 u93 93) u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u120 Z2857 120),Z6959,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4132 u84 84),Z7824,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5017 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z5748 u117 117),Z2069,Z2069⟩,⟨(R u126 Z3201 126),Z7148,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R (R Z4434 u96 96) u107 107),Z493,Z493⟩,⟨(R u62 Z1520 62),(R (R Z5163 u84 84) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6759,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,(R Z5425 u93 93),Z1759,Z1759⟩,⟨(R (R Z2608 u116 116) u122 122),Z6849,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3674,Z7508,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3978 u76 76) u84 84),(R Z7728 u116 116),Z159⟩,⟨(R Z1072 u117 117),(R Z4919 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1953,(R Z5606 u96 96),Z1953,Z1953⟩,⟨(R u57 Z2933 57),(R Z6995 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z334,(R Z4181 u84 84),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5071 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,(R Z5858 u117 117),Z2159,Z2159⟩,⟨Z3327,(R (R Z7192 u16 16) u28 28),Z3327,Z3327⟩⟩,⟨⟨Z550,Z4495,Z550,Z550⟩,⟨(R (R Z1604 u96 96) u127 127),Z5220,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6784 u16 16),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3528,(R Z7412 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4799 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R Z5450 u117 117),Z1814,Z1814⟩,⟨Z2658,Z6869,Z2658,Z2658⟩,⟨Z3756,(R Z7562 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7569,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z4804 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R Z2663 u116 116),Z6877,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z164,(R (R Z3994 u76 76) u93 93),(R Z7736 u28 28),Z164⟩,⟨Z1077,Z4926,Z1077,Z1077⟩,⟨Z1961,(R Z5615 u96 96),Z1961,Z1961⟩,⟨(R u57 Z2945 57),Z7004,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4197 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5093 u84 84) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2166,(R Z6313 u16 16),Z2166,Z2166⟩,⟨Z3341,(R Z7199 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4548,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5226 u93 93) u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2368 62),(R Z6790 u16 16),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3546,(R (R Z7421 u16 16) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1835,(R (R Z5510 u93 93) u96 96),Z1835,Z1835⟩,⟨(R Z2691 u56 56),Z6894,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4050 u84 84),(R Z7759 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z4969 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5666,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7070 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4322,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5117 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2210,Z6722,Z2210,Z2210⟩,⟨Z3386,Z7260,Z3386,Z3386⟩⟩,⟨⟨(R Z676 u16 16),Z4688,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨(R (R u48 Z2475 48) u64 64),Z6811,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3614,(R Z7454 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7626,(R u1 Z41 1)⟩,⟨Z961,(R Z4857 u76 76),Z961,Z961⟩,⟨(R Z1865 u116 116),(R Z5540 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 Z2792 62),(R Z6934 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,Z4099,Z7799,Z294⟩,⟨(R u7 Z1148 7),(R Z4998 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5713 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z7124,Z3107,Z3107⟩⟩,⟨⟨(R Z461 u26 26),(R Z4399 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5143 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2256,(R Z6746 u116 116),Z2256,Z2256⟩,⟨Z3441,(R Z7300 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5283 u107 107),Z1746,Z1746⟩,⟨Z2573,(R Z6837 u116 116),Z2573,Z2573⟩,⟨Z3651,(R Z7483 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z7663,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z991 u28 28),(R Z4904 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1931,(R Z5588 u96 96),Z1931,Z1931⟩,⟨(R u120 Z2912 120),(R Z6969 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4139 u84 84) u96 96),(R Z7830 u116 116),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R Z5043 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4455 u96 96) u117 117),Z514,Z514⟩,⟨(R u63 Z1557 63),(R Z5185 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u109 Z2328 109),(R Z6764 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,Z7363,Z3505,Z3505⟩⟩,⟨⟨Z754,(R Z4769 u76 76),Z754,Z754⟩,⟨Z1764,(R Z5432 u96 96),Z1764,Z1764⟩,⟨Z2619,(R Z6854 u116 116),Z2619,Z2619⟩,⟨Z3691,(R Z7520 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7581,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5467,Z1823,Z1823⟩,⟨Z2669,(R Z6881 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4002 u76 76),(R Z7740 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1083,(R Z4933 u117 117),Z1083,Z1083⟩,⟨Z1966,(R (R Z5623 u96 96) u107 107),Z1966,Z1966⟩,⟨(R u121 Z2955 121),Z7018,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4204 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2177,Z6577,Z2177,Z2177⟩,⟨Z3355,Z7218,Z3355,Z3355⟩⟩,⟨⟨(R Z623 u45 45),Z4571,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6795,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,(R Z7437 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z7601,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R Z4836 u76 76) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1840,(R (R Z5516 u93 93) u96 96),Z1840,Z1840⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨Z261,(R Z4067 u93 93),Z7769,Z261⟩,⟨(R Z1126 u94 94),(R Z4977 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5675 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7075 u16 16),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1379,Z1379⟩,⟨(R u48 Z2243 48),Z6727,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3413,Z7266,Z3413,Z3413⟩⟩,⟨⟨Z683,Z4703,Z683,Z683⟩,⟨Z1726,Z5258,Z1726,Z1726⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z6816 u116 116),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3618,(R Z7458 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7631,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z4864 u76 76) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1869 u116 116),(R (R Z5547 u93 93) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z2815 126),(R Z6940 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,Z4104,(R Z7810 u116 116),Z298⟩,⟨(R u71 Z1163 71),Z5006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2041 48),(R (R Z5721 u107 107) u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3120 u122 122),(R Z7134 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z473,(R (R Z4407 u93 93) u117 117),Z473,Z473⟩,⟨(R Z1471 u61 61),(R Z5151 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u48 Z2260 48),Z6752,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3447,Z7320,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4751 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z5305,Z1752,Z1752⟩,⟨Z2582,(R Z6841 u28 28),Z2582,Z2582⟩,⟨Z3663,(R (R Z7488 u16 16) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R Z7690 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z4909 u84 84),Z1032,Z1032⟩,⟨Z1943,(R (R Z5594 u96 96) u117 117),Z1943,Z1943⟩,⟨(R u120 Z2924 120),Z6975,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R Z7844 u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5061 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7170 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z531,(R Z4463 u96 96),Z531,Z531⟩,⟨Z1564,Z5210,Z1564,Z1564⟩,⟨(R u109 Z2339 109),Z6772,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3512,Z7369,Z3512,Z3512⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4773 u76 76),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1788,(R Z5438 u96 96),Z1788,Z1788⟩,⟨Z2634,Z6858,Z2634,Z2634⟩,⟨Z3713,Z7534,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z868,(R (R (R Z4817 u76 76) u93 93) u107 107),Z868,Z868⟩,⟨Z1827,(R Z5475 u107 107),Z1827,Z1827⟩,⟨Z2676,(R Z6886 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4014 u76 76) u107 107),(R (R Z7746 u28 28) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1098,Z4954,Z1098,Z1098⟩,⟨Z1972,(R Z5645 u96 96),Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z7029 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4212,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2186 u122 122),Z6714,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨(R u109 Z632 109),(R Z4602 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1694 65),(R (R Z5238 u96 96) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6801,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3589,(R (R Z7444 u16 16) u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7612,(R u65 Z33 65)⟩,⟨Z926,(R Z4843 u76 76),Z926,Z926⟩,⟨Z1848,(R (R Z5523 u93 93) u107 107),Z1848,Z1848⟩,⟨(R Z2744 u61 61),Z6905,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R Z4072 u96 96),Z7778,Z268⟩,⟨(R u7 Z1132 7),(R (R Z4982 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5694 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R (R Z7080 u16 16) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4371 u93 93) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R (R Z5129 u84 84) u107 107),Z1387,Z1387⟩,⟨(R u48 Z2247 48),Z6735,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨Z693,(R Z4734 u76 76),Z693,Z693⟩,⟨Z1735,(R Z5264 u117 117),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6820,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7464 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7637,(R u65 Z65 65)⟩,⟨Z974,(R (R (R Z4872 u76 76) u107 107) u117 117),Z974,Z974⟩,⟨Z1894,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1894,Z1894⟩,⟨(R u63 Z2836 63),Z6950,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4124 u84 84),Z7819,(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5012 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2059 120),Z5741,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 Z3192 62),Z7145,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4422 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1510 62),(R (R Z5159 u84 84) u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2282,Z6756,Z2282,Z2282⟩,⟨Z3456,Z7332,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4756 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5420 u93 93),Z1756,Z1756⟩,⟨Z2596,(R Z6845 u28 28),Z2596,Z2596⟩,⟨Z3670,(R Z7499 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3966,(R Z7703 u116 116),Z141⟩,⟨Z1046,(R Z4915 u84 84),Z1046,Z1046⟩,⟨Z1950,(R Z5602 u96 96),Z1950,Z1950⟩,⟨(R u120 Z2928 120),Z6983,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R Z7851 u116 116),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5067 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2145,(R (R Z5812 u107 107) u117 117),Z2145,Z2145⟩,⟨Z3322,Z7185,Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5216,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6780 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3522,(R Z7398 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4779 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5445 u107 107),Z1794,Z1794⟩,⟨Z2655,Z6865,Z2655,Z2655⟩,⟨Z3722,Z7557,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R Z7592 u28 28),(R u65 Z21 65)⟩,⟨(R Z890 u26 26),(R (R Z4824 u76 76) u93 93),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨Z2686,Z6890,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4031 u76 76),(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨Z1976,Z5658,Z1976,Z1976⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z386,(R Z4315 u93 93),Z386,Z386⟩,⟨Z1370,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1370,Z1370⟩,⟨Z2196,Z6718,Z2196,Z2196⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z4616 u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5245 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2418 63),Z6806,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3596,(R (R Z7449 u16 16) u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,Z7622,(R u1 Z37 1)⟩,⟨Z942,(R Z4849 u76 76),Z942,Z942⟩,⟨Z1855,(R Z5532 u93 93),Z1855,Z1855⟩,⟨(R u62 Z2780 62),Z6916,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z288,Z4084,(R Z7789 u116 116),Z288⟩,⟨(R u7 Z1141 7),Z4991,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5703 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3092 u64 64),Z7100,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,(R Z4380 u93 93),Z440,Z440⟩,⟨Z1391,(R Z5136 u84 84),Z1391,Z1391⟩,⟨Z2252,Z6741,Z2252,Z2252⟩,⟨Z3430,(R Z7288 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u94 94),(R Z4739 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,(R Z5273 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R Z7472 u16 16) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7648 u28 28),(R u65 Z69 65)⟩,⟨Z982,(R Z4892 u76 76),Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z5575 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2858 120),Z6960,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4134 u84 84) u93 93),(R Z7825 u116 116),(R u71 Z318 71)⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R u120 Z2072 120),(R Z5755 u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3202 126),Z7153,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z496,(R (R Z4435 u96 96) u107 107),Z496,Z496⟩,⟨Z1553,(R Z5178 u84 84),Z1553,Z1553⟩,⟨(R (R Z2292 u76 76) u107 107),Z6760,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3498,(R Z7341 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4762 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R Z5426 u93 93),Z1760,Z1760⟩,⟨(R (R Z2610 u116 116) u122 122),Z6850,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3675,(R Z7510 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3980 u76 76) u84 84),(R Z7732 u116 116),Z160⟩,⟨(R (R Z1073 u93 93) u117 117),Z4922,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1954,(R (R Z5608 u96 96) u107 107),Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z6997 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),(R (R Z5088 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2160,Z6029,Z2160,Z2160⟩,⟨Z3328,(R Z7193 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5222 u93 93) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6785 u16 16),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3530,(R (R Z7413 u16 16) u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4800 u76 76) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),Z5452,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,Z6870,Z2659,Z2659⟩,⟨Z3758,Z7563,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7575,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4807 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5460 u117 117),Z1820,Z1820⟩,⟨(R Z2664 u116 116),Z6878,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z165,(R (R Z3996 u76 76) u93 93),(R Z7737 u28 28),Z165⟩,⟨Z1079,Z4927,Z1079,Z1079⟩,⟨Z1962,(R (R Z5619 u96 96) u107 107),Z1962,Z1962⟩,⟨(R u57 Z2946 57),(R Z7007 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4199 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5096 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2171,(R Z6333 u16 16),Z2171,Z2171⟩,⟨Z3351,(R (R Z7200 u16 16) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4554 u107 107),Z599,Z599⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5229 u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z6791 u16 16) u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3547,(R Z7423 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,Z7598,(R u65 Z26 65)⟩,⟨(R u90 Z908 90),(R (R Z4832 u76 76) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1836,(R (R Z5511 u93 93) u96 96),Z1836,Z1836⟩,⟨(R Z2692 u56 56),Z6895,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4052 u84 84),(R (R Z7761 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R (R Z4970 u93 93) u107 107),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5667,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z7071 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4330,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,(R (R (R Z5118 u84 84) u96 96) u107 107),Z1376,Z1376⟩,⟨Z2212,Z6723,Z2212,Z2212⟩,⟨Z3388,Z7261,Z3388,Z3388⟩⟩,⟨⟨(R Z678 u16 16),(R Z4695 u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1720,Z5253,Z1720,Z1720⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6812,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3615,(R Z7455 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7627,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z4859 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1866,(R (R Z5542 u93 93) u107 107),Z1866,Z1866⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6937 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z295,Z4100,(R Z7801 u116 116),Z295⟩,⟨(R u7 Z1149 7),Z5000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3116,(R Z7126 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z462,(R Z4400 u93 93),Z462,Z462⟩,⟨Z1461,(R (R Z5144 u84 84) u117 117),Z1461,Z1461⟩,⟨Z2257,Z6748,Z2257,Z2257⟩,⟨Z3443,(R Z7302 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z4746 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨Z2576,Z6838,Z2576,Z2576⟩,⟨Z3654,(R (R Z7484 u16 16) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R Z7676 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z992 u28 28),(R Z4906 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1936,(R (R Z5589 u96 96) u107 107),Z1936,Z1936⟩,⟨(R u120 Z2913 120),Z6971,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4140 u84 84) u96 96),Z7831,(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),(R Z5058 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2093 57),Z5781,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7163,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4456 u96 96) u117 117),Z515,Z515⟩,⟨(R u63 Z1560 63),(R (R Z5188 u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2330 109),Z6767,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3506,Z7364,Z3506,Z3506⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4770 u76 76) u93 93),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1765,(R Z5433 u96 96),Z1765,Z1765⟩,⟨Z2620,Z6855,Z2620,Z2620⟩,⟨Z3696,Z7521,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7584,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4814 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5468,Z1824,Z1824⟩,⟨Z2670,(R Z6883 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R Z189 u76 76),(R Z4004 u76 76),(R Z7741 u28 28),(R Z189 u76 76)⟩,⟨Z1086,Z4935,Z1086,Z1086⟩,⟨Z1968,(R Z5638 u96 96),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R (R Z5102 u84 84) u93 93) u96 96),Z1341,Z1341⟩,⟨Z2180,Z6581,Z2180,Z2180⟩,⟨Z3357,Z7223,Z3357,Z3357⟩⟩,⟨⟨(R Z625 u45 45),Z4572,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1672 1),(R Z5235 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6796 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R Z7439 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,Z7602,(R u65 Z30 65)⟩,⟨Z917,(R Z4838 u76 76),Z917,Z917⟩,⟨Z1844,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1844,Z1844⟩,⟨(R Z2740 u61 61),(R Z6899 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z262,(R Z4068 u93 93),Z7771,Z262⟩,⟨(R Z1127 u94 94),(R Z4979 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7076 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5125 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2244,(R Z6729 u116 116),Z2244,Z2244⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨Z1729,(R Z5259 u107 107),Z1729,Z1729⟩,⟨Z2507,Z6817,Z2507,Z2507⟩,⟨Z3619,(R (R Z7459 u16 16) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7632 u116 116),(R u65 Z62 65)⟩,⟨Z969,(R Z4866 u76 76),Z969,Z969⟩,⟨(R Z1870 u116 116),(R Z5549 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2816 126),(R Z6941 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4107 u117 117),Z7812,(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5007,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2045 48),(R Z5723 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7135 u28 28) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4408 u93 93) u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),(R Z5152 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u48 Z2261 48),Z6753,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3451,(R Z7322 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4753 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z5308 u117 117),Z1753,Z1753⟩,⟨Z2584,(R Z6842 u28 28),Z2584,Z2584⟩,⟨Z3665,Z7490,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R Z7693 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z4910 u84 84),Z1038,Z1038⟩,⟨Z1946,(R Z5596 u96 96),Z1946,Z1946⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6978,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4152 u84 84),(R Z7846 u116 116),(R u71 Z328 71)⟩,⟨Z1235,(R Z5062 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5805 u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3318,(R Z7173 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R Z4464 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1566 63),Z5211,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6773,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3515,Z7380,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4774 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1789,(R (R Z5439 u96 96) u117 117),Z1789,Z1789⟩,⟨Z2635,Z6859,Z2635,Z2635⟩,⟨Z3715,Z7535,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨Z877,(R (R Z4820 u76 76) u93 93),Z877,Z877⟩,⟨Z1828,(R Z5476 u107 107),Z1828,Z1828⟩,⟨Z2680,Z6887,Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4026 u76 76),(R Z7749 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1100,Z4956,Z1100,Z1100⟩,⟨Z1973,(R (R Z5648 u96 96) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2963 121),(R Z7032 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4235,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u122 122),Z6715,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,(R Z7246 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u109 Z638 109),(R Z4603 u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1695 65),(R Z5241 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2408 48),Z6802,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3591,(R (R Z7445 u16 16) u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7613,(R u65 Z34 65)⟩,⟨Z938,(R Z4844 u76 76),Z938,Z938⟩,⟨Z1849,(R Z5526 u93 93),Z1849,Z1849⟩,⟨(R Z2745 u61 61),Z6909,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z269,Z4074,Z7779,Z269⟩,⟨(R u7 Z1135 7),(R Z4985 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5696,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z7096,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4372 u93 93) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5132 u84 84),Z1388,Z1388⟩,⟨(R u48 Z2248 48),Z6737,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3425,Z7278,Z3425,Z3425⟩⟩,⟨⟨Z696,(R Z4736 u76 76),Z696,Z696⟩,⟨Z1736,Z5266,Z1736,Z1736⟩,⟨(R u121 Z2535 121),Z6822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R (R Z7466 u16 16) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7639,(R u65 Z66 65)⟩,⟨Z976,(R (R Z4874 u76 76) u107 107),Z976,Z976⟩,⟨(R Z1897 u45 45),(R (R Z5557 u93 93) u107 107),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u63 Z2839 63),Z6955,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4130 u84 84),Z7822,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2062 120),(R Z5743 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 Z3193 62),Z7146,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4426 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1515 62),(R (R Z5160 u84 84) u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6757,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3458,(R Z7333 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4757 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5421 u93 93),Z1757,Z1757⟩,⟨Z2605,(R (R Z6846 u28 28) u116 116),Z2605,Z2605⟩,⟨Z3671,Z7500,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z156,(R Z3974 u76 76),Z7713,Z156⟩,⟨Z1049,(R Z4916 u84 84),Z1049,Z1049⟩,⟨Z1951,(R Z5603 u96 96),Z1951,Z1951⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6988,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R Z7852 u116 116),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5068 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2151,(R Z5853 u117 117),Z2151,Z2151⟩,⟨Z3323,(R Z7189 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u107 107),(R Z4480 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5217,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6782 u16 16),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3524,(R Z7407 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4780 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z5448,Z1797,Z1797⟩,⟨Z2656,Z6866,Z2656,Z2656⟩,⟨Z3725,(R Z7559 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),(R (R Z4826 u76 76) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1832,(R Z5495 u117 117),Z1832,Z1832⟩,⟨(R Z2687 u56 56),(R Z6891 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4036 u76 76) u117 117),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z4966 u93 93) u96 96),Z1105,Z1105⟩,⟨Z1977,(R Z5659 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7044,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4316 u93 93),Z387,Z387⟩,⟨Z1372,(R (R Z5113 u84 84) u93 93),Z1372,Z1372⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z669,Z4674,Z669,Z669⟩,⟨(R u65 Z1703 65),Z5247,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6807,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3609,(R (R Z7450 u16 16) u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7623,(R u1 Z38 1)⟩,⟨Z943,(R (R Z4850 u76 76) u107 107),Z943,Z943⟩,⟨Z1857,(R (R Z5533 u93 93) u107 107),Z1857,Z1857⟩,⟨(R u62 Z2781 62),Z6920,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R Z4086 u107 107),Z7791,Z291⟩,⟨(R u7 Z1143 7),Z4992,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5708 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7103,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z441,(R Z4384 u93 93),Z441,Z441⟩,⟨Z1392,(R Z5138 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2253 48),Z6742,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3434,(R Z7294 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R Z703 u94 94),(R Z4740 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,Z5275,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7475 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R (R Z7650 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z983,(R (R Z4894 u76 76) u117 117),Z983,Z983⟩,⟨Z1924,(R Z5579 u93 93),Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6961 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4135 u84 84) u93 93),Z7826,(R u71 Z319 71)⟩,⟨Z1187,(R Z5023 u107 107),Z1187,Z1187⟩,⟨(R u120 Z2075 120),(R Z5756 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R Z4447 u96 96),Z499,Z499⟩,⟨Z1554,(R (R Z5179 u84 84) u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6761,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3500,Z7342,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4763 u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R (R Z5427 u93 93) u117 117),Z1761,Z1761⟩,⟨(R Z2611 u122 122),Z6851,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3679,(R Z7512 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z161,(R Z3984 u76 76),(R Z7733 u28 28),Z161⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4923 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1956,(R Z5611 u96 96),Z1956,Z1956⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1317 90),(R (R Z5089 u84 84) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2161,(R Z6041 u16 16),Z2161,Z2161⟩,⟨Z3333,(R Z7195 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z561,Z4534,Z561,Z561⟩,⟨Z1608,(R Z5223 u93 93),Z1608,Z1608⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6786 u16 16),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3531,(R Z7416 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4801 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z5454,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2660 u116 116),Z6874,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,(R Z7566 u116 116),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35720 ok35720)
