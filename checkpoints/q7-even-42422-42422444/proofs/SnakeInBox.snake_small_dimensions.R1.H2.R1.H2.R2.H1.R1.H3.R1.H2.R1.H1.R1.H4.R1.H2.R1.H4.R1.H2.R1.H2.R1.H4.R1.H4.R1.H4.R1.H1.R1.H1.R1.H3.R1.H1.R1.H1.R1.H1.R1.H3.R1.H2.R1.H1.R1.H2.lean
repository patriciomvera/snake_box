import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754091852234776) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 954873079682203720) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 7453277323980437848090) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800631)) (node (node (lf 1400971) (lf 128650377510936) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 126451891093590) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 1071961175925571620) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260715)) (node (node (lf 14026940553) (lf 819754096281436212) (lf 14026940553) (lf 14026940553)) (node (lf 12416622757) (lf 855780695350837256) (lf 12416622757) (lf 12416622757)) (node (lf 1827033) (lf 909823886718697520) (lf 1827033) (lf 1827033)) (lf 810742494416699403)) (node (node (lf 18143888236557) (lf 954863185017077814) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 104465953816588) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 972886377069330500) (lf 66528037642313) (lf 66528037642313)) (lf 109960223178824))) (node (node (node (lf 1138823) (lf 954865381221548056) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 8634112164368642523208) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 7674593220167616217120) (lf 44535388921925) (lf 44535388921925)) (lf 3195139)) (node (node (lf 112711552835717) (lf 954848890963263516) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 1035953266137808996) (lf 3288719399) (lf 3288719399)) (node (lf 5906276434) (lf 101166210383910) (lf 5906276434) (lf 5906276434)) (lf 3342663)) (node (node (lf 14295474323) (lf 918833288083767348) (lf 14295474323) (lf 14295474323)) (node (lf 105015642742935) (lf 891787497708224520) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 122058542874718) (lf 15369789635) (lf 15369789635)) (lf 1026919680415924276)) (node (node (lf 10805829787) (lf 1053942376416755766) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 972854492306014220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 972886378143219782) (lf 130857655943338) (lf 130857655943338)) (lf 126450683002891))) (node (node (node (lf 4630814725) (lf 1035937872303685656) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 1026932873280389196) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 936853186835775520) (lf 6376005711) (lf 6376005711)) (lf 3162383)) (node (node (lf 1187979) (lf 819749697698054188) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 6272523563778688778248) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 8191264187117543702566) (lf 66526426882121) (lf 66526426882121)) (lf 3244399)) (node (node (lf 84023517438318590189256710) (lf 1026919679140855860) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 8191291192222633558024) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369781412) (lf 111063023288394) (lf 15369781412) (lf 15369781412)) (lf 100064618807350)) (node (node (lf 10625473221738958618640) (lf 1026922977675739194) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729259987013) (lf 104465953898518) (lf 57729259987013) (lf 57729259987013)) (lf 131407344681134) (lf 1035953267949748324))) (node (node (node (lf 9739988966106397196292) (lf 7516897304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 1026937271326900308) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 855775199671664676) (lf 16040845519) (lf 16040845519)) (lf 3211553)) (node (node (lf 1140957193) (lf 1026915279752052780) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 7453178234893030866952) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 8781541985277836836906) (lf 50033282596890) (lf 50033282596890)) (lf 125353386082328)) (node (node (lf 85232590831888008332066826) (lf 100063611715638) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532528) (lf 828752500785184780) (lf 532528) (lf 532528)) (node (lf 135805189808295) (lf 999907981678854214) (lf 135805189808295) (lf 135805189808295)) (lf 109960223064128)) (node (node (lf 12013887651) (lf 8456421440) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 7453376400973216923670) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 9329115248)))) (node (node (node (node (lf 548871) (lf 1026919677798285336) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1026930672914841672) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206375243971) (lf 909828290133966874) (lf 129206375243971) (lf 129206375243971)) (lf 16577781943)) (node (node (lf 42334217805837) (lf 8456699928) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 8053981270) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107619411) (lf 7969903257133114802212) (lf 6107619411) (lf 6107619411)) (lf 3244337)) (node (node (lf 7674638256168252833928) (lf 900818886352961588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 891813890416492552) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826977) (lf 8191264192615101841456) (lf 1826977) (lf 1826977)) (lf 981879286095626284)) (node (node (lf 2147721228) (lf 100063611895862) (lf 2147721228) (lf 2147721228)) (node (lf 46734412128261) (lf 101164465848332) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925227) (lf 111057654333508) (lf 1925227) (lf 1925227)) (lf 109960223457352))) (node (node (node (lf 1335435) (lf 102262634922008) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 1053952271484534856) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099844) (lf 7453277327278972731424) (lf 43985633099844) (lf 43985633099844)) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 981870488190664732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1053967665184194660) (lf 7449468967) (lf 7449468967)) (node (lf 14497259730) (lf 972878685722574886) (lf 14497259730) (lf 14497259730)) (lf 3342667)) (node (node (lf 14295670941) (lf 954862085505450036) (lf 14295670941) (lf 14295670941)) (node (lf 9076626847213796245654) (lf 74773770567688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 114361557975108) (lf 15504007331) (lf 15504007331)) (lf 98963563118603)) (node (node (lf 10671579287) (lf 102262098100282) (lf 10671579287) (lf 10671579287)) (node (lf 113812943986883) (lf 7453205264187376533526) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929895) (lf 972888577166475338) (lf 62129856929895) (lf 62129856929895)) (lf 9060679766))) (node (node (node (lf 1155205) (lf 109959619084312) (lf 1155205) (lf 1155205)) (node (lf 58827026571307) (lf 1053954471044661324) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 909815090625675296) (lf 6375989319) (lf 6375989319)) (lf 3293455)) (node (node (lf 1695889) (lf 94566053576748) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 7453115184498247565320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 855780697632538666) (lf 48933972287513) (lf 48933972287513)) (lf 3252619)) (node (node (lf 86871553228934) (lf 1053941276905127988) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155454618) (lf 999873891047030792) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 118759604682840) (lf 1892455) (lf 1892455)) (lf 102263910039610)) (node (node (lf 10805813393) (lf 102262635364410) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 999900282413105174) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913457) (lf 125353386295396))) (node (node (node (lf 9740205143287027277830) (lf 1035947767908483096) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649251) (lf 1053958869091172436) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843418185) (lf 7453250307880231714852) (lf 62127843418185) (lf 62127843418185)) (lf 3178789)) (node (node (lf 2214731785) (lf 981879285223211052) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 720650714149552136) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 909820590197129258) (lf 120410684874907) (lf 120410684874907)) (lf 9060614168)) (node (node (lf 102814874558611) (lf 8412616117599299239990) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 828753600296828940) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 999910180702109770) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9328836672)) (node (node (lf 55528894275619) (lf 1035953265466703936) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 8191264178321450680342) (lf 114912455614601) (lf 114912455614601)) (lf 2023603) (lf 9329164408)))) (node (node (node (node (lf 548883) (lf 98964502642712) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 109959216545864) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 909811792090791962) (lf 129207314800843) (lf 129207314800843)) (lf 8121139288)) (node (node (lf 81000834017453136398098442) (lf 810733702887145500) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1026940569861783642) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 828755801064947750) (lf 14698586323) (lf 14698586323)) (lf 3195205)) (node (node (lf 1466515) (lf 98963563216948) (lf 1466515) (lf 1466515)) (node (lf 64874877337622) (lf 999900281473581064) (lf 64874877337622) (lf 64874877337622)) (node (lf 1712289) (lf 972874283515314224) (lf 1712289) (lf 1712289)) (lf 94565516541963)) (node (node (lf 87971467575436) (lf 981884782378696758) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681115943860034904068) (lf 104463000731660) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 60480320782378) (lf 130849266532420) (lf 60480320782378) (lf 60480320782378)) (lf 1035940073810214988))) (node (node (node (lf 1597603) (lf 5771886616) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 109959619412040) (lf 12416508041) (lf 12416508041)) (node (lf 114362968260748) (lf 104465953980448) (lf 114362968260748) (lf 114362968260748)) (lf 3293449)) (node (node (lf 253969) (lf 1035913684256079900) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 1053968764695822438) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 891817190964641830) (lf 47834326425623) (lf 47834326425623)) (lf 3260753)) (node (node (lf 116560313417874) (lf 98964100268084) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416630964) (lf 8191246156226359771144) (lf 12416630964) (lf 12416630964)) (node (lf 1876069) (lf 909835988728627270) (lf 1876069) (lf 1876069)) (lf 98964502642699)) (node (node (lf 14966579351) (lf 900822188511789114) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 828753600967917590) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856897071) (lf 1071971067906293840) (lf 62129856897071) (lf 62129856897071)) (lf 8456421387))) (node (node (node (lf 188423) (lf 1035944469373550616) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1035944469373567060) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 7674755349754201849888) (lf 14027448519) (lf 14027448519)) (lf 3277079)) (node (node (lf 1302663) (lf 900814491527741484) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 675614715459846152) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900403601495359512) (lf 909828291207708714) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 94567328481304)) (node (node (lf 18143619768329) (lf 8412553067204515938358) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309487) (lf 6493929530858903093260) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 111063425695812) (lf 61029808136231) (lf 61029808136231)) (lf 1053944576715079738)) (node (node (lf 2885984291) (lf 112158239719488) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 936853186164686870) (lf 48933703852101) (lf 48933703852101)) (lf 62129789796400) (lf 126451891093515))) (node (node (node (lf 900799099506311300) (lf 1053967664244621336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 119854821228630) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226405969936) (lf 7453277329477995986980) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3211559)) (node (node (lf 5436088337) (lf 1035922480349102124) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 7453223270889304653832) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 972878686393663536) (lf 120410617757850) (lf 120410617757850)) (lf 9329115160)) (node (node (lf 120409073901723) (lf 900819989488533558) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 855777397084340236) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 114361960824912) (lf 66527500755045) (lf 66527500755045)) (lf 126453166161984)) (node (node (lf 10773348923200854310916) (lf 128650914381888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819656) (lf 972859989864153110) (lf 972891882211819656) (lf 972891882211819656)) (lf 135255098540210) (lf 900814488306286616)))) (node (node (node (node (lf 1138821) (lf 1035927976698888216) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 8634103157169387765832) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478226456714) (lf 972862188887408666) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523792478)) (node (node (lf 112710479126669) (lf 837755300114546716) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119165653132) (lf 1053962167626055770) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 828759099599880230) (lf 14698569875) (lf 14698569875)) (lf 3211591)) (node (node (lf 14161207443) (lf 8486403092794760036404) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 909831587460890632) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 108864403341382) (lf 7181475939) (lf 7181475939)) (lf 98960341893131)) (node (node (lf 6375612447) (lf 1026920779055136822) (lf 6375612447) (lf 6375612447)) (node (lf 47834057990211) (lf 7674755338759085572108) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407411765419) (lf 7969930297422576746566) (lf 131407411765419) (lf 131407411765419)) (lf 1035944469373550603))) (node (node (node (lf 2483101701) (lf 8456241176) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 112158642454604) (lf 12416589961) (lf 12416589961)) (node (lf 13960323212) (lf 999900283084193824) (lf 13960323212) (lf 13960323212)) (lf 3244301)) (node (node (lf 385035) (lf 85770363666460) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 128650914431082) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 909818389160558630) (lf 1777753) (lf 1777753)) (lf 3342681)) (node (node (lf 1237015) (lf 981883682867068980) (lf 1237015) (lf 1237015)) (node (lf 3959832602) (lf 8191264170624869285896) (lf 3959832602) (lf 3959832602)) (node (lf 57181383442468) (lf 1071965575314260038) (lf 57181383442468) (lf 57181383442468)) (lf 1026920777309929483)) (node (node (lf 35736342749213) (lf 102262635151418) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035941177349128326) (lf 7453250300183650320406) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411994799) (lf 1035947770391609434))) (node (node (node (lf 1237127) (lf 116556688949272) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 116556688965716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8781559994178788212768) (lf 14966972619) (lf 14966972619)) (lf 3195163)) (node (node (lf 1695903) (lf 954857684774584364) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 7969669054559328321544) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 104465013997610) (lf 52232909905995) (lf 52232909905995)) (lf 112159514787864)) (node (node (lf 48380189523976) (lf 954863182198341686) (lf 48380189523976) (lf 48380189523976)) (node (lf 105015844192414) (lf 675616916899020812) (lf 105015844192414) (lf 105015844192414)) (node (lf 127008828350631) (lf 130854635290692) (lf 127008828350631) (lf 127008828350631)) (lf 102262634921991)) (node (node (lf 11476967587) (lf 116556286296128) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 891795194289618966) (lf 48933166948361) (lf 48933166948361)) (lf 974931) (lf 128650914381831))) (node (node (node (lf 352267) (lf 1053968763756265496) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 125351842578518) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432137) (lf 909831589339938852) (lf 14027432137) (lf 14027432137)) (lf 3326247)) (node (node (lf 11879456909) (lf 94566456688684) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 6494019600652427411464) (lf 3557179428) (lf 3557179428)) (node (lf 14967070927) (lf 909831590145245232) (lf 14967070927) (lf 14967070927)) (lf 1035913685531148316)) (node (node (lf 8043618172539944263818) (lf 918834387595395126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 855780695619272716) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 122058542219358) (lf 66527500755017) (lf 66527500755017)) (lf 9060679744)) (node (node (lf 125905692565667) (lf 918844283200045128) (lf 125905692565667) (lf 125905692565667)) (node (lf 118761216090248) (lf 855775199000576026) (lf 118761216090248) (lf 118761216090248)) (lf 8121147479) (lf 1026915279751708696))))) (node (node (node (node (node (lf 90117) (lf 900818886352863256) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 954873080219074632) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 792718203792261146) (lf 120410416455883) (lf 120410416455883)) (lf 7986798679)) (node (node (lf 1663115) (lf 128650914381848) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 126452293746774) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 909817289648930852) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 11879587985) (lf 819754096684089396) (lf 11879587985) (lf 11879587985)) (node (lf 101167217918116) (lf 7453277314084833198088) (lf 101167217918116) (lf 101167217918116)) (node (lf 14967054497) (lf 7453376415266868084784) (lf 14967054497) (lf 14967054497)) (lf 810742500255236140)) (node (node (lf 2147721242) (lf 1026920777310191670) (lf 2147721242) (lf 2147721242)) (node (lf 55530505183301) (lf 101164465553420) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282160193960349040712) (lf 999907975236206660) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1035937874518523976))) (node (node (node (lf 1204359) (lf 102260353220632) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1035937872975020104) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 6494019613846566944800) (lf 44535388921869) (lf 44535388921869)) (lf 3227907)) (node (node (lf 112711552966797) (lf 1026906483659030556) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1035953266674679908) (lf 7449485359) (lf 7449485359)) (node (lf 5704925252) (lf 891813892429758502) (lf 5704925252) (lf 5704925252)) (lf 3162443)) (node (node (lf 14295670931) (lf 954862082821095476) (lf 14295670931) (lf 14295670931)) (node (lf 7010591510958326464662) (lf 909801896486141960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 12752191592) (lf 15369789603) (lf 15369789603)) (lf 1035926877187244043)) (node (node (lf 10805829783) (lf 100063612108854) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 7453178242589612261398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 999907975907491910) (lf 129207784521898) (lf 129207784521898)) (lf 9060614230))) (node (node (node (lf 9463472261) (lf 1053952271081603096) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 1035940071998275660) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 104464342908960) (lf 7449747535) (lf 7449747535)) (lf 3211535)) (node (node (lf 1187975) (lf 819749698234925100) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 6493884492663606050824) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106505241) (lf 909818391173873702) (lf 48934106505241) (lf 48934106505241)) (lf 3285391)) (node (node (lf 84023517546408279848181766) (lf 1026919679543509044) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 936823496263729160) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369781412) (lf 1071967774337515594) (lf 15369781412) (lf 15369781412)) (lf 100064887242806)) (node (node (lf 10625612834976808796176) (lf 1035930176393625658) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 101165136642070) (lf 40136939708425) (lf 40136939708425)) (lf 131407076245678) (lf 1053967666459263076))) (node (node (node (lf 79791760533807327459983364) (lf 8053768216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 1035944470044786772) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 7453232293481722200100) (lf 1712209) (lf 1712209)) (lf 3244321)) (node (node (lf 2214731789) (lf 94566053756972) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 828750301493461000) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 7674755355251759988778) (lf 122610245066955) (lf 122610245066955)) (lf 125353654517784)) (node (node (lf 85232590957989897410068490) (lf 100064014368822) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532512) (lf 855774098549407756) (lf 532512) (lf 532512)) (node (lf 1108016365720846534) (lf 108864402686022) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 112159514787904)) (node (node (lf 15235113123) (lf 1026940568519524416) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 7674737329858134196246) (lf 57730333745161) (lf 57730333745161)) (lf 64877763379250) (lf 9060728944)))) (node (node (node (node (lf 155659) (lf 1053941275965161496) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1035937872303800392) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 972878684917268506) (lf 129207314784459) (lf 129207314784459)) (lf 16577773750)) (node (node (lf 80999653353768227677749252) (lf 774704905331245084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299260428) (lf 8456634454) (lf 26391299260428) (lf 26391299260428)) (node (lf 5839151171) (lf 8191264186018032074788) (lf 5839151171) (lf 5839151171)) (lf 3309873)) (node (node (lf 1812127763) (lf 954862082686713908) (lf 1812127763) (lf 1812127763)) (node (lf 30239925518358) (lf 909828288926007304) (lf 30239925518358) (lf 30239925518358)) (node (lf 1777873) (lf 909823888732012592) (lf 1777873) (lf 1777873)) (lf 1026915279751708683)) (node (node (lf 10805813403) (lf 100064014549046) (lf 10805813403) (lf 10805813403)) (node (lf 97926090784102505085681668) (lf 104463000436748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 972891874627551300) (lf 61030076604459) (lf 61030076604459)) (lf 109960491892808))) (node (node (node (lf 1597579) (lf 102263037575192) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 1053952272021405768) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099788) (lf 7674638256163890004000) (lf 43985633099788) (lf 43985633099788)) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 1026906484464451612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 125352379547748) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 999900283486847014) (lf 52232775721031) (lf 52232775721031)) (lf 3178833)) (node (node (lf 14295670917) (lf 1026919677798563892) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651826838) (lf 7453376393276635529224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 118759604551748) (lf 15772442819) (lf 15772442819)) (lf 98965375549492)) (node (node (lf 12819095707) (lf 102262634971194) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 6272631657866327261206) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574827) (lf 972891875701358672) (lf 69826572574827) (lf 69826572574827)) (lf 8053768203))) (node (node (node (lf 11074117765) (lf 112158239719448) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 112158240014412) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 87967910101024) (lf 7449731143) (lf 7449731143)) (lf 3326223)) (node (node (lf 1302667) (lf 900814489246040108) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 7674476113383164837896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 7453277332776530870314) (lf 66526426865689) (lf 66526426865689)) (lf 3187075)) (node (node (lf 100065692762246) (lf 98964100481076) (lf 100065692762246) (lf 100065692762246)) (node (lf 104466155389082) (lf 1071931485487693832) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029942616135) (lf 122058139566174) (lf 61029942616135) (lf 61029942616135)) (lf 1026922978950807610)) (node (node (lf 88521290514576) (lf 102263038017594) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745223) (lf 101165136936982) (lf 57730333745223) (lf 57730333745223)) (lf 62129856716849) (lf 125352782102539))) (node (node (node (lf 9731907717) (lf 119854284357656) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715875) (lf 116556286525524) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396576851988690042896) (lf 765702103586127908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195173)) (node (node (lf 3288473609) (lf 8486529189186280128556) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 6272631650169745866760) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 8781559999676346351658) (lf 122060489244874) (lf 122060489244874)) (lf 9329049624)) (node (node (lf 120407060603027) (lf 8486403093894271664182) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 855775198061051916) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 111063425941578) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 119856096297024)) (node (node (lf 55528894341157) (lf 125352379449408) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 909809595080851478) (lf 119310502125705) (lf 119310502125705)) (lf 1859795) (lf 1026906483658555416)))) (node (node (node (node (lf 548899) (lf 954863182198259736) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 109959619199048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 7453376403172240179226) (lf 129207314768067) (lf 129207314768067)) (lf 8121024600)) (node (node (lf 95117487743109) (lf 8412535038512355262492) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768634470564) (lf 1026940570264436826) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 855777398829170726) (lf 14295916739) (lf 14295916739)) (lf 3227973)) (node (node (lf 1728659) (lf 98964100087860) (lf 1728659) (lf 1728659)) (node (lf 105015777091763) (lf 101164197412872) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060287901856) (lf 8781623053369664536624) (lf 122060287901856) (lf 122060287901856)) (lf 94566053412875)) (node (node (lf 1302559) (lf 8486529194683838267446) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 909804095509397516) (lf 1630279) (lf 1630279)) (node (lf 58830449360938) (lf 7674755370644922777670) (lf 58830449360938) (lf 58830449360938)) (lf 112159515082828))) (node (node (node (lf 7158066364012550996100) (lf 125351036977176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 109959619477576) (lf 12416589989) (lf 12416589989)) (node (lf 114362968260748) (lf 101165807730720) (lf 114362968260748) (lf 114362968260748)) (lf 3326217)) (node (node (lf 385041) (lf 1053928082765594652) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 126451891175526) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 909831589474156582) (lf 52232641372183) (lf 52232641372183)) (lf 3342673)) (node (node (lf 116560313335940) (lf 98964502921268) (lf 116560313335940) (lf 116560313335940)) (node (lf 1531963) (lf 891787499989942280) (lf 1531963) (lf 1531963)) (node (lf 57731139264581) (lf 936857586492899398) (lf 57731139264581) (lf 57731139264581)) (lf 837769590141796363)) (node (node (lf 14966841503) (lf 918836586618650682) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 855775198732140566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 999917871512141912) (lf 69826438324327) (lf 69826438324327)) (lf 9329164374))) (node (node (node (lf 319495) (lf 1053958868151468056) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 1053958868151484500) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 7969903254934091546656) (lf 14966989007) (lf 14966989007)) (lf 3293463)) (node (node (lf 1433735) (lf 900814491930394668) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 7305586267904576503816) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 104465013702698) (lf 14564368585) (lf 14564368585)) (lf 98965375057944)) (node (node (lf 48930482233367) (lf 837769593765707830) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309471) (lf 675616914483101708) (lf 105015911309471) (lf 105015911309471)) (node (lf 4353927054535982596166) (lf 114361960628292) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 102262098051079)) (node (node (lf 3422855203) (lf 116554004594752) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874309) (lf 972881983183716374) (lf 57729796874309) (lf 57729796874309)) (lf 62129789599792) (lf 126453166309478))) (node (node (node (lf 1138699) (lf 125351842578456) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 119855223881814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858317001) (lf 792723701350400036) (lf 114912858317001) (lf 114912858317001)) (lf 3227943)) (node (node (lf 5436219409) (lf 1053936878858616876) (lf 5436219409) (lf 5436219409)) (node (lf 3557179428) (lf 828753600028393480) (lf 3557179428) (lf 3557179428)) (node (lf 1826911) (lf 1071957878195994672) (lf 1826911) (lf 1826911)) (lf 9060728856)) (node (node (lf 120409073868947) (lf 8412634131997808754742) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 7305676342096147333132) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 999917877283504216) (lf 57731273498697) (lf 57731273498697)) (lf 128652189450304)) (node (node (lf 11611185315) (lf 8053981248) (lf 11611185315) (lf 11611185315)) (node (lf 114362699792520) (lf 7453205266386399789082) (lf 114362699792520) (lf 114362699792520)) (lf 2023543) (lf 918828887084204056)))) (node (node (node (node (lf 1204357) (lf 100063074762776) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1026930673720262728) (lf 15503515811) (lf 15503515811)) (node (lf 8634058123378647646346) (lf 7453223284083444187168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523726942)) (node (node (lf 112711552868493) (lf 837755300651417628) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634421388) (lf 119854821408858) (lf 96768634421388) (lf 96768634421388)) (node (lf 981901281160872082) (lf 7453277330577507614758) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227975)) (node (node (lf 12013756563) (lf 900818889037381684) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 936853185225162760) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181492323) (lf 111063426596938) (lf 7181492323) (lf 7181492323)) (lf 98965375156276)) (node (node (lf 2080595991) (lf 1035927977370370102) (lf 2080595991) (lf 2080595991)) (node (lf 56630151012419) (lf 7969903243938975268876) (lf 56630151012419) (lf 56630151012419)) (node (lf 129207851638955) (lf 8191291226307494019142) (lf 129207851638955) (lf 129207851638955)) (lf 116557293224020))) (node (node (node (lf 4630585349) (lf 954873077803057176) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 981896877006602316) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 101165808025632) (lf 1695823) (lf 1695823)) (lf 3260685)) (node (node (lf 647179) (lf 7379508371979579588652) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 128651317149802) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 7453376409769309945894) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 30238247673875) (lf 981883683269722164) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959767066) (lf 909801898499457032) (lf 3959767066) (lf 3959767066)) (node (lf 55531914428452) (lf 936859785516154954) (lf 55531914428452) (lf 55531914428452)) (lf 1053942377691824182)) (node (node (lf 35736342732825) (lf 981886981401952314) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 855780696290361366) (lf 1646665) (lf 1646665)) (lf 131407344877774) (lf 119856096477274))) (node (node (node (lf 1368199) (lf 125351037157400) (lf 1368199) (lf 1368199)) (node (lf 90068884532266470469812234) (lf 981901275053113428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 8781587015776552484896) (lf 16040714443) (lf 16040714443)) (lf 3244315)) (node (node (lf 1695919) (lf 954857686519414828) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 675614717875765256) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1071961176328224810) (lf 52232909840411) (lf 52232909840411)) (lf 116557292929048)) (node (node (lf 1269787) (lf 100061330014262) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 6272586616372495335436) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805726941383) (lf 909835989131280454) (lf 135805726941383) (lf 135805726941383)) (lf 102262634921995)) (node (node (lf 12013838499) (lf 125351037157440) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 909809593067536406) (lf 57729259970569) (lf 57729259970569)) (lf 974899) (lf 128650914381835))) (node (node (node (lf 614411) (lf 126451354222616) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 125352379449430) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 936853187104210980) (lf 114912724066449) (lf 114912724066449)) (lf 3162411)) (node (node (lf 14026940557) (lf 819754093999734836) (lf 14026940557) (lf 14026940557)) (node (lf 434212) (lf 828755799051681800) (lf 434212) (lf 434212)) (node (lf 14967070879) (lf 972881984928546864) (lf 14967070879) (lf 14967070879)) (lf 85771236016156)) (node (node (lf 8043618171440365453450) (lf 954863182332723254) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1017928978064261315) (lf 7453277316283856453644) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66528037642341) (lf 130854635290728) (lf 66528037642341) (lf 66528037642341)) (lf 8053587979)) (node (node (lf 125906229436579) (lf 954873077937373256) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 7453232287984164061210) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 94565516541976))))) (node (node (node (node (node (lf 155653) (lf 954862082686615576) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 954873080621727816) (lf 15369412773) (lf 15369412773)) (node (lf 129206509478091) (lf 8781442897289941483546) (lf 129206509478091) (lf 129206509478091)) (lf 7986798647)) (node (node (lf 1155085) (lf 8053981208) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 128650914381910) (lf 26391299309604) (lf 26391299309604)) (node (lf 5839167571) (lf 7453376408669798318116) (lf 5839167571) (lf 5839167571)) (lf 3178801)) (node (node (lf 14027071633) (lf 837768494254080052) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 104465953783816) (lf 1499191) (lf 1499191)) (node (lf 1827025) (lf 8781541988576371720240) (lf 1827025) (lf 1827025)) (lf 819749693805658123)) (node (node (lf 17594132414476) (lf 1035927976699150390) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042054213) (lf 909828289194442764) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004680) (lf 108858631045188) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 109960223391816))) (node (node (node (lf 1335431) (lf 1026922976333217816) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1035937873511891016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7453250305681208459296) (lf 42336231399437) (lf 42336231399437)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 85769423863836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035953267077333092) (lf 3154468903) (lf 3154468903)) (node (lf 5906276420) (lf 909828290939273254) (lf 5906276420) (lf 5906276420)) (lf 3195211)) (node (node (lf 12147990661) (lf 8412670159695316156468) (lf 12147990661) (lf 12147990661)) (node (lf 9076653869361651925158) (lf 936823494653018120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 130854635896942) (lf 15772475619) (lf 15772475619)) (lf 1035926879670681652)) (node (node (lf 12819112095) (lf 100064014762038) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821732469624815622) (lf 828750302432985110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071985919098699946) (lf 1071965570348154950) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9329049686))) (node (node (node (lf 1122437) (lf 109958679560216) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 1035940072535146572) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1071961175657136160) (lf 5302214727) (lf 5302214727)) (lf 3244303)) (node (node (lf 1302673) (lf 837764096744439852) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 855760904141242376) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 8781559997477323096102) (lf 66526426882073) (lf 66526426882073)) (lf 3309935)) (node (node (lf 84023517546408279781031942) (lf 1035926877858742324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 8191327221019652587528) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369781412) (lf 114361558171728) (lf 15369781412) (lf 15369781412)) (lf 100064618856502)) (node (node (lf 10625612834976808763408) (lf 1035930176930496570) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933703852103) (lf 909828289865531414) (lf 48933703852103) (lf 48933703852103)) (lf 1076488969238724782) (lf 125353654616164))) (node (node (node (lf 9740205138888510980100) (lf 8456421400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 1035944470581657684) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434573) (lf 828755800930730020) (lf 62127843434573) (lf 62127843434573)) (lf 3277089)) (node (node (lf 3288473613) (lf 94566456410156) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 855771899257683976) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 7969903260431649685546) (lf 122610245066907) (lf 122610245066907)) (lf 126452897726488)) (node (node (lf 102815008792731) (lf 7822320307239519846454) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362469408) (lf 7453223273088327909388) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846502) (lf 936859785918808138) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557561364544)) (node (node (lf 8338730055520019054755) (lf 119854284357696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3837319128084159971396) (lf 7674755344256643710998) (lf 3837319128084159971396) (lf 3837319128084159971396)) (lf 2023651) (lf 8456634379)))) (node (node (node (node (lf 286731) (lf 98963563118616) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 1053952271081717832) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 104463939960858) (lf 120410416439491) (lf 120410416439491)) (lf 66528373178456)) (node (node (lf 81000833945388945089052676) (lf 774704905868115996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8456699990) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 909817291662245924) (lf 6107586627) (lf 6107586627)) (lf 3350935)) (node (node (lf 1237139) (lf 98961818386484) (lf 1237139) (lf 1237139)) (node (lf 64874877435942) (lf 936849886690279432) (lf 64874877435942) (lf 64874877435942)) (node (lf 14564335777) (lf 8781560002974881234992) (lf 14564335777) (lf 14564335777)) (lf 1053936880133685292)) (node (node (lf 10537361549) (lf 8412697182392592056374) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 909831587729326092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 60480320979018) (lf 114356189265988) (lf 60480320979018) (lf 60480320979018)) (lf 109960223506504))) (node (node (node (lf 1335443) (lf 112155286831128) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 1053952272424058952) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 792721502327144480) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 1026906485001322524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 125352782200932) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 101166210678822) (lf 52232775720983) (lf 52232775720983)) (lf 3211601)) (node (node (lf 98966516678788) (lf 1053941275965440052) (lf 98966516678788) (lf 98966516678788)) (node (lf 9076653868811560468630) (lf 7674737322161552801800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 122058139484228) (lf 15772442787) (lf 15772442787)) (lf 98964099989515)) (node (node (lf 14966579355) (lf 102263037624378) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 6493992586751244533782) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826572574823) (lf 8781623070961850581072) (lf 69826572574823) (lf 69826572574823)) (lf 9329115222))) (node (node (node (lf 1351813) (lf 116554004594712) (lf 1351813) (lf 1351813)) (node (lf 58826892337187) (lf 112158642733132) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 7453376406470775062560) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 1433739) (lf 8043681230626878980140) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 828744803935240200) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 792726999885283370) (lf 66526426767385) (lf 66526426767385)) (lf 3219847)) (node (node (lf 100066162565254) (lf 98964503134260) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816283967642) (lf 6051207673089068548108) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029942616103) (lf 130854232637544) (lf 61029942616103) (lf 61029942616103)) (lf 1035930175722176523)) (node (node (lf 1335331) (lf 102263038083130) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 891817189890899990) (lf 48933166964745) (lf 48933166964745)) (lf 62129454063665) (lf 1053968765970890854))) (node (node (node (lf 13490004101) (lf 119854821228568) (lf 13490004101) (lf 13490004101)) (node (lf 129205167055019) (lf 116556689178708) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901283135817486237712) (lf 828759099465662500) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227941)) (node (node (lf 5435957257) (lf 1026915281094344748) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 6493992579054663139336) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244826) (lf 104465954111536) (lf 122060489244826) (lf 122060489244826)) (lf 9060679704)) (node (node (lf 120409073885339) (lf 900819988549009462) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644342851) (lf 7453232280287582666764) (lf 6644342851) (lf 6644342851)) (node (lf 9076870067985174806694) (lf 1071967774740168778) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 125351036977163)) (node (node (lf 55528894275589) (lf 126451354222656) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013001) (lf 8781559988681230073878) (lf 119311039013001) (lf 119311039013001)) (lf 1859763) (lf 85769423388696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061329932312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 981894677983346760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 7674755346455666966554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826908110942)) (node (node (lf 112709673787525) (lf 819740901605031964) (lf 112709673787525) (lf 112709673787525)) (node (lf 792728653582860428) (lf 1035947768579670106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7453250308979743342630) (lf 14295916691) (lf 14295916691)) (lf 3342661)) (node (node (lf 10403111059) (lf 7822320306140008218676) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 104462732001288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1859683) (lf 1071953475720249392) (lf 1859683) (lf 1859683)) (lf 94567329103916)) (node (node (lf 2214846491) (lf 1026920778115612726) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 972854491232108556) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7969903275824812474438) (lf 131407411962059) (lf 131407411962059)) (lf 112159515148364))) (node (node (node (lf 1089541) (lf 128649974513688) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 954875279242330188) (lf 11879620745) (lf 11879620745)) (node (lf 114362968260748) (lf 909828290536620064) (lf 114362968260748) (lf 114362968260748)) (lf 3178765)) (node (node (lf 647185) (lf 85769960947740) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 126452293828710) (lf 12819226795) (lf 12819226795)) (node (lf 4353854988144777773126) (lf 972881984257458214) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178841)) (node (node (lf 954862087519223940) (lf 8412697181293080428596) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 32439015923739) (lf 7674755336560062316552) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 972886383511928902) (lf 57731139018789) (lf 57731139018789)) (lf 100059853537291)) (node (node (lf 8191210140627843104918) (lf 954865381355978810) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035937878814244998) (lf 7453232285785140805654) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110620845065368920025317422) (lf 1071975465952804952) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026940571136852058))) (node (node (node (lf 581639) (lf 116555749425176) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 116555749441620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 8191264183819008819232) (lf 16040730831) (lf 16040730831)) (lf 3326231)) (node (node (lf 1695879) (lf 918828887755554860) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 7453160220494521352200) (lf 3691421747) (lf 3691421747)) (node (lf 14564360392) (lf 909831589742592042) (lf 14564360392) (lf 14564360392)) (lf 9328656408)) (node (node (lf 48929945346057) (lf 837769594302578742) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 7453160222693544607756) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526599) (lf 118760007204932) (lf 131407143526599) (lf 131407143526599)) (lf 102262098051083)) (node (node (lf 6644080675) (lf 1026937269984591936) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 999903580947988502) (lf 44535120437257) (lf 44535120437257)) (lf 62129386946608) (lf 126452293746699))) (node (node (node (lf 106507) (lf 125352379449368) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 1035953265466703958) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448525) (lf 104465954013220) (lf 14027448525) (lf 14027448525)) (lf 3260711)) (node (node (lf 9731940489) (lf 94566053969964) (lf 9731940489) (lf 9731940489)) (node (lf 3557179428) (lf 855775197792616456) (lf 3557179428) (lf 3557179428)) (node (lf 52232909938767) (lf 104465416355888) (lf 52232909938767) (lf 52232909938767)) (lf 85771235622940)) (node (node (lf 6862900449933387776138) (lf 8486421108292781178934) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 7453250294686092181516) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 118760007336024) (lf 66528037642343) (lf 66528037642343)) (lf 7516717067)) (node (node (lf 12148056227) (lf 8456699968) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303624) (lf 7453223280784909303834) (lf 118760746303624) (lf 118760746303624)) (lf 8523817079) (lf 954857684640038936)))) (node (node (node (node (lf 1335429) (lf 100063611633688) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 1026930674257133640) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 828753601639006240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162371)) (node (node (lf 95118293049477) (lf 85769960554524) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 119855224062042) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8781442903887011250214) (lf 1744981) (lf 1744981)) (lf 3260743)) (node (node (lf 14161240211) (lf 900818889574252596) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 972881982244192264) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504023779) (lf 114361961480272) (lf 15504023779) (lf 15504023779)) (lf 981883684142137396)) (node (node (lf 6375596059) (lf 1035927977907241014) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 8191264172823892541452) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139978) (lf 936857581124190278) (lf 130857656139978) (lf 130857656139978)) (lf 125353654517846))) (node (node (node (lf 2483134469) (lf 109956934729752) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 8486529206778466173004) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 104464342614048) (lf 5436465227) (lf 5436465227)) (lf 3293453)) (node (node (lf 647199) (lf 810742498980167724) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 8456700016) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 7674755353052736733222) (lf 66526426882133) (lf 66526426882133)) (lf 3228009)) (node (node (lf 47832447000599) (lf 8486529193584326639668) (lf 47832447000599) (lf 47832447000599)) (node (lf 32438948806682) (lf 8781559980984648679432) (lf 32438948806682) (lf 32438948806682)) (node (lf 57181383196708) (lf 972888582535184458) (lf 57181383196708) (lf 57181383196708)) (lf 100063074762763)) (node (node (lf 35736342732817) (lf 8486529196882861523002) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120453701) (lf 7453277321781414592534) (lf 44535120453701) (lf 44535120453701)) (lf 131407344877742) (lf 119854821228555))) (node (node (node (lf 1630343) (lf 126450683002904) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 8486529211176512684116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 972865487422292000) (lf 14966972615) (lf 14966972615)) (lf 3277083)) (node (node (lf 7600842271574581133446) (lf 954857687056285740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 855768600722751496) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083914) (lf 909820588183814186) (lf 51683154083914) (lf 51683154083914)) (lf 9060401176)) (node (node (lf 50031738724379) (lf 1026920777310011446) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 7453178237092054122508) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805726941351) (lf 936857586895552582) (lf 135805726941351) (lf 135805726941351)) (lf 102263910498362)) (node (node (lf 15235063971) (lf 7516897344) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 936831191234412566) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 128652189565034))) (node (node (node (lf 1155211) (lf 126451891093528) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 125352782102614) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 972881984123240484) (lf 14027432081) (lf 14027432081)) (lf 3195179)) (node (node (lf 10805715081) (lf 8412535051706494795828) (lf 10805715081) (lf 10805715081)) (node (lf 12416622771) (lf 855777396815904776) (lf 12416622771) (lf 12416622771)) (node (lf 122610177917086) (lf 104465416650800) (lf 122610177917086) (lf 122610177917086)) (lf 85769960259595)) (node (node (lf 8043618172539877081226) (lf 8486457137089800208438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181763) (lf 792710507210866700) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454227529) (lf 909835981346619460) (lf 62129454227529) (lf 62129454227529)) (lf 9329115200)) (node (node (lf 12148121765) (lf 8412670170690432434248) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 7453250302382673575962) (lf 58829979623499) (lf 58829979623499)) (lf 8523800679) (lf 94566053412888))))) (node (node (node (node (node (lf 286725) (lf 98961818288152) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 981894675970048072) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 101165405077530) (lf 120410282221763) (lf 120410282221763)) (lf 7986667575)) (node (node (lf 42333143932933) (lf 8456634392) (lf 42333143932933) (lf 42333143932933)) (node (lf 26391299309580) (lf 128651317035094) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 7674755351953225105444) (lf 6107603027) (lf 6107603027)) (lf 3211569)) (node (node (lf 14027202705) (lf 837768494790950964) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 101164197117960) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966988961) (lf 7674755358550294872112) (lf 14966988961) (lf 14966988961)) (lf 94567328645164)) (node (node (lf 1946370060) (lf 100063075024950) (lf 1946370060) (lf 1946370060)) (node (lf 55531042086981) (lf 936849886958714892) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860028488) (lf 972888576092618820) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 109959216431111))) (node (node (node (lf 1204363) (lf 102262098051096) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 1035937873914544200) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 855780696961450016) (lf 44535388872717) (lf 44535388872717)) (lf 3326211)) (node (node (lf 7526974222789667537028) (lf 85769960734748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1053967664647323748) (lf 7449468971) (lf 7449468971)) (node (lf 14564368595) (lf 936849888703545382) (lf 14564368595) (lf 14564368595)) (lf 3244363)) (node (node (lf 14295474309) (lf 954862085102796852) (lf 14295474309) (lf 14295474309)) (node (lf 9076653869361651925142) (lf 972852292208853000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 111063023042628) (lf 15504007363) (lf 15504007363)) (lf 98963563118599)) (node (node (lf 14966595743) (lf 100064014827574) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 855771900197208086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7969930299621600002122) (lf 1957999) (lf 1957999)) (lf 8053768199))) (node (node (node (lf 11074084997) (lf 109959216431128) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 1035940072937799756) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 891800691847757856) (lf 6375989323) (lf 6375989323)) (lf 3260687)) (node (node (lf 1433745) (lf 94565516705836) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 630578719186059272) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426865737) (lf 828759099868315690) (lf 66526426865737) (lf 66526426865737)) (lf 3342703)) (node (node (lf 819742003734659206) (lf 1035926878395613236) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454634) (lf 972852293282758664) (lf 104466155454634) (lf 104466155454634)) (node (lf 1876132) (lf 999917876880851032) (lf 1876132) (lf 1876132)) (lf 100064014286859)) (node (node (lf 10805829789) (lf 1053944575440011322) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874311) (lf 972878684648833046) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913489) (lf 125353654681700))) (node (node (node (lf 9740205143286557491204) (lf 1026940568519524376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 1035944470984310868) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 855777398694952996) (lf 62127843434569) (lf 62127843434569)) (lf 3326241)) (node (node (lf 5435957261) (lf 981879284820557868) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 7453205256490795139080) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 8191264189316566958122) (lf 122610245001371) (lf 122610245001371)) (lf 128652189450264)) (node (node (lf 120407194837147) (lf 900819986804178998) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 738667311682322444) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 972888582937837642) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 5771886603)) (node (node (lf 1351717) (lf 119854821228608) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 7969903249436533407766) (lf 119311039013063) (lf 119311039013063)) (lf 2023635) (lf 8456699915)))) (node (node (node (node (lf 286739) (lf 98964099989528) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 109958679674952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509461699) (lf 909831588668850202) (lf 129206509461699) (lf 129206509461699)) (lf 8121139304)) (node (node (lf 81000834017446539126980612) (lf 810733702350274588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1026940569324912730) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 8781559996377811468324) (lf 6107586579) (lf 6107586579)) (lf 3178821)) (node (node (lf 1269907) (lf 1026919677798383668) (lf 1269907) (lf 1269907)) (node (lf 64874877435926) (lf 972878683709308936) (lf 64874877435926) (lf 64874877435926)) (node (lf 1777825) (lf 7969930285327948841008) (lf 1777825) (lf 1777825)) (lf 94565516541959)) (node (node (lf 10805813389) (lf 981884781841825846) (lf 10805813389) (lf 10805813389)) (node (lf 97926681115941660810297348) (lf 972881982512627724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 60480320978986) (lf 118754235842628) (lf 60480320978986) (lf 60480320978986)) (lf 1026932874555457612))) (node (node (node (lf 1597587) (lf 116553870213144) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 109959216758856) (lf 11879637129) (lf 11879637129)) (node (lf 13960323274) (lf 8781442900588476366880) (lf 13960323274) (lf 13960323274)) (lf 3260681)) (node (node (lf 139275) (lf 1035913683719208988) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 125352782266468) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1071957877524906022) (lf 48934106488855) (lf 48934106488855)) (lf 3244369)) (node (node (lf 116558702723204) (lf 98963563397172) (lf 116558702723204) (lf 116558702723204)) (node (lf 12416639157) (lf 7969885227341442498568) (lf 12416639157) (lf 12416639157)) (node (lf 8634112179769926238370) (lf 12348883012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 98965375615028)) (node (node (lf 12819095703) (lf 900822188109135930) (lf 12819095703) (lf 12819095703)) (node (lf 127007486173379) (lf 7453223278585886048278) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856897103) (lf 999913473465630800) (lf 62129856897103) (lf 62129856897103)) (lf 9060728918))) (node (node (node (lf 73735) (lf 1026937269984591896) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1026937269984608340) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7674737335355692335136) (lf 14027448523) (lf 14027448523)) (lf 3227927)) (node (node (lf 1695883) (lf 900814490990870572) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 855766401699463176) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 8781442906086034505770) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9329115143)) (node (node (lf 819742003734659206) (lf 98964503199796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 6272568601973985820684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273252903) (lf 108864402407492) (lf 57731273252903) (lf 57731273252903)) (lf 1035930178205564986)) (node (node (lf 2617548835) (lf 109959216431168) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 909831588400414742) (lf 57729259986953) (lf 57729259986953)) (lf 62129789796432) (lf 126453166243942))) (node (node (node (lf 13490069641) (lf 1035953265466703896) (lf 13490069641) (lf 13490069641)) (node (lf 129205167022243) (lf 116556689244244) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716465226540187664) (lf 855780697229885476) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162407)) (node (node (lf 3288604689) (lf 1026915281496997932) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 855774098280972296) (lf 12550824083) (lf 12550824083)) (node (lf 122060489179290) (lf 909828291610361904) (lf 122060489179290) (lf 122060489179290)) (lf 8053260299)) (node (node (lf 102815008776339) (lf 900819989085880374) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 828755799320117260) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 972891881472720976) (lf 62129454243941) (lf 62129454243941)) (lf 125353654517824)) (node (node (lf 10773132750418740527108) (lf 126451891093568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118761216090310) (lf 936831192845123606) (lf 118761216090310) (lf 118761216090310)) (lf 1728691) (lf 85769960259608)))) (node (node (node (node (lf 1106053) (lf 1026920777309929496) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 8486529204579442917448) (lf 11745419427) (lf 11745419427)) (node (lf 8634004080183119200394) (lf 909811794104107034) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523792494)) (node (node (lf 95118293082253) (lf 819740902141902876) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470540) (lf 1035947769116541018) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 8781415882289246978086) (lf 14698569923) (lf 14698569923)) (lf 3162439)) (node (node (lf 12013723795) (lf 900818887292551220) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 891817188951375880) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 12752191556) (lf 6913040483) (lf 6913040483)) (lf 94566456066059)) (node (node (lf 2214846487) (lf 1026920778652483638) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7453376395475658784780) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 909835983359918150) (lf 131407411962027) (lf 131407411962027)) (lf 116557292945492))) (node (node (node (lf 872488965) (lf 8053587992) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 112158239801420) (lf 12416491657) (lf 12416491657)) (node (lf 13758972044) (lf 972878685319921696) (lf 13758972044) (lf 13758972044)) (lf 3195149)) (node (node (lf 253963) (lf 85770363600924) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 126452293894246) (lf 16040452267) (lf 16040452267)) (node (lf 4353854988144777773078) (lf 104464745562150) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3277145)) (node (node (lf 116560313417860) (lf 981883682330198068) (lf 116560313417860) (lf 116560313417860)) (node (lf 3959832618) (lf 7969903241739952013320) (lf 3959832618) (lf 3959832618)) (node (lf 57181383442500) (lf 108864000032838) (lf 57181383442500) (lf 57181383442500)) (lf 100064618528822)) (node (node (lf 1318945) (lf 954865383637680186) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 6494019608349008805910) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131407411994831) (lf 1035947767908483083))) (node (node (node (lf 1122439) (lf 116556286296088) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 116556286312532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 909815092638990368) (lf 13893198023) (lf 13893198023)) (lf 3162395)) (node (node (lf 1433759) (lf 918828890037256236) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 7674521149379438624776) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 972881984525893674) (lf 1794139) (lf 1794139)) (lf 109960223064088)) (node (node (lf 48930482233353) (lf 900819985864589366) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015844192430) (lf 7674521151578461880332) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407143526567) (lf 12751536196) (lf 131407143526567) (lf 131407143526567)) (lf 102263910432826)) (node (node (lf 2886000675) (lf 116555749425216) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 104463671820310) (lf 57730333745221) (lf 57730333745221)) (lf 974947) (lf 128652189499498))) (node (node (node (lf 221195) (lf 125352782102552) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 1053967664244621398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448521) (lf 909828290805055524) (lf 14027448521) (lf 14027448521)) (lf 3309863)) (node (node (lf 10805715085) (lf 94566456623148) (lf 10805715085) (lf 10805715085)) (node (lf 434226) (lf 7453232278088559411208) (lf 434226) (lf 434226)) (node (lf 69825364451415) (lf 891817191635730480) (lf 69825364451415) (lf 69825364451415)) (lf 1035913683047514123)) (node (node (lf 8043492070650799079562) (lf 918834387058524214) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 765688909446594572) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 1071975471321563224) (lf 62129454243913) (lf 62129454243913)) (lf 9329049664)) (node (node (lf 99517413499043) (lf 918844280918343752) (lf 99517413499043) (lf 99517413499043)) (node (lf 972891882211819656) (lf 828753601236353050) (lf 972891882211819656) (lf 972891882211819656)) (lf 8121147495) (lf 94563771711512)))) (node (node (node (node (lf 1597573) (lf 100064014286872) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1026930674659786824) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 7453232291282698944544) (lf 1679437) (lf 1679437)) (lf 3187075)) (node (node (lf 112710479093893) (lf 900805695434719260) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 119855224127578) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 104465954029606) (lf 48384216547396) (lf 48384216547396)) (lf 3293511)) (node (node (lf 12147990675) (lf 900818889976905780) (lf 12147990675) (lf 12147990675)) (node (lf 105015642841239) (lf 104462732296200) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772459235) (lf 118760007991384) (lf 15772459235) (lf 15772459235)) (lf 1026919677798285323)) (node (node (lf 6375596055) (lf 1035927978309894198) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 909804097522712588) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139946) (lf 8191327255104513048646) (lf 130857656139946) (lf 130857656139946)) (lf 126452897726550))) (node (node (node (lf 4630618117) (lf 1026930672914726936) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 1026932872743518284) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 909831589071503392) (lf 5436465223) (lf 5436465223)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 8412535047308448284716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 6051162634893771505672) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 7969903258232626429990) (lf 48934106603545) (lf 48934106603545)) (lf 3342697)) (node (node (lf 84022336846697872777953286) (lf 1026919678603984948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 7969930263337716285448) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876194) (lf 999910180299456586) (lf 1876194) (lf 1876194)) (lf 100064887177270)) (node (node (lf 87045020344130017658339344) (lf 1026922977138868282) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964805) (lf 8781442895090918227990) (lf 48933166964805) (lf 48933166964805)) (lf 1076488969238724782) (lf 119856096542810))) (node (node (node (lf 1122313) (lf 128649974693912) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1026937270790029396) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 828753601907441700) (lf 16040714439) (lf 16040714439)) (lf 3178785)) (node (node (lf 1187857) (lf 954857687458938924) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 7305604282303086018568) (lf 12282405043) (lf 12282405043)) (node (lf 51683154083866) (lf 7453376411968333201450) (lf 51683154083866) (lf 51683154083866)) (lf 119856096296984)) (node (node (lf 85231410240267290920763402) (lf 100063074844726) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 7453205258689818394636) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143297191) (lf 972886383914582086) (lf 131407143297191) (lf 131407143297191)) (lf 102263037575179)) (node (node (lf 11476983971) (lf 8053768256) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 82470351962134) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 8053981195))) (node (node (node (lf 1269899) (lf 126452293746712) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 126451354222678) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 104464611344420) (lf 14027399313) (lf 14027399313)) (lf 3244331)) (node (node (lf 11879456905) (lf 819754095744565300) (lf 11879456905) (lf 11879456905)) (node (lf 12148170917) (lf 7453250292487068925960) (lf 12148170917) (lf 12148170917)) (node (lf 14967054545) (lf 1071961176730878000) (lf 14967054545) (lf 14967054545)) (lf 85771236081692)) (node (node (lf 1286173) (lf 954863184614424630) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 8781442889593360089100) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 936857579513495620) (lf 66527500738633) (lf 66527500738633)) (lf 9060728896)) (node (node (lf 11611185285) (lf 8634031099575349706824) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 855780696558796826) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800663) (lf 94566456066072))))))
set_option maxRecDepth 524288 in
private def p26446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c72d421580a619fc10a867c9d8f09fc5c24ec5846e2d92341cc5707d2153c626464f84ae1a0c35d863d1d46022a1bec27f04fa2d9205fc37d196633e46078cd5179e0a8403b81d71d8a30fc07780bf171a09fc0c082570d061aec31e808b007a3b2a05fcd1b181e3b1461f810b033601dc321804301ea03bc15080571ca602fc0a980711ace0fac7638d6a8c8709f411b8c78817f075c150805300ae095c729867f0cfa152436486cd0c9e190c3438141017e0b2c1cf843b1ab60edc1f48d6b0b9a3592762c0771d8a2e347648ecb98f208dc68d4ec9854201dc0eb827f04ae19f436686870cfe1b2433680e5007a394c16581f10ade35aa762c0fd0542015c0218d1b046e3b1463c80711ad603cc13e8d651ca60fa4763c54f1ab53b1602180fd03ae0a8402b823718f201c46b5827d1ca6153c12b8d5b0cfa0fa43668d650d0e17341654ec1997a0fa465d4ebd8a9e2f82725cc63046e32921bec37d196633e46078cd516322f3c02982a100ee075c0cd8ebd02a2055461f8d6701ee392a75ec0eb03ae01dc15080531d82014c0bf818f187e3af4761c19b01d618b631686c90cc60702755ceab0cf93af60758ebc9d833b0412b867f0d9218b475e4ec180fa09ec13e8c79009602940568ebf81f610ba75ec06100763542755c6cd0cc20702725ce4b0a0609ec6b482570cfa1b343218eab0a1a359275dc27b1ce9058e03b81628d5319fc33e86c90d9a193c32186a902813ae60aa850f19c90e6e1b3839b0a9210ec68183b980ba0ee275bc1a709f93a061ea8cdc8d5313d405f437d996633e46078cd516322f3c5c68053054201dc0eb80eb021600dc13f82570cfe1a0c36486bb0c4618b431e801500ca023c1be8d5082c7058c12e865d9d021972339c68d0d51195e3658656842b1b24366866d0ce61a1c0f882151d6b15bc1654eb3834603726eac0811ba93ac630085e29d5f17fc30b4ead80a60852755c0f3088202fa323c647017d3aa6083845101b93a9e2448dd688a7041c22980dc9d4b172c2364ea382fe072a71ac2a51c691a9636686a49d43020415580dc8833020c20c441d8106107274fc3d508d53a7601b808e9d37398c33f4e998d5611b2325c64b017d190605f86410d9618a40324e97809e05440a04e959cc61aba749c641017d38de71b82149bdf01346f74677809e19da720c0e900d3013c034467780720182007c15101d20a840074653809e00ec1ed8062801f013c09f86bb0cee084c00780071c8104fe02786310ca604fa748c68b0cb5390e00a80bf1c861882747c6bb0d053a360868e8b80b206c40a446938d921a4a350c68d0d413a2632180be9bbf02fc6ef846a9d0f02fc2378ddf9bbe1902742ce65037d3a0e731863884ab01e412a4e818d861a0273fc6b30d1a18fa73ec6830d7618f2730c07d01f20a447304e7b890e37fe26584a08c93192405f467b85ae0bda164c67b1bfe0b2273cc1ab06bd39de16e83389ceb03dc7254e7385ae0ce2716ce2d11cd39c607a8e5a9c6303140658e309cdf03f40e54e6d85ae0bd2735c257017e390c33e4e698d9619ea733c6c90ce539963318e638d9218b2726c67d1c9a0b2a6fdc0451bf518de36686368d0b1a141654e6180960292729c07900a6075c72982570ce2397e366867c9cbb014c7294e5b80fa010c05246458c8a02fa34dc6c90d3539660d78e5780b20c640a64e558cee1aec34f4e5383ae0852728c18f0395393e06e8027029104fe0308005027d393636686868d171b2432746258c4a1a2a725c07d031e38c2326c6cb0c9938ce028803901d2054403080bf1c6618a2724c6c30cb938f618283568cdf38f43374e47833604fa722c6cb0cdd196636686588d2f1b2c34b4e438d9a190a0bcc07f02f1187e05f86410c3e197c0e046518ca21b0c33a4e41827e018471fc64d1c7b1b2c3144df1810637c271dc6250ced38e628c858c9c6f19dc05f86250c9105f603f817c9c6b075c109417d822a05f2342c0bf0d0a38ce36586409c6301240524e2f8bea185a716c4f711c538ae2fe86169c5301fc0be4e2788ba13f2712c4c111c90d662fa860e86af0d6406b835685e7079c1794e23813210e2710c15d0305387e2fa86189c3b0afc1b04e1b83ba00ca70cc6010c31385e09e830e9c2b054c1874e1386920d2c17682728a5f00b4017852e9c2302640e481909c1f04f425b4e0d856a09c2705c2b304e53826205842e9c0f18041864e0586920d3404081d9056a09ca6edc3711bb5380e041845706e2107251eca3d1487290c2b7857b1489290e5258571148528f65208a3f0aea28f2700ce01167e0f1c5974e019bfa2d0c1e58b2c9bff1b2c3424dfd87ba0f1459943b180ba0ec26fdc05701fa01c26fcc6c30ca137de17083029beb033c06a803283bb076c0ee85f09be7017422b83b09be3116420e4def860204b26f6c0fd0346072a6f5c46101b937a6089849a9bcf0c0409b4de5821a04ba6f1c10305a1378623586971bbf1b2c3554ddd8562170a6edc08308ae10526ecc2050a8d083622883e9076107ee10681fb0065375e1fe84dc9bab0adc13a4dd383be09c26e8c3fd0b21373e1fe84e09b9b11dc23f80dc9b9717e46e4c4c50c21371e08e81769b8b17ec3084dc3892612540194dc18c2236fe2ed82f49b7b0b142ea4dbb85ba0cda6dcc1df056608926dbc2c50509) (q (ReplayFast.packedGroup 6 0xccc06983549dab012407581d7053e029477a827b1836095c01c8ed49df33bd460d465d82be197412e4ef78666057a77ac301066107760ee820e9ddf0c14032866f1c6939460d28e509da7398c0324ed181d60f7c7684ec781d60a7c13e8e4a9b53084c74d825c85930ccc1ab40b5800e075c03c80bf016a0b245af827f01ca3b4a164c2c901ca2b245c98b8503ae0a7c11b837d16ca095c020867f0cda07c429a8b9e8593075c03c82c91dba2b22164c0fd1b520b2402380711dde34ec1f48ec71de73bc43634eef9d8e075c7268e558b9a35026d4c0fd03ae0a7c11b8e6f06fa05fc12b8e8f0c7a1b0c01a808b1dde2d92361c6c300e11a0e5cc8def190d02d6003829f1d762b9c07a804300e20eec34180b501e631441f48c4918ae31341b4854f1caa3972341cc3501ea075c11b8c1b18ae09f43638e4d0d0617346284d959b52153c6ca4ef19a82153c6984ebd9d7a2faa777c36313ed3bb621f8e369dd70c141984ee986d20e8a341c0430d0601c2773c51116693b9622883b89dc7063c7374ee19a8215347648d429dbf2d7c76ec27f1da53b6e0d7814c9db300fc59146c383ae0df4726829f04ae1b1c3618def173e08540208b929daf0af422f80dc8593075c1b1807913ee0b2413f8b649c9b0a7c72682568b5f10ec2d780dd057a316276ac21518ad3b0e15e835a9d831aac2354e9b866638f2328ce350ca2391a73ec2bd01b91b0e64685cd0a9e321c1f48c848d0f0ccc1aa40078d86307c07780bf0d0e2bdc0038b6d04fe060401b808b0c723294731806102a239645da4007800e329212cce6300d1001e72c8bb502a203bc003827b197205fc729825899870f846614e5382a23b0a65cc0491ca60292003c0ef02a2001c12cc061007632e2003c29f032a03bc0a88007021618a43268e690d96096430383350619392e0e8803904ae3a6c030462d8c5a0182343c6c3183e03bc14f80bf0d0e2db413f81811c9637be01e81d11983022c73e82568d0f307c02180f501de06540388687194932ee0bf8e7093ef01e413e81d105911a1e07a807d053e01e411b8e5918c6330c5da827d03a2014412b8e5f0d0e3a241658ec10b9a06cc65e8cc107d2112465d46c3817e3aec6528b6d1daa318c072827f034a0a7c03c8e59046e2ed457b8051033600dc76b80c70192041465e8ed9060a38fc0aa8cbf0d8605fc04586390c6a18f473186bf0c4a019423382ca8d8732f411b8af716da37bc361802f09a6140c65c8431076233041ea8427197612cc4fb4ed999860d5419983e104b23a6c0324ed7806e0144072827f053e01e40e5817f011618e431a863d1cc61afc312806100ca0b2c0aa8467197e143465e4ed581ca09fc0db807903a23b4e1b182c8827f067435f4007827e391c7478df904ae18bc00380609c7f018471f8e469da3172c221846c9d930af41ae4ebf85aa0bd275dc0bf1d5306947644e9f8a2210ba749c66d0cfd02fe67c80bf19a9190e0868148817f32cc32180bf060a075c1508e9304ae09fc5c646438c8633e274ec1511c8d190e3218cd49d2f140c2868ce70882338a321ccb30542190c02980bf060a01e40eb8e971632303c61f80eb001e065471a8bcf0ce219d471d8e5f0cca192412b827d18f209ec086804900fa3a740bf8e9f02ae359c7458d690892356c68d810d00b20c7418a83010266129c2f881dd06ea00ca74fc0eb03813a760868e3102913a5e0eb82a1060a38d43388e5f1d76095a321ccf9196602fc1828cd503ae0a8471a86711cbe190c12b4e938cfe0cae733821286470c8c2f4832a9cab39541d14e539d7e02b2354c19f0d510b2614f82c89c6f014c71b4e33832e38ca6fec0ed1d3d379e220846e8d9b017475446cb832e3a5a007c197001d1b2603a8e9c8d8f0a9472946c587be37f2361c04d1bcd0196027806480c3013c0304067809e019a031c04f00c5057e03b815e8427014c109408f80ea023a12dc07904b5095e03c825682c301dc0b043a580aa0e921d1c0550745022e03a808a880301ec20043a180aa0e821d3c055074d05160288144828301440a0414380a2050a1ffc07b07fd023603a808c812301d4048425d80f2097212cc07904b1188e36486228d7b1b2435e466d8d9219b235fc6cb1d251876365861c8d471b2c351468d8d1a1b1a35dc68d0d7d1ae634686b88d671a3435946958d1a1a5235bc6bb0d891a4636186b68ccb1b0c33246218d9a1882335c6cd0d21189e366866a802b189c00a46238c460052310c6210029187630e80149d0b03a40278e849c6b014c71a4e47821601447234e6f834a39ba705c0811c1538360408e0c841b0174106441581061052056c07d015902a603e80a8882f020c20b441b8106106a112c05b044909e6040827884e302041384273810209ca13ac08104e9374e0408dd284ef020413b43b380ba0eca0a7c059029d01c602b8070814f01f405340a580fa0292055c07d0155052602c81489b8f01fc6e3417780fe05da0bac07f02e905ee03f817a876b01741da43b780ba0eda6f9c3711be536e602d8db89d93063c7644ec180ae10ec06e82bd198a110c2258ec0817f3b2c05f42c98592095a321c6431a353b3e0ab81c09d0b3a140304ecd8a5600ca765c10d029701640a5414d80b20532764c0f70395051e02c81a3028d396e220844919c60fa466f467d81ea) (ReplayFast.packedGroup 6 0x305472c8ba302a2337460b44678cbe03dc5cd8c8f017e051472c846702a22f945ed803b17d6037c06280c7053e0f84609806488cf396406f84670d423374643817f17d632e6729806100763622643c27b19711a8672c8ec7190e2f9418086a099bb037c06280c7053e0f840348c138d0e18a25cdc0b517e5119e0ca80ef03ae014c14f807904ae1b1c233867f1cbe15247318e8900d210ec1ca83bb076e364a32fcc8f0b0a02fc344865f15c239645d181511d8e2fd45cd8c168cbf1a2464780bf028a012432f4467853e01e412b8e4d0cfe397c7318e8908ce01a232fce590cbe2fac0a8800f1d8e0c1477a8c8c8cbf39640ca80ef03ae014c14f807900fa304c0a88be507c21734726827b0152107c6ca843b087e110c2208be117da197c5f44c139cb203bc763825904f602940bf8b9b190e2ebc1f08e5300d12e6e72c80ef0602084c03483e117ca1a86775800e8427075c14f86291c8a3bac1094689817e02d47548bf28b0b1a242c28c9b19960a9402180f500e208dc1dd83e91a02342c6388d030a6a01042a783690d8e397413d8671015219ac20f838c8b0b1a2402180f5173632541508071046e0eec1f683e919ba33a46348ce519be010429a81cf0a9e0da475686710cf219ac35086bb071e0e9425e858497371a2402180f5191e2e6c038823707d2305c5fa8c1304fa153c3634c8f800e2fea344c0bf0d12326c683807d00ae03d46478c0100ee332c1528053008601c41dd8d0b1dc630a40ca80f11b5209ec054841f1bbd323e2208c8f036634226d4c2a503ae014c12b86c71cbe321474481b308823422647c43b0886037415e8d0c990b15342a78d0d1dae340a344c0bf190a325467180f317fa01dc1508053008603d402b807d00e208dc1dd8ce918d21734344827b0152107c73a8c25032a365472d8c8f0366339a6cac6bf1d31323e21d844301ba0af46754689839e0a8416586890cda3374020853503e132165cd8bfb182a075c0798237182e2fd42e68ede9737017c0a24881808601c402b807d03ae32141f4823b1de609ec05288811736168c2958c88990b010c642827b085e02a2644c11f03ea00ca642c0ef1c9a395469d4881906a0b144404145816a001c05f8145018e031406480f501f62cd402480ef032a075c029829f00f2321433ac6491c763a3c33a4c859cb22b54085819503ae0a7c2208b39190a0c145ce8e3502a619c459b86591cbe095c27e827d09ae13c457881610226129c180817f026932161af8333069a197417082ef02fe04b20a2c0bf000e02d472c814515aa03bc0ca8c8902a62cdc642850b1669322e15e85c2990b01f40eb8053053e01e433e86491c763a3c1098257060a3212644c0bf000e02d40a28b9d1da9321613e8ef515e119f621d8441087e110c59c8b2b167a197e0d9805d1cf9051672c804901de06540eb829f00e208dc33e817f1df6197419981450cbe0fa41f68c850d8e09f45d78153191132166ca81531d79197e1dd81d70cbe03bc14f86710cf2397c359825704f609f40548c8d190e107c2e684708cbf075c14f8e3d042505160bf823700e203bc0ca81d700a60a7c03c865f07d232143248e371d1e095c13e8144990b0a7c0eb81951b52095c13e8baf190a1944224844b060a322c6478eab83663b226d4c17f01de3aaa32fc3bb00fa06540eb80531b52197a77dc1d7053e00140858baf17d609f410a82568cbf03bc14f80790c921afc747865f0d56095c0df827b04fa0b140548c87083e11b26d4c05703ae0a7c21d8efb04ae09f464384410886322c6d48c8e9df703bc76e4edf84fa3932748c1411d22058276ec1951d5536a60d98e7c973b0c1418c865115a90cd619a830e9737168c28f852d041d193e59e854d16750516646854f190902d600381d700f202d407581451dbe051405a8007017e193c063810501d6075c14f8da9173634ec5c2827f006e095c726867f1d1e398c31e806508d21b225cdc0eb03ae0a7c03c8e591dba06940eb805317322d540cd815517362e7477cc33306b52e7603c825d1cbe3a24220850317393aee0308037170936a60d280eb053e1a1c314806100d200dc5cc83e1173d1a1e0eb8e451cd219d6109825d060a1a1a327c145016a001c05f81a501d6075c14f84f50c9e2e140eb805300f239645aa819b02aa2e6c286850317322e7422086491c763a3c6d4464f83ae069427a80eb170a069472c81cb16aa05fc0cd810b0ca20c145cf864f00d218a432b82c902bd193e1f183e1173614345cc425981d6075c14f86c704ae393433f857704b116be2a483b9172d13d6075829f00f209fc01b864e828b02d4075800703ae014c14f8079017e3aec61a8e59028a2ea406380c5019203ec0cd810b18a20d741828e350ce238ec32c8e5f0c92095c220827b18aa13f465c84d71df5051675d80bf00f20a7c00381d7016a03ac02480531cb22ea40cd810b0b5e06cc62a8ef9060a38d433886751c76196472f8df90c92095c0a2827b09ea029477dc17f02c13be602f8ed586620c0411e45af9cb22ea4085819b009203ac0eb8053053e01e42d783051c6a19c433a8e3b0cb2397c6fc864904ae051421d827b014a05fc0b084d709ea13f462a45af9cb22ea403e80eb1daa05fc2d7827d1df116be085819b03ae014c14f80790d8e095c72686811cbe3924744815f0b5e))) (q (q (ReplayFast.packedGroup 6 0x346a5dec19b179d2e7e1f480709737065461f4b9982fe2e5e02480a49103035c0e5425b800a2fec0038af704b62db46598881172e307c0ca80e1006e18b25cbc00517f6001c57b825b16da32cc44082af01c200dc08180610c5618dc0458b0384f60b42440c17f0302307c153c1031069096e00280f9000e2bdc5fd8c951102307c12d8cb3055e0a9c01c8b0318c50a9e07481950c59096e07480f902fe3984631804903a200e4052806104f618a4725864d1cd20a9c12d8cb3198a0ccc76181af176a38f474e4b7b855e03e4581c29105a122060c7888093ef08cc6314881800a03e46598835834a072a365c35b06ba0b9c1a64007800e3292229c2af0366114a361c1d104ae3a4c0f846a182fe06f434185a110691a0e02180ff00e20abc053842f08e618f232fc12f026e0444181463d8b861704318c5250b4518961b483a0800f08e4002c005000e33ba2d7c4491c6d161615286c71cba09ec71d80a50c6200d403344f58c6e1982003c005000e3342233c03703023a12009cead00260e8a1cfc46119150b2e22e83b8842b0af46f540bf88ba0eda05ac51f0b45003e2928568800f0014604800703ae0a840078005016a0b2c01f8d26801f00146048005170a02d40038005017e003c585821502a20e7a10ac215073f2f141cdc1af0c85096671a8e5d060a3b8210ac21501f634ec66e8d40842b01240ca80ef04b209ec052817f1ca6018401d8d26801f01f405a819501de001c1508005017e03d4021800f00e205160a2805700f2014c5e281af021a053c1828e351c76192421d80dd057a350c221844b1a760fa4698414583ae01e40a98d3d07d60fb47788d311dda34ea007c005000e02d407a8880800b02fc0a28005193630046658b7b00ee003c614819501c60854581865f006e39641cd8bbc837f038c317866506c206fa10acb7b19360a946008c290302038c082823718e104161408dee801f332c5bd81a5001e2c0c07080371a02342c15283db00ca18a472286871cba033406980c71909003e66582a516f608dc7378c7102fe0a046f780e71a0e37ec1f48d0b0d8e153c6814005828a02fc00382a1020a03bc0028bfd16ba075c13f82570cfe398c72c8ba3001e2b8401b815100c1003e0778bfd03ae0a845ae827f04ae08dc5fa803d042a305a002c005073e2dd400781511cb22ee2007c0370302065407780610c52195c72c8bb90216003c6dd815e873f0a840eb839f006e0b2a1cfce59054203bc03b819516aa042c1be803b17250df60a881d700a60184314864d1c8a1afc30e86cb1cba10ec1b3839f0b5d0016077800516ea2bfc0c0823706fa00f46344465884e02321bec2a1046e33a463481cf0506022c31c863d0cda399c31281f11d6a3ab2002c37d09ea001476c8ac8800b001401a81d7032a01dc07782a100a6119c13f8181007e095c72f8e8901de09fc0eb82a104ae3a3c31e80911c9a119421444f583ae0a841658ac909ea39645aa44f58542075c16580450216119e76281d7032a03bc15081e704fa27dc12b81bb0cfe19743618e670666031c0628e35060a0d521bec1d701de0a8423380350b0a13d4080823700e20df436183e90d8e06045cb854f173d16160778ac904fe060476e825689eb075c07782a1046e0df472684f5030237bc34185cd191913d65cc8b6504fa39342e68b9e88cf075c07782a105962b2476281d7054209f412b8215173d0b2e077818104fe3302082c0070542051405f82cb17fa2d745f981d704fe03940d282570cfe3a3c731863d08ce2b8401b80650d92393423484f5020a3052233c2371cde2fd40bf8dee8597001c1508053028a02fc05a8b75184a03940d282cb15fe119c2c2807703360554672850d16ea00dc6718e970d7e18a4740806488cf0b2c57f81a501ca0a8423385859cae2ee2233c03700c218a432681a500ee014c0cd810b1c7e050435f830508ce338c74b850719ca12b4673446788863b2467542cb81ca0a8411b8e6f18d205fc0e78283007a022c31c863d0cda399c31281f11d5a0b2c2b78ce8800f2fec0038c94828b02fc2c28145193630046658b031d52119c614468988a20ec2233c65f01d2065415281d708ce01843148e451cd238d472e825d05ba181418780770737042c15281d700a601843148e450d7e18741cd8e5c8cbf054472c8bbc88cf00ec68041458b0a02fc0a28c9517fa2bfc150807701d639645dc819b02163aa4612800f060a119c77a8c6888cf054402981cf0cee00e471986290c56188421d864d1c8a0d9c0a08ead073a15241dc8cde872b0b5c19b4213834a395a0a2cc8f03ae0a7c2c280bf0d1203bc0a28ae11cb22e8c0a8800f060e304401d80610c5239a419c825c828b119c34480ef191e02fc0a28e59042605445f58e59072a09f45d7830117b60cc401d83db1ddd0e560eb829f04ae1b1c726867f0aee398c032803b17b5096607781d700a60a7c03c82570d8e19fc72f85491cc63a240308069087600ec1dd8395076e35f2109cec71cb203bc07d825917b62ebc5f586530602084a12cc0491cb2096413d80a502fe03bc65c804904f602940bf800f060a3b1c77a80ef1906394c3294259832a03bc0eb8053053e01e412b82590d8e19fc72f8beb0a92398c3458e8902161b2c034843b073e0eec1db8d9688cf197c07b8c8f0b0a02fc5cd846715c2) (ReplayFast.packedGroup 6 0x31542a7819d0b5d04160028239181200140038239046a04140028061000e03fc11c807d17f6011403882a5186a06540a24105854a2e1461a8c77030204121b6c007000a08d411c8dfb07d202bc0c7830702060c2615782d104f63bca164c0050206001c15283090592072c0bf818f15920414578823316150c260028239046a001c15280af02fe063c5c2810518ed02be11a8103015e20d4183c2a5171a31e46b5803d05021b0c29a8d508593069458c42a7971a041463c40b3966a08e469d400780c2001c57b80b3183e05446528bb51cb232ca12dc375028f0dcc2f840b3800e2bdc05980ed0a2232f2059cca500c2001c57b80b3197a32cc72c850d176a055465f40b3800e2bdc00280b316da040c65981a5039605fc4fb80370502022c31c8e6319860192059c1031ca232ca057c0ff008a063c74f80a680c3018405780b315fe03a40768c250a22338a059c00504ba02be030814701d203b40578bf30a223052057c061028e038407480df04b600140578b5f171a2e140d28e5906da2d52058c27b0a921b1a057c061028e03a405780b10166037c12d8005054e394461a81d71cb208cc5d48c1b0216194401c8305060e05fc1644307855e315c1848067060e18a45d481af0d0d0c261ed8c48860f075c02980670b0a18a42a4864d0c3a1a1c0a0836701b20e741dc8c4c854f01840a380e9187e01840a380ed0a22359212cc4510765051e0028c8700c2037c12d80051802051c12c8ac901c62b9c5858e5908a62b5212cc23904b208e406f81a5046a072c0bf8c8f0c8602cc5c28c7717d600f414086c30a6a2f6a0a3c1471616012472c8ad5021608cc57881d7016202cc06f8b9d0ca20c1c15382c985921972153cb9904f6095c591867f008219b43024147873602cc05881470472075c5e2810b0ca23a6c32e4147847202cc0a386a11869051e0c7814684b32e140718c34837f069415786ca828f069411c81d71ce209ec12b867f1cce0962030c25b000a051c184846719a20abc5fe82bf1cb22ee40cd810b0cee2dd401b80611c7e18a41828657054e057c19981bf06aa069461242a782fe06041538c248cef39645dc810b03360abc07c8233009231a40e780390cee38fc314862b0c5e0c1418386570c4e1994302815f06660d540d281c1184918160bf80a504f60bdc0f74467828e335219ac2df06050c661f580708613051c0028aff04bb08e4668414784b600140a3830904ba1a3412e8c0901f208cc5fa82af054a2c0c725425d88ce0cd412e8193055e0a9418c4467866a09743548193055e0a946098676866b09740c982af054a1a1c314867700c200ec5ae425d96f60cd412e437d88821afa12ec25d057e2e1461a836108cd0cd65bd825d055e0a940d283198d0e18a475d425d83ae0a9419a825d06660c645d7823303ae0a9419a825706fa2d943178665183618140e0437d854a01e401c828116aa2d7c085837c96cb19dc030803716c92ebe18c82af054a06943438355046618a418286770ca22eba5dec059035e03725bdcb7b0c520a940eb8e6904ae09ec07c8b93855e0b425bdc67700c200ec3548b5d8466320a354cb7b18ed0c261848c0e8d1b2d7415281d7066a095c1408bf504663022340c03707aa109c0318e83011918165b28181183515460c081c0866b19fc7318061007600dc5c94309800a096c0a38309066a346a1ccc2b105a10cd609c8399054a075c33b86291c8a39a471a8e5d04ba181419a4309979e2ef468d810b06120e661198c7886130a940eb807900a600e433b86290c9a391435f861d0282397421d8367073215241dc8d5a828f096c0028c01190e051c06280ff01f2040c5648ae7030215440ca82af054a075c0858ef90cb9051e0a383090aa32b5472c8b0a86132c2c15283091592114c573848b830204141198af088a706941b6cea3191d0c2615782a503ae114c57383091dba3232184c10b03360a940eb807900a605fc5cc8e6104f62bc412b867f0d16391c0a08309060e2c8c020862309160db42f1445383360abc0d2867500fa19f47734147828e114c15282390d021542341c51f0a7d1a060c08c3488a70a9411c84531bda05fc2a8c105046a31da229c1a5054a3a8c0828c8f1909051e0a384530d010c660d782af06320d52229c147182e015c0d782af00fa037421d82a50d0606540ce8c55042a114c22e8c5918a231342a88e5d0cf21a342da85c718ad1a0e02b81af055e01f406e843b054a01e402986451cce38d4182814c8d03305c03e8c6300ae0abc152807900a61a0c3408ba90d52187c0d98be901b23256157844d0c7a2fb2340c23900fa318c02b82af054a075c03c80530d5206cc69f8681191b2c0c12b46a981ba10ec33a46838472318c15782a503ae01e4029817f1732323413d81b304ae1b1c33f8e5f0d163a240bf804318c601c43548be9089a1a0c5f646a98216050469f8ef1095a0fac69e46818d02392408586a902c1318e0ca819b1751051e63181a5055e051c18f834d06b5051e0d28355028e045c1a64675854a075c03c80530ce9318e737817f18c6323e0d282af054a075c0cd810b0cba0ccc1aa83050ca1323602b807900fa39c406e827b087639aa643cae104723022642c235175d31c671a83050295318e11c8bc4982f08e45c24c0198022c62608c0591d6530060028bfb8472)) (q (ReplayFast.packedGroup 6 0x31c628584a898d316ac71c4631810602043184c63857e1742104c07d0102082414c4c5983fa0a525eec2dd066d2dbe1418b6e96af020c03f84ee96a72f745ab842116a52f76211842517b9315e09e8bc898ab15ec3074c53810601f421b4c51870e14da626c5a70c2d31261028540987f134c2544c358af630962fd860e8f3b372c3ce4c1f84020a5235bc2d505ed192635b8648983707ac7364c1797220a0463f4c15850209f45bc4b6396c609fc6374c138a3214e25fac08300fe2fd2607c6071c2d303624284bf094112de303813d097e12da604c519049e30061fe859297fb01f403f819097f7079c7364bf5892213c25f9c07d01020a625f6c1fd05312fae01b80631d061b225f4c0270196053a5f3c48709410cde127833683c307840f185f097c317c40f1834c979f01e414f8648978b30f40c08c0c977301ec22386be976b01245d74b8d8842109c5c64baf81f20a340544ba9834a03720d3c103034e03725d1c45f076d2e760ec8270808f011c0384b9b8afe15ec5114a1b8aea15e42b88a1a973316b45174b7b8af614f25b6c5190a752d9658580dd00fe0d325afc2c506c10c4626886b90c650c2e18585db06212d7613e8254967b136c1ff4b3b809a04ca59cc55f0449057e0cd810b02bd2cde74a846c9617020415a80dc9607046c7144aff8c4218aa57bc5270c1217c2578c0c9018e17021d1c44b0a960e8a573c1a9022a053a391c4570e452b862eb861495ab0d6c1a086ca93ef093c2d58cda8fab145c29c47d183fa0c0a09bc10f02e904c609b801b02611ede2d58616837f06fc3e847a1856a0d723ccc4f9082d1d3624884a88e470dc41d946f781460a6a366c5df0a751b0e07d80a88d53177c29b46a185c20d32343c07500f20c7233ec4cb0c2113962f5853e837f19f43db807700f601d40df84e1030e1e642f084e50ded19f633e86868d1b099c1a646878faa01dc03a81870dee19b43a6816d1c3e13cc276467d890612443cc87a1097a128233bc5ab0b2119d628f859c8cdb01dc03c833a8cbb102c275465182da13b2327c2d305ed16162fa86108aab0ad41ad45238942176430844e58252139227ac5d70a6d139617b872288cf148c290803288a71244275443b8bf218421cec1c9038e03721b6c4b90c210c761628286862b0814181430984ce167a183c51f0a810a9e133834684bb0b5c19e425783b209ca109c5190b2506fe24384e083270ad41a18e7882c701f407b80dc828f18dc34c41458a4a167208ec043014d04160d4811502e902ce2728dc6816314942e0408b811613d40e040af821e06840c5817480c3039c01f8427011d001e0ba8179023a13aa002c00500c2001c12e8aff015e30940a880b119a102be66880af01632ee472c8cd4815f097475c8afe800f0184058800701d203b40578c51186a02cc5d48e59187d02ce0aa850b18a502be2888d3b015e2f940aa850f1b4d02be1098d64800f02cc0308005015e04145858d1b0162037c022807107d200141848006820b08e4573810515aa396458c41058472054c2858b36816702bc002836d037e2c62057c0b1000a02bc07880b2815f02c40038005015e041461a40af81be051405781a50396063c69d80e7170902be5858235015e063c183414581be08e459a80e71592394458c410584722b9a058c061020a095c0588bf302a230245d18e59181d02c612b8105000e01840028163028e064c1cd82a503ae01e463180b101b205140a88be917d6325471b854d08a62fb20a2c0b101b2318c15281d700f2315462b845318b211342a68e368163318c1578107054a02c40ab815117ce2fa434386750c6a10ec2248be10d9a0f9c168848100fa09ec20f86c916a902c663182af020e0a940eb8079175205546298675028a10ec36683e700560ecc05882d083273a340c94147800a0184003810504ae058c152805300f22e6c153858501b206d40868c3f02ae359c68d8d690c9e11342248d6d1ab60f9c0a583b70d120c7418a8555028d0a9e12b800500c2001c0828163054e06c4233400f8b86003c2e042c98a5a3b32153c6430327064c0ab815109fe2f9a0c9cba902aa13fc6294163854a075c02980790ca20abc0b180c5032606bc0d982a702a20b243248e8f19190a9e03c8c51054e30d43228e630466306c62b803907c201920b1c65102c6190c1578c63073a05441648674873b0abc153867482c73a3432882a503ae318c1ce82af02c605445e2835d06b60c4c1a641638876318c1578ba902160d6c27e833302c51946152805300f22e6c2c28467021a06c46b28d690882193e3248e3b18e11816017811102260ee42d7c5550ab617c22c2c64308cd122e26b84fc88cf30fc0a88bce82c7135c0b142a798a2110462a42578a22001400381bf1a360a940eb805300f20a9c0c981a71aca35a422086491d1e095c13d8e75171a08cc1408c78854f040c15281cb02fe063c153439d855e19d2153c233054d0b265f2844117d104160038061000a0b240828ae716162b841ce81951632396456a8153166e0abc59d82a503ae01e423386751c6e03642a684531679119e21d8453167a113427f8b3888a70abc31e439d96162cd458c82a5073a03e4229439d854a06541ce845389162b221cec2a503ae014c03c807d0cfa3a243248e5f1c76095c13d83990c9e3ab20a2cc57189a) (ReplayFast.packedGroup 6 0x3ac616a8eb09e2f169c75c4f1583d63afa662c37719893c4e0f3856a9e23146c2d9858c9e1f169c2b3428981120a22786c04b014d3c2e16a82f29e130afc1494f07844215a2782c1e70a8d3c0e1c38e549e0303ec0534eff893205cc2764efd889e105a72ace5509453bee1c384a49df3121477ac387093d3bce1b88457082d3bc61738353068d3bbe1a381ab02ed3bb622784a90926124420e4eeb89821832773c883098628aa772c60b0be13b8e0e585129dc313dc26e4edf8bfe3b7627b86189db3107422784389daf03641ae4ed58b5634c627b8d309da715ec2be8a2a9d9f15f429e4ecd8d8a1e223b0c6c50ec13b1e15a8ec583560d6a714c02d1c513b0e2fa867c9d7b11ec06e4ebb836e0d8a75cc6010c2d3ad60b281909d67057412e4ea988b60adc7544e479c8e164a754c27900621072751c5750c1d3a7e25e84c714193a762ba8358822b06a408a8176912b371444a4e9b83ce151274cc45b0b813a5e6a1860e9d27145c2b78536944716ac2d98a229d1f13dc70c4c5789ee315a2a9c3970aa53a162fc8932944328845144e83897a10ea740c677155539f623c84389cf311ec21c4e6b8bbe0bda734c1e705f53986100854696f70e145bd42b3840215020efc1df056609e272ec3e70acd396e167829a9caf128472ac5e105ed337615b85c0920737144814c8981da3372045c0e30115311e1018c88982b15c46234b63982a2d8a6d3c0e91d9d181622f8604986717b41a44bd988c6369a10ac07d04291b8601e8bd880a7014c3704be3879e30ca5a0cb4117c52e6e2b88b9a88cb039c23244b7890a12da340c0e70d01379e0788de69afb10f46be4e53835a139a728c1a30291339608a8ce49c9f15bc3ea4b3985762ce2364c0e10d91392e1708346816706b40594dd38566374a71bce371c9602a2726c419082e00c41bb865104ed392e00e801f04e6036c20b4e478bba1382722c16d09dd38fe0b684ed0bde0d3271ec07700f2097271bc0c7019209cc01884169c6b118415b80dc9c6707ac1444e1782da364a705c57b0c2538062ff86149bdf17b42b44ded85c20d22055c0fb015537ae22d82b70b3216fa6efc04d026936ce30185f90bfe2ada6d7c4f71d4d36a62be85770b022a8a6d3c3c90dc9368e5108a270b5228b2510c5ad0b562882523ca270706291a6cdca65070e291250dc56f0afa15ec5124a17943a286c50b421580ae03d410a411d81ea04726cbc0451bc9364e24884ec9b1306b409b4d838a5200ca6bec36b08420ffa6b6c34d06bd35a60ef8e0a9acb01041e98535071916f629584090b3916ee2dd80db0b79356e1338292989f01dc085819b1c85311e2fb860e979f121c24f46718ce23ab2273c4e702ed2cd612a8e8f179d2ba62f385ef06592b5e0cf84b302812b4616283648dcb1b941ea83db1b3918b60cb80e90c591b8603c81d70c411b1637086c500ba015c5688b211666017402b83d30a162cb2568cb350d8a1b842858ad109662ba2568c05900ae2b441de8ad698670f1c6194ae98d8a12e43d785850f511b86362850b0dc20f6c1ea8ae900ba3672316c1510c592f66141808e8dc32ba402e86e10dcb35a46bf46e180ba2ba4362805917b214346238151189e1bb42bc857f0dca320c3704c4f95d201746c24ae9879e0f241e18d8d0d8a143462783cf07862ba40a88c4a9a7f05445ef4c4f966a0f0c1e78ae909661b72574c05917bd2b662d68e2a95a70f2c1eb8b208d8b1b1459a851115a62d0459a805900ae2ba456c8b470966356a574c05900ae0f2c5748d3f15b52b4e02e805900ae313c5978ad3166612b46adc7a30b021ea2627c05d17c72f8c6c083e31b092f8e1ec8d5a96830f0c1e783cd1b1d1b1602e805716821b145f18c4f16592f8e1e583cd16852d065f18b41189d2f8e02e80571c022d1a5a0c3cf079236aa59acb3517c62d026a0c2a51cb92f8e02e8be3189e14146cf83e31b45313e02e8d4097c70f241e783cd1b6614146d54b41966a017402b8b411c022ccc02e80571c022d1c02e80571c020f145a14b41966a14145a04b4996660efc5944b45965e2c9c1e08b469683017402b8b4516620f2c5a44b358a162f8c02b8c4f168214045a44acb966a10945654b4180ae0f1c2808b40989f2f8c02e80570a022cc25f1c4b900ba01646b283d507b60f0c6b68d9b17c6140c62781510dda1b742fc860c9adb017427f8da29acb14046b24d6987c236126b2c05d1b060f241e7850b1b5d356e1ed8da09a87176c17b4d419a820f7c1f08da09a8336641f18d9c9a7f054c25786dc98670f04592456b8a3a15022b3c56b0bca159a5e1cbc302a230ca69dc5e10bb612d2698c5f50c29339e0518438839f073c6734d0b86de0ffa684c1eb0a79341e01d8063071a19ac31540b18ad202c42b54d038bfa16b430a4acd961e054c5664c3982a230e2680c05b00b20b7c1944ceb80ba016c674c51d0ad1339e1508e3699cb06a40a44ce386d20efc1d042a9839e0aa47564cdf895204ca66ec46b1da61aba66ac04301ea01c2668c5250b4933161bc85f09987139c6ed46498c9216d2660c191021e38a265fc0591c9d32f60448188997315ec1ac4c9b87ea3b941fc42f98bbe0be264ac5190a6d323e29c85d70c1d32360d28b0a990f17d43064c85881610da641c51d0a7d1aa635482f698f3101421a4c778872)))) (q (q (ReplayFast.packedGroup 6 0x269226cc5710af62512195c4790952124c21c842f031e37c428942878afe15ec46741cd82da13c20afc4d905ce0a1c0af81cd08623fb40af84d905ce0a1c0e68c5683c7179c25441cd892205b47a780310f31057e7f6815f11e63c6c4a4415f82be0a1c7f684d905ce337c7f28d3d1fee07340c684a909263b620e6c34d032209140428e3311f23eb447a415f89b23fdc0f182e71ee2071c0a481c9178e062c173830502fe0ccc1a48f4f069a302c1a881cd1ad2057c1688ca90cb633c4150832a83c7071c0e482e7031e062c70281e308ea10e269ec94b12623ec44a74cdf82da385c1a48f4f069a38447b584f9004a2c2a26cc2871fda3fdc26c8f5719be0b4c7a982f71ff5337e1438fed1fee13647ab900518af3fd47fd44d9a002401419884d91ed613f406d835d1a3d13667ab9001200a3f9419890031ee214642898eed08ea11e47f98c5715ce351c69e84d9200e0ec400f849319bd401e5e38d471a6a12cc4c48eb11519315e1a487a1035e315a802c16d1c2e3dac3d050039ffe40062f784a89fff071c0c587a09ffb17f45404ffb926224e44a784f7126224e475389208f33385c3cc84f098af315c7d082d5134e26247d889a29ff3031c062835c98af238c47c88c318ae1ff27fbc2870a02385c21882871fda134c7f98ff585f607ac47188e71dbe23e27f9c94b117a247452d894e9eaf3d5c4794ff18482011c11d4fef8ae62aca7f6c129050d3fae1fe8a369fcb3f9454f4e0f89ee383a7f4c99f0c193f9e09e8bc69f8b0abc1ae45d78bae1832143cfc5050d3f5e7e683029f8b382c7e1c6111f7717d42fc8a8a9c1f12247074ef9870e3f5a143cef9050d3d4e17385ef02da194427884fb09f21424041841703223d4c00f80c701513be617382e105a63be47be8fb70a322a1454c89a11d1e2aea7dbc9911e66178c7f08fc511f13df617082ef0bde05b432885091f393be64a4894b12023e5c4a74ecf91ea07ac4a54e4d870a3b3a52dc57d0b563eea0f1cf7d06923d3c1a6831703c63dfa143c28714b5361e5428ef91491296e52d8d871f6e2f3c5268edf146d361e0b6834d1c9a1e847e1816d1b0e3d3a7d7c8f913ea2d7c55e4e4d81b213ec7268e4494b7295c5378faf1dbe296a7d7ca6914de05b41a682451f4a16ac5354f6b82ca384a218ca8515763b7c54c428788622a144f88abb1dbe2a647b588f302da3d3c1a68269048a3f640e38191010a0a1a218cfdf1f5e3ea47f28f3308623b7c54444318b563804471843113bd3f965388a9b1fc717fc3db44318862127c29a8fba9fc317fc30089889f5f295c53585ff1f523ebc52d4fdf951a29bc7eec48509413ea60b68349069a091415a8fd909f63ea47224fdb819213f27eccf7d02da3d3c708802501ba100c27c8e449faf0e144fc4fb79f6e29c2799c4871e653f5623e847501b93f4e53e8dcb10ed360e2938d829fa305b41a44fbd8b563ef27e7c13d17493f360fa820300653f2e30482210a4e0eac2b44fc9934a23de78a88f69f8f0d7415e82b90acd3f0e0b68fc29f8b253c78a89a69f8738141978df69f83371421d89829f7f39fc2354fbd8af63eea7abcf571291175e2eb85389f77304c2e8827d1f492cd614f8b349f7315ec7944fb79df228ea7dacb5f0ff910c62188e389ee300b47b84fb3890a12fc77a4fb18bfe3ebe27b8f8c95c32b842c7443187f60b1414580851b6e162c2188aa69f5b16ac7d24fab99ba15925f0cbe11e9d3ea61fd82129f4f15f4794443188c610c27d2c5190b1d3e8e168823c9d7b11cc75e4fa183d60bd27cfc25b07712f3e1c38bce9b0f00740168132972b0e046c58d8708462e527cec191009204ca7cdc4cb1b893e6608c814a889f113c20c4f978b563ae23d0c34d0f420d227cac5a91f270b142e84f9185560d1a7c7c5ab0c0218527c6c5ab0c293e2e22c84169f13132c2914e4787fa391a7c3c5fb0bee25f27c2c2d50bf60c32709c0cb1c251b5e36286d69f0701fc0108f749f033dbc1a34f7f804a079413480dc9b3f13dc6cf4f7d80fe00a47a7499f8bea17ec2fb899e9ef7052419148fb8bf617e447d4f798ad2158c10f85c09eef24bc6e5880c9233160448c4f7586920d2c0408f6e9ee701fc040834a9ee305a47a74f6f85da0bbc0194f6d8bf617e44ad4f6b95720b144794ed99db210da7b4c2ab04e5081e10385429ecf0ff47884e0189ee38027b2c15b1b9d3d761fe8f5c9ec715a42b2845f0761384e06b81b31c253d8613e85d09ebf13dc30a4ee189123b827aec5ab0b1a175c30b4f5b8bd61592553c2c50ba528a614182fa943328a42bd8581143128a6553857f14513d662fc860e9eaf3c544d0499193223c544734f558c1214a42f84f5386ba384a7a8c04901f20292111c5eb0bce088a7a7c34d06920ad41394f4d8bea17e45394f4b8bee17e45414223844615b21e5c3dd07ae0f2c6bf4f498bda0d1a7a3c4391ce20fca7a2cd430c213d0e2fb836c9e8337cc2b34f3f8c1208841964f3d9012372c4954f3b85ce0d441a34f398bd215a279bc35d068d3cd6173834e9e67122452b4f31890e12145384f2f8a66178a366c6cd05e93cb60db85129e570e1c2514f2983d6304a793c5e90bda158a792c3531615154e28d85b30aa53c8e2ef858c9e433c4c75f4f1f8a3a3c1e3048f069e3b13a42f84f1b83d60bea78cc2b7068d) (q (ReplayFast.packedGroup 6 0x40560858140a027234c096501182160582598c1e104e1001e0d58343000d2cae59884db1655403e01b862ca01b135c0bb500b820e1202804c4af099d401e01b806292cf17ec2fc8966a00b031406c8480a00706b40ba4ffd854a014a66fc7fd19be238a7fdc6950c7d19e602281328ce305340a580c5003601c22c1c45706e20ee2154c54d055219e435d858280a7014c33848d5881613c23f9c8d70fe610ec46a47f391aa235c26287f28baf15ec2eb4cf18fea33c27fbc2210c1214942b24fd99b8612a2744c2450729397e20984ea8ce714647ec85388c9712f42c2425586de111402a807b0336192c74486731cbe18dc1ff825502ba0242752c0f31d491906027864099c711246714ff5887e12bc6714ff3888a0dbc1d04da78332369a7f6c59919b93fae28f859e9873083c11e4bc98a4a0c2219cc4ed02b60ce2588cbc918722c427f2c599082d3f861e18d8c95ff2bfc0324fdb85ba0c327eccfa503ce09141494fbd894e17c2725c2671c953ee618482671e913ede05184369d531664754421583660852370c0e50dc139460868e509f530f5401d8062945328a41b24fa7808a01c2675c25f06950ac615881a69893147462442078c1233ac28e8fcb040e0a1a7c1c0d701b217027bec59f1ba615b27b8c07f010613c25a2cb41168909663918259085d0c6e18d85f09ec701fc04080cb019a1b2c7c14f5781ea02a2290c5210a7d0c9e2f685e5064d3d4e10c81e498af17d462b455d8aba17c2794c1b306b53c9630485688aab15540d281ab03213bb601981691ee938a60c8811f1c513b9e12782849dab09f41b04e2980fe00ca663c07f01020d325b7ccc716de3192633ce2904e12dc65b18cc916e20a0c6334e9f83660d22719c5e71ec505ae0b5882e9c4b0aac13a4e1385560ac42cf4e0f855609c26f8cced17020a0c63a4465807e11926d9c1d904ed0976127825c9a8f29c47f58a849a7b0ddc20a48d98c32386446c4cc1818a3f6a62bcdb31ff9281650288f8986b059c2764a878c120a1c2f84a5b99f631f413e8cd694a70ca4506c1190be1281655d824f139927fe1e383e11611264608f803285d70b8c1728032850f0ba4175803284d309a4143491f824200ca46fc0a30869236e2f7832491b317f44ce48d38222044c2f848cf8bea3f82466c2eb0649232e23485d490bf025c0c84853873a037404b8cc0905f126427647ff8c1e0d647a547f784020a62218c51f05650a1e48f89d884d320bc25e882f099620c2012c15f097209a41958025050e28641ac88da850f057c25c802504d20cac7738a84804b057c25c828704d20cac012843102521ffc46987f710a6233a3fbc4c10fed214e4658ed5119910c60af84b9050e009421888528fff1ffc42f83590afe283c262884490bf2a2c2608a308fff3ee47de88d88863057c25c8269065610c45178a8909862212218c15f097209a41958287004a3f942188a5b0b563804508443194662a34261888884d3057c25c8287004a1ffc13484308fff057c3ff89910fe91ffe0af8287097200943ff88539fca23e476f88e28fff0a1c3ff815e84d3214c25e84cb10bd0096173816d04d238441a68f4f069211d40128f248fff1ffc46f89ff1fca3fcc7098f29157a15f451949ff85ce3ea23ffc7ff1323264425e84cb10ca3ef4430499193223ef452a89d3898a21524c8c859098a2962417c9d3098a20ba46fc4b905ce11e4134843109720b9c23c82691fca237c4b28b5f123d237e5378a6b1f62295a134c16d069a3d3c6f882691fb11ffe6788d3d0ffe210e7198e0f099212fc50847ff897211e442187ff1fca259446f81b70a263dac27e8459085d25965358885097e2a2246fc5ab11be2b4448fc9df097e20da46fce0114ad210e173816d1bda37c41a88fd88fff29bc44484bf15190a1e0af84b913221ffc195884311a617d4143860e91a73894469484382be26443ff81291085236e51684c1150d210e25c832b1085236648f84c112651ffe4c8815f11b2236c26587ff19721fea46dc8df1972236a46cc8d9132228140af48d99322057c25c8d4708f227fc46c8965109b131c426496591b22594265883c91b312f426089648fe31fc446587f7899a1fda3f8c4c1098a1fc2421c84311b22834266885e91b323642bf84cd1e52201a46cc9671e2a245a421c4c1098a21144218fb910051fd63fa84bd09961fda3fac8d9098a1fd2502cc571409214e52984c510a528165028a55186a25ea62bc4bd0996217c4308fb9100d28162fc84c518aa21524ffce9f13fe1304529484d899a21324c8c15f140a3d5c4c888f911ea3e5c46149919eae12e44c8832b1fe6315c78a89a314b625ba709cf291dbe2a242be8a10932312e44c88e130a223bb24c8cf570a323d4c4c88fb705aa269c76f89889ea724c449c8edf129d384e0b68df11efa1e826f8ce13038e144a195c74d065528160af81291be22812776c16d032214142168e44940b38cc7078a05099212fc5064a05899212fc50789671f2e284a4b2ca0112ca3e5c5024e3394ae215c2618a029c1f211c25d88629be3057c25c84791a8f0b846a385131ed61e840b684fd08b2063421a4d4785c23ffa69eca69150a12fc4414cf191ba238c25f87fc99bf04f44614c57946623e47d38abc9817181c707415f82be184c0af87998af63f0a32dc5f50bf6) (ReplayFast.packedGroup 6 0x14323869f0ec61e4c2ba87910a3a0acc56887f28d3f02d402983fd0ee61f5c2ba87cd06ca147416282b30e19191e029876b0f7615d43dc851d05662b443844005816a191c0298083010201fc34f87d7000a15d417b87cd05aa088439d469f80a61a7c7a284c50f491a7e029854b018206dc0668083010215d434f83650ee2147415982d10e0e33bc6658331049e0e9c3a4469f8b923c8c17b464786aa06dc36a86eb0dbe1b6437383fd0c4f0bdc1b285df0b9216322e2c3650e3516fe029876f0af61dda2a5c355019603040e5812900a63aec36a876b1cf61d921afc0530e9615ec3ab43558a122d5a190cbf5004201f40158027003200a4152c12f1c5204ca123c02100fa00ac00c80291c5107be01580191ec5014e02986310fba1f843f487b70bfe1eb209dc15d1ced014e02980cf2081014e0f786a1019a032c1ad805280e70cbc16f831480a707bc029832f05be1f4412387150fa61a843ae80cf019a02043f48073016a1f742e2824f0c4d01ce123905a80a7091c0668029044a07bc3508be900a6032c1aa82a50e861bc419080730a9e04ec5e6432183de081482c42a5848e1f4a125c08301023342123c05300be07bc15286a100fa02045f68be90eba013c06680c1010601f4040807f0e2a2bbc3be87e105a20b145ff8cc919ee2de467c8bbb0496091c222836f01c200dc62742a58d421d7419782df04421f447928241047e1c5429282bf03ce3b9c3ee41ef83de1df212ac51b0b520936127858e849300dc2c3901f0d7618ca0f7c1ef00a6013c02f80cf019a0304041807d010201fc3f082550e2a0b4416282a50fa615bc3e380b50fba16fc2d48d0d1a0a333c6028b7f016211141b7824f049209340708037189e1d745df83211e690a9600c80290c1208846748c3884ab07bc1d3875d0e5e01f404083611cda0afc0f3829484a718f42d04251986205445e041ef8e5e1adc3a1413b827a1eb2043c3cf0dc901ce027808300fa01cc040807f19262fe45b58cb3176632c463081d101c200dc08583cf06de2bfa029c05304a207bc05a87dd0e2a04ec043875d049e094a043c3a7010d04ee029825103de1c5405a87dd010e0e9c3ae824f04aa04ec11482a484ab01f404082310a95094e12987d300a602d43ee80cf019a02042df87e10b5233842a78c9684a309440294253810e3c7c02940878182033412982d1010d094e029807d01021fda128c07d01021fdc06680c105a1021e04380cd01960d7209dc07d01022b0409d8abf04fa2b0a09dc27f05022bb2043c053016a020c03e8073010201fc09d86cf0fba3dcc5f4875d162e2b7457e8ac516322c045678251049e094c072844506de066c08582550c8e390c1fe8e49010e05821a7c2310ad104ee066802902760894115856a827707bc38a80b50fba1d0c09d87d30d3e2f743ae41ef80fa020460f40b1993a153c682405383de02c4029413b80fa0204812823715d5014e3e3805320ae1f4a029c0cb004e053c3788743010601f4040807f0a920d7c57a8235045e08e456f8d1b069e1d746dd8d1917822e0464f8c7506de04ec0294af586be1f8403e808115ea3dcc14a875d03ce07f4736872e95eb01f404087150efa0b146648ced046e2d8a1afc0cd019601f4040807f1ada0d7c56f86a1046208bc11582950e2a405c6328c6d04fe2d82577c0cd01960d52575c29516e21c5256fc5e91bdd1a7e040807f069e30cc79c40b18f8e1f842b787d30c12088405846278b66336a2a5c22b16dd07be0f787d315be152c71587e8874f0b9c663432d810602042d141ef819a032c040807f03de0cb42f486091ad90cb60f780cd0196020403f80b1074e158c2f6832c874f033c0668083010218f2058c0cf019a02c2196c2211ad90a960408afa83df033c06680cb018207bc30482a483df2c142a48adf0662020c58c836f088a020457e807d158a1d0c1788be90de22b3c09e83a70d321a7c3138e3b1a822bd4114822d15de2d8c01e81d103dd0a9611085690bda32fc1964053854a075c01e80528d43020403f86a095832b04575828315f12b7e82d8b0915be2cac7b880cf019613f2595c0cd0196020403f85e70bd617bc2b48b17062e35b256fc07f15be020c595505b8fa641663e390578ade1f82595c4ef16561efa801c4f1200613aa82ac28d055e0d340d580dc82e705cc1318f8082e700cc0b98f748807100c27c84ea816b020404180b4a0a7099c6ad829920a303e4053504f83fa0a4a16dc2db05ed4136202842ea0970af42cf493d8ae221ea26cc4d9127a15d449f50498d2e1ad2823c4cb100d411621f846aa0871a5c3474fa981da3ea2820c02b0771280626588450af620fa4fec9fd0af6280281fc57510e5298e40781eb10e9297e52f857114c540f6265885aa077182419650398a4a167a81bcdbb06c23c261228f088ce70afc3394a53864a0ca40d78a53029140d62788d8909d540ce0f58c8ea063098c1a6502f809202b2158c461056140b62058e449d3f06b474f4f57869a0bf417781328087010c7ab502b80961b0a814c5ab0b1d3c7678e834ca04f11845e3482f821e20ba19ac32f0669409668c854f193d408e56c8888a0432a0443e84bf14c9236e2f388daa03f0384032501d856e09e280dc451076d40661c18536a02f1f1c38a81eb0e5d2f1e15e85c0959b2b340ab8151178d))) (q (q (ReplayFast.packedGroup 6 0x2f6e2568b1882eb06ac1a08174979b10842c64929926612f44944bc391ea23e456c88f095d71044575497b896e2a2240ac97b1786207425e8814978712fc265898892f7204c4bd84c512fd2efe2488499025d2eee6d685c91a1d2ee655b8abd0ade2aba5dbc3571ede1e8218dc28706351b2e15e86ca95d713e427745a995d616a25d9c2671fd52eb625584ad17992eae2f485ed0ac92ea6132852d1ea52e9613281e497371f0c2b64669892a04b20f0c49503c107c630e866903e12dfe22d8414852b047414a4b778e3a35225bac1f303fe00ca5b8c8ad0afa22d2363ccb70d8e33625b7cb6f1856172462d4b6f8b9a171c617498b9a3a33b42e58d2483c30284096414f8bd217bc0f04117822e053a25ac48909ee12d23d6c5fb0bea262a303c8cf0c0e269a2a8c1950aa10a9601d87ac81d70f1c152406981d601a25b5c4431d492d362f58b4c804b14c4012432b89a60caa222c4451a151ee602b87b88c4b10fc3124b67820e0e625b1c0e1200d2d8601b901e96b7116c7f64b518956338a0d4c3ed056506860c581a082fb06a40be4b4f85da3dfa5a6c4971c652cf62fa8f4a90871f144214b2f85d23d5204ac0951cf12cae0268e1a8aa3038c2a84b238e9a04c258cc19b20292c261f482b28eaf016403f81a91b990f3615b859904ad0e8e1e083a287931d5c1e483cd078a0efc59247578eae2c241ec83d116592c266bf83df16411d5e3ab8d80960317942f6877695ff049c0908d82929311e4217480b9016252257ec5ad0b9d2bee3008610925b0b7460744df82ba137a405c92d0bf21844262880a95f311842e04af58afa36f2577c4c51fcd2bb62b9851720311d5e3ab8d98958b2b146dc834695d72bac55985b315712bae2d585ad156116a655b8abd0b522aea128c251160927ee044828a909b102c81a8499025e0124642483d94b2132c432483b8b46167415b85c28f8b1f14260884c8f8b1f1426284cb13f51f1641d84bd10791b3e3e286cf169d2b8e13781e495bb05b47a74acd983a2ec40a88af2958b0ae41124ac383560d720ebc1d71ff92b060dd8e20957f145c6284a1b887e11b250bc03f07163fec04642f985f214e2506c73f0bd62352440c3fb08a51fde2be857b14651f5e15e81b3032211841ad816d09f91f4e0cb81c084930f6c29a82488f9f2c942118b228f9b2d4c5ed47c5810a1b3c5d58283176d1f0e12d83b0803b0074016812e8f83031c44047bb824a047c6c147b981fa32323dac44909560e8482484ce8f5b0f646d38e650df11e962238b3c8f3b01240c84793821e05da3c8c0491e01068608781a102ed1e3e02480a68eef096c1da4771948a2b64526471d8e3a36a43b8857f0af22a823b8cda90ee22aaa3b9c4fb18691dc62988da91fdd1dbe018827104ee0adc2de454388ce150a3b5c26705311d960fe8334823317c481d811902911d8e017801f02591c863908b7d16ce09f45bb475787920f5459746d9959a1b623a8c5df0a2a0bcc2a2430f861e12b470c474f82163a423a5c3fb1f6d1d2626285848e87099c2d1473f8816168a39dc1bb058a30a4617858b18451cbe21784370e5703ec0524725857a2ea218cc04506311c863908ccd050231ca390c28304fe31aa1bec0f106f91c7650b8b9b143628ba38dc5bb0b86116c2d146e3880a0512150c03b07aa1b8a009c2a1087e0f1c2a786df0d5e1a6c73380128e1b10fc1de8ee88e1306645dc47078b324072381c4d7198115762ac85610be1155e2ab855c8dcb0664372422385d2088c7aa46fb887a11aa37cc0e902ae018a312c3bd0c4907860f0827881db03b4320414f835e053a37ac10318211bae21e836b08011b9e08b8a0c877303241dc46e588823a1a106c25b04191b8e07680648dbf03cc2e6846e87931b7c59383c91b151b7e1de83c3167d1b6661b8ae302aa2e92367c6cf050209f45a846cf969a09fc5d646bb97862c1a1d1c369074516fe6cd8aa28a9703845f54135809204d21aac1711bd9004600883a086430d340d5834682eb046c0ba42b382023e9a152c3c9077a2ca2104c3d31b3102d6110824080a71b3c38340218112093c18e4005800a152c01080b5004216fc002805306420acc3dd85750ad61ee205ac3210e3900861aa80210b7e014c35087570aea31243a740218a960014010807d0056006401480b504121cac71486fa841302d42df854b000a014c010807d0056009c00c80290aea082415242b3840a16fa104c2b30252312437c40b5866616fc013801902fe0574096820918a6061c05a86d901121b4205acc5309ae02d40c186bb04121c1a0c1c1bb030516fe02986e30af61b7c37d86eb0daa16fa36fc6df000a091a371c0530f3a1b8a36fc54b00a61cac2bd87208dab06ec1b146cf8dea1aee3b9876b0ec61d24323c24f0c8d1a7e03e808117d9191e041807d010201fc0448b7516b60ff40ae87508c4f006401381328b8b139461f454b85e20d56013801906aa04b21afc3b907dd0d565fe800598a60012159cc830e4900162a581b700a60014395857b0aea1c84392851d05661c0c38d82c50b8900161aa81b7000a16fc35d86470c4e0bdc16b82d506be0e9c39f46278c4e1a7a35dc0530f7615ec3da46478c8e014c1fe869f0f8a1f5c2b886310f9d1a7e029857b0aea1f0c31887c08c8f014c3c9857b0f1d00160298355036e) (ReplayFast.packedGroup 6 0x3f2c21d89d3098a2cbc4fe886b0b4e34c444340c3890a030a4fec2210c12001457f85649147372c52a40b5816a2332427c123006502d62ba80b513f920fe26284bd109d137e24484f709bd02d641f80b51146276c36a885a816b02d42c08b82816b02d421d84c5193a21da659c2210c12324e16f832f14eb0c941cd8328816b20fc05a8e8314ea2c8e2698b2294eb372c42740b58442182416f832f06520e6c05a483f907e23342ba89fd94ea15d46e5886e907f2334649883f13fa32c66e589da93fb32c42fa89fd06c132c6649883f1b9629f241fc581000a213c43b883f10b63f2c5978c9d9dbe219a597c491165e325e093891e99273e2443b864b10b523364398dcb14f102d611083230c120c9446680051f960a1c0a4806d01ae031405a823f16ea0b42646c10d065131d6087812e8e5f10243974c7388261d0a636c2e1024a1a340b4879a8dd305b4170878d0dd206cc3d04afb814606423c1c78312d225bc51989af15f6280450a4afb9d1e2842500ce191cee13cc0ad8d9292d325a43fb8a010af621143a48a0e940325a43fb883f0e9228224b4c35912e21fdc61247838f0628cc517896f135e36ec1228eb90b4e16b42d58a25207228aa3c1cc6d12d21fdc57d878293fb172430b45d18b5617424d8c359136125a650089fc8f071e0c4b447f7943e1fdc5184c6d8c1e0d642fd897098d716dc2dc80dc807300e43164c658f5a1842630cce51bd92e160dd8fce970728246e5883e96fb0b145be4acb859a0b3c06e4ac99592108c2108b829593349c2138b8481a7034c5658421084e2b2262dc29f1921313e6728f3e97db08fc11d80ff00e12e6e2f585ef17352fae2bd8dbc801f003c6274bd9801e2fb25a9c00f16a52cae0078b2a96eb003c5ba431b801e0c6a5dbc00f176d2bfe0078afe8a87003c2a14bd5801e360a3ddc00f0f751c960078724975b003c82a4173801e05ca543c00f150d119e0078466974f003c7ec4b65801e3e02158c00f05612d560078eec923f003c48f42eb801e0baa585c00f1fa90a1e007828690a7003c4294acf801e3af2563c00f1f99281e0078f6e9323003c7ba47e3801e32323e7c00f1d41069e00781a68f93003c58547af801e2d920b1c00f02c50e76007839c83f7003c0fd40dd801e03723d4c00f1b9900ce00780328f47003c6e1479f83760d923cdc2c906111e5e5178789939e2d7c46847858a4a3df2339c0a30531174633985d089eb13d4307478392da15ec4b74781870e3a4a3bfc4db140d1de62f682e71d56167a3a2c2671e921d0a2cdc59b069907362f781cc873f0e7c1a188d4873f102c39f85a10a4a0e7a003c65d205a17ac0034741801e05b43288125189d001e205873f000e13ba39bca031df22872379c00f16a6397c01946ed85de0b8409642c9801e0b22374c1250dad1b9e0078fd68dbb003c0fa8fcd0a562d5236dc09717f11b5e0078e3f0ca2098c5a946c5801e01f47ec8134882b063c0968131022612a20bcc34302f10186259806082af003c092899081ab1b9c0a440d38f9e2b1a068c369071501762bd8d2280b704f43e6405988822faa02bc1e7060d005e26b8414801f016402b800f002e12e436e4059802e3d0c02bc057001e1b143c180170d8a3d0c3c4400f801e3b340078057802e12e426987a90f361214250879a801f015c00b84b900b601742b380d501a6003c3048dc50e6d015e00b84b90875005e36d805b00ba159c36280d501a6034402c8057001e18241ae80170f121bb43a087a907ee04f45e98acf175a055c5ea8507174d005e00b80d300ba016c2b380d5001e182419885c10dae1f8c37487490f451b5e02e86c500ae1bcc36b83f50f011b5e02e8057098a0fd436b46f38c1201642c286f30e8a1ebc09e8bf10af61f243b0c205060d1b6e36d86c500ba015c1fa87828dbb10ec3cf46db80ba015c1fa8ecd0bee3a8c362805d00ae0fd43c2449f9daa36ea061cf2f093d005e3bc805d00ae005c06186db09a60fd2061c0170dda3a0c36e401781861de402c8057002e1d843bf4023960a05545e040178046005c099478d85c23f42061c78d0f52030c3c68c0d0f351e365ec830501a2030c069835d0f1a04f43cb8ec30f5d2f660618bd91a0217cc30884cb098a1e5a5eccbd9102a18423c6c0591781030e06880c30f1a04a40e5478d8ef2016402b877f89a61b623bcc7611d9a1b5c362805900ae1b6425c85850f191d8675d877f0ec216143bc476189721d8402e805707e9313e2f78b53188f09bc1a64c3984ce1a341a585ed05ce06cc7648308986f12446e34bd98bf217ec39b40eb81d62d0c7f08d9c966716a46bd414f856a053a075cbd901d62cca61acd7b1ad6162c66c4c33805e008c6238334985f108c3644c2d8b8e17346894c2b939215f44d74a1994322aa47698ab884130f041044c299b1e36841de8daa9807109c01f83bd06d21c34821838c89c7138c22c8d3c86b7032c350835a96fb30b45be818118051eb62fc87ac984710f4211846b1cfe023a5f2cbe5096612b46af4be59ac212bc6b94b558be22d4e24c849700651f365a987cd16aa109c5f24c1f8886172c2374c118e86116c1844c0f899a13044304c05910a1b544f94bff8a5a09942cf4bf984ce0a5a4e9c4bd13a5051e22d8fe480c318940a3806097db020471a413f80ee04fa5f5c0391911)) (q (ReplayFast.packedGroup 6 0x3ae6d18a22810f021c0754b0796822d22516ca2d19260f841e98b0699272c4c1ea8d2e98db31242be8a7b152213dc5574c4995122a6c27b8abc8af315e46da8d110b9636aa616c5ed06f5307e52b813d12fd2c365868d2a9447288c5184c0f8e3a35325f1c303009a3792587cfdd14d1153e69c8caf0a9e3532586cb0f078634d242ec0c9076d208642e8820945b351458683db1a5128865108a2c883b330428940fb814a032407d841d085d2eee53e84c510ed2eb61ce879c915722ac0ae8a8e96cb2bdc5ea8a86969f079c6474aef82320d6255ac4f31e59248e2ee84a290ff21fc26384c112452ab6176826314ff0d34190879290570d644154467824e0484233452f8a5e04ba0b7c2ad0449009e013816e8e831a8463646d796ae1b5a303cb570e8112d60798c1e863f17e430341c38bfe12d20d5c0f1038505e60d58178829f0cfc0a74117863e045a187c5ff061d26d603e8bac805300a45a7437d83320df2428c8512041070e0cc81c282e73dcc0b948239ee62d92410cd2f1a6e0ef46a242078642081a25ec821097a132c4114821904213144da409b8136396a53bc50b087129d61bd85e70ad129561908f369303358c58f83c31aad1166597841701b204dc22c497d88f230fc269842f09223272497cbd503c90d6e066835a91f70b8c4274895844229d240fcc870c1a17642fd881f1bfe26021a7c34f07e521c624986e690d7179c61f4869866a048c56348559966205a40cc4d308f21d341f783f91c0639c421948178232196e3d6860e8af330b45dd42079f8e0d1a0fdc21b14a9046608c865b0aea205c0fd80b5040e15e4434881710322152434c11903f6205c10380b51029206605a81fb0232196c40b8575040e21a42bcc97d1032132c2bc48699892205a42ac0b50c22215447d4817816a196c2bd81fb130617e440b861083f707ec2fd865b0af621a43db8fd2906732c4419486990e2372c53b41fb823207ec43485fb040e184479087f690d30464103865b0aea21446e241fb823207ec1028dc50ad6196c2ba885083f7001461f85470246124c0fd47ed955a15c455a465b816a196c43588690fda04a444a86b71019225605a88690232134c76587ed02520cc457786b7125d21867418a7e8fdb21843f688a5098a2252430c0b50cb62184435c9870c21218643080b50cb6184426286d513b9218608c886909a621844438e1909ee1d344354a7f94f215c453f493d927a21ca44ac0b511292e0e1d583f494ab098c0f2486990d2274e4e98a5509962182596c65b0c22274c52a867d10c12c866e2881a871f0b144fd4015802a1a541c74ac3816a26542b8899a902f260c2628816930f261c262881a90d302d44344a4f8bce17ac7bc49ff88aa17024d6cd1d1a322f0468b8b8100c234824c2c1ab1d9125d672e81e30ac90db63d6836c92db05c4278416f805e006c5b2899104be05bc06e496b9d3e1e824b3c6110bb217ec2fb8f8712ea3bd44c949639de60fd24a2c96313c226b449688389237246c0fa8156922f159c779891692370c0c09282ea92330eac0ab491789d6179c7ad491585c237dc48a8ac31c0924561708df704ae0d1a43cc04d00651f167b2834c823321e408c8dd90e3915e630885f90bf6261208cc57910f21f1435b81188af315e42c08879016a266c2fd8611098229fa469ca4f052521fe48a84bd122d1f1605a896b0aea25b23a4c0b50f8a25a44b3861109721d2243cc879016a320c4b448798b02303c05a858110d3196c3084087810e2f8c59083d3165921764ff8b0d079e34ca42acf131b8109760ad825c8f8b1f1405a8c64908b031c10f8ff090832f542b2452391a604ba103c4d30e91046608c85751231046648d8579128902d629180b5040e1a0c08c8b830e9300142a388550951081e42088450b0215d41038a0b0e92289a420c8450aea148c05a88410d06046442e887f0aea1a0c43c85ab09a634c43a68868908321142c08575040e2102422c845016a17142914845908a324c2bc8a0f0e9228c2649c845040e2ad43a48a7e94cf151c0908c92908b148c05a8005108a228e61f854710ab124c24a8bbc908b081c43d85791089148e42a8575040e21442914207990602d208cc221000a081c08c485594ce228c42a4a679f12215642a8fc3097a2182291c5230b0a299a64ece0307dd046628e860919d215941d686091f062f1c08c4c938a4200145dec53f0bd617945954b8389722e0a528c5f914b1293e786829689cb1394254452f8a5e234a41fc83f207a293a428cbbd14a213144284bbd899612f442e45838b063d1a5c1cb3d0c2111666c98459165f124481a4b238cf20fe2545c4910be127f63d18a8686530d441a980dc864b0c9419483511779213e095884e907b133450947f78fee201426289228fef12f4823443b907a12f42628858816b02d42b8857b087629fc6e5887a8877182405a857b044210ec3fb8c93125d1fde3fb80b50af63eec6e447f78876088430480b50af6324c4064799821e05ea21dc43b016a15ec3cc89dd0daa21823ccc0b50af615fc3fb80b50af610ec178817f1f761e644e984c5164621ac76e88868f331e6405a443b816a15ec21d88a510c21e642658a5513fa169c2bd8fbb0af6185c545443b816a15ec21d8dcb0fd910ee05a857b0afe10ec3fbc7f70e92211221dc57b000a) (ReplayFast.packedGroup 6 0x18645a98ac113f613cc32e884a97132e245c6c9d3107e32e421d4b899642175c7e0487d910a408c43e401399da348c64f8d1d002634625c2ccf104d22dbe5af8964961f3f7c58688cf0f6e2c3c542473b9d96014c1ab873b166209a45e08b4182a60d8a598c3571a3d1cee0358053003212e439d8c6504560fac7ef87ed0b4e159c5868ad915023f745324b0d95123f74535473b8032014c1ab850f0e751fb646786168abf35d467d8cb51ade004c6af42ad8fda2ee2011c0231a3d08964418829110a1ff44fb888880332c34029806b060617b432f806d00320b4c00e8ac1048608fc7078d13055a08943d483f30abe167a41cc36110712c3603580530cbe01b458683571d960942586c7c11bc6090a39dc25105fe2f8a368c56f110918f62bd893c86eb2b645a1405380d60dd40fa8203135a1a84035837503ea080c4d68bf5019e033406580830102134c10281fd0da201bc11a81cb09fa144c23c863d0b42205c1f080530e7630224d6c7a3187d1b461ab82ff09a626b4040807d0182032c066800517d2072c58986d105a228ea51fc4fd0a2528ee66c8cfd04fe2e42516cc3102a62f024d6c84f0f462d022a1c52b1a023b921bac3030bde30fc03542af8a6a300a035c2af1f4e03140358ff902020dd432f8205108a150c3c14375855e37ec7d3810106ea144c06480c50e9a13f21bac37509a9262e1de8d5690e30f1c1e08d52908b0b84338cc750f41150e68e8d2307a6345a1bac2af1f4e04047fc8cd500d6031406380c101fe37ec338837505c237dc3d083470fa2079c0fa8205109e048c2538177048a09cc642852b0dba104c66785f30c160dec2d785431a461fae4388cc68a87150c02dc05b0b161f343c2857d16de27ac0dd88ac8f0b268c09e8a8880b715fc2c08a3f132a016c53c45438a862e242c5ca4b11ae2d7c4e84543897218321bac2af1f4e335407f837503fa0a6a1bac2af1f4e040406380c10a860c0c0fa8205173a213c25380c91ff21e0c6948d1d1a460dc41ba83b70b5e0f4c2d18cd31ab235442c58a188a870abc7d385ef02023fe466a85e9018201ac17585ed018a04dc33880ff1bf60bfc2a183070ad6205c5788d248a87032463b80c716621e0c2a185011b2630242d18df3097214046c984190fd632cc3c285a7171a15f440d4543819231dc7fc80c70a860dc481a863d0b46205c68e898b147622d22a1cff90a0237c44d642af8a860b846138df7040608141578845025e2d2408787a1069203640d286d90762210c5868cc0908b150c3508df703ea0abc1018ba6906b227c36a89ce855f13542a18df7040a0abc5168cc0855f34c47fc88350a860b846138df7040a0abc4b489cf1422227c5c2896e855f34c42a182e1178a13fc74f882106ba02fc15788449a63150c1708c271bee080c0fa87d10692094409186a10f82140c0d086f3122928b65e284ff14592f165e281230d4237dc0fa884f05c21f441b8825b08a6182c2b08c451a2609022a1cdd90a8600ac06780c10762020c03e8783104210dc240473b8e2a1bfc39d87e08a8734c42a183571086347a433c68915a5216e6aa8b1d07b635d23f5c85b0fd6209443b84df10cd34962d48d249a63150c26a48718b0215fc43945438a86048c43884a89813205c60448718bde21c22a1c12b024634c410285429a631e0c2858a2c978b142c4104b8d8c262e2e4428fb5106d2b0640b87fd10520cdc4414a3b94762e345c54a3b936628ec56089d097172f145c54d2f818e0892686c2e105d61dbc6864d299a4634641e38d1c9a3700bc67c4d1381ae03141684c4582ee1e82613cae71db60d222e5cc27188a172c6204d119826393c5584c09910621b44148875109630243fe4d0f9e62128265eccbd11e934362f68ccb05d5342e55785ab15512a9655c8c1315551fb63f685750af62a92682ca4d051222e2680cc6b0acd33e6209900299df29ac5f38a9a997b292c65e88b491b323644444ce990a22d0a4bdcc4914d625ec4d14ce3949a32f445c4ce18fde21b440e813b1051336e2958b271bea170a665c4090b4530ee29585a48aaf155c635806f04812f7e1f786050af122c6522828911612f2e1c38a6a968b39c40d4843896872a5c5f38a6496272c4c61d815117952d061fa83ab06ea3b92594c27119652c9647a8ab913922f744d1481b910e3ae440d4b0792d228bc5128ad914650f8e4568a91138204ec4cb43e1999626821eecb2907c20f8c1eb83dd16492b4e5a28b4115a62c1a56dcbdf15b52ca61f08b2907b20f445a14b2996520f7c6c64cd191ba13243fe4c4b885e1c8c0434b3f989634fc59443e187c22cfc1e983d5168d2cfe59f83db1b552fbe4cb8a7b18162a42367c13d0d9d2f7e5f783d517bd333e4b488d113f20a2444f4ccd99ca0c8a65bcdf3196d332e45989c702762a62664ca9109ee29ea663c8850afa21d25c3ce2d11f12886431886d09ee2222075c0eb144119062f3837a82ab32a40aa8bb081db03b432080e1170d33064b4884697133514697842717112d665f78bdf084e2d625bbc4d510862dda65fcc6b043e051420780dc996f2e8c2d24cb38e36167a630ce5918c132c65938ddd0e3614ac6fa4b278b3e168404182c887c3363c6c583e1164d32762ad825a992700c41d8428198be2da41408c90969300bc00f812e944715a412d8df50f85))))) (q (q (q (ReplayFast.packedGroup 6 0x9b43d48349031a34746918ac9147905be4fb8a388057008c00c8df7040a04a40098b768047004c01185bb102e0d5c69240238032008c094811f0606080c10281f50fa20d5c009802b123637d4040807d0182032c066800518a60cb416885eb1ee213f415782508057047c30581290606081410181e70056331436e8845055e19740b788511c9e25920b7cb0d1c9e2d0a011c2ff060e006400985ed065a246c00f82e505c6008c379841309f220ea011c019002617b4196891b05c6007c01183c702520b940a5835706ea0ea42ab816f062a2144516818f1a460a646dc90248aaf2e347f4858505590dd61578b8506ae0c565868d2306ea0ab2157cb8d12cd05be51088d8808f258441b88c90d9e277a011c16f17da34bc7d340138032004c35082e1025237dc48d87d1062a3b2c7ff8023102e2454063821f044a159c1d5884309aa011c0af86d910e9089606d8bc71e31008e00c801305c23ffc09483151bee080c3e886a11236008c11285bd055e0eac2b38061043e08ac1e5c34902ca1ea41f942af908613543cb80531a55089600c8013025237dc17087d1062a3ffc350891b148e008c10181e7044a0f1c15783ab00c10abe76582ae844b3b2c26a82250db23e9c159841c844b221443a88571c9a3302011c01900261a8448d82e11bee080c3e880230b7a08944368144844b3ffc2b3822b1d9605fc03082248047004c6fb820305c20c5400c87d10d42246c0948c9d1d960f2c4218022879716dc2dc839d078e0184157c349055e05940378c6a878f10244a442af82fe08961a4818d079501867fc8fc701523ad2011c5b71d96079c26a896900463fe402385a70e4a38bc36c888710b22dec43b40138032004c48d800506ae348a009c01902520d5c00983ab1086008e26a8d1e80270064157881700c20c0c3e8812900260f1c1ab8d1f04d233c44b282c519d9004e03087d100320c0c15783c7062a3b2c0948817004636cc1ab8225045606a4009425194762e1c6bc42258482087c29382510449149e4ff83f2878f089c2b383c595e20e62011c3570f06210c26a83c714be0acc01142af803204a415785270056006403081290fa20c0c18a8ecb03ea0d5c1e2822b046a15a42b385e70b6e16e41ce82711996010c0c885c10aae1dcc0d687e9166228b46908b8d14411fa60d48357002517063c184d514e50f160308315078a0fd45698782878b006409484d5078a14341f943c58032018409484d50a4e1f441818ecb06ae05fc1e28dd319960fcc81583cb960a30c45e0900f17010f161e283f280c30064030891b0c620aee06780cd102e17043f44061803204a403082af8756210c26a8b3080c33c9c56f82bb00c23a644fd40619e4e2b7c15d85a705fe0064094802b05ca052c1ab85b7060e0e740308b31145a2e34117c7ed1111018600c85ef1e4e16dc56f82bb00560b8c172812905fe0e7453a8b1100de03743b9822f060e169c0a58549097229641f689fb0e0e413c280804300c20d5c68e82af0b9a1fb41e58abd1d0629b2157ccf516f231bc1578cf696230b9456f801902520bfc79382bb005616dc1ce8a7507ea0bfc1728adf003204a479382bb005616dc1ce8a751583142c1f94a75860e052c3c1884309aa297c36c8a739f4e04041044a5f86ae1fac6ba47e18b821f8252cc01f00563434204850b11bd291e0b68497082613c251cc52b0b3928d606d8ed693ef322c15e8ed68fd30014041808106ae30d43ee47e181020d5c3ee87150eba1fa44fb87e08c83149c320856293f717bc616498b9ab214d46404871931621c46a783d31ab9262e6b1898b1ae125ee5c88d71084e355a436c08306e2246a1e3cd5f1ade0f1c6ba484598a63edc48d852b0edf1dbc66545978b760b242cb80cd19b51c862938a74879728e45398a59179e29f2030c3570e422f5c6b88d631aae35e40308b90878b159c5b38240841308241e588451b1a0f146c24209985208246c583c71b0121161e883bf1b3920e6209837a8a7b14f455547fb94d616ac53743a986e20ea441d406b8e3a2cca029c05300d6298239dcc7d1aaa14d46ba465d95562abc56c8aa28c0322bc4e18a950276266a121ca5f14d505be121816f047d175e29e87d5148d0e0640b85a9156e3ae44ce436d9b0e29a2035c381070a2902029c383070a28d200cc06b00a600641708df7184e1f440f3820318ea21141a4834d1d3e09141b685d7110a1ff46db88368baf37dc10281e705c21f442eb8cf104d22d7c4e945d78c022c8430985d70cba21da300c7fb0bae1fe21b6c2e10fa237dc101812f1dfe09140d28e3106da39f4300465d8fda1724142460183ce197c30086d90a2608ac1f4897b0cba33c45af82688c0325ec25c81e70cbe18043f6837504560fac787465f9a0a23e232ec7ed1e1e0dd2300cb11170e34143f682850b922c4a1b6cdf7034a0b843e8820506da144c23187ad0c2233c4134833993a62fac41f401980a600643e881fd0bde0b4c32f80490cba1cec414881d11121fbc09d86010c3221b427983388e770a6414d8245057e1cec40a8dbb09791cee2c288388cbb01ac029801903fa197c0368ecb0cba1b6428883f88cbb01ac00c805303fa197c0368ecb06ae094628782508033014c00c81e703ea0814101873b171220a444287fd103a20dc44487ef19c21bc416e82c5119e) (q (ReplayFast.packedGroup 6 0x27ac06189de8413120c0a8416f911222e447c89f50376338a0a8c4a1027b22844ec86d510ad016e38d801907560fe4269802f1c1212e400982fd0602016c2ae823d1ea201ac40f80d392f6162a035cff91725016e00980190e360eac1fc84d3005e2efc0248e0905fa309c18085250a1e196c2c5897b16b23fe42e0823d043e0d740b887ef167e297c1c38c1e805f004c17e83011bd2157411e8d1307b5006600c8013005e016c11c823719aa04941598071019204a414d813d076e1354104405b803204a40178b0712ce406c26a8ad2803300bc38e8019102e16ec2d4805b169601140388ff900d5016e0178019102e0f8c2d485bb0e3a364440b85a90b760f0c1ea8da5203636c200cc013005e0bf400c8045056601c406080c50192016c58340ad85923b9202dc71d076e082402d81230592182c7de405b8ce20ea200cc013005e00641168db900b601248278b07015a1cac625405b960e016c06980870fd20f02069cdb9160232da00cc01305fa0c04017871d047a00647a88049051a0b348288a5519661e0c295825907510066009802f060208f417e8151053209943b5878300b6034c285808709aa048c095860b00310546583805b01a60544285808682a32174391839905a2036c1558c3b0765034e56983dd08a2402a02dca77086e1c8c569402f8026034c11c8237046200bc02d881719aa0114159812900e22bc47a0884309aa10cc2bc8a2f14962e54535405b99aa01146fd82fd056604a408f807103221354289829b027a388c1048cc3028a16bc1b98b4d093500be00980d3047208dc118805b102e0f8c66a804505fa01c406380c91ff22bc414d8567102e15240a882750f860ec46f985e7005e400c15782e482a30d1c649827280b7335414d8cd5008a37ec17e82b300e203040628ff900b61e0c7fc80c9018a05440b784a7145a21c20b7c74d147d054626a8b490762082202dc14d0a4a2b8c3d08c750f26043c511884f186e32142f98413109e14942cb837b0b5e05443cb8a6d0b16016c4bd4151897225a4306805b0fd5034e0698129106a034c00983cf02a2205c17e81fd02521a8437487bb03f6055c26a816f198228cc4b78a03142a28442adc4f7096d05be4b38ad308a2380c12d8fb70ac240140b7415185fa07f409485250c621c6c3c189670a162b4c264815704b60dc40a844c98a4a086c5d243cf81a604a42ad8817079e118c34483570f062114264850b10b51a2640b88430d1120d61ab8a470f051e160838b931f220b42344c15f0ac7219c476455b81a604a409e8a3b06ae291a1e7c0d30252259c09ec9690f2d034e069855b106a04f463843af836a15740b7cacb047904f62f385eb09261a2452784550ac5034e52c855b07c620d406981fd00260bf4765855b14b20f7404384a71be60ebc1ab8b2f0b5e157411e813d085e05bc61a83e0827b0afc0438df3048a0a3421b813c875f20d40438df301a607f41ee84a70256004c17e8ecb0246156c52c86a10aba2f5411e81fb057e0b344278a55075e09141468acb086e25b409ec13d02df2864636816f0afa268c70c8abc82df2a4453d8ea7148104f61ee84b915b61e1442c88871a8e04f4465816e81a720d40098a590ab60f8c0438df3079e0d5c18083dd05fa3b2c253855d047a3d44217850f01a50f3e52c855b079e0f8e5178a3312de3e5c51543cf906a156c1e784a70246004c18082e1010e37cc2d7855d047a344c2178c450a02245a157cb71055e0f8a2adc8350026156c3c182fd1302142c4fb45a58b4a383c11e455b8a4a20d400986a105c21c6c2ad850b0602165c3e6c21b15c51c6e17086a10a4a07f46ad830904ce0b3c1908c6a8ab720d452c879705c226020a8c55b0b39034e536858b12f61f3406981510e3529b63f5897b1095132666884c914c229ac57a89d8908b1fac422486795562d7c4f5483594b220d45a48a6d09aa219a3f7c7ef110a20dc5be87fc94db29644b3883494bf22b436a89ea94b31eb44b4860f0b0215fc4664a4789aa210c42d4a3b85c2259c26a8ad308a237cc3e1855b028928e611e8b670acd28b66f989fb8b5e05124fbcad3095211442f387c2930314941ee8087094e37cc2d7859c92cf13541ee491594c22f9c54848d99a162aaa3c2c7851109216642c88870f0a19dc4d0813d1509221e44188511f4a21d242cca8d10b2222243bcf83188921b64448a210c31216609e89a690a3220c44285ab111121164418875192a21d41c28856906b20d466047e99ff228d424045d78bae2aba172cc3505c90f3e35082e10246165c10d83ce87b71e4c3d043cf89521d342f38c4501b23e0c5cd43c193020f0458a83cf1a9d0f061ed83c1162d1f8660b8cd88e3730f41ed8ae48dbb04ac4d640238a5a008a367c81711f2205c55d89cd17ba269a2e0ce1305a1165e0958ba6889f2d6c38d821703c90ea61ab8d571ac621c44c083bf035235d21bac817019a033c3f04315889e40143a6813709fe364a172ca3b0d8d0abe2bf8c2b0afa268c09d8a9a84a30b14465416f8c2625e2015c9c1049e23b2011c2c90b2e0204593401984b637d47cf40138032008c17087d11bee00ac0098205102e21f42d481f515ba16ec0948d4d055a05bc4288ad912c905be0af8bee8057008c17080190d42246c01580130c1633146fb8205078e05bc1a4834702ca) (ReplayFast.packedGroup 6 0x9d44ba80d701b61f0451f40479ce2205c1ab801d1b2e09dc023815f19e2059e11b82c500b1057e52d8cdf17a502ae017802906ea0d5c00c8549077608f415f8f511c4a02ac02c812302562f540f28596815732d458e8b8f19ae2d843378d40805300bc04c8019015600a425c815e8133205c46c89971d722aba014c2e11ffe02640b3806f0052159c11289ff15f2144a014c6a10f760b841d583ad1612055c2898e9f0051059e1708fff047a1e140358d1307ee144c3c683ad09f905464598897116a3e3c45c40ab803200bc170809902a2134c0554151803a3d3c63a806d047a3da403583468157006401782e1013202ac35081230256078c5ea8a8b10ee2102055c2e1003a3d3c63a806d07f21e1411e4099843e35a452a406181321fb44d3405986c209a2017c01306020bf401780590c621c6c264835702ae3b2c030850f0a0202ac116829b031a025c0da8cbe815700bc00982fd024a0c0402c84c900c218c408f85010de6143c25c801902ae0eac765871b06ae14942b385690b7216dc2f98853036a063414d82bf0c220d844fa89df1dbe279a030c019005e0164318801305fa0c04264815707563b2c38d83570252018403782390462340414d8567031a063c2d381b50a0a054440a8b8d013308bc3f68a8d125a2732030c019005e0164318801305fa0c042648b8302ad016600985250032026425c805904620fb41f5834f0ace17cc2d3861106a9016604c8059005e004c18080190156086c116821f0496018413884b9025204941f986c31d9631940238b0d16be235c46e8efb11d9018600c802f0156086c125821f0026016409282fd0d423ffc03083ca815700bc00980990252006417e8301049208f425c805907e60eac055816704b2055c5ab8503048d059e15f82fd060214940f2826b048a2ed46f1819102b631940b3403998f62c6c5e880391881059e1b0833b1355034e58f8c4318fe00e45eb40ab8d4202ac0ab409980b200bc094801305fa0c042c480190a9202641ab82ab00de08e4118804302ce2c2476580d30ace16dc2dc85a71a020e740c881ad034a2e341aa41a586ae2e3c5e98c7d19f61cec5f2828311c1059e02183570b1215241f783ab075a059c069c081000a034a0b3c1290a4a055c0f2826b01ba06942d78de902ce0e740c841a58a4a15942f3877303490aae1fc824904360fd4125c3ab1672092c0ab4249847a28e45b381070756092c1248156813300bc00982fd0602006435080ab02ae0eac04c816f84620fd204cc019005e1a84009830105fa02ac0ab83ab024a149409485670ad2179c04c8a3900de150c390816516b63d5a04cc3ab0a4a15a42f385670b6e0fe4037854302ca3a7c7ab83490f72144a02cc02f0252004c17e83010a4a00643188479078e055c10d81e515c609ac264835700b20b441248ecb01320c6453b850f0a0234040c681b482a30d5c2af409988f20eec2178b5b05ca0d5c2bc8d771aea31f465a873b0551016606280991c2210d42058c66805f006402c84d3002600640178059046214940a88b0910d615a20a8c01900260c0417e802f046201640b782ab0472047414d806d02a2048c1598c3f0c62179c42085a706ab1fb47d742b3824630fc31885e71082169c3d686170c1e2eec2bd894510361b5445b4151823a1d341f78ddb02a10aae35080ab0db905be23c842f087218c420482b31ce10166009802f046208e400c806f00da0c042928523025e17cc02c811d05360d541558b090ace169c0b74339858a25920b7c339171a1fb40b7435589720c642b385a70673184430b816e85570aac172ccf104d22e345b742ab98ca2f7c5864059803211e402c42999d3e39bc28940598026149400c802f00da148c2f38c7511aa17cc0978231047201bc02c871b209e0aac14c83190ace3aa421742ab84d22e34436813d097e1b54453429997be18446774059814a39f2017c01305fa0c0400c8059005e0aac14c42b38992213a155c01909a600ba14cc3f5075611fc318884f09920926292821b03ca09ac7d1415186ae31942c58d551ace10945c7402f80b2142c02c8013003200bc23c879108c60c040a882990536091415f8249102a36ec25e89b7137212fc414424986ae31941558d7482a30544678826906722dba0a8c35718ca05bc6aa8b8f163a35d463e87ed04921724155405980b2006426983f881a71f84363405980262d24017835705fa0c0400c83bb07e60fe41d684b91d96034c0a881a50a0220bc097804905360afc02c8c6505570d8406189f480b30d5c6b88c7f163e25ec02c8d78834b37a46ed89fa82a3143c3188e090f3237a428083ae81a7004c00c83f307f212e45a482fd060206940a8801900260c0417e8b4907e60fe40d2902f005e0d5c069801907f212e440f42598a4a37a46ed855d0b5e16920d2ce0914ee37a47a8855d047902ae29287cc805f00640178ac107e900be00c801305fa309c38d86a106020eac017846308f21e141f380ab047a086c10f855d0dba1ea46f48bbf06aa05c401a81a504b20aac678826916de0abe41f857b13a50aae632820884b3016c67882691b7a08de4e9896480b730645a38bf118ba2e840c0862c805f00641d5871b07f212e4269802f1c12016c0a8cc6502de00641fc84b900260bf418082090aba08f415f80c3919e05441b085e113b2))) (q (q (ReplayFast.packedGroup 6 0x6440b85a9003a00d4122803915723e945554039804e006400e8035048a205c2d4803915763e945574039804e006400e8035048a205c2d4803915b23e94558403995523e5c4cb403583fa0b8452a82cd0525007640b85a9003a00be5598e2b1579007640b801d055a2aec55b88f91f2a27d200ec81715b2034a00cc0270032004c00e802f006a018434f81fd024601aa01ac02f003a009c01a81fd025200e2035c2fd02561b741648bff04ca113c2d14039807201ac1568c25134901ae0358c15137e265450088ab1ced01ae45789c31336280473b815d152900e64cf8039133e3a740358cb9132640dc4de406b98aa27a201ac027133e00740358039006a23342b8835880d7009c00e8035133e3a8a01ac99f00d600d443d89c3133627b41b1858505ba3852035c99f007100d665c806c805f0074013803503fa00bc03580ab139a27d481b89a681572b644f989a3206e2722035c9ef133a40dc4e2402f804e267c01c8027133e00bc307893d0cfa090a017ce9d005e0d6201ac01d004e00d4030cfaf0ac6034c2fe861715b223d44f989a313923f6c24f854d0fa900d6013899f00d600e2017c02f015624f2017c57b10de3b0c52e401d806a00740948027015a0184156802f14dd018601a801d018602b4013856300c2034c2b785fd18921862069c9ef15662d7c4784061806a02b4069802f802600d400e80ad0ac60b84350802700320c04092811f059201840ab83c7005d034e46e8a6b16be2762061c2e102da25ac30340ad804e267c01c8035004e01ae1ac806b0c7a15ec055c0ab048501ae035806d0aea2182055cf9b158501b64758aa116be27a2035c24315b2297201ac2e103fa099c6ad82cd14a90076013801d006a124409582e10d42048c056406195c609bc10b8a5480b7080c350805983ea26b201ac2e10d42048c0958c4505920c84137803480730ab4307401d85c2009c00c801306020074562803900b201b463a87a11d3e04bc77f8557027a158c798802f1e5628f202cc01d158a2d2411e878500d60d1c13682d107720fca01cc01306020b8423c802918ea1e841a4834d018a03646898e9f0fc608f45a28512806b1e8c772402f805e2acc55f8a4a805f1dc41c3892318a100a60248e7c804f006401788170052009c01c81290186016c01a8a8d111229bc7d98a4c806b00bc013801900720aec467803505c624646268f26806b00bc0138019007200a409480c300b212e440b8b0d006a016a02cc0590026233c00c83f5046202aa02dc81711b2018202cc019005e009c01c82bb005207f43dd80c30252205c1d583ad1de6055c10d81e5048a016c02c877309e22b2c0c6829a8187028c73e4039802600e401780270052006406984d307de11dc06140d3803200bc01480390026009c1d680c392fa134c0fe84a90bce17ac02d815107f21e4462c822d059a27fc2b2405b8bd6179c0ef8faa8073004c017881701320bf401481fd003200bc013801d0072016c06180d282a308e414a40d38026233c0fe8293045a02aa061c4b9102e011c1ab80c31de6034c104903481a72d241f08de919de16ac2d7898b1af5030e1f3842f1cfa14047018049105e04ba02dc02f005207f40138817008e0d5c39d802f102e009c134823700c20d8c42885ab037622ca01cc817008e0d5c12281df04f2407444382cd0f82159c11e83eb16121cec2898269046e13cc2e581bb02a1009e01481fd005e205c00c86a105c200e401381290dd2055c1d58207048a016c04cca8d11123034537405b902e016602c888700b63e942d589a315122a6c4b28c0a80b726845348a850ab62a6202cc87514c2265c5578a7b199212da013c02903fa0b8401c86a100321b74009802905c200bc40b8019004e081c12f805b097202642b382311fbe016423c83f281333e0c4ff87a118ea01b41f9405b80b605bc2b3405b9f062bc45ec89ff1dc500e629481fa804f00a40fe8013004e08b42b085590a46012414d4027805e205c00c83ad005207f417086a10072009c25c83eb047a0a3473e8fdf00b3205c0238b0d102e00d63f685ab06d9009e00c83ad005207f435082e10072097c013802903fa08f415f802f102e00d41b089f4804f01b40378b09025e037414c8026806b004c00c802f005207f41708c610d4200e411e82bf15960a3474f8059102e011c40b813d006a04bc77f8d0e806b205c01a83f90e7614440c980c300b5011e43a8a61181a29ea01cc34d064231d4565815e8053004c1808013005e006401480470132059c10d822d0462087c40b8357097205fc1ba812902ae3b2c1d585270a16143c0698039161a17342e38cfe82cf00bc01486cf0132011c1ba801902ce069411e83eb119e02ae62685668133011c094802f00520d5c04c80ab0e7506963dd8e25078a079448c8566808f00bc0148019008e069426982110972205c592813d0d9e12842ec85e10f6e0c344d041a5808e00bc0148019034a0fac2b385a7102e01820d2c37502ce08f471283c50ace06941d58123025624bc42741a58972205c587404780260bf4023416797562b7c57883ab07320bac0afc06d0479011e009802f102e00a41ba83570032011c10d822d046235a4765815f01562e0c42740ab99e2059c1344047805e004c0148375003202ac0368239008e048c5ea89ad103200c40f284591baa) (ReplayFast.packedGroup 6 0x28d4065420983ce078a102c26714a9080e2bd85710c0107f63518ec0800f102c3a187450bd6001a0fdc267179216e452a41f5802602fc73481fb102e07d42bd8c15037b16240de888e83f707d40fd857b0d6e257a0fdc1f50af624420facb4f017f004c03980bf03ea02d47ac80b51d2e24aa0fac1f503f61adc05f8073133107ee0fa8073017e250a0fac073017e07d42c281fb03fa080c03980bf0b0a19ec1028817132a06b4103cb5f117d08164a8820385aa0c3a0fec35913060d8475c85c914f107ee1ac88fd06c23ae42e4893e83eb07d405a81fa83eb01cc05f81f5121d07ee03980bf1eb2276a0fac6b712b9078e70e8d5a817f004c0f181f5017d07de2928a8683eb02d474b41e589ea0e1c1ac8a510c1d078e05f80b506b23a1430741df89ae376a0eec6b712ed02fe05f80130cb607742bd88170d6e19ec4a981ad1e3623020eec57b102e15242c4888f122206f63948727129a06d61b18361037206f47178e1f0546113432440bf802601cc05f857b15861adc26c4193802624ca0b7c0b506b1059e43984c514f1057e3fa883f20661fda0aec52b1995055e24984a882a3004c0ee413d80921b1209bc0f10dc9048e19f877881af012420a4007873e001a065c0f9136902b61338309064231ac65940738ad601ca04cc0e71845021e27c841108a501ce02387fe80db01b426284c1109101b641e886480c3057449b405b88aa10ba023c307023100d6567843880570c0c0fb884e80331a0c08c4013802602b400c82df0c122252009c03500320cd4101832f00e61d943508013027a00ac0948c331236016c012804680b70b242de8409078e20ec230845509aa31e40c78512805700d400c833503ea0cbc3b282e10056080c3508e05021e1b9c09e85a90b7601cc5a489ad181d00ae01a8019027a01cc3b28335040607d40f382e1002601b40978c7502260d3446a8245178600ac142833904d101661338a7e806b004c01a813d00321d941978073066a049408f81e703ea059c02c4035827a00d40ab81e7040a01662d4865d043e0ab401ccc570c2d00d600980190eca04f402c8dd9109a077c01a809919d2340c2d68a21170e3e4c0fe4035840e15bc674402f955e2a4476f8a7a8057343c5328a611c9e29aa009c061025200ac0568df705c21f440098e05040631d400980ad005637dc3508205040607d409e89ad0b7616a46074013802602b40158df7040608140f382e10fa204f463a834d048a00ba009c02b002602b46fb81f50406048c350884f059226b401a816e802704f4056802b1bee081400982e10fa229fc12281e7005f197c0da802f0b7e2b640f24013802602b4015805b1bed00be10b8a41115a0a24476401380560b840568a7f048a37dc3e8820503ce04f400980530e3a06d410b853d1b6e23b2009c13d015a004c01582e11bee080c35081f50f461f4401781230592213c53f820503ce1c7401c813d05c21f446fb8ded032633940d0822b1626078a01cc71d0bae09141a98bc300722d6c20784fd1a96353462485ad116100e61bd8ba30b3900ae01c80ad00260b7c043802b0422055c10280ca8057021c01c85e701ae2d2401580390bce021c06b801f00623dc44d640d7a06a105c7c580d9026e13b2043c0ad0ec200e4043813d0449032e101852e810f004c2488bf51a3621a2015c13d0056210c26a8dd900a62d241da8d81094a295c5328397140500ae01c80ad00261d9416f813d006a40bc091812b1bb21d34065821108b217cc018827702ae079c01580d704560544043871d182628aa0a8c315165d035e248815f018e035c038813709da13cc27f8619104228ca015ca41115a23b453d8aa300562874044839716e5032e5fa801302a20cd201cc03900c3055c102813d019500e609e822f015a004c3b282090256055c0fa89ad027a08bc0ab820503ce07ec030823118ae00e41c18a45149228dc2b985528073315c01c822c846329345198aed156d014e029873683f707ec030422f827a1d8402c822582ae032e0f3865d042e16fc727821a80b302b4009812b0246032c112805902ad08b65198a111ebe2852112c12b015a004c09180cb05921d9411681f5044a2ca40638e131fe108b619a8012844b086410e8b28843f3444552421b9796292a10bc53b0bba145c2518a64805700ac554421188b2331459742098fba1bfc3ae87150f2a191c3df420794f621d448a84bf14c107960f2888483fb277c60689d883f714ec5b68517156106d60da89f283cb22d40dd8cbc83c722143fe88371096094442341df92ca33ba0dac9eb13de27443c089d8835b414c024876a834b0c1c40b41678196059a0c9cccd069105be5a9883882bf057c7bd8323036204146c9416785921dbc019415f9d8a3ca42764149816a183a065c0cb06b60cb40a4832682af0cd400c413d80320b7c056813d003202d43ff415183ea2d4c67c8ac6827b182411088550a4a294a061c5ad1f2501ae73b806b1b7502fe4cf860e815b0cbc00c40ab907e3f02036c6a102561cbc427406b848a056c5064061955229045518aaf1ece2a4201cca2b0b66289201ac723017e114a017cf4f0f26035c1398320804f28ac4fc83fd1429007628d858e803337640138019102e16a401780270032205c2d4801d06ae16ec01c8035070100e640b865c806b15bc6bd401d804e)) (q (ReplayFast.packedGroup 6 0x31c2cc835d0dc2317c0ec82570e0e09ec1a18099012109e60808ca708820d5406f82410d5e0db2120c05f036e0d54062832e828f32bc0a38c9901fe2bcc0818c1d00aa0d540808ca7018a090413c8de70d5e0cbe731832e84f30404653844106aa037c2d882791941090660e80750202329c1aa80c506fa18a4198414780ea01540808ca708820d5406f82a3096a1aac35f813f033e0d42031c5cd1959002607c80f50481000e0808ca7195611040018b6901ea03e45798c9900ca1abc7318062800732ac0808ca70882000c31c863f1cc61acc0328c99020603fc0348af2800732ac0018009194a0dc4060817915e603fc64c82a3053e32bc64881470b32107c70186e118be20bc0ec887882f30404653844106ea3264081817886eb0d5403286af0543398c5b041798202329c220835501be01a431986b306d902660c08bf680d3017c1aa80c5065d00260808ca708820d5406280090d5e1ab473186a50c6e01a464c80f9020603fc1988b6880d30404653829f193e32440348b69194235f423284d709b605fc0bc8bf680d30d5407a80f715e601a41cd8acc80c70a84650400986aa040465380df08d6108c5b480f900de3262001c101194e32ac220835500122da407a80f901ee32640378af3009e30740808ca708820d5406f86ab000604fc5668ce517ed000e02786af0d56398c1be800300c501961aa810100de329a004c101194e32ac220835501be01d40048bb100a2067c35f8374801304046538cab08820d5406f80c9018e03040048c1d01fa1bd45798c99006e019431986b300df1b7c656400980ea04046538cab08820d54063837b0d460df4027800100122bcc07f8c9900de32942118099080209ec141827f0b12317c12b8c9080df013c579806f1be50dee1aa8101194e037c1bac6ab06db11ac1aec42719410d6e1a08ca486ab04046538cad07a632821a8cbf7069f33945d8434182fe06045fb810f09cd0ce67298bf6820f152c370827b04fe317c1e68c90820304040838240866b3a34566433195e60cbe5b183278c862b320a6c14d159908c628c823085330a6475f431582da099c18a430d80262492180c5650ad2117c66e422f937219ec49840d381a616a401c8ab681a70c344e280d306022adc003822f152d0c060698301061a27141938ab1035a079c00982fb128d0c9e5598ab718ae1eda0c4ca2903110c5661c8e3e86030c54180432384c609bc012431593de0c344e28315152e05b45598b5f11e20d8c0db879d0dae0bdc2ed84f30c322ada18ac22f156d0c4e1b082bf1cd21bda117ca8109ee08ba187ce6d03ce0d847848394861b0c04736839503ce0c3415f824504fa0a4c478430d86c227ba181ce6b0b1d0c06009894685fb081415382bd0e810bae25583bf16a21a7434884d085d308543eb42e58b8e11b2171c1270f450b765e48a2a85a306cc3e442cd859a1d2451742cd94620d6451742bb9b7e183a159cb9914490aae5098a0f14220aac74e8a0a855f147c156ce9b1cd90aae6418a13141e282465c8a1085372fec039429983ce01ca14ac3130661082e30783590bee289a0fcc20b03f200ca0f0c3a703c10a360098330841f0764009820e85131a342f68742850f07ac009890084f3109c6f0870c84ef10f42108dfc84eb0ef450d40f381e61a146ca827b083e010a12cc341160500463268697096611240088ad684a300ec0318fa901d23082125ccc51df909263b1812d050e3232123ca630ff908b62f3822c848717e4775423d990611e42c18948803b2aec502801d156d08e67098cb080b314ac02c4237831a0a5a02ccc7300b108c63a5858c815b0b9c153868d06a208c405682cf0db508c6295816905922dd404e876a845f315c30c420385d2080a014c4d3005206f2116c5eb0bde294a115c157192d089617382a6843f012c39542179be610da108ca4d070e29ba101c1f3175107ee23c842f1cfa0fec04284dd156a06220f0c2e716c906f633484a882bf134c00984a903c239f202ecc650972205c030805d037a018402e8c650a62339c23c89690afe131c2668c25102501760098c650a62017423c89690afe133426087f12066201a02ec05d0a6231944b4857f06b201b202ec061102e057c009833118ca12e420f817f07761d347658e7d085e063c202851309fa06cc6188d1d1782054c07887d30cce1acc02e847082bf319429882af18ca004c298815e837b06f40fac51119cd06f60ab8bfd024e048448f8b7504ca19ca0dac409006504ee23d8e2280b7101402d400f82da19443ce800e80c3004c32d8061102e16240fa813b03f606f40da8f0b042106d62bd88f70ae215ec1018f150e1e1c440da42039e2a222a0dec13b0cb615ec2b881bd102d07ee32d85310af60184002881703ea23fc5618f1b00d6230209dc65b00c215c42bd8005102e07d4488895f13da3c54463806b84ce08440fd815d042d0186030821f0cb615ec40b858903ea08940358525027619ec2b8857b13961d4c3aa81b4827726a409d89e51d121cfa035c21f0cb615c42bd881703ea270c0358202843f196c2bd821f11fd0896030865b043e17ec2bd881703ea22dc44c806b11523b74452421f8af619ec4a9406183ea196c2bd88ff111e205c2bd8060842f0bbc5ba4061920a01ac0308e768423099c6ad876b02ba01f40508a071046) (ReplayFast.packedGroup 6 0x2bcc287815480a30024001818f18390026650800907a632b2004cb69084e00fc0288069001201bc0418ca506d60e2c009849d0c4d01be5798427007e000c60e805f191100260288af316d21a54004406980a22bcc64c8b690542109c31c86a70d5e1b243708b6b04f609fc62f8caf192207641e682b704e632942c486ea80a30114000807116d2109c01f80e7195a014411a8c5f0a6a01a465785c7028e1abc34d86930d7a0e8c1c885871946132c1f58ca880d3000c60e8cad000a0004038805100be2da411a8c5f0a6a004c213803f08c601a43498d6507220da424e8ca307d618145914069884e039c357846a80bf110c2208caf056232aa028ccad00262da464c823b0b9a109c0738471084e00fc07386af0d5a1a4c31b8465011e05fc13d827f192204c4107849d0a620e42001c00100062bcc02f8bb102a632a418c80450352328c6508ca706d20ef421f801301e201a45fb805116d20604032405180be2ec40018af3008a00040a98ca9194206a4653831919460da41de801301e201a45fb810b00ee10fc0cb8051002a026403780911975026602f8bb100062bcc022800102a632a465081a9194e0c646518369077a004c078806917ee042c03b8cad00a208d462f80411aca1a3c34b861d0c4a1c340e981d50c0612c42f14015995a000420f80a904f6024411a8baf002a317c6488387071207440f84091995a326411d85cd01e60a3c62d4015846a2ebc62f8c91008214d40e8801480df01dc6568c9904761734079846d053e1ab464f8c910cb207641478ef71c1901a6087812d026605fc0c6849d16d2109c50b405f821a000c57980130cf204e41cd814b11b612a425c8158807b12a41168f988007017c0db8acd000600f2031c013026100f602f81b7064d00de0098132801318cc5b04003835e327a000c0c1018a000c2f480c900022da407a806302fe00240a682df00920922004c00116d203d4579804f01f232640048cab019230740cc8101194e01a4220800306aa037c0628e410c5218bc3198c9f0cca1acc12c81c51bce2fdc161813e8003002465580c9183a0404653844106aa037c03a809908d61ab435586b10c6e199403781ab011a000401e803706fa317c579823519320b04048406f8192307403480c502fe060403740c980d2002465581a117ee067400180d103b6031406380c902c62da403a80fd15e600dc0818c990202329c0048cab08820d545b080ed0c560a8c14f8637193e32bc648814f067e09c42cc827b185e3292068c0c5018e03240b18b6901fa2bcc01b810319320404653835501be317c5b082830c5618dc1ae808e80d3002400185ef09da018c0bf800302ea327a031c06316d204046538009195611041aa80df194201962138fbf08c9018e0018063022e327a031c0f7183a03d406f8bb1159a1f4c3318e6300c9002600183550202037c0348c1d01aa32840318af301a209443178665038200246508355020201a403180d115e6094431486a301fe30740018ca7018a06041a08bf7194a046c0bb84d71af904260858bb081ff05fc6508101194e03fc57980d10d02002207fc17f194201a41aa8101194e03fc07a8c9916d2109c232863f0d662dac65782e9193d03560cb8c9f022e2ec2068c069000617b42f480c501aa2b32034cca10182032406381a7193203140b18b6901fa2bcc00185e90bde0d540808ca701be109c034854b04f60a0c62f8111009a2cac0a883670a62341a034c0c501fa2bcc00185ed0bd20354281815480cb2bcc1aa8e408007002404c80c10192000c0638109183a069c64c80d115e601a465483550202329c09b8b630a9618cc13d828304fe1acc62f8c911da2095c657859900ca10f4652413781a22bcc0348155018a190a084cca101a22bcc0348ca9006e0d5437c86330d6618ac31b8101194e000c062846504ee0d6a068c00300c70d540808ca701be031407a80fd16d23074650842700c605fc0c08bf706821e4c65284d7087a07f46be406381ea2da40808ca71942109c07f8c9906aa037c232863f0d66018c238406f8f262fda034c0030202329c06f8069194604245b4806f01fe03f464c8c1d1942109c01f8cad0b9a09d435686a50c6e1c0c09b406f82122bcc5b483550542000c08480c10192031c0348ca301a230740d38c990d5e04046538069194610fc1aa806e81a32da45798101194e12e41aa81b7066a0344650413781be0314046844506b503465b1862b0cd618a434b8037084e18947ee80d08213000c1aa80f501ee2bcc60e83351c8204046538069194610fc1aa80df0c661acc23780f9193204040318ca680d301a4004c00916d101a60648cad19420d540808ca701be109c0848c99020603fc5798069028e32bc09b8ddc828f110c1724137994204046538427010a000c1aa80df0b5e04dc37d8ca480d31abc7318068826f10e42714109800604046538085195a0d5415f85cd059a0fac281810880cb0d540808ca701be32b45b085cd166d000e6558003194600245b48065183a03f40bc8af2813304041ae8ca680cb01d402a8101194e11041aa80df0332019409b864504822bcc07f8063193101960a38101194e11041aa827915e603fc64c829f193e324403286af0d5a1a6c3528637013232941b784231fe61e941ff84b317ee135c5d8834302f902660808ca701be)))) (q (q (ReplayFast.packedGroup 6 0x1962e288070c962012031c5810486201a02fc013123901562fe8603151901461438996809f05b42d58fad1c7209141fd81cd069900fe2d58230807b31ac5e4403b89d2371a01bc47d1c4500ae07d8ed880370124087818d025900566e280b51001004604e829680130804023400380360bbc34680a48003005401b8ca10022328c0158bb1021a000465380c90006365c579803d01a22da2001c74d1ca2144c0d88e26800300446518ca1006e114400080030952179c2f7820d0f862bcc1dd803b00cd000e0158bb1194200dc65480151b2e2bcc1ec805100123072000c0111946114400083b10022328c01b801506e612a45a440018c5619ac0088ca31942005400083bb07d211e4579878f195a00ec5b4800306ce0dc41d58ca5084a290c1c640038022328c656800507d200ac5d8810d000617bc2f48b2b047d000e0088ca307d22bcc000801508f21e3c5b480e1195a0014027862f0cca398c314845100562ec40018e51183a15445fb8115020a1d5c14e8055195600fc38484e91949015657382cb0c120c9201fc02b17621d5c14e8015020a045400080370022328c7288c1d07d22bcc23c878f16d2038403a804f195613ac0cc89630c8a09b42268f3b068e2614657402b805600dc08984a9007d00ae6508037195200ac1eb8cac8057005402a8bf700be00ac0318af280573074650803719520054001800100a218bc332855116d201f40248b97025e04b40ab88fb0055017e02f85091955018e02280130259017e02a8bf7006e32a400a8003095a2f6c32a86b9099e127403140099942000c7d4800880ab00dc00a805f034202bc3a6805480bf017c655819f006e32a425680111946328400a8003183a144c0328af30076014404886290c5e19343488143099e0c1424e881700aa04bc0bd884d009a02fa032c3e90555017e01b8015016636242548055826204bc0268df680a300ec37c4011994200dc654801500060efc01f849d0952044c0288bb1095e402435a86970c9a00447f98b1919560ce46524051807e00dc2548113093a32841b48ca9077e000c3da8050807b000c01b8ca907be2d8c31986b30c5e1994315863701c200542358441088610f46558caf194a394c041810717ee32642a8805f183900de01b850b194d00de0008015006e2bcc650803d08821404655403f802a018a01ec015000603247d48e951bf900de7d384d300c50056001800102fe00f45b48049031e063460e8bf700ee06546508065194e03c40e086631cc63ea4579803719520c64037803f19462ec402a8369087e042c00a4037807a2da4034800319420194653818f183a06345fb819502fe03c40e086631cc63ea457986670d661a6c25c83d10a2600dc0458ca3011e1892045c08b1bb611ac2108ca4806f000c6508065194e00f45b4818f183a06345fb819502fe03c40e086631cc63ea457986610cb2135c3a69011006e2ec2034c00319420194653803d16d2063c60e818d17ee06540bf80f10382198c7318fa915e6199c359841f00d232a428983d108d6022e2218caf042a327a034c00319420194653803d16d2063c60e818d17ee06540bf80f10382198c7318fa915e6199c3598001063201bc8228ca280cb328401e8b69031e30740c68bf7032a05fc001806515e603a40454065807a2da40248001173e06a46548ca1007a2da40c68bf719460efc032842d08f232942828cab09de12ac3bf406599420da40d48ca9077e015401e8b69031e30740c68bf7032a01dc024817f00060004054806505222ebc2828c5f192232ac02081d116a21ed434c849d0c4200dc08440658006326407781c10cc61a6c5a88505195500f665080850006000401e80e701c203940718ca715e6326460e81a9038e141c6fd8ca9046a32ac23b83e9195a317c3e78ca3000a14d414082eb159602d40d287f8807b05fc000803d195202345d8806903520c647d38ca719460eec21f806480d305fc0018af30d02329c2868c1d00d21f4a046c03d195205fc0018001021a3a2c655803f15e61a04653850d183a0664045c1c100d30304331403f9f4e134c01b403d897200fc5d8806901162bcc01e803681172fdc00183d916c618bc33285511ca23072034c34f007f00fc0bf800300d212bc2568ca31956022c0c58c1d0fa6198431b808d083e10946618ca48117117401f817f00062fdc0cd810b0116107c04686350c76195c33281610fa6135c75b8c1c811700fc0bf80030116023431d86650fa60d8c416408b884e14146534069807e05fc00180bd0d3a18ec0458465011a328c653841f084a32946ed84d700d22fdc0cd874e80d311440bf80011986062c6558c1d054a01a424040bd82fe000c6fc866516321f4c5fb818b1839022e1b483bf007e000c7fa8b51074a0e847f98ca71956152405e844b194a141c6578c1d011609ec5b38c9904fe37ac64840d1802604d2033caf30006019a01bc10d008a00da00ac0f100061f4c032866716d21acc00a846a8193000420f84270f1e2da2060ce630ca632b204cc2ff1bbd024618886f8811f12ac2578cab1d1a2ec2038c071207e21d2038c5710da101be00083bd07aa328c18c8af280d30fa457940519d1632aa004c511194d000e0048ca70006144460e4009800201440018c1d03960144004806919aa0474738815f00c501a60018c1d0346) (q (ReplayFast.packedGroup 6 0x656c8000804f0b3403a804f017228cc0348a2b004e31a2027c2cd0f12011c44f80b9146601a416680b7062a013c51540b78cf626ba048c30f135d01d617880750a621adc048407580d201d478d88d080eb011c44f8313139d011e33d89af016e23441668a33008e169c2d582dd0201011e4d780b711a2273c03a8047145501d64e780b900d228cc05b82cd0f0e3e9471c80750c36185c1b182c7088e176c0dc8b3503d20bd205cc6b705e214c404840b78d6e0bc478d809081370bb462340799d72386422682d506c20d8c75f8e0701de066403c406d93b20054036406f8bde1e82036c9d900da25640098299121501b64ea89d913ae15ec6128958802b02d430983590876004c03680b506b205242fc893300de239404d8a7d01ce17dc54185250f66323c0f38fcb0406005409389fc80db02d41ac806d0c25026e0a480b506b217e43d98613097203ac254406f816a0d640a485f9206629f403981e7020d0006000806e811b000430f40798002073a03bc0010c4501d61b089ce80e301c43418a7a80e33c6c4714065a072034a005cfeb048a0c1c0f3828480132a7c00580091526003600c800c801300244748065206500260068009152601962bd8a9c802b057c05f400d9e9a183a005c0131275001e41b888500260054003888305ee176c3db8888800f003400580c9000e01942188b8a80cb034c4258013110a1bc443a807115da393c55f884703ce091c42b84d3035a040c25440078a4a001c0068885001603240328ddb0e862e2a032c0010a4a15240098015111201bc783881c8017004c00a800b1cda0c3c123400d80ca00340644065910a3ed403282670ce6079c00982fb002901960098015110a0194069868310ea3c6c72782090ff901960328c8310e901960098007002a3c6c3fe82670c9e29fa023c20905f5001e00388888017004c1578014800f004c00a8885008e21d478d87fd000e220c005885705f6395429a85d0801701940038883001603240098015008e21d403a8f1b0ffa124420180130ec6221400a86f105f6079c04d8f97103a0ca40b9874d014229da032c04710ea001c441851910a2004c00a884b1e06215c43185ff00c9001e0098015008e21d403a8f1b0ffa002c064800705f6079c0d64075808e21d4442800b0192004c00a88630bfe013c4418315048e3afc40e861710fa169c7fb40478026023400a400b80161ff4009801505ae0cdc4418e6d03ce0c1c123400d802619ec00a400b80260302000c075022e002c000800d021210c438b400b80ea002c2fd860f0002011c0f3800d00ee042475c85a717663afc0824001801a000403a800b0bf6183c2ba81bf0af601dc084870b17923c5c3e5400d82221a1c000400b80020424088800b0e7210c434387048017000403a8cb90e8d000639e810900ea17ec30787e51d7238642d3800b0a92153403c8feb1b720a34000400b822201d46e281090b12003400580bb016e02e42da86c10d16399c756830b095a2d040a0407980ea17ec3078c150a9a3e1408a407780ee1d7c71e807880ef19b403a81110e660d6475c83610b9201da08bc16f029217e43d8405b880a016c2ce411580261c7a088c075022202d430785f90ecd0446088873500ea045414c876c822b01d439a85fb18aa1dd2084c0e700e9041e05a82ba820b004c380407b8376005203cc0130e6101de03b807906761d5203ac77b00f61bf403b8075030a06ec377407b80f61c4c3bd807500f20c743ef407b820a041c18a87db00f601e408487de820f041c3de4105820a1d6a083c07700f6041a088c0130e31008e01187428217025c04e80a3062a05940b482671ab600f407e80230471041e08384e0821319dc3f341059c7a0412083c4890f550416009872c82071254248849301fa049c01940cf8af6038a066c2e105f9027e2178439013e03e2040c0810106033406782528123024448e4101856628ca07fc6171f4a2aea07ec0310a5a03f207bc08101ed03f613280f681f700cc503903081f3020c0da40f78b3e2dfc2d140f5919e0c7c5464045808a06f2079c0150cf60322078ce6d12a103b62b28c9a81d7125424981f900e503a63078c831679039e08c80e586b2183c2fc8e970325038e00980bc80e301c443d886f01c315ec06940df8d06205a06ac4d30e99034614f81d116b903264148827019204642bd868310490326415882881830c3c00a406f86c20d8c163806e8133044404c40558bee015205ecf77129502ce2db86e28163301445a403598a600d2011c525004502be1228db6814b3afc0f380a4812301a4048853f0a8e147434185bb01d6179405782e7040202cc0588d4d19e602d411380d31602153a058c2330452345405a80d30eee02c2059c2cd0166273c16288d0816702d410540af815e28cc4d782cd1cda079c2b58ad901a502be05a829b13610296023860e812301a4047c08f003225ba047c97106b225ba046cf0505f5022e74d82fa80d301a44b48a1c80df0b5475c8e191d7e381c2268199039d01a650e816f143d019e71c85cf084214da032c61509e622042c6406388f230fc269843909222e5c73a841c80a301444614015802a2034407806700c6202200ac0151012019c4074015802a2044407806510fd005640780151022321c4074067901a15ec7ac880680c71b4c03188a31005) (ReplayFast.packedGroup 6 0x6b2001c02d01060284019810f000501a61b1814a80c3004c4058133028204dc030812f00d2029409884f309ee385c004413381de04da098c0a5012a04ba034c069026e0504077c6d5000d01ae641800e80d305fc09a8137014a04c4099812f0bfe0d841b18619181a185c07782c3033201aa002c00500d1003e002800e80cb00140324067800a019a038c00500e1001e002800681eb001407a40ff800a03fa028c00500a1034e00280d2830b0014117401d800a00720c0c005042105f60028ece82f7001410d4053800a014a0bcc0050ff502c600280b082ef00146154173800a16a20b7c0051e6505ae00287a682cf00143be4163800a295a0b0c0051511057e002898882b300144dc4157800a24c20aac0051355054e00289f282a300144bc414f800a24820a6c005146d052e00289d0829300145254147800a22d20a1c0051119050600288b2827f0014489413d800a241a09dc005120104e60028926826f00144f84135800a29a2099c005157104c600287d8825f0014542412d800a2582095c00512fd047600288dc8237001447a4119800a232208bc00511f1045600289f48223001455e4109800a2932083c005139904160028a8c820700144d340fd800a29ba07bc005136503ce00288c481e300144e440ed800a2552075c005136d03a6002875c81cf00143ac40e5800a253a06fc0051185036e002889c819f001444d40bf800a22e205bc00511c502ae00288bc814b001455d408f800a224203cc00514d501ce67580dc80c300144e38ab916be0c3c4794045800a23d447985ab11f10066002894f00f202f200ac3431d8d001600c807300c2005402280bf03ce02ac002808f014a224c4ca88bf071e25ca055c015016e011405580bf0402023c0f38013000a03c447e40b781ce011405580bf03fe004c09686ed016b043c34640ab80e6018600a8060812305ac004408d8922002202ec2e70be1011602280e700e60234014805d187d023600280191066006400280131e7a006400283bb002a0d840468091058a23ba048c019000a26540b38dc4811b001404683591d7e3ae416a80010552381a00cc01901d101ce055868315de02ac21d807303ce370404840ab800a005405540918122005405b801312050246048801906b10246002830d00260014741892a810f17c460887431a7a1d0c1338f1c80c300a40484005802a001202ec491092617ac0434005819e001424884930bd6017405a881700c2021e07b8102800b005406f80b500ba001405f80cf102e049c06d80fd04ca021c3b98acb0525037e05a8bf3000b079c07380df000a0cb428a853881bf02d40f981ff019e005406dc531135a296206bcaf703ed033e02e801501ae03942bd81dd019d035e00a81e50af62cb206ac4eb001103266c9800881830e9c01b80e108ea413205ac0e5016a15ec00980bd1f92161435b898680bb005402e40b7802624a2052c061011e257204fc4bb004d003e00789ea805f06ec0c4400f801e00ba04ac5ff0c31003e00788ad06c606ec43a400f955e29ec2ff8095138205b43e3861909e638fc32885ef06920ad404f8aeb073a003a04fce4507f638fc1228e81155102562ff861913d6004c4a083631ce606dc279816b0026056c6c98f9c80c734b469384db180d016e1e483f1004d011600a80908057277c0158830806b277c2fa8013121a0d6405a80a512b500ae00a802b01be276a015cf6d005600d4134860c806b00d44ee8e0b13bd00d626680270ed2228c4ed802b06b22782015c57b13b900a673e804909a600a400981bc805300ac0148ecb09a604a473e828d031e0d5c6188bc11a3e054c079402b80560cac23c81291cfa048404f801b013500ae06a84d300c630fc0ab8e7d155a125409e812b18a6213c0168aad005500a6629801312fa00a406484d308f239f461f822b2002035c01a82190a26011474681b3207501160ab835e8053004c01440358026129c01a805b0656011202dc4a7092600d42f585e70c86016c2398c9b04422ba45e380ec80b7129c1fc40358bd6179c0098035012a04ec8094035894e17ac321801300b606f4024803501b6087457487c92095016e2f5832d00b60b8c06e821904d6412c574409181be2962046c091132901ae226808c80bf01ac608830900be170a03cc5ab101500362bb80268013030400a80c1016e00345478c15016e00244c789e5002601e449b40b7801203ac06080b5001a15ec4c68013126a02dc4f1400d801a0302080c127135903ae1ac80c1953603ac004801313ce24e40f380c114e217fc08082d71376078c3db8a988203004c17b893881d7004c17d89388183030454d40e185ce0ca41a3834904da059406e40c988e64132060c8e716be279a032c5a70b5a019205dc469004d02e61c28026816f0004004408f80260c1404780610d6e243a016c52d005a09bc176809b0e7e3bba047c08f060a018400986b71285023e2fd860f06c2023c00986b701790246103895c811f172471740758ade0382034c7fb14d1019e4e689c90b56271a02fc2611c260a5a027c51900cd011e04b809d044a0b9c194868d182205a41644027804e011c00a8968808f009c00a82cd008e2d7c01380730026023c10082991175011e013801312ae0a64484402780be273c166878b008e227c5198797004e00044b780ad0121))) (q (q (ReplayFast.packedGroup 6 0x16e007806100aa0ff402d81eb04260bd412285e105a61f1202dc05b00c501b6009813e80c7004c0ab405b9b5e018202ac005022e002476f80b680a70c1c007404f811a12a2023c07900da00145af811c8087169c2d683fb026900260b681ef009e014c04d8047001217bc03e8349069a00cc15a8bac80130154023809b000a00240d285010a12068c0c8879d008602a45aa80331ff2043418d86d9000d01562f585ed0b360692029c00500a617ac2f685e517c1014e0028053034a17bc1a68e05000a35a412285e70a820c0402a4053809e001402980091ed614240c8879d00b60d340f18a07018e065c054405b9c6e38440cb87c91321014e02780050bde04ec1a68e051e9e105c1918545001d013e00280d9032a00240d385eb0bde068422b845b069a1e847028f4f048a088c2a08054808f04ec0cf81a4802b01c40ab401183322cd2002c00502ca05a40238015009e018405681ef1f8a3b24008404f80260194027800502da014c76f811480a700140b6804f0912056c6e7831300a5013e002816d020a00ac0b08f5d06260532023c00502da05940ad81ef00c612240238061009e0b9c1a3824500b6391c0a6404f809e00140b6806309120584082804700c216ac730800f091a123c2f0815f02522b647d28e0700ca075c0f68ebe808f00140b6806309120894725804702be3c2c0324063800a05940f78e61001e018c1a382d30bda0b9c07a806900c23044565823680d314642f14063800a05b40b281ef1cc2003c122826700c2146402d807280a7053408481c11c01013e02782a7068e091412f8e61001e00140b6805300c205940ad81ef1b9e14642c98fa507f6070458588de80a7018424380fd1f5a01e2027c00502da0b841738065009e121c07e806d00f20004095404f9cc20b840328005068a0b9c169816d02b6003c02780610a320bd46e781e70ce604247588150809f0b8403282d3000a0bcc023c1ef02161daa018c1151d6204b2002ce61001e013c002834b048a099c030851903b201ca002c0050062142457d40319cc2001461c81b3009e003c0188a35091500c6030851905ce0d341228072800b013c0f78e61001e014c0028047024e076409080fb00620404034806100c604cc0848149039a2b640f080d280d307bc13386cb0f35018e0298047024e39840ec812100260014027858900d20b9c14a8a3500c501a62c4800f069a1e8412281e102e63e92023c1d9008e06dc037806906c601b2034ce61001e0e1c034406f9cc2013c007806f05ce0d34346809080df011c0e48005009e07bc3d08a35051a17b419f87250b3e018e0d58062808f06440378e61009e003c1738047069a024603082450a3201ce2c78c010381001602781ef018a03640e38353035e2bec3ce8073002e03ec1448121000901ce0188afb009e07bc730800f00de04047d38007051a073409986ba80df001434680cd05a60bdc0324005809e05bc07a8e61001e018428c800505a6178a002ce61001e018428c834d048a004c032806f0b1e3954002406f83023eb40bd4053809e07bc73085e70bde0d34346824500a6031406c8f83038e07743ce811300e603ec02a825b0c81014e2f7868d069a09142f585e7009e07bc73087a100de01cc048849300aa025c7e58052812f018c18b830080ab003c069817300aa03fa048c04f0bde07bc1a6826305c6044c0d6407386ee06a2037c5ef069a016e12f80a3161610e2027c1ef03b6047c039804f034e02440648009167619e42f385ef0ed6092c779805b07e61352027c1ef00e6064404b81c703920654027832900de069204bc34b0692097c2f7839d032a0022039c1ef013a025c06e8195024a064c039412583de027406e8195012e06cc027832903a62eda06ec091001204ec07d404f83de39840ed800f187206547c5902703660184779832905a20de406e87a103ca0ae42f48111021215b403a8173009d047e1708ded024a047c1a680fb04be04ec0d28009033a06cc1ce885f0f5d0796030816d069a17bc2f485ed05ce069400483fb1de6078c7558f11057215b4069401180221e6a0f1c34d069606cc56a41a782da069a0eec16506421f8c57d41db82da07660fa8afa83ab19d4030409f813e3f720e9c13b0349073e0ad81a680a3079c2b58050839b05440848e8f0299072e055867b01e5071605e80bb029d07060a485ab021106fe33d8106831f00640c741bd817a023c03dc07b00ca2b44055402787ca009a0dcc4c3004d06d61cb8026836315f401341ad89ae126a0d5c4d7083106a626b841a801313b400441a789de00220d2c4f10011068e205800883431044004417182e200220cfc413001106762068008832f101c004419589f200220c9c4fb001105b60b680088277125c004407d89320022023c07d008d00f6318803c815b0e9c0564065817a0394032819700c101960ce80e5032a04f40c985a700ca09146dd8ff7027506760728ad901a5066e7fb80d2832f3f8c0ab4195832a064e0c980e4832b169c5e4801883273abc0ab405d8a3a182402e418f827a018407286170bb60cda0c6cc8301a5062e014802714ce15f400741038d6e040a0c4c02f000d02be0f58f930b4e02bc81c41458026023a0a0c013029d04de00980e4826b051406940cf861e033a099c383004d04c608e812f800e303405b40a59e1a) (ReplayFast.packedGroup 6 0x64014800f01e205dc7c9803100cd00fe33d80190052005400381590372041c0518217005a003c6738fb701e200fc03081a30a0a142c6cf4033803200a4016802b022a00cc05180070372070c0468c76806700540aa82d7001e3e8408c402d805a19ec02a80150032041c0ac803300d2034c0da84d300d613dc027406b80aa0054083803300d2034c68180f08067015400a803280d3015400a839301d2006457f8f0680ab015402fc0030026019433d810701e2056435b85ff01da185c56c85a70336019a02cc003019d012e001804b02a9015e003802f83762b4401780bc80a7045c029800e80ab003c01b811901de050a01bc03716be3c6c036405383d604da026c79f000d01061fd803500c100f60d18039811a035201ac5a70b5a04d2011c00d15f900860be8e6c803300640718021003219ec00180f0804300e400c814701c6046c0c481528033008c01a81190042006478d82fb00ae003a01ac021004619ec00181548047008c17d80208047008c01081e7006a00f400781eb025d00f602b8018806b008401c8003019e00840018019004600d417b867b0bc203dc7958052806b0084011801905ee395c72a85e109720c1c00780b903f611e4048402386c2008c16280030239008e026802180720514036801300f5006601a80230032008401c80130379008603081bf0b56350c30b4019802601840018021003207043f98083029d006600980390006018400c800f037a00f47f18f1b016d00f678d81168033004c01c803500c2000c00c823d007206f4001809f010602da00cc01302e6006428e808a806b018407e81791d5e058a010c061004205e401a8003023a004c0418138806b03ac009867b027100860308039004216ac01e803501ce004c09e82f705f6395416d85e105b20154181804106fe01dc2e9867f01a100d601180390042018400187b70bfe00d202ac4a305ee177c5e64023804600aa01ec0390042018419987b70bfe004c0c2402180c2045405f803d020e008408b804b8cf6025a01ec1150006012a01cc03d0072045401d804b96be045a01dc003020e004c33d80e48073004c01d80550072012c0a7867b01ed012e02c804b001e00ec02a83871caa01940e540598076015409c804d8cf603aa025c03d15b2063201dc009007600e40a5803d02aa012c03085ab049e37442c7859115c2177c1fd84f3039e0cf2025c03b00da01260aa80111cd9011600680c280772d7c01e4039807a004c02280710072012428f82ad00750126022800f009207ac09840499cda00ea022c013008a00ea01cc013007600e4022c67b00c900e603080130076002401e8039049e063c0228049022a01f46db4049809214640354049807600f42d5824c808b018412a80d28073018408b8045007200ec08e8117002602ac16b8c83016e003c24285ff00d100ee009800902aa00f401d8b5f01e500ee0048107007a3984007803b01a601d42d68e4f03ce318c37b403b801204f417d80a3001204f40aa803b03ce19cc2aa86f7057e0d940db8afb0c9e313a01ec0e3001219ec078403b801200cc33d802c806700b4078815501da0004083402d802601940394023981a001a00fc1a30cea147c2d182b70a8a024421b8b9d0012087a00bc30700c100460f381eb00a500160ad84f30191000e002801100060b9c34680170ed6043c026801e802f00440018005002d007e173868d04ce3cec77880810592008c659803b01ad005e173868d04ce3cec040810f00b2012401982c9005a32cc3048086800703d400180171ff2001400882670102007c6ad88d3009600b40ae8a07016a00ca00fc003002e28d400882670026032c03285ed0b3e169c30b81028007005c00280110006099c3b58bf91f8a02641904017800a004413387451f720d1c1a5859508b6017c133834705da0bbc7dc874508b60d2c0408093007a05c400b80a101f1005e053801f002d00f6133834705de3ee43a2845b069600f48068ddd0346234a049c267068e0bbc1a580930e89000e1338081013617b417785a3014a0d2c04e800301270314049900d033e281a04ec2670bda167c608805f81021dac5fc82271bba0b3c02f85ed04ce168c01e809d02e10296133809b0bda167c60885a301023fe40ba812319160324001876b17f2089c02f809d83be2b7a001c0030149026e1338205054e0c840638fc5057a234c5fc85a10007102400140118022001408a80ef017d004604d8e61001e018400985ab04f60ccc0328e391f4a1edc2ed85ff05ea00ac0b5861b06c20d8c0e88447058e004204dc153000a03bc0a3409780260192048c1a3085d020e17d82f70bb60c0c13e87b706c2045203ec1e703d615ac0074037802600da03ccc1b001d01ce05e807180e202aa037c02b02c200d65af80b68013002402a8015006a2d7c0888edf02c100d608a8edf0069011e5af8148806f3c6c05e40258106069200ac06f002a004c0078055004a3c6c5af80bc8063062c7c980af0b5a034a012c005001e00940f7800900aa04fc0a981eb006200a40038047025a00dc72780d2808f00ac0dc8c0a806f02cc01b80e08063003c02a81eb000a00940048047090e0be43668533018200c2038cb5f027d01be02a811516be044202dc2c50362175200ac05b0012004c0028edf0029016e004805b02820154031cf1b001d)) (q (ReplayFast.packedGroup 5 0x7c3a88061205216ac7b082fa800f3ec470080411dc100160008119000a036c09f8009000e0182004c0010232001406d8153003200ac08a85ff027e3e346d784f30012032412e8154800f0024024400582a6045409f802b02ce02240bf800300321d8c45180bb08560fec002808d092a3ec45de8016800b000c17d818703ce056c18381a51f620182000c019000a023400a8c3f0016000405d800f023500060088003000e0064002808d187e002c0e287f3029219ec00080f702a2017402280d28017006c00380150286051c162800b154d006e0038003003200140468c3f00ae02ac08d867b000203cc06f805d0046034a003c015000e045a00ac019000a023400d800308ce15040018521003200140468015003701fc0124015803204845de80028023001400c808d095231dc280801b0191001e02b80be800b00140088b5f000d002e00185a70b56002c03040078006058408880070291004600180b70fe6045c003c48909ee17fc30a84dd1bae169c1fd81d4800b000c6418005003202dc001802901a606d427284b90386045a002c005000e0024007c057028d001e001800d000e079c2b5830701a63e54030400d803200a4001800d0319001e162828b1b7a02142318438800b001408b8005020e000c0728e6d03ce15ac00881730039001676f806e800700140018edf000e003c05b4007812e00bc001c019011a30fc0014005801e00ec08b4003800e000c009800f000a02aa007c037001d0016002800f02361fcc0d881330d51001e0098031000e0054002800f0156071402d80bc800f00c400a80050066001c02387f2800f003c010800f02660054003802d036202ec6de80b70372009a019c005001e03cc07b817702663422018c065037e0014007867b01ee05dc0788133192a02ec03085cf008610a200ac04b00260464031813e800b00140188014800b025c0024031800a00be001867b020e3b7c0ac4015800a00640098065002a000c007803d007201841fd8e390cf6019a00ac0190a02004c0278015000a000c00784f300ca02c40198019005206c417c81e7005e091414982bf006100ce01580db022a137c0aa4031809a0162017c00500060054032802f00b23acc083809502b100be06d8eb302a900160098015003200a40168007006200bc0a180ab023202dc0dc82f7030634ec0e180048063045c017c063000e0054047813f005e02aa00ac0150062004c0394031812e005601f80150062014c7364031802a00fc03c80b70bfe00c403087b7023500c600a803f00f202dc2ff811b1cda185c2d385ad006a034c0d18ff71d1e014200ac03f002a03cc00a81070066) (ReplayFast.packedGroup 0 0x5f0026000408a8001000a052c0a9800d0232000c09f802b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26446 : (runProg 6 (evenMask 217) (s26446,get4 s26446 0) p26446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h58 h61 h64 h74 h76 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4784 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),(R Z5669 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,Z7347,Z1894,Z1894⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4898 u76 76) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5809 u107 107) u124 124),Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z7538 u31 31),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3522⟩,⟨⟨(R u71 Z367 71),(R Z5325 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u74 Z1328 74),(R Z6830 u31 31),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7706 u98 98),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z4191⟩,⟨⟨Z654,(R Z5472 u127 127),Z654,Z654⟩,⟨Z1723,(R (R Z6992 u28 28) u31 31),Z1723,Z1723⟩,⟨Z2683,(R Z7799 u98 98),Z2683,Z2683⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4816 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),Z5698,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z7418,Z1925,Z1925⟩,Z3319⟩,⟨⟨Z292,(R Z5019 u124 124),Z292,Z292⟩,⟨(R u7 Z1135 7),(R Z5854 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R Z7589 u28 28) u98 98),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨(R u74 Z473 74),(R Z5371 u124 124),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1384,(R Z6856 u98 98),Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R (R Z7738 u28 28) u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4292⟩,⟨⟨(R u71 Z733 71),(R Z5504 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z7032 u116 116),Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7828 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4844 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5741 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7456 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R Z5219 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,Z6719,Z1184,Z1184⟩,⟨Z2250,Z7620,Z2250,Z2250⟩,Z3821⟩,⟨⟨Z515,(R Z5406 u124 124),Z515,Z515⟩,⟨Z1485,Z6875,Z1485,Z1485⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7757 u28 28) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4362 u124 124)⟩,⟨⟨(R Z780 u48 48),(R Z5575 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1821,(R (R Z7248 u28 28) u31 31),Z1821,Z1821⟩,(R (R Z2875 u120 120) u127 127),Z4676⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4873 u76 76) u107 107) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1053,(R Z5777 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R Z7492 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3470⟩,⟨⟨(R u7 Z335 7),(R Z5279 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z6773,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7672,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4026 u76 76)⟩,⟨⟨Z621,(R (R Z5441 u96 96) u124 124),Z621,Z621⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z6949 u28 28),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2659,(R Z7779 u31 31),Z2659,Z2659⟩,(R Z4422 u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z7272,Z1837,Z1837⟩,(R u57 Z2947 57),(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4793 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5674 u107 107),Z908,Z908⟩,⟨Z1903,(R Z7356 u28 28),Z1903,Z1903⟩,(R u121 Z3059 121)⟩,⟨⟨Z267,(R (R (R Z4903 u76 76) u124 124) u127 127),Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5814 u107 107) u120 120) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),Z7553,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547⟩,⟨⟨Z386,(R Z5340 u96 96),Z386,Z386⟩,⟨Z1361,(R Z6841 u28 28),Z1361,Z1361⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7720,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z4224⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z5479 u107 107) u124 124),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1730,(R (R Z6999 u28 28) u116 116),Z1730,Z1730⟩,⟨Z2719,(R (R Z7806 u98 98) u116 116),Z2719,Z2719⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4824 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5702 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7438,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3351⟩,⟨⟨Z296,(R Z5033 u120 120),Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5858 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7593 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3670⟩,⟨⟨(R u74 Z485 74),(R Z5381 u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1391,(R (R Z6861 u98 98) u116 116),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R (R Z7743 u28 28) u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u71 Z742 71),(R (R Z5518 u96 96) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1792,Z7196,Z1792,Z1792⟩,⟨Z2826,(R Z7838 u116 116),Z2826,Z2826⟩,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4848 u76 76) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,(R Z5748 u124 124),Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R Z7462 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R (R Z5245 u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z6725,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2257,(R Z7634 u31 31),Z2257,Z2257⟩,Z3854⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5413 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6881 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2613,(R (R Z7764 u28 28) u116 116),Z2613,Z2613⟩,(R Z4372 u96 96)⟩,⟨⟨(R u112 Z799 112),(R (R Z5584 u120 120) u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1825,(R Z7254 u28 28),Z1825,Z1825⟩,Z2885,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4878 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1060,(R Z5784 u124 124),Z1060,Z1060⟩,⟨Z2042,Z7506,Z2042,Z2042⟩,Z3488⟩,⟨⟨(R u7 Z339 7),(R Z5291 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z6791 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z7676 u116 116),Z2339,Z2339⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z631,Z5448,Z631,Z631⟩,⟨(R u1 Z1663 1),(R Z6961 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R Z7784 u31 31),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z873,(R Z5638 u96 96),Z873,Z873⟩,⟨Z1851,Z7280,Z1851,Z1851⟩,(R u121 Z2957 121),(R (R Z4732 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4798 u76 76) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5678 u107 107) u124 124),Z917,Z917⟩,⟨Z1911,(R Z7371 u98 98),Z1911,Z1911⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z271,(R Z4950 u124 124),Z271,Z271⟩,⟨Z1114,(R Z5826 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z7568 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3633⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5349 u96 96) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z6845 u28 28),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7728 u116 116),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,(R Z4243 u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5486 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1738,(R (R Z7007 u31 31) u116 116),Z1738,Z1738⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7817 u98 98) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R (R Z5706 u120 120) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z7444 u28 28) u31 31),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R Z5049 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5864 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R Z7598 u31 31),Z2204,Z2204⟩,Z3692⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z5388 u107 107) u124 124),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6866,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2560,(R Z7748 u28 28),Z2560,Z2560⟩,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5531 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z7217 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2832,(R Z7848 u116 116),Z2832,Z2832⟩,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5756 u107 107),Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z7474,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3427⟩,⟨⟨(R u71 Z327 71),(R Z5256 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6756 u98 98),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2267 u48 48),(R Z7646 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3984 u76 76)⟩,⟨⟨Z551,Z5425,Z551,Z551⟩,⟨Z1590,Z6906,Z1590,Z1590⟩,⟨Z2632,(R (R Z7770 u31 31) u98 98),Z2632,Z2632⟩,Z4408⟩,⟨⟨(R u1 Z817 1),(R (R Z5606 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z7260 u31 31),Z1829,Z1829⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4890 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1070,(R (R Z5794 u107 107) u124 124),Z1070,Z1070⟩,⟨(R Z2056 u48 48),Z7516,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3500⟩,⟨⟨(R u7 Z343 7),(R Z5305 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z6800,Z1288,Z1288⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7693 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z641,(R Z5453 u127 127),Z641,Z641⟩,⟨(R u65 Z1698 65),(R Z6973 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z7789 u31 31) u116 116),Z2668,Z2668⟩,(R Z4452 u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z5648 u96 96) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1866 u98 98),(R Z7288 u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4808 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),Z5694,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1921,(R Z7393 u116 116),Z1921,Z1921⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z288,(R Z4976 u120 120),Z288,Z288⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5833 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7578 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3644⟩,⟨⟨(R u65 Z428 65),Z5358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z6850 u31 31),Z1373,Z1373⟩,⟨(R u57 Z2512 57),(R (R Z7734 u28 28) u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4263 u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z5498 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1776,Z7022,Z1776,Z1776⟩,⟨Z2761,Z7823,Z2761,Z2761⟩,Z4571⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4837 u76 76) u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R (R Z5724 u107 107) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7450 u28 28),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3375⟩,⟨⟨(R u7 Z309 7),(R (R Z5056 u124 124) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5869 u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z7606 u98 98),Z2242,Z2242⟩,Z3732⟩,⟨⟨Z493,(R Z5395 u124 124),Z493,Z493⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z6871,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7753 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4347⟩,⟨⟨Z761,(R (R Z5557 u107 107) u124 124),Z761,Z761⟩,⟨(R Z1817 u107 107),Z7232,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2864,Z4632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4867 u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R Z5760 u107 107) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z7478,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z5268 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),Z6760,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R (R Z7658 u31 31) u116 116),Z2306,Z2306⟩,(R Z4008 u76 76)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z5433 u96 96),(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6915 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2655,(R (R Z7775 u31 31) u98 98),Z2655,Z2655⟩,(R Z4413 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5615 u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z7265 u98 98),Z1833,Z1833⟩,(R u57 Z2940 57),(R Z4713 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4894 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R Z5804 u107 107) u120 120),Z1075,Z1075⟩,⟨(R u112 Z2067 112),(R Z7533 u31 31),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3506⟩,⟨⟨(R u71 Z363 71),(R (R Z5312 u124 124) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z6818,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u112 Z2429 112),(R Z7699 u31 31),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4104⟩,⟨⟨Z649,(R Z5462 u124 124),Z649,Z649⟩,⟨(R u65 Z1704 65),(R Z6983 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R (R Z7794 u31 31) u116 116),Z2674,Z2674⟩,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z897,(R Z5661 u124 124),Z897,Z897⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7323 u31 31),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u57 Z3021 57),(R Z4778 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4787 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5670 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,(R Z7351 u116 116),Z1899,Z1899⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4899 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5810 u107 107) u127 127),Z1088,Z1088⟩,⟨Z2083,(R Z7540 u98 98),Z2083,Z2083⟩,Z3524⟩,⟨⟨(R u71 Z368 71),(R Z5326 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6833,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u112 Z2487 112),Z7712,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4192⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5475 u107 107),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1724,(R (R Z6993 u28 28) u98 98),Z1724,Z1724⟩,⟨(R Z2689 u20 20),(R Z7800 u98 98),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4817 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5699 u120 120),Z958,Z958⟩,⟨Z1928,Z7423,Z1928,Z1928⟩,Z3321⟩,⟨⟨Z293,(R Z5023 u107 107),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5855 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z7590 u28 28),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3661⟩,⟨⟨(R u74 Z476 74),(R Z5373 u107 107),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1388,(R Z6857 u98 98),Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4295⟩,⟨⟨(R u71 Z736 71),(R (R Z5506 u120 120) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z7182,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7830 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4845 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5744 u120 120),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),(R (R Z7459 u31 31) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3384⟩,⟨⟨(R u71 Z319 71),(R Z5220 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z6720,Z1191,Z1191⟩,⟨Z2251,(R Z7621 u116 116),Z2251,Z2251⟩,Z3823⟩,⟨⟨Z518,(R Z5407 u127 127),Z518,Z518⟩,⟨Z1487,(R Z6876 u116 116),Z1487,Z1487⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7758 u28 28),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,(R Z4364 u124 124)⟩,⟨⟨(R Z782 u48 48),(R Z5578 u120 120),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1822,(R (R Z7249 u28 28) u98 98),Z1822,Z1822⟩,(R (R Z2876 u120 120) u127 127),Z4680⟩⟩,⟨⟨⟨Z163,(R (R (R Z4874 u76 76) u107 107) u124 124),Z163,Z163⟩,⟨Z1054,(R Z5780 u120 120),Z1054,Z1054⟩,⟨Z2030,Z7495,Z2030,Z2030⟩,Z3471⟩,⟨⟨(R u7 Z336 7),(R (R Z5283 u107 107) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z6783 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,Z7673,Z2332,Z2332⟩,(R Z4028 u76 76)⟩,⟨⟨Z625,(R (R Z5442 u96 96) u127 127),Z625,Z625⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z6950 u31 31),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),(R (R Z7780 u31 31) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4428 u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5626 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z7273,Z1838,Z1838⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4726 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4795 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5675 u107 107),Z909,Z909⟩,⟨Z1905,(R Z7358 u28 28),Z1905,Z1905⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z268,(R Z4934 u120 120),Z268,Z268⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5815 u107 107) u120 120) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2097 57),Z7554,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R Z5342 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z6842 u28 28),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7721 u116 116),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z4231⟩,⟨⟨(R u74 Z679 74),(R (R Z5480 u107 107) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1734,(R (R Z7001 u31 31) u98 98),Z1734,Z1734⟩,⟨Z2735,(R Z7808 u98 98),Z2735,Z2735⟩,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4825 u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z5703 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7439,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3352⟩,⟨⟨Z297,(R Z5044 u120 120),Z297,Z297⟩,⟨(R u71 Z1158 71),(R (R Z5860 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z7594 u28 28),Z2194,Z2194⟩,Z3689⟩,⟨⟨(R u74 Z486 74),(R Z5384 u107 107),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1392,Z6863,Z1392,Z1392⟩,⟨(R u121 Z2550 121),(R (R Z7744 u28 28) u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z5519 u96 96) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,Z7203,Z1794,Z1794⟩,⟨Z2827,(R Z7844 u116 116),Z2827,Z2827⟩,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4857 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z5750 u120 120) u124 124),Z1028,Z1028⟩,⟨(R u7 Z1996 7),(R (R Z7466 u98 98) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R Z5249 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z6726,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z7637,Z2258,Z2258⟩,Z3866⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5415 u120 120) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6883 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2619,(R (R Z7766 u28 28) u116 116),Z2619,Z2619⟩,Z4400⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5585 u120 120) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1826,(R (R Z7255 u28 28) u116 116),Z1826,Z1826⟩,Z2888,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4880 u76 76) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1062,(R (R Z5786 u120 120) u124 124),Z1062,Z1062⟩,⟨(R Z2052 u48 48),(R Z7510 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3489⟩,⟨⟨(R u7 Z340 7),Z5298,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z6794,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7677,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z4040 u76 76) u120 120)⟩,⟨⟨Z632,Z5449,Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z6962 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R (R Z7785 u31 31) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4440 u96 96)⟩,⟨⟨Z882,(R (R Z5641 u96 96) u124 124),Z882,Z882⟩,⟨Z1853,(R Z7281 u116 116),Z1853,Z1853⟩,(R u121 Z2961 121),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4803 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5679 u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z7377,Z1914,Z1914⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z285,Z4960,Z285,Z285⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5827 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7569 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3635⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5350 u96 96) u124 124),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1368,(R (R Z6846 u28 28) u116 116),Z1368,Z1368⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7729,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,(R Z4247 u124 124)⟩,⟨⟨Z705,Z5494,Z705,Z705⟩,⟨Z1765,(R Z7010 u98 98),Z1765,Z1765⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7818,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4832 u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),(R (R Z5707 u124 124) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7445 u28 28) u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3359⟩,⟨⟨(R u7 Z305 7),(R Z5052 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5866 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z7599 u31 31),Z2207,Z2207⟩,Z3696⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R Z5389 u107 107) u127 127),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1447,(R Z6867 u116 116),Z1447,Z1447⟩,⟨Z2563,(R Z7749 u28 28),Z2563,Z2563⟩,Z4315⟩,⟨⟨(R u71 Z751 71),(R Z5540 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R Z7218 u31 31),Z1814,Z1814⟩,⟨Z2836,(R Z7849 u116 116),Z2836,Z2836⟩,(R (R Z4620 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5757 u107 107),Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z7475,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3428⟩,⟨⟨(R u71 Z328 71),(R Z5257 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z6757,Z1235,Z1235⟩,⟨(R u112 Z2279 112),(R (R Z7652 u31 31) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3988 u76 76)⟩,⟨⟨Z553,(R Z5428 u120 120),Z553,Z553⟩,⟨Z1591,(R Z6909 u98 98),Z1591,Z1591⟩,⟨(R Z2634 u179 179),(R (R Z7771 u31 31) u98 98),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4409 u120 120)⟩,⟨⟨(R u1 Z819 1),(R (R Z5608 u96 96) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1830,(R Z7261 u31 31),Z1830,Z1830⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4704 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z4891 u76 76) u120 120),Z194,Z194⟩,⟨Z1072,(R (R Z5795 u107 107) u127 127),Z1072,Z1072⟩,⟨Z2057,(R Z7520 u116 116),Z2057,Z2057⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R Z5308 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R Z6808 u28 28),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,⟨Z2401,(R Z7696 u28 28),Z2401,Z2401⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z644,Z5458,Z644,Z644⟩,⟨(R u65 Z1700 65),Z6975,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z7791 u31 31),Z2669,Z2669⟩,(R Z4456 u96 96)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1867 u98 98) u116 116),Z7301,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z3018,(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4810 u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5695 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1922,Z7405,Z1922,Z1922⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z289,(R Z4977 u124 124),Z289,Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5835 u120 120) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2131 u107 107),Z7582,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3645⟩,⟨⟨(R u65 Z430 65),(R Z5360 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,(R Z6851 u31 31),Z1374,Z1374⟩,⟨(R u57 Z2518 57),(R (R Z7735 u28 28) u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4264 u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5500 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1777,Z7023,Z1777,Z1777⟩,⟨Z2764,Z7824,Z2764,Z2764⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4839 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5730 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R (R Z7451 u28 28) u116 116),Z1977,Z1977⟩,Z3376⟩,⟨⟨(R u7 Z310 7),Z5196,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R (R Z5871 u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z7612,Z2244,Z2244⟩,Z3756⟩,⟨⟨Z496,(R Z5396 u127 127),Z496,Z496⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z6872 u116 116),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7754 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4356⟩,⟨⟨Z770,(R Z5564 u124 124),Z770,Z770⟩,⟨Z1818,(R Z7239 u31 31),Z1818,Z1818⟩,(R (R Z2872 u120 120) u127 127),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z5766 u124 124),Z1048,Z1048⟩,⟨(R u71 Z2019 71),Z7482,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3445⟩,⟨⟨(R u71 Z332 71),(R Z5274 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R Z6762 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R Z7659 u31 31),Z2310,Z2310⟩,(R Z4010 u76 76)⟩,⟨⟨Z599,(R (R Z5434 u96 96) u107 107),Z599,Z599⟩,⟨(R (R Z1603 u96 96) u127 127),Z6920,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2656,(R Z7776 u31 31),Z2656,Z2656⟩,(R Z4415 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5619 u96 96) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R Z7266 u98 98),Z1834,Z1834⟩,(R u57 Z2941 57),(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4895 u76 76) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5805 u107 107) u124 124),Z1076,Z1076⟩,⟨Z2069,(R Z7534 u31 31),Z2069,Z2069⟩,Z3517⟩,⟨⟨(R u71 Z364 71),(R Z5318 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z6819 u28 28),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 Z2431 112),(R Z7701 u31 31),(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R Z4112 u120 120)⟩,⟨⟨Z650,(R Z5464 u107 107),Z650,Z650⟩,⟨(R Z1706 u98 98),Z6986,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2677,(R (R Z7796 u31 31) u116 116),Z2677,Z2677⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z899,(R Z5663 u107 107),Z899,Z899⟩,⟨Z1871,Z7326,Z1871,Z1871⟩,(R u57 Z3022 57),(R (R Z4781 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4789 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5671 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1900,Z7352,Z1900,Z1900⟩,(R u57 Z3033 57)⟩,⟨⟨Z247,(R (R (R Z4901 u76 76) u120 120) u124 124),Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5812 u107 107) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z7546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3545⟩,⟨⟨(R u71 Z369 71),(R Z5337 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R (R Z6839 u28 28) u31 31),Z1341,Z1341⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7717,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z4195⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5476 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1726,(R Z6995 u28 28),Z1726,Z1726⟩,⟨(R Z2690 u20 20),(R (R Z7801 u98 98) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4820 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5700 u124 124),Z969,Z969⟩,⟨Z1931,Z7428,Z1931,Z1931⟩,Z3326⟩,⟨⟨Z294,(R (R Z5026 u107 107) u120 120),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5856 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z7591 u28 28),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3663⟩,⟨⟨(R u74 Z483 74),Z5376,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1389,(R Z6858 u98 98),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R (R Z7740 u28 28) u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4296⟩,⟨⟨(R u71 Z739 71),(R (R Z5507 u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1789,(R Z7192 u28 28),Z1789,Z1789⟩,⟨(R Z2771 u125 125),(R Z7832 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4612 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4846 u76 76) u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,(R Z5745 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z7460 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385⟩,⟨⟨(R u71 Z320 71),(R Z5233 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z6722 u31 31),Z1197,Z1197⟩,⟨Z2252,Z7622,Z2252,Z2252⟩,Z3824⟩,⟨⟨Z519,(R Z5409 u120 120),Z519,Z519⟩,⟨Z1490,Z6878,Z1490,Z1490⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z7761 u28 28) u116 116),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,(R Z4366 u127 127)⟩,⟨⟨(R Z783 u48 48),(R Z5579 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1823,(R Z7251 u28 28),Z1823,Z1823⟩,(R Z2877 u127 127),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1056,(R Z5781 u124 124),Z1056,Z1056⟩,⟨Z2033,(R Z7502 u28 28),Z2033,Z2033⟩,Z3472⟩,⟨⟨(R u7 Z337 7),(R (R Z5284 u107 107) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z6784 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z7674,Z2334,Z2334⟩,(R Z4030 u76 76)⟩,⟨⟨Z628,Z5444,Z628,Z628⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6953,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),(R Z7782 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4432 u96 96)⟩,⟨⟨Z859,(R (R Z5629 u96 96) u120 120),Z859,Z859⟩,⟨(R Z1839 u164 164),Z7278,(R Z1839 u164 164),(R Z1839 u164 164)⟩,(R u121 Z2955 121),(R (R Z4727 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4796 u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R Z5676 u107 107),Z910,Z910⟩,⟨Z1908,(R (R Z7362 u31 31) u98 98),Z1908,Z1908⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z269,(R Z4935 u124 124),Z269,Z269⟩,⟨Z1105,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z7555 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3613⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5343 u96 96) u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z6843 u28 28),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u112 Z2498 112),Z7722,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z4240⟩,⟨⟨(R u74 Z683 74),Z5482,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1735,(R Z7003 u31 31),Z1735,Z1735⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7810 u98 98) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z5704 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,(R Z7442 u116 116),Z1954,Z1954⟩,Z3353⟩,⟨⟨Z298,(R Z5045 u124 124),Z298,Z298⟩,⟨(R u71 Z1161 71),(R (R Z5861 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R Z7595 u28 28) u116 116),Z2196,Z2196⟩,Z3690⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5386 u107 107),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1393,Z6864,Z1393,Z1393⟩,⟨(R u121 Z2551 121),(R (R Z7745 u28 28) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4307 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5520 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,Z7204,Z1797,Z1797⟩,⟨Z2830,Z7845,Z2830,Z2830⟩,(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4859 u76 76) u107 107),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1030,(R (R Z5752 u124 124) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1997 7),Z7468,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),Z5250,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z6754 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2262,(R Z7641 u116 116),Z2262,Z2262⟩,Z3868⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5416 u120 120) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6903,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2620,(R (R Z7768 u28 28) u116 116),Z2620,Z2620⟩,Z4403⟩,⟨⟨Z811,(R (R Z5586 u124 124) u127 127),Z811,Z811⟩,⟨Z1827,(R Z7258 u31 31),Z1827,Z1827⟩,Z2897,Z4696⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4881 u76 76) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1064,(R (R Z5787 u120 120) u127 127),Z1064,Z1064⟩,⟨Z2053,(R Z7512 u28 28),Z2053,Z2053⟩,Z3491⟩,⟨⟨(R u7 Z341 7),(R Z5301 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z6795,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7688 u28 28) u31 31),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z635,(R Z5451 u120 120),Z635,Z635⟩,⟨(R u1 Z1669 1),Z6965,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2665,(R Z7786 u31 31),Z2665,Z2665⟩,(R Z4447 u96 96)⟩,⟨⟨Z884,(R (R Z5644 u96 96) u120 120),Z884,Z884⟩,⟨Z1862,Z7282,Z1862,Z1862⟩,(R u121 Z2962 121),(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4804 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5685 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z7383,Z1919,Z1919⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z286,(R Z4963 u120 120),Z286,Z286⟩,⟨(R Z1125 u118 118),(R Z5829 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),Z7572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3641⟩,⟨⟨(R u65 Z424 65),Z5353,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R (R Z6848 u31 31) u98 98),Z1370,Z1370⟩,⟨Z2507,(R Z7732 u116 116),Z2507,Z2507⟩,(R Z4248 u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5496 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z7012 u98 98),Z1771,Z1771⟩,⟨Z2757,Z7819,Z2757,Z2757⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4834 u76 76) u96 96),Z35,Z35⟩,⟨(R u84 Z1008 84),(R Z5715 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7447 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R (R Z5054 u120 120) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5867 u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u171 171),(R Z7601 u31 31),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3725⟩,⟨⟨(R u74 Z491 74),Z5391,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1464,Z6869,Z1464,Z1464⟩,⟨Z2576,(R Z7750 u28 28),Z2576,Z2576⟩,(R Z4319 u96 96)⟩,⟨⟨Z754,(R Z5542 u107 107),Z754,Z754⟩,⟨(R Z1815 u107 107),Z7221,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2848,(R Z7851 u116 116),Z2848,Z2848⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4865 u76 76) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5758 u107 107) u120 120),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z7476,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3430⟩,⟨⟨(R u71 Z329 71),(R Z5259 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z6758,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7654 u31 31),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨Z555,(R Z5429 u124 124),Z555,Z555⟩,⟨(R Z1600 u96 96),Z6911,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2651,(R (R Z7772 u31 31) u98 98),Z2651,Z2651⟩,(R Z4411 u120 120)⟩,⟨⟨(R u1 Z821 1),(R Z5611 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,(R Z7262 u31 31),Z1831,Z1831⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4892 u76 76) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z5802 u107 107),Z1073,Z1073⟩,⟨(R u112 Z2058 112),(R (R Z7522 u28 28) u31 31),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3503⟩,⟨⟨(R u71 Z361 71),(R (R Z5310 u120 120) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6809 u31 31),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2412,(R (R Z7697 u31 31) u98 98),Z2412,Z2412⟩,(R Z4072 u96 96)⟩,⟨⟨Z646,Z5459,Z646,Z646⟩,⟨(R u65 Z1701 65),Z6976,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R (R Z7792 u31 31) u116 116),Z2671,Z2671⟩,(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1868 u98 98) u116 116),Z7314,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u57 Z3019 57),(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4811 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z5696 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R Z7413 u28 28),Z1923,Z1923⟩,Z3317⟩,⟨⟨Z290,(R (R Z4989 u96 96) u124 124),Z290,Z290⟩,⟨Z1129,(R (R Z5836 u120 120) u127 127),Z1129,Z1129⟩,⟨Z2136,Z7587,Z2136,Z2136⟩,Z3647⟩,⟨⟨(R u65 Z431 65),(R Z5361 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z6852 u31 31),Z1377,Z1377⟩,⟨(R u121 Z2535 121),(R (R Z7736 u28 28) u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4284⟩,⟨⟨(R u7 Z720 7),(R Z5501 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z7024,Z1779,Z1779⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7825 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4840 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5738,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z7453 u31 31) u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3378⟩,⟨⟨(R u7 Z315 7),(R Z5206 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z7618,Z2245,Z2245⟩,Z3795⟩,⟨⟨Z503,Z5403,Z503,Z503⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6873,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7755 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4359 u120 120)⟩,⟨⟨Z772,Z5572,Z772,Z772⟩,⟨Z1819,Z7242,Z1819,Z1819⟩,(R (R Z2873 u120 120) u127 127),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5774,Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z7484 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3446⟩,⟨⟨(R u71 Z333 71),(R Z5275 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R Z6770 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7661 u98 98),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z609,(R Z5437 u96 96),Z609,Z609⟩,⟨(R (R Z1604 u96 96) u127 127),Z6926,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2657,(R Z7777 u31 31),Z2657,Z2657⟩,(R Z4416 u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5622 u96 96) u107 107) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z7267 u98 98),Z1835,Z1835⟩,(R u57 Z2945 57),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4896 u76 76) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5806 u107 107) u127 127),Z1077,Z1077⟩,⟨(R u112 Z2071 112),(R Z7535 u31 31),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3519⟩,⟨⟨(R u71 Z365 71),Z5321,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u74 Z1317 74),(R Z6820 u31 31),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7703 u31 31) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4115 u124 124)⟩,⟨⟨Z651,Z5468,Z651,Z651⟩,⟨Z1713,(R Z6990 u116 116),Z1713,Z1713⟩,⟨Z2678,(R Z7797 u98 98),Z2678,Z2678⟩,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u84 Z901 84),Z5666,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z7337,Z1879,Z1879⟩,(R u57 Z3029 57),(R (R Z4782 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4790 u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5672 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,(R (R Z7354 u28 28) u98 98),Z1902,Z1902⟩,(R u57 Z3034 57)⟩,⟨⟨Z265,(R (R (R Z4902 u76 76) u120 120) u127 127),Z265,Z265⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5813 u107 107) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z7552,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3546⟩,⟨⟨(R u71 Z370 71),(R Z5338 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z6840 u28 28) u98 98),Z1355,Z1355⟩,⟨(R u112 Z2489 112),Z7718,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z4204 u96 96)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z5478 u107 107) u120 120),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1729,(R Z6996 u28 28),Z1729,Z1729⟩,⟨(R Z2692 u20 20),(R Z7804 u98 98),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4505 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4823 u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z5701 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,(R Z7435 u31 31),Z1937,Z1937⟩,Z3327⟩,⟨⟨Z295,(R (R Z5027 u107 107) u124 124),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5857 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2166 74),(R Z7592 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3665⟩,⟨⟨(R u74 Z484 74),(R Z5380 u124 124),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1390,(R Z6859 u98 98),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R (R Z7742 u28 28) u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4301 u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z5508 u124 124) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z7193 u31 31),Z1791,Z1791⟩,⟨Z2825,Z7833,Z2825,Z2825⟩,(R (R Z4613 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4847 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5746 u127 127),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z7461 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3386⟩,⟨⟨(R u71 Z321 71),(R (R Z5244 u96 96) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z6723 u98 98),Z1202,Z1202⟩,⟨Z2256,(R Z7633 u28 28),Z2256,Z2256⟩,Z3825⟩,⟨⟨(R Z540 u76 76),(R Z5410 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6879 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7763 u28 28),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u112 Z788 112),(R Z5582 u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1824,(R Z7253 u28 28),Z1824,Z1824⟩,Z2884,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4877 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,(R Z5782 u127 127),Z1058,Z1058⟩,⟨Z2036,(R Z7503 u31 31),Z2036,Z2036⟩,Z3475⟩,⟨⟨(R u7 Z338 7),(R Z5290 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),Z6787,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z7675,Z2336,Z2336⟩,(R Z4036 u76 76)⟩,⟨⟨Z629,(R Z5445 u107 107),Z629,Z629⟩,⟨Z1659,(R Z6957 u116 116),Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R Z7783 u31 31),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨Z864,(R (R Z5630 u96 96) u124 124),Z864,Z864⟩,⟨Z1849,Z7279,Z1849,Z1849⟩,(R u121 Z2956 121),(R (R Z4731 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4797 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5677 u107 107) u120 120),Z915,Z915⟩,⟨Z1909,(R Z7364 u31 31),Z1909,Z1909⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z270,(R Z4949 u120 120),Z270,Z270⟩,⟨Z1108,(R Z5825 u120 120),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z7556,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3632⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5346 u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z6844 u28 28),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7723,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,(R Z4241 u120 120)⟩,⟨⟨(R u74 Z689 74),(R Z5485 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1736,(R Z7005 u31 31),Z1736,Z1736⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7813 u98 98) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4828 u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R (R Z5705 u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z7443,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),(R Z5048 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z5862 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z7596 u28 28),Z2198,Z2198⟩,Z3691⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5387 u107 107) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u84 Z1422 84),Z6865,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2556,(R (R (R Z7746 u28 28) u98 98) u116 116),Z2556,Z2556⟩,(R Z4308 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5530 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1803,Z7209,Z1803,Z1803⟩,⟨Z2831,(R Z7846 u116 116),Z2831,Z2831⟩,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5755 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z7469,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3425⟩,⟨⟨(R u71 Z326 71),(R Z5255 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),(R Z6755 u31 31),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2264 u48 48),Z7642,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3966 u124 124)⟩,⟨⟨(R Z545 u107 107),(R (R Z5417 u124 124) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1499 u125 125),Z6905,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2623,(R (R Z7769 u31 31) u98 98),Z2623,Z2623⟩,Z4404⟩,⟨⟨(R u1 Z814 1),(R (R Z5596 u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z7259 u31 31),Z1828,Z1828⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4889 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1067,(R (R Z5788 u124 124) u127 127),Z1067,Z1067⟩,⟨(R Z2055 u48 48),(R Z7513 u31 31),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R Z5302 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z6797 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7691 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z637,(R Z5452 u124 124),Z637,Z637⟩,⟨(R u1 Z1672 1),(R Z6972 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,(R Z7787 u31 31),Z2667,Z2667⟩,(R Z4448 u96 96)⟩,⟨⟨(R Z885 u20 20),(R (R Z5645 u96 96) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7285 u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u121 Z2963 121),(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4807 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z944 84),Z5693,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1920,(R Z7386 u116 116),Z1920,Z1920⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z287,(R Z4964 u124 124),Z287,Z287⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5830 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7577,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3642⟩,⟨⟨(R u65 Z427 65),(R Z5354 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z6849 u31 31),Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R (R (R Z7733 u28 28) u31 31) u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5497 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z7016,Z1773,Z1773⟩,⟨Z2758,(R Z7821 u116 116),Z2758,Z2758⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R (R Z5723 u107 107) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7449 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u7 Z308 7),(R (R Z5055 u120 120) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z5868 u124 124) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u171 171),(R (R Z7603 u31 31) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3729⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z5394 u120 120),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6870,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7752 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4334 u107 107)⟩,⟨⟨Z758,(R Z5549 u124 124),Z758,Z758⟩,⟨(R Z1816 u107 107),Z7227,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2863,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4866 u76 76) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R Z5759 u107 107) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z7477 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3441⟩,⟨⟨(R u71 Z330 71),(R Z5266 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z6759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7656 u31 31),Z2295,Z2295⟩,(R Z4002 u76 76)⟩,⟨⟨Z564,(R Z5431 u96 96),Z564,Z564⟩,⟨(R (R Z1601 u96 96) u127 127),Z6912,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2652,(R (R (R Z7774 u31 31) u98 98) u116 116),Z2652,Z2652⟩,(R Z4412 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5614 u96 96) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z7263 u31 31) u116 116),Z1832,Z1832⟩,(R u57 Z2939 57),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4893 u76 76) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R Z5803 u107 107),Z1074,Z1074⟩,⟨(R u112 Z2061 112),(R Z7525 u28 28),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3505⟩,⟨⟨(R u71 Z362 71),(R (R Z5311 u120 120) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z6812,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2413,(R Z7698 u31 31),Z2413,Z2413⟩,Z4103⟩,⟨⟨Z647,(R Z5461 u120 120),Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z6980 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,(R Z7793 u31 31),Z2672,Z2672⟩,(R (R Z4460 u96 96) u120 120)⟩,⟨⟨Z895,(R Z5654 u107 107),Z895,Z895⟩,⟨(R Z1869 u116 116),(R Z7322 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z3020 57),(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4812 u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z5697 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z7417,Z1924,Z1924⟩,Z3318⟩,⟨⟨Z291,(R Z5000 u124 124),Z291,Z291⟩,⟨(R u7 Z1132 7),(R (R Z5837 u124 124) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7588 u28 28) u31 31),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨(R u74 Z472 74),(R Z5362 u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1379,(R (R Z6854 u31 31) u116 116),Z1379,Z1379⟩,⟨(R u121 Z2538 121),(R (R Z7737 u28 28) u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4291⟩,⟨⟨(R u7 Z723 7),(R Z5502 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R Z7025 u116 116),Z1782,Z1782⟩,⟨(R (R Z2767 u118 118) u125 125),Z7827,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4843 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5740 u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7455 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3380⟩,⟨⟨(R u7 Z317 7),Z5216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6717,Z1182,Z1182⟩,⟨Z2246,Z7619,Z2246,Z2246⟩,Z3800⟩,⟨⟨Z514,(R Z5405 u120 120),Z514,Z514⟩,⟨Z1484,Z6874,Z1484,Z1484⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7756 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4360 u120 120)⟩,⟨⟨Z779,(R Z5574 u120 120),Z779,Z779⟩,⟨Z1820,Z7247,Z1820,Z1820⟩,(R Z2874 u120 120),(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4872 u76 76) u107 107),Z141,Z141⟩,⟨Z1051,(R Z5776 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z7491 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3469⟩,⟨⟨Z334,(R Z5276 u127 127),Z334,Z334⟩,⟨(R u121 Z1265 121),Z6772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7667,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4020 u76 76)⟩,⟨⟨Z620,(R (R Z5440 u96 96) u120 120),Z620,Z620⟩,⟨(R Z1605 u127 127),Z6940,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2658,(R Z7778 u31 31),Z2658,Z2658⟩,(R Z4419 u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R (R Z7270 u98 98) u116 116),Z1836,Z1836⟩,(R u57 Z2946 57),(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4897 u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5808 u107 107) u120 120),Z1079,Z1079⟩,⟨(R u112 Z2074 112),(R (R Z7537 u31 31) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3521⟩,⟨⟨(R u71 Z366 71),(R Z5324 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u74 Z1322 74),Z6823,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u112 Z2485 112),(R Z7704 u31 31),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z4116 u124 124)⟩,⟨⟨Z652,(R Z5471 u124 124),Z652,Z652⟩,⟨Z1717,Z6991,Z1717,Z1717⟩,⟨Z2680,(R Z7798 u98 98),Z2680,Z2680⟩,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨(R u84 Z902 84),Z5668,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z7344 u31 31),Z1893,Z1893⟩,(R u57 Z3030 57),(R (R Z4783 u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26446 ok26446)
