import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s15799 : Store4 := (node (node (node (node (node (lf 57349) (lf 1098981675319574692) (lf 53332622835744) (lf 9150422815860589019164)) (node (lf 112160656171146) (lf 11953868503918561476612) (lf 7584210991) (lf 8486511179185817124916)) (node (lf 102815008792731) (lf 990906280989720716) (lf 2105569) (lf 1026937269984608340)) (node (lf 15100813469) (lf 4353854987594686316566) (lf 3285391) (lf 11140382728))) (node (node (lf 1204363) (lf 34638576050203) (lf 15369789635) (lf 9150611967044938924060)) (node (lf 1204243) (lf 1630279) (lf 2007267) (lf 954863184077553718)) (node (lf 17594132414476) (lf 14966972619) (lf 3260687) (lf 119854284357718)) (node (lf 15369412773) (lf 16711950553) (lf 1116991672695062580) (lf 91269397528596))) (node (node (lf 11074183301) (lf 4228341791) (lf 1099004218327990436) (lf 1117012562409111596)) (node (lf 10182836931262867980292) (lf 1663051) (lf 8121147495) (lf 954865381355978810)) (node (lf 2214846487) (lf 5839167571) (lf 3277089) (lf 8486529214475047567450)) (node (lf 10994520702000933650442) (lf 15101305051) (lf 1117009264881107028) (lf 122056797306916))) (node (node (lf 221195) (lf 5033730115) (lf 62129454243941) (lf 8043735278220454035508)) (node (lf 12282159251) (lf 42336231399437) (lf 1153058410315284696) (lf 8486457149184428113996)) (node (lf 12819095703) (lf 117112149942421) (lf 3293511) (lf 16442900502)) (node (lf 12282405043) (lf 105784551419033653416149022) (lf 1117018059967332363) (lf 111063828348996)))) (node (node (node (lf 155655) (lf 1499191) (lf 141302345490593) (lf 954848890426392604)) (node (lf 1302667) (lf 13758931139) (lf 16040902862) (lf 1026919678603984948)) (node (lf 120407194820755) (lf 6376005711) (lf 3318163) (lf 8265123246295321624660)) (node (lf 12013838499) (lf 66526963769431) (lf 1116978478555529244) (lf 15972810760))) (node (node (lf 1597603) (lf 855787295844221098) (lf 15504007331) (lf 981883680853491756)) (node (lf 3422740499) (lf 13893165251) (lf 2023635) (lf 100063075024950)) (node (lf 121506840682651) (lf 16040845519) (lf 3195157) (lf 123152819290198)) (node (lf 1368103) (lf 51683154083914) (lf 981884780365135879) (lf 122055857782806))) (node (node (lf 188423) (lf 12819292319) (lf 61029942616103) (lf 126451354222636)) (node (lf 12147925139) (lf 120410416455883) (lf 974935) (lf 1026922976333447226)) (node (lf 4228112411) (lf 14698586323) (lf 3162411) (lf 1117012562409291866)) (node (lf 3020242956) (lf 15101305045) (lf 123151745466379) (lf 104464745218086))) (node (node (lf 1269899) (lf 13624713411) (lf 1621361844068098150) (lf 954862084565925940)) (node (lf 14563860629) (lf 42336164282380) (lf 2105533) (lf 1117004865827684428)) (node (lf 1318945) (lf 9003002018649834406036) (lf 3342667) (lf 16443031590)) (node (lf 12550856883) (lf 1008928926708908190) (lf 136347495825419) (lf 122059079008326)))) (node (node (node (lf 77978150488493595035746308) (lf 135802505322647) (lf 9445746397716005191840) (lf 85769423863836)) (node (lf 1695903) (lf 14295867589) (lf 7584202832) (lf 1116991671688364084)) (node (lf 8043618171440365453450) (lf 6375989319) (lf 3260681) (lf 8486511196778003169364)) (node (lf 15235113123) (lf 1549304248956297302) (lf 126450682658827) (lf 87970325725196))) (node (node (lf 2483101701) (lf 1548475) (lf 57731139018789) (lf 981884780365135916)) (node (lf 14161191059) (lf 14027382981) (lf 1728691) (lf 9150566945342316298294)) (node (lf 6936696433977169445004) (lf 12396716465226540220432) (lf 3277079) (lf 1117018059967332438)) (node (lf 15503646887) (lf 122610379350171) (lf 1008908580172857402) (lf 7674737332057157451802))) (node (node (lf 1368199) (lf 12819341473) (lf 131407143526599) (lf 8264979113515059462196)) (node (lf 14295474325) (lf 14698520779) (lf 16577781943) (lf 8412724206189379584058)) (node (lf 6375858207) (lf 14698569875) (lf 3350935) (lf 1035951067114553440)) (node (lf 7449468971) (lf 14832803997) (lf 136347495612427) (lf 114360350015526))) (node (node (lf 42333143932933) (lf 14161600707) (lf 15973761226) (lf 1026919677798563892)) (node (lf 118757994446996) (lf 114912724082829) (lf 140753864720572) (lf 8486529206778466173004)) (node (lf 1297089471455674384) (lf 48934106587207) (lf 3342673) (lf 16443490398)) (node (lf 12550824083) (lf 122610177917086) (lf 1116978477548273692) (lf 122059347443786)))) (node (node (node (lf 1597573) (lf 1107986125593821334) (lf 6913040483) (lf 8412724189696705167388)) (node (lf 5435957261) (lf 15369543813) (lf 974899) (lf 9150503894947532996662)) (node (lf 18143888236557) (lf 14027448519) (lf 3244301) (lf 9150621005030519259220)) (node (lf 12148056227) (lf 16711885013) (lf 98965106901044) (lf 114358605185036))) (node (node (lf 4630683653) (lf 1548445) (lf 57181383196708) (lf 981901273039798316)) (node (lf 14161240211) (lf 13960265924) (lf 2007253) (lf 9150611981338590085174)) (node (lf 8117414155484147122316) (lf 15101206735) (lf 3244315) (lf 8412724223781565628506)) (node (lf 1360036) (lf 999920078253867162) (lf 1117004865827602443) (lf 122056528871456))) (node (node (lf 1188959098322862084) (lf 1548449) (lf 1108016365720846502) (lf 8412634130898297126964)) (node (lf 7822230220957683957892) (lf 8043708269824413548682) (lf 8121139304) (lf 9150620990736868098106)) (node (lf 14966595743) (lf 48384216547396) (lf 3162439) (lf 1117018059967430756)) (node (lf 3691421747) (lf 53332690034775) (lf 1117012563684425818) (lf 130853024677926))) (node (node (lf 112710479093893) (lf 8338874188302428700867) (lf 130857051963562) (lf 8412697181293080428596)) (node (lf 1269787) (lf 990906280989769924) (lf 7919616062) (lf 9150621000632472748108)) (node (lf 15100813471) (lf 48934106488855) (lf 3162463) (lf 1103503968053215306)) (node (lf 3557179412) (lf 53332689952801) (lf 810733702350274588) (lf 130856782774366))))) (node (node (node (node (lf 155653) (lf 1098981675319574676) (lf 123710025179345) (lf 9150503880653881835548)) (node (lf 253969) (lf 11953940561512599404548) (lf 7449927727) (lf 1008905280094470196)) (node (lf 102814874558611) (lf 1695823) (lf 3162371) (lf 1035944469373567060)) (node (lf 1843361) (lf 1777753) (lf 3252619) (lf 12751192072))) (node (node (lf 1597579) (lf 34088820293674) (lf 15369789603) (lf 9150620974244193681436)) (node (lf 1543675923) (lf 12027664488512300269574) (lf 2007251) (lf 9150539923744552026166)) (node (lf 15944663597068) (lf 16040714443) (lf 3293455) (lf 1117012562409111638)) (node (lf 15369281669) (lf 2040025) (lf 1116991671687872523) (lf 7674539171474529533974))) (node (node (lf 13221666949) (lf 11732412989545260630046) (lf 134155788124324) (lf 1026943867054456876)) (node (lf 10182981046450943836164) (lf 99739700883462732043010058) (lf 8121147479) (lf 8265096210403906191418)) (node (lf 4228128799) (lf 6107603027) (lf 3326241) (lf 1026940569324912730)) (node (lf 12550758563) (lf 14832853205) (lf 1117009263874179083) (lf 11006705700))) (node (node (lf 352267) (lf 5033746499) (lf 66527500755045) (lf 8265096207105371308084)) (node (lf 12282224791) (lf 44535388872717) (lf 140754200461528) (lf 954875278705459276)) (node (lf 14966579351) (lf 119311307415701) (lf 3342663) (lf 1103503964831989786)) (node (lf 12550840499) (lf 123710025195727) (lf 1117018061242564708) (lf 114362363281476)))) (node (node (node (lf 286739) (lf 34638307581975) (lf 123709622460577) (lf 9150539909450900865052)) (node (lf 1695883) (lf 14295802051) (lf 62129856913489) (lf 9150611980239078457396)) (node (lf 120409073901723) (lf 7449747535) (lf 3178761) (lf 8412697198885266473044)) (node (lf 15235063971) (lf 66526963769429) (lf 1116978477548142603) (lf 936857579513495560))) (node (node (lf 7158066364012550996100) (lf 855787295844221082) (lf 1859779) (lf 1008905279020367916)) (node (lf 10134659219) (lf 15503777987) (lf 2023603) (lf 1116992771199778870)) (node (lf 86322065875085) (lf 1712209) (lf 3162391) (lf 1117015860944044118)) (node (lf 10847144907794593103878) (lf 51683154083866) (lf 1008906381149601846) (lf 7674737329858134196246))) (node (node (lf 319495) (lf 105015911309471) (lf 57731273252903) (lf 1117019159478976556)) (node (lf 14295408787) (lf 13893214411) (lf 974903) (lf 1116994970223034426)) (node (lf 6375596059) (lf 14295916739) (lf 3195179) (lf 8486529217773582450784)) (node (lf 24741830492172) (lf 15101305037) (lf 125353386082390) (lf 107763280150566))) (node (node (lf 1400971) (lf 14161584323) (lf 1621361844068098148) (lf 9150539922645040398388)) (node (lf 14563942551) (lf 43985633050636) (lf 2007261) (lf 9150566957436944203852)) (node (lf 53328528777233) (lf 9002984002601856041108) (lf 3178833) (lf 16443228222)) (node (lf 12282388643) (lf 123160269373598) (lf 981870486713892892) (lf 13288407110)))) (node (node (node (lf 1106053) (lf 855784546461073558) (lf 9445746397716005126304) (lf 1116978477548617756)) (node (lf 113260301992070) (lf 15369609413) (lf 7584153680) (lf 8264979114614571089974)) (node (lf 8043618172539877081226) (lf 7449731143) (lf 3293449) (lf 1008922872280514644)) (node (lf 1351717) (lf 1549304248956297300) (lf 136348502523948) (lf 91268860657676))) (node (node (lf 4630585349) (lf 12685107381) (lf 57181383442500) (lf 1008908577555300396)) (node (lf 10403111059) (lf 14564253893) (lf 1108019663920054450) (lf 8412724203990356328502)) (node (lf 8117288054694580748428) (lf 12396716473473078771728) (lf 3326231) (lf 126451354222678)) (node (lf 127005875298467) (lf 122610245066907) (lf 1116994971229945914) (lf 7674755346455666966554))) (node (node (lf 1630343) (lf 1564833) (lf 135805726941383) (lf 9150422829054728552500)) (node (lf 12147925125) (lf 13893198019) (lf 136356019617974) (lf 1008908578629353530)) (node (lf 10805829787) (lf 981901281160872082) (lf 3178821) (lf 1117015860944175200)) (node (lf 4228243495) (lf 14832738461) (lf 1008926169741606923) (lf 118758396592166))) (node (node (lf 42334217805837) (lf 15235342531) (lf 15973761194) (lf 1035926877187522612)) (node (lf 14496743572) (lf 112713566560397) (lf 7449862207) (lf 1026932872743518284)) (node (lf 10805829789) (lf 52232775721031) (lf 3178841) (lf 2007144)) (node (lf 1482805) (lf 1843297) (lf 7822230220953321111580) (lf 122059750096976)))) (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 6913024035) (lf 8486511165991677591580)) (node (lf 2214731785) (lf 125908377247941) (lf 811059) (lf 954863182332723254)) (node (lf 15944730714125) (lf 14966989007) (lf 3162383) (lf 1117009263874408532)) (node (lf 15369281699) (lf 1777877) (lf 1008905281637974068) (lf 122055186694156))) (node (node (lf 10000375941) (lf 12685058205) (lf 125909316706469) (lf 116555749425196)) (node (lf 7748434236364146507923) (lf 14497136836) (lf 2007221) (lf 1035927977370370102)) (node (lf 8117414157133615890572) (lf 15101206733) (lf 3178785) (lf 8486511200076538052698)) (node (lf 1400875) (lf 999920078253801626) (lf 116557292945492) (lf 130852622024736))) (node (node (lf 145136138895364) (lf 2105505) (lf 1071983720075411622) (lf 918833287546896436)) (node (lf 1237015) (lf 1679437) (lf 8121139288) (lf 1116994970223247418)) (node (lf 10671579287) (lf 48384216547348) (lf 3211591) (lf 2007048)) (node (lf 3959857203) (lf 6510338139) (lf 1117015861950873696) (lf 107764890763326))) (node (node (lf 85771370446980) (lf 1613893) (lf 1957999) (lf 981883682330198068)) (node (lf 50031738724379) (lf 936861435992506508) (lf 7382745150) (lf 1117004865827897420)) (node (lf 15100813471) (lf 47834326425623) (lf 3318163) (lf 1103503968455868496)) (node (lf 29140413874196) (lf 53332287299617) (lf 9150395794262824747036) (lf 15972810856))))) (node (node (node (node (lf 286725) (lf 1098977826827436180) (lf 123710025179297) (lf 954848888681562140)) (node (lf 385041) (lf 11953940565910645915652) (lf 13503521126143398363182) (lf 9150593965840568942644)) (node (lf 120407060603027) (lf 5436465227) (lf 3187075) (lf 116555749441620)) (node (lf 1335331) (lf 53332287348821) (lf 3187075) (lf 14898937864))) (node (node (lf 1335443) (lf 32438948806682) (lf 1892579) (lf 1116978477548830748)) (node (lf 1812111379) (lf 12027736546106338197510) (lf 2007219) (lf 1008906378532274230)) (node (lf 88521223397525) (lf 14966972615) (lf 3326223) (lf 1026943867054456918)) (node (lf 125906229436549) (lf 1794139) (lf 100064618528822) (lf 91269531746326))) (node (node (lf 13221798021) (lf 12819325111) (lf 1892455) (lf 1117015860944044076)) (node (lf 10182981059645083369476) (lf 12175202411205714526218) (lf 8121147447) (lf 9150539925943575281722)) (node (lf 6375612447) (lf 6107619411) (lf 3162407) (lf 9150612001129799385178)) (node (lf 102266058326154) (lf 14832853197) (lf 119855827861590) (lf 130852890460196))) (node (node (lf 614411) (lf 6644359235) (lf 66528037642343) (lf 8412670159695316156468)) (node (lf 819742003734659206) (lf 43985633099844) (lf 2105589) (lf 9150539935839179931724)) (node (lf 14966841503) (lf 121510330671253) (lf 3162443) (lf 1103503965234642976)) (node (lf 12148170915) (lf 123710025195679) (lf 1117019160485757030) (lf 122058944790596)))) (node (node (node (lf 548883) (lf 531458844581576726) (lf 9445746397716005191888) (lf 1008892084881113116)) (node (lf 1302663) (lf 15369543875) (lf 62129789796432) (lf 1035926877858742324)) (node (lf 6862900449933387776138) (lf 5302214727) (lf 3211529) (lf 9150566961834990714964)) (node (lf 11476983971) (lf 1549291054346977364) (lf 98959536521227) (lf 81373255860236))) (node (node (lf 872488965) (lf 855787295844155546) (lf 1859747) (lf 1026919677798285356)) (node (lf 10403094675) (lf 15503843527) (lf 1859795) (lf 8412697182392592056374)) (node (lf 121506572230805) (lf 62128917192781) (lf 3211543) (lf 1035953265466703958)) (node (lf 12282290339) (lf 51683154018330) (lf 1116992772206690358) (lf 7674755344256643710998))) (node (node (lf 581639) (lf 105015844192414) (lf 65428391780423) (lf 136347495825452)) (node (lf 10537312389) (lf 120410282221763) (lf 16712130791) (lf 8412697184591615311930)) (node (lf 4228112407) (lf 14295916691) (lf 3309867) (lf 1026943867859796064)) (node (lf 3020193804) (lf 15101304989) (lf 126452897726550) (lf 108862791794726))) (node (node (lf 1663115) (lf 15235326147) (lf 16040681643) (lf 981883680853770292)) (node (lf 14563942549) (lf 114912724082885) (lf 2007229) (lf 8412724216084984234060)) (node (lf 1297054836638056464) (lf 9003002017000365523092) (lf 3211601) (lf 16443293766)) (node (lf 12282388627) (lf 1008928926708908190) (lf 1008892084880769052) (lf 130855172161606)))) (node (node (node (lf 1204357) (lf 1107989974220161190) (lf 9445746397715736690848) (lf 8412697168098940895260)) (node (lf 1140957193) (lf 15369674949) (lf 974947) (lf 837769593765707830)) (node (lf 1286173) (lf 7449862223) (lf 3326217) (lf 9150593983432754987092)) (node (lf 55528894275619) (lf 15101272277) (lf 136347495268363) (lf 107761535320076))) (node (node (lf 1409392645) (lf 12685107357) (lf 57181383442468) (lf 1116994970222805036)) (node (lf 14161207443) (lf 14564335815) (lf 2040053) (lf 1008906379606097974)) (node (lf 8117414157133615939732) (lf 14027448525) (lf 3162395) (lf 1117019159478976598)) (node (lf 1035927981061849222) (lf 122610245001371) (lf 1116994970222805003) (lf 91270202834976))) (node (node (lf 1188959098322862084) (lf 2105535) (lf 131407143297191) (lf 7822338320538517733428)) (node (lf 14295408773) (lf 14698537163) (lf 66528440295513) (lf 9150593969139103825978)) (node (lf 10805829783) (lf 1744981) (lf 3195205) (lf 1035953266137808996)) (node (lf 7449468967) (lf 8265136760400524181660) (lf 1117012562409111559) (lf 122056931524646))) (node (node (lf 80999653353768227677749252) (lf 14161633475) (lf 15973564586) (lf 98963563397172)) (node (lf 14496825494) (lf 121510062301381) (lf 7919747166) (lf 9150611993433217990732)) (node (lf 123705863954589) (lf 52232775720983) (lf 3277145) (lf 16443621486)) (node (lf 29140413874196) (lf 53332690018385) (lf 8264952078723155656732) (lf 122060286967896)))) (node (node (node (lf 1335431) (lf 1531963) (lf 15504023779) (lf 1008892085954936860)) (node (lf 5435957257) (lf 117111747289221) (lf 64877763379250) (lf 8265096208204882935862)) (node (lf 18143888187405) (lf 16040730831) (lf 3211535) (lf 1026940568519524438)) (node (lf 125906229436579) (lf 16711885013) (lf 1008905281906409524) (lf 9396092940))) (node (node (lf 11074117765) (lf 1564735) (lf 134155788370116) (lf 1117009263874179116)) (node (lf 1220629) (lf 14497218758) (lf 2023543) (lf 9150620988537844842550)) (node (lf 1302559) (lf 123159329751244) (lf 3211553) (lf 1008926170815397978)) (node (lf 32438613270563) (lf 990912328639266970) (lf 981901273039798279) (lf 91270471270436))) (node (node (lf 145136608681990) (lf 140750240579744) (lf 1108012517094375590) (lf 9150503893848021368884)) (node (lf 10256632915856606773254) (lf 44535388921925) (lf 8121024600) (lf 954875276960628812)) (node (lf 12819095707) (lf 46734747664404) (lf 3227975) (lf 134705073340424)) (node (lf 3557187619) (lf 6510338135) (lf 1117015860944044043) (lf 122058542137406))) (node (node (lf 918820095354028164) (lf 55531042086981) (lf 7584211047) (lf 9150566944242804670516)) (node (lf 85231410240267290920763402) (lf 990906280989769868) (lf 17249018081) (lf 981901273039814740)) (node (lf 1319069) (lf 52232641372183) (lf 3309929) (lf 999881586956746760)) (node (lf 3557064724) (lf 53332622901328) (lf 8264961085922410414108) (lf 3557064724))))) (node (node (node (node (lf 548869) (lf 1098981675319459988) (lf 123710025113761) (lf 8265096193911231774748)) (node (lf 81605370723245044590002182) (lf 11953940565911115702276) (lf 16040911055) (lf 8486529193584326639668)) (node (lf 120409073885339) (lf 5436465223) (lf 3195139) (lf 1117009263874195540)) (node (lf 11476967587) (lf 66526426882133) (lf 3219847) (lf 851976))) (node (node (lf 1597587) (lf 105015911276699) (lf 15504007363) (lf 954862082686615596)) (node (lf 1812127763) (lf 12027736550504854511622) (lf 2023651) (lf 1026920777310191670)) (node (lf 88521223397517) (lf 16040714439) (lf 3178773) (lf 1035951066443415638)) (node (lf 1026919682161262724) (lf 52232909840411) (lf 100061329932299) (lf 118757322850326))) (node (node (lf 73735) (lf 12819325087) (lf 61029942616135) (lf 1117018059967332396)) (node (lf 10537312403) (lf 12175256455500754599946) (lf 974951) (lf 1008908577555529786)) (node (lf 2080595991) (lf 5839151171) (lf 3309863) (lf 9150621008329054142554)) (node (lf 3020242980) (lf 14832853149) (lf 123154362794070) (lf 93469628776486))) (node (node (lf 1155211) (lf 13356277955) (lf 66528037642341) (lf 8486457135990288580660)) (node (lf 10805764245) (lf 43985633099788) (lf 2105565) (lf 1008918473160179788)) (node (lf 8191210140627843104918) (lf 9003002018649834406084) (lf 3195211) (lf 1103503965503078436)) (node (lf 12148170899) (lf 123160269373646) (lf 136348502524016) (lf 130855037943876)))) (node (node (node (lf 548899) (lf 531454995955236886) (lf 8302034753247350751392) (lf 1035913683047989276)) (node (lf 1695879) (lf 117111747289283) (lf 7584202856) (lf 9150620987438333214772)) (node (lf 8043492070650799079562) (lf 6375989323) (lf 3227913) (lf 8412724220483030745172)) (node (lf 12013887651) (lf 1549304248486510676) (lf 125351036813323) (lf 7674521151578461880332))) (node (node (lf 1409359877) (lf 846779546229620890) (lf 1876069) (lf 1116991671687872556)) (node (lf 12013707411) (lf 1035941177349128326) (lf 1859763) (lf 981884781841825846)) (node (lf 88521223348365) (lf 12396644407632502292496) (lf 3227927) (lf 125351842578518)) (node (lf 15503515811) (lf 423388398255423514) (lf 102263641784378) (lf 91269800181786))) (node (node (lf 1237127) (lf 1564861) (lf 61029808136231) (lf 9150404814656219037748)) (node (lf 12147990677) (lf 13758980291) (lf 16712130743) (lf 9150566947541339553850)) (node (lf 6375596055) (lf 14698569923) (lf 3244351) (lf 9150612004428334268512)) (node (lf 4228243499) (lf 14832804045) (lf 136348502523990) (lf 111061815083046))) (node (node (lf 1155085) (lf 13624729795) (lf 15235375275) (lf 1008905279020646452)) (node (lf 10738647188) (lf 121510062301387) (lf 1810621) (lf 9150593979034708475980)) (node (lf 10625756950164884652048) (lf 9003002018649834291348) (lf 3244369) (lf 16443375696)) (node (lf 12550824099) (lf 123160269275294) (lf 85769423519772) (lf 114362765934666)))) (node (node (node (lf 1335429) (lf 1107989974220161174) (lf 9445746396616225063072) (lf 9150566931048665137180)) (node (lf 2214731789) (lf 14295801989) (lf 974931) (lf 9150422830154240180278)) (node (lf 18143888236565) (lf 14027448523) (lf 3195149) (lf 9150611997831264501844)) (node (lf 55528894341157) (lf 15101272277) (lf 136348770959404) (lf 111060070252556))) (node (node (lf 4630618117) (lf 1548469) (lf 55531914428452) (lf 1117004865827602476)) (node (lf 12013756563) (lf 14564335813) (lf 2007269) (lf 9150593966940080570422)) (node (lf 8117414157133615939724) (lf 123709085573325) (lf 3195163) (lf 136347495825494)) (node (lf 1368229) (lf 999920078253867210) (lf 1117004866834595916) (lf 104464342564896))) (node (node (lf 1188959098322862084) (lf 17248542881) (lf 1108016365720846534) (lf 8265060178308352278580)) (node (lf 14295670933) (lf 14698504387) (lf 66528373178456) (lf 9150611983537613340730)) (node (lf 12819112095) (lf 48933972254741) (lf 3342661) (lf 9150621013826612281444)) (node (lf 7449600047) (lf 1826911) (lf 1117012562409111563) (lf 11140923430))) (node (node (lf 81000833945388945089052676) (lf 15235375299) (lf 15168258218) (lf 1116991671688151092)) (node (lf 14496825492) (lf 114912724033677) (lf 7919747134) (lf 1035940071998275660)) (node (lf 1319071) (lf 65426915254343) (lf 3342681) (lf 1103503967784779846)) (node (lf 3557179428) (lf 53332690018337) (lf 8412526031313100505116) (lf 14899019870)))) (node (node (node (lf 1597575) (lf 34638576115739) (lf 1876195) (lf 9150593952646429409308)) (node (lf 5436088337) (lf 8412670172895966150788) (lf 2023669) (lf 8412670160794827784246)) (node (lf 17594132414484) (lf 13893198023) (lf 3244303) (lf 1035947767908483158)) (node (lf 12148056197) (lf 1843417) (lf 1026919677798285323) (lf 7674521155976508391444))) (node (node (lf 13221601413) (lf 4228341815) (lf 134155788370084) (lf 136347495612460)) (node (lf 46732801187861) (lf 14497218756) (lf 991351) (lf 1116992771199991862)) (node (lf 2214846491) (lf 1728595) (lf 3244321) (lf 9150593986731289870426)) (node (lf 10994466657705893576714) (lf 999919527894007962) (lf 1008922873824018516) (lf 104464611000356))) (node (node (lf 106507) (lf 4765294659) (lf 1108016365720617126) (lf 954862082821095476)) (node (lf 10256777031044682629126) (lf 44535388921869) (lf 140754200477940) (lf 8265096220299510841420)) (node (lf 14966579355) (lf 48384216432660) (lf 3260743) (lf 1103503963892465676)) (node (lf 3959873587) (lf 6376087639) (lf 1117018060974129252) (lf 12751536190))) (node (node (lf 112159649513604) (lf 11953940565911115702338) (lf 7584211023) (lf 8412724202890844700724)) (node (lf 85232590831888008332066826) (lf 990904631520952460) (lf 2105593) (lf 1008922871206690900)) (node (lf 15100813469) (lf 4353854988144777773078) (lf 3162479) (lf 999883785980035080)) (node (lf 99517816152213) (lf 53332622901280) (lf 819740901605031964) (lf 99517816152213))))))
set_option maxRecDepth 524288 in
private def p15799 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb447ec2df00ed23ee1d382c290df00e4437452986ae215c29480c291f3011401548f782b602cc07241e183c208ec10148f580e60baa479c24503d208a2271c32909110e861d084e2915b08f445648dd83060f2446e48f1911a105a477c2d7077d23b61a0838506b523ae20c843491d3033c10148e781ae080a472c0ad0219238e256843c8b23017c031859091c30d2441648df86920d9a46ec4170822223412e48db832e072a46cc1931165235e1e1834906d123560f1822e875f0f7c1d7436d86920db2469c05f00c60722468c47b09e9233e1c584da917712fc45d48cd87ae13d2465c41f08e123260c0825c918f0f1416883b6875b0f6c1d648c5897e136a24bc35b092e136a461c495086510862118421005523061a483b6917f130c26d417582ea024a45ec397081922ee1c184da917303441b445918392164245bc0bf024522d61c384da9167107c21f48b183b60892457c06500be0b9e19682e6915b05a412e48ab878a0ef2454c03f00f9229e131889e914b109423848a3879a04ea450c033113f0a9444ec85910ad20160ad80b3021910561d98804881f0e7c20a84e7081d226e0568153024a0432099c42d0265114e18d83ee88a3009c05780b1055e09ce2288453096509c613982710965096612d825909e122660f08200912f013c0b08092912b00b4171889190ae2116422807690c3107c21e4549809e21820e8c1d10a3d088612a84f0838308840e785350a92224400581c0912700ec03d48918442052407e488f848e024a446c16510b5222e0b2881091131224443c42508ed221612f82a2910702ac072488182c2013c2c1487f805a046402a487d864a0aba43dc41f08ed21e602e884d065d21de1fd887580ba151c0b748738a6a03fa438c1db044521be1ab80c284cf099c157486d84be0a92435c319055d21a6193809280af146c02b48678436146242ec50f00b9213e17b807e84db09b413584b28b0f052c28d458583b207da10dc50f10ad084e10984ab0435141602685048b030274197451d8612147203ac05f00e915fe029885c8afb0504427405b808e016a07ec06101f906fe03181be81ff018407f42a5809a0a92162c06505890a8e02682a2854f013415340df8092037a161c065058501de02f80768af70cb417241c180c60702163c065058d146e2c2851a8023161400845778b0a15fa2b2c5850ac915462a885768ae315442b845578aa2155a2bac57b0af915562c085748a8316042a045038b0e1552008c5030021015604d804700a92076119881c89c712d4271480d896a203216cc06d05b101fe033807e887f12dc21f4205897608120dac0510369071603581c4900f01ac403436989720da2072c04f01c901f6033807c80f7019c03d408180ce0202221c4b70885110625b844086df12e41b7436b89720daa1b3c4b906cd0db625c836c840712ec10142078976081a100c4bb0401137e25a84de900b01a4402410f80d2043a086c069021904460348110902b12ec40a405582da0152099c42b005504c609984ef02610abe02982ae90cb05641f745698aa215a229ac5850a69218e034815f10b521860aa8092835700a414f404b809606aa42fc39f082d217618c809290b70c6c04948598ab2142a42bc04700a92156285805c90a7156c2b3c5870acd21460358092800f011c00382a28a4b0c6c1f840578ad60cc2003c00700ad021e2928086909f011c06f484d8a1e15ba28dc51b010d211e02388469097026c02ec04700b921261f983e6908f00c402a4839808e20e202cc04700b114761fc83328a0f0044043851d0a0d15362bd854c8ac715442b1416d8a8e05b203ac047012a01d402b88458a1e1462284c0670a11210e0c184168a47148c043484183b607e241dc4c907ba13e202cc03300b114a629485870a19160e18e80928ac3076c0fb454b837e021c28e854a8a9316142a445478a7e143e2c1850e8a8b024412645178b0e145a284c03d00f514162a285470a0a142428585611075147e28f8086907720ec02c483f810e0a9428f855d8b06157241ec0a701b914be03683170125037606e80868a43160c29740dd8a4214c406e483b800e0a92295c5850a5520e602a8831810e20c428548378ab214ea29bc5870a6d15662c285588a3b161c28e48358a56161428548338b0e14a2418c5850a35044e0348112905f12fc26c482d89720a441e7836683eb02f40c981f4905712fc27c482589762092414c38909b5209e1a0835a904b07841014823899e13820c4c189005520861a283aa903f132c27c481d8972078c06b820289c313fc25a84e09037060420b46f7847213c221ec4b708791bce1a0835887d709bc1f546f1897608dc10044fd89fa1bc423084670df11bc637d84630ded13f637a86f308ca1bc2271c4fd09c52066192881782c60fa2000c0070006000418383790546037c2af85318b0214c240ac23303c60802409c08b011e00aa0c4c189031612ca408c3290125203e0ac83e8901b13fc27145798b0a15e21f5c06d063e0b620d2c06d04d206921f3c3eb01220f9a405c159080e0c6c1f641a585da0c5c16c419d834a0674015480987a613c2403c18d03890ce619c8092900b02e408747058e0a1c4c1c387288e0b0e241c587049007131426d434d86960d34015480189b6126624c81f68fff0f643fec3450751) (q (ReplayFast.packedGroup 6 0x28ba46fc3c7146523761198a3c913b0f0c46f40dd809203722bec50111b9001e00385310afa0034001889c949f10f44f0892e92f30e5c4bc4a4d87b6207a525c06700da0bfa524c0e10431085e25784a7042d291e29b850c948b04c447b80ee9487134422e422d8056040c11647e781a205fc1cb8411026202e41b447bf89e61efa3f2c06900d608ba089c11303891e463cc83f90f211f6e3ed87e509e61f9a51dc06d147529060b2822a946704145194a3f87de0eea51ec1e3040528ee134802a9473028c06f472393c61c8c1ee873e946f15843674a35843202d4259484f83ca079c0154709807e213a37ec16301e916c637e85b08dff12c410a45b18dfe0f7c38440af815e02c4259456d897e15b22d7c5b107ba16ba519c3510771007e009801f00a60a7c15d4a3191ee04d2346c46308ce1a32517c107077928b625483669457192c0cb868e840328741004a298136215a26ec4db09ba130c26284670d51289e32681970d21289619d839f057d15b626484cb0d55159e2b3856c90bf0cec42f4a23817a0da2510c91506d125b6213896c943f065c21a4a1d8332067c0154a1b89a206c421382ab08b908ee0f1823a8e4b1c3c4ca87249433130c26286a6942f0e2c45f4a1580f225924ddc38513751c861ed83dd0e41284e14889f694230cd40494a0f80a621a2506c271055d282e048833c941312fc38284da888306842204a0781f22402502c92f0879280e14c844093a327440e34a0181f2243a106c1d904191b9e1c386e68dbb0e2436e413980fe04e24ffc1a3088527f618d82c905f108b6115822d00d627ee0f781f1005520f6024883c92eb0f744ba49f987ba25624fbc3d101a20e6c1b749f58fe21f94170879a92ef09144bb49f3870a27c61ee83fc93af107422044c7898e11f44eb49ef898613624f6c125021d0e761ce880c93d7047c1fd82e493730f6c4dc49e9928619024f3c4d1085212ca4f2c3db07f9278e1ef83db0e55108e211843c93c3108c0cd843e93bf247440180bd07060da24eec3df0e49271e0d889c693b7127c250845693b30e8c40649d787ba13d2340c38b0d0126c64d8870e93ab0e2432f49d389a208624e8c193087d273e25f88b50ce127361c3866e9287065c2c2427584ea250a4e5c3230125272611881e9048a08aa4e3c4d112ed271603981ca85d301cc17449c3807a01f2302c3890c0927060ec89bc937f0f7441549bd832607da1aec34106b926ee1a089248c1b0e1c30649b987ba1c72467c4bf119d044e0128112936f0e1c1c58724936b07640fd49b3897e136c4d8c3890e0126be0d8845a9347040409b427784ee268a4d6c465105d26ae1498930935312fc26d83870ce9269e10b89a582b602cc08749a384d210f24d0c467091d267e11e84f68dfb0f6c1ee86fc933b0f7c393499b893e13c2487c343121d012e02580f49333130c414499787ba0ffa4cac387117d264e05f891c9323189405f871a931f054c04945ab923a16aa4c6c19303f9262e05f81f8931302fc0fe498787160e142e740f1870603c24c2c2b508b5260e05680d893030e2c1c2867690ef027443b496788c6259a003c09d000d25fe04d816e92fb0c6c19e4451864e11421d7c345075d225604c88948a3b027c28e497b878e25ea161c3050585227e0af889e91d3057c4b0423b847623a24aec03512b9239e11b88e691d71184475497383c625ca05cc15f0171078606781e0882b057c20a444f807a069a002c44f000925ee08383ba9163018403188b092f3060c208497783d208524bac4c909e9133626684de92e708cc1144971895e11724b7c4b10431220e0f182330455012e44180f6800b001402543b38082036203ac02d00e902e605c83b292db10a4015496b8716135a161c26105ba0b0a44fc321113d25a601f807a92cf130426c45bf92ce16fc1c485ba92cf0e2c1c385c692cb0f4c09d49638aca0b124b0c3b5021d257e0a7837d01bd257608e809700ed256e0cb81fc88bf107421f445b88be129c22d4959897e13d24abc2d108e1227e1da83ec8873098c161435986860d62007c197087100160078005113d255614189518a061432450c25f1141253e1d1894f12a1254e263847d09e92546027805300a21fd43f487a90faa0de427084cd0b9a112c3fb494f811e02341f7494d80a61fa2267c4cf09bd141620e845c800f14442af800680971414025421b843615ba4a5c42508f12526179894784d20b624a2c0a5023603fa1d9c3b30225202611a8808928709dc2594941876a0faa49fc0b501c924f60dd82c108f123ce11888f2875703ec1d5493b846213c2435c2bb10d60afa49cc3991059125621a849509b124de0ab8850926b12fc26b4933826e242409a4931883a10f2219c419086524be14682990055221e036806b110d24b605e81fa92570a5415d4929832e071a43fc13f10fd13fe19683fc89bf13fc26f492783060972492c27d06b1248e036806b10f5248611f84f6923f131426c491d83b207e248cc23900ce01a448c491b832e158248cc3cd030204da48bc38b092d244e03680690786244a48ac0bd03f1244e1a483bc92230cac15e48a7861a229a487c3db07552436045806d00d6222423a490b807e01fa0c7c18f032212ca484c03b00fd241e0ab8092920b05640494903830e0712480c3430755227644e82a291ff) (ReplayFast.packedGroup 6 0x2ac611f881e952b1c74356823f137d032e06580d5005525be09f896e8b6f04fc2db4a838066151a21cc30d087129de16e8a7692f314044bc4a578a02295a21dc3071109062e0c5843a922f00b448b45ab86e616aa2cdc1170b3523061e188c094cb04bc03e4a35824a2a52116c235045927f60f68a348afb0e5c2be47e7879a1f9a42fc3cb10bd279e1e289fc83d707ac4f3486990d211c20c4c041031125be04b8a64814f051c053452380920534291424f809e01a40ad8338825b057c056812d15050886127822091e312a44b743fd87fa0ea419582c114e5152e2a58224919314041e688f111912abe145836691730e5c45c481b879a206a556c1b10425295e1e68a56891b11f42464979879225e2555c0bf023d073603981cc9553107c149843c954f12242384aa5879e0d9a2a5c0630a952a8e0ed81fa94bf045c1ff443594be10d2003c307000d2a860a0816e953f12bc0f681eb14092a76149844295370434088815f076d2976280893a92a30c441fb8373054629741c642858862016c4a882848a8f14a42a38a2884af029412b48fb861e23ea54cc137007604d254bc0ad021d2a560568153021d01f601d807c949f00a40e249ff949e2784210892f13fd280e11b8206883b1074501430189ce0c02549c3c9082d2a463268645065a18da4e5c06d00a2272a482c06d0642241239dc71f07ba1cea39ec7210e792a3e118825c951b13bc12e48c98a0208e446448ab852222aa545c1d9137a22ca518ca3101dd2a260b283ee93db0b4423b411382a6044c46e80ad13d9085625784a704292a1e11b882480f31224191847680cf019c11a807904592a1616588a494c310145304a838762043a162c2db05892a0653a896392c6142a436c30710d929fe1da83f094c30c845304a7d8a66158c1534a7b888e2954153445588aa0c9e19382ae94f305840724a77860a098416248f980c6073c28f426d84da23e253ac09d10ad29ce1e982f894e3028c06e4a6f86061522536c03b01b129ae02180d8835712dc25c80170355086e04e821b0665220e0858882947f003415143ed87da28fc04940b7816e0432533ca69095e299a51fc08b011201b40348a3e94d308c43f2494b80da01ac4a54971895625c2533c06d00d611da532c11902dd2356035806904662352531ca630cd51a1e346868708ca1a22531c27d0cb929861da880e94bf126c0fb4a5d8ab215ca52dc1071391296602d885990b2169252bc1810821295642c805a94a70bdc4544a51817e1972523c09d00b1290630f80bf0e2928ce0be80f693d7036c079498783261582490c4cb124125fe212847292f702b44744977832e12524b9c3cf05360d9a4b3c32912092556168897a8447057c52041df847e077c111494f80d6160a166c2cd04f11bfe25486fe800b0c4c002494d806609841708955122f025442b48ab879e0dba053c0a701bd224605380fe831f063c0e2482986420ed44a3405582820152404c3a5021d1fd644b80f48f870de41c647a784c60c34152443b887617f230ec31f04de0aba30dc2d111551836447885112e5086610a88970431181e02281ab034d17f602281a68bdb213c01580c90405176e19082d88b9b0f3c18045cb846e22622e3c2d7076d117e2f685c70c3a172c30f882f135a119c30d845f0c31172e26684df0c3612ac25386f1087e17d430c819708c21f0a2e3c61d0b8e186c0c989ad0c3e172c47586188b97064c0d085f5099e16142fe45c7899a187c41788c50c3a119c30c8931052a171630686068b7f011451d45bb874e1eba252c2350456129440445b7805e029408b809b01fe291c42b45af829e0dd451c45ab862222122d2c30d04c60a8a2cdc0a5027e03fa2ccc2e1112106460e2819108e114a61fb814512fd02ce05988e884af00bc294425184ae09442784589883e11ca24bc095114d0e760c981b8811b023445d839c811b013c04680f2811f12c4115408d811e02341f7859b0b12125c1ee894f14661fd224bc5890b3602f42df85bb092e245c27085c6892f166c4a78987092e173a2c4c08f011a0fbc2df80510b1217144a785990b9e16ac2d2882b0bb61f522d5c05300a21fa43ea85ab105e117422585cc8b3316242e2808f011a0fbc029804f0f521fd41bc87e88b13023c04683ef0b5e16644a7834907860edc16083b9113a166c4cc8589129e03e413d859b017a1fd441689eb0b6d16664a785cf069216641e185cb077116be2cd80bd0b7e0f742cc81f90b360f7402881d903b616944bb85ae8b1322e42c445bf90521e9c1ce859b07120e0c2df85cd09a216940ec8915117f013c07948b987a222e22e5c5cb13be1692414c8c50739172e046804f0036172c122810d02fa034407745cb80a2013c10945bf80a60e0c2df82bb052a259c2e547a7897a0e742cd88290b31176e027820b0f510e762cd839d0b4216641ee894e873b0e744ec85cf0b82166c476804f017a02fc077817d0b1117162cd83dd07b617121cec39d0b9e166c047808d00a6013c1f785c70fd21ea41bc839b0fe9171e1ee85ce8b37171c2cd89d90bb6023c04683ef118a0dd41bc894c8b57014402784af094e08622cdc59b0706276445f85da8b3727642ed804f0b3616fc3d3459b809e03cc05e80f501ae166c2d58051009e094c1094a3d852a24c2519c5bf0b820e142ed4a2f878e))) (q (q (ReplayFast.packedGroup 6 0x18260be8a3083a703b412e40bb807a010409d40af90fa02ec05788b30342074c23286090a0a199a304c74b03a6119405788b3034202ec4ca867283a702bc45981a1017626a433440bb8176182423280af10c2141438182930dc2074c133871083a71d441ee84fe817718243a584bf015e218413d88b303262784232890d10a2074c05d83830ea20e1c4c4872701c21d5430740bb916a03841ac835f0e3e02f405f80bb0c1d1826057886104f6107c486874b0c2218ec428829301c21b8c504839f01ea05e40bf872d0fc21822308c0af1166064c48688a7118a0e0c1c3885101c203d40bf89890c21229e05788b303261c1440046f7879a140437b488f93c2068c01543e587ca104a43ec0af121a21440138a3d052a22ec43546e787161b9a3a5c0af0a0b2434428801513c2223c25b893109a206c428282b30e951cb6486872d0579108648685c7084210f2125c0e30496084a361c24901c6084a360c6c107121b0a408c29b11c625ca3f7c9e707dd1d461c4838b0e051cbe1cd88d70e5e2272399c8c9077d1cb630e88688bbf277439c4191832211d22d8c39703062a4a1b7c34907862a6c05683bc853b16c44ac40b5855609cc05a8ac8851f0f3c14e836906ce0a3c065429d879e0d2c1a680cb053a0dba0c4c15f077902be0578267031202be057846308ce062c39989990ea10e761948092843307a412289a71391062e50d890d09a206c439681b90bbe0e7425782150316086412482ad135e160c15c47e78d06266433a475582fe03d23a5c90d0e5a06e4136802b04e309c415d40af8e9602bc133c90d03060e7c07a80e306720afc15e840f10fa0aa4133474d848a2a3a3a5c189015d0eae1a283df0755062626881b10e5a060c4868a1b073a0e7c25684a10372062407b472f8516032a396c1ed14911b26131883e836706cc52140bb820a02ea338c0d1073628ca259c9990ce102be05784b30e9a11943a584c1848a271a259c0af09661b243aa84c109b60e2439746c9938e08f440844b388ca1cb405789c7049613440f481b1121a109452188cf04a615fc4d984b9073612cc07b8361057d0e7648684d103621164243839d0492024a1cec90d0426038c04940af914e1f9c3f784d1084a02bc0d8845908f627e4364839d0ce102be48680ae8fcf1f9c453c725097224343a686d108ca1d2c0d88a1b09a210944fe881f0cfe0e761ce8560903f177c2e54811937e1cba392c725119e26ca057c5cb150e12ec2688425143602bc2ef47ef88ca1cb64cc872c8fcf266439747e384f60cb447a457d846215f23f0c32b11e91e6611f8a4c8f2f0f5c40f47958302246445f8a56882f121c0494131813a229a05cc0b902620b7c16e879482631f84171879681731e643f782e10fc500fe1e887e7117203441cb817f1596105c208803f05ee02e4098401380262042483c013131d24160098ac49193004c56148c380262b020c4c0130311032e00980ca90d3004c43441d38026074a45fc0131191223e0098a9e911b004c482488b802625b2033c01300cd14be009852e84db004c13645bf802616fa2c1c0130b051086009842087db004c1f648638026253a306c0130c1917b600985ec90b7004c4b34851802627fa116c0130459213e0098a3a903b004c44745e78026213a2f2c0131421177e0098a1c8b9f004c4fd45c7802624ba2e0c013126d16ce00988508b5b004c483457d802615f20bac01302e91686009888a8b27004c44644358026218a1fec01310b50676009819c8127004c049433980260ce2015c01300550d36009834c86b709f4461896a85eb0d6413d83fc8403065c21a41d586520fba099c0131586171c015408d8966014e009813280a30324027c0130401007e1e284f0803b0a3c552401393b2004a002c1d50009006e12f82808027006c2c980510372004c0d085a10326071c0dd801d017a07ec55181d90b6623cc2d6401d80a206e400981a115aa0232009c01b0bce01440dc819300a6004c00e85df034e08dc00f838315b2173c2e0834106b602f4475820312e2179200fc01300a206e400e81a70976013c00f401b809e22ec00d88bf0976007e40e80f500a60af415d801f05ea096245fc01b00a2004c00e81a70371006e45d8ad7009e006c00980f5117e05f449580d895af014456b4add846e249e280892686db0f0c1b6413180fe04c2495c053073624aa2e7c3a30b9d2b6e0418856906b20d40534ad98736035c45f4ad7834206e256ac39f117d2b4e0a2816e917b0f2445e4ad1852a2182567c957095a231a566c1c3045d239e1cd881d81ae22fc06b8a0311ce12c41b5881d03ce2b3425c85bf095e12ac258818f831e11da566c1e511cd2b2e1e8836e931f01a44c74ac987820f241a9483d80c220f253eca7d01bd0a9e18982a6958f097c41fc04d062620fa562c4b315870d441a7802a91fb00d408d88fc881b105c0ac840c8f1b215c48b802f0f1902ee1a880ba902301ac408458780c2161a113c375014d02de0ae8227016d001604a8004958310ac21680ca957f08c41144a5582aa03924b4c02f1451214e442803314a90bf621c88530b490be617e896905f12af6191894695770b444524ab9873622aa55bc47b12e92ad61cd88e0940b0c8c16c45218a7e148405341d3895e07b450241cf83a6073c3e34a9b95360ef2559c23f1075) (ReplayFast.packedGroup 6 0x83c05e89ea840709d410181af105e2314459823b01020e0c05786190dda190c3598073123a02f446b83e70dc61e6a11dc023116612ca0d7c275118a20bc23184d508ce24341c18203010208ec0dc81af0bce1c841f3882b09ea1f043cd8785047a075c23d8431012a211c3ed850b051615dc065848501e629bc07b423b88c6119c057802311661a1c35d823392861922101c27511661c9413a8203105e02bc23388c50d42250c11d420384ea008c10184670d0619a432d838b124a0d0433a420384ea24d4011838304e222cc4d0849308fa0cac10181b90dc20afc00a8a6b036208ca13ac167046f060c280839f046d09b60c18397016e25e20bdc50102f500761a5801c826709b40994273828e20f2138c65b0d060d6c334426d80d201b41dd426582fe242c451425581b203da126c299051a08b211dc63b132617ba11bc73d016e13bc208423381ee2954079422985a2255c553831d05f108861e083b884231b94039863c84170b2c049420784ca20fa01ec03d00fd078e0f186ee83cb079435141ff895a11c20f2c1e50d55079e31f80730dd107961c286b683c70e1437441d38c3e182c1c2861283430e64411419f835a1d420ccc7310e2e23b43a7407980a601e4015418f815e13620b3c0af105d05861948aa6826311f424741138d820e1c1c586c6819f08bc0678a96821f0a442e6410b80e60722069c42508e6201c22c40cf8452057411740b78dfa012a05ac107078e0d3c16b83bc80f3293c2f24051806204c2027c26f05522a9a014c1b50371008e11b8029073e1e5456e804f048a02dc0c180f504221a940b0824d03421ccc0ff823d01a61cb447384bb04da008c036829f10d60aec4a5827308f602d41a983bb07ae13ea027c029073e08ca014c0d3009e235411d8051102a23740148027085601e412288f31392033c08582d71106043c073856c821f1d34273809308e20ca4099410b8226269407a40cf81d215b203cc079101a013c46a8051085600a406980cf0e5e0b5c26982ab059a0af44be868108e2218c23b40cf80f2013c40a88d500a208ec47382370976033c0cf8247103a0b4c08583d504a1042e14482fa819f078c114822b11ee044c07a40798746239c02788dd01d20e0c40a88d500a208ec06981b700f103261f2872080f310ac01481e311aa08dc25d80790192091c40e822105520b4c2ef847107aa121c269872e819310ac013802903c612ec11580c909a61cbc13a810f01222a9a064c1e3045603e421588d50556116c23d846d082e1104085822304f60324391820b0d46240435840c991ba02f40e94079845201e423984871039013e11b804f104a032444c819901a6033c486802a819f013c01182371132034c0c7404f81a6033c0b3890d046e081c069804e83a70d7c14e416782ce034c11b890d009f013c0c7c42b036e240c0c78477055609a42e582b8831f009c014890308e9059e0698237121a013c0148167038a063c39e81770126034c11b890d009e0b4c23c848703c9063e11b80d3121a013c3788167085600a40e285e5096202f41c181d3047a1b7c05b8545067a23bc37884ab09be063c3918270831f239c48681e70de212ac0698237009e12fc0c781e50556115c15c847b04f6135c233835f0e1e25d4380418f8e4220aa0b3c6f1095612c40698237009e10ac01384bb031e09bc13482d705a604441f3825502ce0aea3a8c1c500f1059e07680e902ce024a2b6c1b7042509c62b684f884db066425d881f04da09c22f2c2cf08ed11e6215847885f7179428482fa8bbf0a242f282b887cb177c1f284611371177e1f284610bbd172e013888b08b6110418e82cf0679079637881b903ca06d2126c5cb102a0932224c3cf05fd111e223844908961fb2223c7cd088e1f623a5c09d00b901e603c847288eb11d424480790856204a23ac47308ea01b4029420b8fba1ea410587d48e7b067c12e472f897623540f189048e531cc41ef87448e431c8439483df0e791b7e0b2824c82eb05d454c46dd83261252306c0f706d603cc0aa893e89d31b7436f403f89d208d401f46098376077a2ccc0950b3101460f1805082f70f040bd4605813223f2003c09b000d17b6280881a8bcf244c39745b18a0216c2142c03105090c4e1898a7a8b8f23543064599806e16622e2c5c507161812067c0cf0409110613c84a908b9013e2f3804e840b109c1e98204884f08e430442cd884e0aac144834f059908160be807f1489013e2f68025009d079e0d081e7040a032442842338306067c56e41e7895e07940f385c70881067e07a872d14f10146119805111b9034e0cf80d314051ad61cf8501108510760d1841c8d4b14040c1885e8d371a6c352869c8d370e2c34d46a18d6a0e2c350436d817a0db2259c4b30cfd1cee3a5873b0cc51d2e1c589d48d370e2434d473b87162732399c18301ed1aa635a83890d51125e0188447092d1cb607b80ab01e91a560ec86948d3f02bc35084670d3d1c9e1cd82be8e3f116c4c28459056228b21a6c34d0e070e6c1b4839b155e032a371c9b90bbd1a961c386a48dc30af415f82ab053d1a0608587328ce7042c33983bb0962088a339c10b0779199e4ef867e8c2326dc4d843e58e760f6c4ce42038d02199a05bc0b702ba2394101417b82f60f92307c6b313321a9a1b7c36f11ad0f461e8823901a2)) (q (ReplayFast.packedGroup 6 0xd4430d41d182c6114a0e1c9910d21064620f89d082db132c11f84f708f618242c44161896e1bda09dc64b00461a3c09d86bd02c2008c347813b15161af20b0c9430ead04ee00286d9027607843478561145602e43ab413b80461a3c00286d903b6188c0fc8337017a0e6c46b874707561cd2090c0bf1319047e1da85da82171044345410380c60742071c09b02da212a05dc48b066102e620f8923000a22cc428819b03da03841ad875080630014018808b00da01ac4448190806300c412483390062092404980b9030600140c88329081d02e60c180310492024c2978321081d00c62808005124e060c277890d0062038c04980b9032214bc1a140b98b060ca42094031800a084c10b8aad033d00161188245124e02e4002803103d229a426088f3038609140be80cd041608b4238842f05fd02e64e480050202040c52d823103d229a42678031098223cc0e18245043a02ec12e84e7012602e4417821d099e07a4118824511e6272453481c3098200c40028a5b020602ec12e84e70202024c05c872307ce1fda05cc0af017210bc21a8471042a06dc08f40b9815e008c085886109fa02e403f844f003206e415c8455064a047e3918208821702bc485813b0086014c0b087230fe61fc43cd82df084213f205dc17d000b133c01884c1004623cc0e189c9048a042c002811f024202ec4d28219042e12f4468847082431fc4040879b024227d416f87f3085e0ac446587f90fd217f43fb8785092e1f02090c6f912a61bea08fc4cf000a042c11881e914d200c426088f303862724111841509c60ff41f3809311960ec419282f90046103415c8703057a09ec1a6838306be1bcc27e873709fe1caa002c10b006208c40f48a6909822724057811f0446138c1fe8093064a0f9c1d882f9010206a40db87d70f0e1fec3f580050f39047e05787f6821700c411881e914d213044e4824507ae042c0db82130dfe085412589a5076e139c238886904ba10bc07582bc8217042c0b3811e817700c426080ba823f27240b483d70062130401180f9099e1c8c460811f01770f1405d8228823f090c0908211023e2aac32e424388be0f74309411f823e01cc094c2cf0c5d042e1eb80310462130447981bb048a133c12e84e7017611c423d842f05f202040d4810b0c9a2a44248410b8046042c3c8812900e617ec49488b30c4104a61ee86e88217187c08586ee817712b425383b7043100c626088f313920914267821d08da04a4280889f0176096c10480310f7e1f12018c023116600c405787fb09e61f7a018c2430f761e243fd80310136215c289857505f6289c23542fb85f6118451542fb8e9e0fe42484243862a13cc3db87df0f060514018809b10ae144c2ba8243107217842f484610b21090e240848308d1082610487dd0ff21f043dc814303ae090c2a7850f0f0a00c451440bb8252139c47981c3139208c41ea81030b7e096c05d886105f50f560f48a69139209140db82130496269416a8092825323cc118846d048a097444683d50462091412e89c9025224ec3ba877109e61daa1eac245046209744e481e914d2054c04982d5146a0b2c4d28219133603cc493839b07a911d60b285b288df064c24c84d883a717140e941e383c61b92231c193015e125222dc72305521b8a17dc1870046069a114c3c50451075611a83c705a207544aa8673095a0bea224c395115511062198567058510ce18282dd0b010c46295855906fa0c4451f895e885f0c74244442d8f9a0c443ea440d8e9e1d5c39884c70eb10d0e190841284f30cec1e58395117a103413c83f085eb0d0c17a41398536218201fca13007e04e219bc719017e188a167c63d017e17c213cc2cb066e0be2027c04f059e09e2208c69108c21a3a1a6c7190e361c1c2638714836306c4361834c819b08e40be80cc87cb1a144c0866a8783139c546434d884a0d3203dc07b08910e8e463895713da186c0af801286bf0d7c219864a86bf003c219868e86b706c44e943538dce13a21a6c4d10362105c22c434b87920d32132c23d0dfd04e64fb80d104c9031e00a8105018e04e217fc2cf051229ca02ec84d00b90bee238801308ed0b4e081822e859b12b402981050c3505860b0847081a708d40ea84ad01a504ce1e388df02650aa600e82a905570e7c3ca42a9905e119c00e83d10e0a137214ec103018e04d2119c2cb063a29ca027c2ab009d03ee20b80fa819b033450a420b847212bc3f2842d0856019c116820b00862592105c42d085612bc1e98abf00ce11bc17f41d585a228ba07dc20b08e1034e1e982d112ae255433981d4819f03ec48740cb8522289200ec023097e0aa4417846705320b3414e8721121a08cc0698231118a0e0c00e882d1156032c25881c3019d034e4628383105a12a446880d28467118c23382330d750b364178467141108ce231846704661a32154c6a505310a7616883490522230430d815f0fdd0a662178023059a0a7423381a903260a6440085850d510a6614e846705320b340d48193121a26240fb8585055215f434f42cd853a08dc23387e68553076c34a429d8dba06a214cc82f08ce06a40c985f90b0a17fa138c50d00b508ee16081bb08ed083e25c834903d6179a101c3a507d506be20c8a1e835320bc4628383097e02bc13a88b3035e08ec1018389037206a435381d9123a) (ReplayFast.packedGroup 6 0x1f4c02087a5022a0fcc3c088950fa2102c3da805915410106001804080ef05bc02cc0590a7d009e3d7800107e6245c288854112de039c3da400782fe1ed2001c00107061e52000c00100061f2c0038027022a01dc16d82f10f2600dc06bc78101a3245c04a884480ef000419a800680b71cec1f24027800e000401382f100f9009e3c087930002001c18b805b004a005401380ad0f5e06e4011833d122e143428b809500061f2c01b82db00ee04640d387b5135603b4435405b81a206e401dc0230765001e003803b008303a43e9403b80061f2c3c08033001a00ec3c980070f02000c3e587cf04c2142c28885650a8201040b1815502b61f543da87af0a5223ec08a82db00f9010601d879301a2001c020800100060e0c15d831900761e4c3c087cb022a04bc3da8a8307de1f52020c0ab004629b201dc90d000e000c1c182bb0f021f2c3e780010b32039c3da81190f5e056c2bf40078f4a1f3c00187cb0fae016c3e98007007601043c987810f7a10c44a6405b80061f2c00082b50f021f34186885300020ad43e6837d00b61f5205bc03300a9016e000831b056a1f3418680030f961e040198261001a142c2b282c50679001e3d280010706001c1ba87d50636219407a400787061e943e780030f9600040688781057600cc18c8007001a142c29580a70f5e260c07a81530b8e226a006c05b0f01001e00187cb006604542cc8793025e04ac3da87af106a28a2001c001056e0ac43e987810f9a000c3d28379000e1f3c14385a50f26157c529853102560c52003c7810f9a1f4c3d2837903d60cd2001c00100060bb419a40038002039c3da82b10f9a1e0415b87d30f9e001c0ad80b7022a000c00640b782b6294c3c9828706e6003622987d4800f1f3c068800101ce1ed415887cd0f020adc3e987af000e294c3c9828702320dcc0e987d5099e02da003c00101ce1ed415887cd0f9e1e0415b87d3022a0744001c373031214a2000c007057a1f4400080070fa60fec00687b480031f4406b80e70f4a000418287cf00da0b3a000c0030faa035c00387d300020de43e6832510c9000606b80030faa1da400687cd000205340a387c90f5e04b4128400d80061f540ac8325121a024a000c0070fa61f44000800d0a1629d43c0400d8ab214ac151800d01bd035e3e887b5013e000c3ea828b0f96001c3c080d706861e4c48b821901ea14540b18571042a1f3c18282c28687027c03e825b85b60bcc3e7830510f1035e3c087d10f6a000c3ea828b0f96045410c80d70f25086604f802d122e143428885170a8201dc47f896f05b6086206bc1150f02001c3e987d102561ebc09f88768007001c3e987d101ae04543c0800304b61ed2001c003066f039c3d2425b828a21da001c0d7022a1f4418480070fa60fd40a783750f02096c295833701be1ed4001854681af1f4418480070fa60fd406b87b501ce1e9419b825b0f010cde1ba814f0a5615e411383e10f5e0e9451a425b813a215206bc00704b60a2c3e580d10156035a193c09f00b90b8e3c0850f148d0a2e13d8007057d096e0b480f4800f1f4407680e90f6a1e043d280070f9a0acc3e58a470a16159417187d504b60a2c3d742e3948e14542b885110a82027c1fc83091542160408a827e84b70c9444f815f0f9e096c1f4428b8066015408a81190283224c3c9400781da1ed407487a502821e043e8809f000e0df41bd87d50516010c17187af05ee146429c83270f26046444888ff07510c9e3c080ed0f6a03a43d281b90282142408a80e285ef21743c042e38fae1e0444f815f0f9e2174486856f01260ca43ec80bb05b60b7c03f879285170a8415c427f85b60b8c105c07d0f250166287805883d70bdc1768793050e1f3a0c4c8370b49035e0118a6a81a30e6c0c482bd15a20e6c0c482bf01a2035c3eb839b03121f44148836106ca0a2c45487930f02026448b85150ae207ac30e83270f9e1f6416f80ba83d71e0448b85110aaa243438187d306aa1da415681eb04161f541fa83930532199c359420b90ca02da0c4c1890f960cdc3e7826104fe0d54068807d0f2600dc17082810aae14541054337866e0e6c3e9433784fe06241c1889d07d60e0c15d418984fe062419ac317067906263c0827f05621f341b187d306ca0d841aa87cf066a1f541f3818908a50cd6131837312a20a1c3da8a650f2507460e887d4862b029c3d742ff86f20a1e42c891684ff0b6c13f80ed05fe1ed213fc0d1079e0b6c1aa87690fa60a443e58a4b154a227425484ad09620cd413f8a0d0f021c7c019831501ce206444087b50faa1bfc1fb8a290a1a14442818555050e00741c943158f0200cc3e987a511e203d44058a350faa1ebc1ba80a70a5a14cc281855106860a1a13fc7d305221f2c44e8335154a034416d83550f9a097c18a87a511e20de419b87d50622154c2b9827f068700741c74337901603d218ac0e70f6a254440b87d485ff0d541b187810f96026c01982b510ae1f342868503003500f601e81b885f70c8c2a442f981d61e92167c30b06121f6442d87d485870b7c197425b874a0b0a121c5b70f5d08a618287ce844704641d28a970f5d08663d788290f9d02ee18580ba842f143c48b4215822a04643d780ad12c1084e47487ae8417245c3c04209847e248423d8797159d07b6266871083d3008c3324105820a)))) (q (q (ReplayFast.packedGroup 6 0x2bc47b87af006e16dc20b81790f6900d61f987d30f0206941d283d700da00043d0802f0fae0ac43e6842d06e60c4c1f087d902a222043e4402185621f32004c78101be06e402280010f42008405287af00d2028c3d2800901421f4404c803501a2245c16d82df0a1e1f3c134884f023e061c3ea87c7061202ac3da82fb04a61f643e481510205008601082bd00021e8401a80df00b21e0448b850d106603040f980c306aa142c29a80d105b609a4036831f07d606e430383a500021e84049813d111e251408487ae80b300043d080350fa21f3c16f80d680431f4404c80010f4200d43c080210f9e219c47f40218f020e0c06f87d1013200043d0803500de0acc3e6878d01a2142c28685150a5614d44198571018601643da80ad00421f544af82f88043000404c806f05661f343c685150ae20c1c134806d080a008444f80b0815b0acc3e68383065a02b41ff40598fa200043d080df04f602ac02c87d507e6227c1ac859b0f5d037e3e887cb112a1e0206dc19511d5036603680010f4200d448b80d105b60fac08f80b1874a029c3d740ad8a3a0c4417c87b4815700043d0811d07f20162053c0010f42046c052850b0a6a029c07f407580021e843d7811b0f0202540178047014a01843e5889504ae1f443e982b50f9a097c03a89170a1614d40088185014e03f410e81bd038a1f1a053c14b02921f543e483210b59025e3c080010f42026c03b85110a82025c08a811d01021e4a04bc317067a0fcc201816f028a1f5203bc00112d21e8202ec0010f420b6c178895d0f25010e1d281a4807705a400080f0806f088415784a908b100ce48683330916283c3ec401b80021e840b1815902be1e943da87af022e2a82006ca47109a10ca003c32514fd000e07b80018006001c3e5801b0f4a02ac01d80070f9600043c08033001900060018001067601f43c985110a82006c3d283f301ce1ed44b787af00361e9412780008037001c3e580970fa6000c00083f3006e02b43d787810066006c3e8800d0a1614442958541044e1f5419d840700fa1ed44b7879280371e0401b801b0f9a001c3e5876900ee0c2c22887d8806f036c01b809701e900de00387cb0006000401b87d5080e00ee3e8827f0f0201740a04037806e1ebc04b87d3044e14c428887810006245c0a04037800e1f2c01b87d500761e0402187d1061201da021c01b0f9a0c64483403b812e036c07a403781b6025c001815f11d22a5c3e783a501ea001c3e5800107e6101c3e884410f01009e0198a288037001c04b87d3000600041f9802706aa0f241b380b100361e941bc87c30ae6156429583110b4a029c3ea82130f9d006e0008027000e025c44e83550f96000c1f980e7134a1ed43d787810066026c42b850d0a22140c2a0801b12de0b6c1054027804e0004021833b0fa1009e04b87d3000e1f2c001807d0f26009c3e782e1006e1e943c08599122e0a1c28583730aca039c3ea84390f6a058c1114037804e1f3c186800300fa1e4c00387cb05c200dc12f80970fa600041f98379110a0bf42ad855f074a140c29885550506029c1c887af003a02b454b824b0221009e001807d0f26010c3e882a1012e1f4c00083f3004e1e941bc803b085a101c3da80d912f61eba06cc52112dd009e04b87d3000e1f2c0018781122e142c2ac85ab0faa02cc013403b8006025c3e980070f9600041f98379110a157c2988555014e0e443d781a9015a00ea021c0070f960c1c03b8780800f025c3e9800300020fcc00387cd01d21f44529879300861f3c3c08917050e14441b983790a821f543d2831b080e058c3da896f0f5e01a40494043812e03a43e8878104d20bb4036800314a61e4c00387cd00861f4c48b850b0a2214ac2a0855501be0d5414f88b301b202ac05687a50f5e0de405340d9833a036206fc0970fa6000c00083f30f860e343d283730156039c3ea88e901bd03a600380971221037e3d7896f0f69008619085db12920b6c3c98099065d001e3c0800705621f42003c0210f26001c000805d05b60b7c3e7806d063e0fac195817b0125017648b85150ae214442a08095000600041f9832f06120c143ea87cf11d201b43d7896f059e1ed2010c00314a61f443c0809d00ba037a003c00300020fcc003879300fa294c01087d081bf000c52987d100fa00041f9809d005900863c0809d04b5001e05587a5015a1ebc01080970fa600041f982b10f021f5c3e88917000e142c08c852b0f6a089c3ea8159064a024a04bc39f000101de001800107e609fc523884d0b010106171853e800701043e580030f2604bc3da812b0f5e04fc000811507e61e0404d80768083000c3c987090f02000c3c9812f0f6a04ac3d7813f00020fcc08a87d1013e21d2016c2db05e608a41974003800204541f980030f961e0401687b500821f4402cc095122e086428887d50a822b4a020c0410f5e00b43da878100061f2c0008059056e1f4a02cc069012a04541f989170a2215040b7852902861f542c987c8808300b43da878100020fcc4b782170a7d00b600187cb022a000409287af066e051c016840708161f543e982270a5a14dc44883a5074e06943e7402d8f020fcc3e887d7000f051c016809501a2245c16d82df0a1614543e785350ae222441d28947157a0c0c3ec848b0665000e0008003012e001a001c0010006) (q (ReplayFast.packedGroup 6 0x1f4c00087a1005e001c3e787cd04c60c340108a810fa100d600387cf005b291c285856514ed008600187b5080a0564229400980021e843d280a3000e1f3c3e6830d00061ed400487d100421f2c01d87d502b2101c22940278abe158c298851515b628e2010c7a500121f443e680210f261e0400387cf056e0bfc3e9402180121c243e8400985b6001c3e782df05ba1e4c48587ca8007000c00487ca8007001c3e7800300421f441fc800d0f01002601080090f26000c3e883f9013e051417b853f0ade00b40b74021800e1f3c03280210f96000c1878145004e1e0404280010f4200843e58039000e1f3c001830f006a215c285803d0f9a228418887a5006e1f5c4868583088d00f600087a1056a0c643e985af121a1e940498037800e1f3c0ad85bb006d00d6298851100ed008601a803d0f5e01a4010815b0f02001c3e78003061e051400087a1005e026c42b850b0a2215642b2854102de024c18c87cd04c616941ec82c68043000c00087a10f4a1e04017809b10ae142c1888020807b000c00387cf00021e841d38074806b00043d08115023a294c3c94033808e20c4514402d822a00b445440278f02004e023809b1062009a001c01302d2000a00cc0a50f5d004e00987d4801300043d0811d0011004e01980070f9e00643e68263061a013400087a1056e1f443c087d7013e00bc42b890d05ee142c2ac82a5088e16843e4814311f21f1c009815f02c61ebc3d2811700a900ce00087a10f9600cc18d8781121a024c0af81630f5e1e9408b80b68067006415c401b921a122c1ce87d88033001c3e782b30f96098415a87d1060a0b743c08963148d001e0038793007a1ed400087a1023a002401987cb0072006404b82db01ad001e00d82f10fa200f43da80070faa0fe4184809f05b6010a003c0410f9a00f43da801b05e21f4404f80010f42001c3d787810b6e0e944248034800f057c003404180021e8401e87b501021ebc08b813f014a0184037804100360bc43e882db00661f2c03680570126059402e87c880af0c1c12f804d013e00e428d851f00ae141c29385530aba030414180db10d90206020806f02be29fa037c01b05e21f44183803d0f6a027c16d87d507f2010e19783270f01010600d82f10fa20c1c01e87b5013e0b6c00087a106420b243ea8041028a0fe40b7832f022a045c2b587af062226943d2401b807a1ed401987cb00861f4404f801b06060c7c19083230f9a1f543ec878111420c9c23e851c803701bc01e87b500021e8400d87cd07d625041d287af00eb16dc3c0401b8f02010c3e880330f9601bc1eb803d0f6a00043d082c1148e142c2ac85350876006c1f9889f0f5e029409f81170ffa03fa00dc0430fa200cc3e58a470a221504037803d0f6a027c036801b012501be01e87b500861f4404f87d5028a0fe40b88041806601043e54043807a1ed404b8018807b006401e879300860c5c178840b0679010e01987cb00da1f443c08047013a291c28580430f9a0c7c049888d120e055c3ea87af0f920c242c3805d83ae073c23687d88087006417c8019008600cc3e58781148e142c295895f0155010e00087a101460be201ec033007a01b403a403d80661f2c00c80010f4203ac3d280a314c21f5401e80430f9a10b401d4043856a006201ec01901d61e9453087d500021e8405180330f961f4401e87cd063e241a01ec3070077257c1be85330ac62212019c01900021e84019879305661f3401d87d10012026408e811b0f6a1ebc3c0878d0a1603ac3d2831114c21f5201dc2b7003100ce179890a803300643ea803b0f260b04019803c803300ec3c9801905e20bcc15f4019864200043d080430f5e029401d87930fa601743e5808100fe045400c878110de095c16c852701060e94439403d807a1f4202ec03b00b3242c3c9404380da010c3ea832102be024a021c0430fa20b04019c781013a00ca021c03b0f260bc4040803b0f26010c3ea82c1024e1ed43c0809b0065010e178811f003201fa01dc0430f6a01743ea80010f42047400487d30076058c29740438fa601b400087a10f02025448b80590f5e046c12b80a70012010c3e54059858201643ea83b510160b0402c87d5076a1e043e980ad0f9a0c8404a87d100120454059880f00de1e92056c2c100b21f543c08001015a1ebc0588009022a02cc07940b1880e227a056c26f00021e8408d80d880df00043d083f300de02ae44687d480df0de40518307029e0c4453e856b0ae60ccc4d6839080bb0b0402cc781012a00ca01ec2f1007900d619283eb05b600043d083f10036057c0ac81650a7a14ec2a187af0f6a1f2428b8571022e01740e087d10f8e11b4197830b0fb100ce3e987cf00021e843c0802f006a1f441fa830910ae086c28585110aaa016401982be80b315641fa87cf063e0c8c3e687d906e6122c153844d09b20e42019c7d3006a1f441fa8781061200043d0802f10ae14542b8832f05b6251c1d287810fa61f4400087a1005e215c285852b0b5e1e9401b85150ae20fd418482bd00661f5a01bc0010f4205540ad82430f6900d63c08035066a00043d0802f0ed20b6c17882ef0f26034408e82590f6900d619d83f3062e0f5c3e9806d00021e843c0802f10ae142c28885590a5615e42aa85af0f4a00d43e583570b560e4c3e683eb04de18741d287d7084a) (ReplayFast.packedGroup 6 0x1443a4801d0e8501460288a8b0d5d0146011867a806713241ba84f8803300642244025938206a2006c46100650006000806b09420032000c4ed09ca0004049817704ba092411b8076800313ac048800106721ad2000c773094212d401281b1000a02bc03e813b0eda112c0cf8000804b02443b984eb096e128c028807d004a14bc1fe807480fb13ac25b84a30c3a0c9403ac3b701921dc2012c75b0ede1d2c28a85710a16027404887730eda0ae403a80250356039416d876101760c443ba83290ee101d625b84bb0bfa00a2028c09109d6128424f84a3088a0ab422e89db036e160c19489cb076e01d43ae87770ece1dec028877880ef13ac27684e50946024c09e817704ba2a2444b815d01de0ee403a87650eba1d8c071887f022a224c3af4075896e12d422d407383de2b32031c2a91432018a038c3d91202297c413406f86a6078a034c6d7032e194a032c72d04a9018e30884da80ab1cb44474013802600da00dc055003501864bf813a80bf22b4200405d80d617043fa40598472091c0808135026e12944844057859608cc238405580aa01640c782a900ae234c2c7405780aa0164568818f00460aa402b805d1516169a02ec05900aa136c0c78389070e08dc001405780ae167a02cc4bf00a9015e45981930b1a017c03181ca80ab01541d0805f00c607242ca405580ae01544ec85d700ca1ffc2e8405780aa018403285d3075e172202ac9d900aa162c2ee805703aa16e445785e880af008c02b85a280ab015401185a280ab018402f8595116e170c091805506d9015e45885b480ab09ec032805f00c6236c2f082e9053616e2027c473140a11da026c81d04550126144804e808f11bc459403388ce04ea009c5610069002e1ee84c907e62664023832d12ea11f423f848109fe0eac27c8ab308020e14120816b115e012400580f9043e0464139804d05ce0cfc1a382c1058e0efc2b480870b7a17540d085a880170f74023832d07e613244ba847f090213fc27c8ab3080209040b588af08fa01241c283830756045410e800b05ce0bac09182c104f6004c5638261017a29c41c0877d058e0cfc402856906d60efc2de808680170f74023832d07e613244ba847f090213fc27c8ab3080209040b588af08fa012408a821d00e201cc019800b0efa20143bf404d8702081c24e400b8a4603742a6800b015206fc112404985b6045410e897d00920fbc1908325009a04641758013158e1e2a026c04d00aa20143d986c90f6101563d686c90f5501361bc80dd0f620284086404985b6057c0b1804d0f46012453880dd0246002c05480730a95013608a8117023209cc3cf807d0f1d011e4ec8047098e266409d888707ba13240268ab1075606c4358404d91a22aea023c9d9133216e42638ab3075604ec34c86eb0036083c3724045898a0832021c2350539010621481b280230044348403f890e2a1201dc987116500de01b89d90d0900de01d867f006e0aa201dc86104f618ac20f803b0bea0a4c32b88b3032600e201dc03b0526195a01dc2db007600fc2c48abd08f622cc02284bf03362334099403f9166064c315803d8376071a01dc8b3083e21ec238819b038a11ec25f859d133e093201cc9c504760ba201bc0af09b2130c337401985220cec00c8893060100d601b80350d26276440186d4806f00e401b8ad10da100de01b86d30046194423389770c6500e6089803793b21b5201ac035099e1b5201ac0af13de1b1a017c1e70c2500b60c98197153a1d12013c00505510086108807314a1006e26483dd06820e144cb882713e213d427c8143013e0c2c0eb8a7106fd00661ca88e104f1004633a8011132a19a2008c67500222664341401180222b44344803f0352118c14c4011918a0e0c41780af10220aa4344400d80da11da004c6870215000e0018009099e000e34e801100061c4c0f6802308c2003433140118d3a004448f871480231c4c09881ec80071c54154870f083e000a006ca8b0e1d00260b38714800f059c15440038046198c0ec89bd087d000600387cf001200443e582b10fa2000416d82df00b100063c080010f4200bc00480110f960ac43e8809d10ae14542b880070f9e0c143eb800d0fa6000c3da832f06620fd43ea81590035004600087a10f0200bc13880010f4200343e983570f02001c3e78261005e1f5c14287bd00061ed4281883305020b6c170879313860454093801910dd00363c08009000e1f3c15a82b30fa200b43e540098f0200043d0802f0012001c3e78a590f99002600187b5001205543e680370fa60dcc3ea8039001a114c3e8400d8f9a00dc3e9800900061ed4013878100021e84017815506e20ddc00387cf04c60c340268065013a003442b83850a1614342ac88330f4e00d407280a10022008406240358f9a00240138781000e1f3c00087a1005e027442b850b0a1a145c2b2830d006a1f2c13180e100761e4c16288a88077000c3da800902aa1f3400387cf00021e8430282df0f5e202421c40398f9a00dc3e983730faa009c00187b5000e1f3c18683f3080e1f443c0800d800e1f3c00087a1005e027400688570f9614542b8832f05b60b7c4548792806f000c3da80eb0011009e001817d0f69008620d81dd093900263d287cd000e1f3c00087a10f0200bc00480270b4900263c080090f4a1f341be83790faa))) (q (q (ReplayFast.packedGroup 6 0x20c4ad801081ab013c420401983760064490404f817a013a020c2970562035407b890d0696010411b40ff80d6245207ec9b500c903de07b8025067903ee03d87ff016103de06a831d062e229207ac05d11ea0162079c8f50101035606a827b052a031400f8419001a008c060843681ab0adc406401d803a03541b440f180b203c407683ab015503c64908031012103be379808c81db004423d847d018a039c45240178772005a075c3bb002d03a61de801681cf0b4400b40e585aa005a071c2d7002d03861f1801681bf041c00b40dd869e005a06dc351002d03661e3801681ab0f0c00b404d84620132066c235019901262158048819f025406a801707b6033c02c898105e9035606a80c5098e02aa06ac0d51575035e19680a281ab11ec4ba80aa81a72294062406b83b6076403540d18146065c05240cd83e20b4a003c0071481007e003801e8033001c00c4069800e01a2065c00703c900be003802e8043001c01040c9800e04a2063c00703850316003813a8187001c20840c1800e289a05dc00714c502de0038a90816b001c4f140b3800e1c1a058c0070e6d02be00386aa815b001c36540ab800e19da054c0070dc9029e0038698814b001c31b40a3800e1972050c0070dd1027e00386fa813b001c377409b800e180a04cc0070c3d025e0038624812b001c3294091800e193a046c0070cd5021e00386a2810b001c31e4083800e1932040c0070c8901f6003859680f7001c3a94079800e1ada03bc0070c6901d600386da80d7001c34b4067800e1b12032c0070d7d018e003860080c3001c31f405d800e18ba02cc0070bf501460038612808f001c305403d800e1c6a016c8df002d00761a48016800f001c568801c800f059c003802d003a00940d4819304ea00f42c2860e807b00740128007005a008c0d481930c5a19640e685f6805b19c400ec01d00a200744598193005a200402380af007a1a6a023c047003900f600e88611166248c01e4047808e00b2028ca8b0059007613a816700c500560be80ef040a109c00a801c809f0e7c399402d80a2008c02c8037009e2aa40d48193083e218413d88cf005901660278aa90352248c430803d851a00f2027c023009e016401b89990cbd013e027805982c2014600381e90046001c4e7404f8046233c01b4029879600a201ec183073e0152019c2450462249a016c6550be600e4313401f807a013c36b80310d722ac4016801f0e5100b6310802d00a21c5c05f804f00650146310804f0dae014400b83ab0e6101463108647007a16c41958397009e22741b7827b05da23d437a403d809e1b5c3988051002e00f41d58620807b1d3c3988051002e016438b804f0dae009401e4059809e1b5c3cc801a80a31cc43a7804f0dae00b40ed8ab300361c5c1e1834907362882027c73100a20d14027405180a2013e027801680a31cc41ef84c904620ea427a84f9058211ec11e882101f208ac2578470809f008c00f86210d1601140278717017e0662027c39b0d16235c05e891d000a1ae2022c50103061d3411b401f8046007c02786b9008a033434580d30dae178c16882cd020a01e423b818d03760e8c1328870809f007c02280d304121b5a00fc2390a02007c155804584720f1c2f1874f007a1b5c08380b500e605f40638a99005500f601e86b915661cc201ec1e10dea1a2c42080bd0eb20cb4519838313e21cc2019c8410dad00b6011868a80030004046401f8002007a014c00114b9009e00084f0804b00941cc893909521382012c02501960a445098ab901aa01ec16083cf07360d9c19f8ab5002e04e422d83a8804b0a444fb83cf0522292c1cd8ab9118603541478367035a1bfc478889300f6043c165888100ba11ca00eca790781005e4ec8025002e009c36680330e72007401680288067009c012803300621ab2019c025002e009c36680230cf2007425f823f008a136c019871c805b02bc54a4027800e007200bc017004a00740138741005211943a14017803a009446284c10552005c1c1802d0e720e2c338870a805b0f3401640258046009400e801702c200dc5688661142e19b2012c0b9004900a6417801c804b22cc0c98aa9004a06ec54581c70c610076011867d003a1bac0148745002e19040cb81f7093610dc13d827d13ee1c32016c5010302295c2f680590a4900a600e8025037606443204025883e21ec13b804e803b1d2400e8aa90e890076011867d0c8200b451b801d001a005c1e985d9046a109401f881d01f604040128073009a019c2588048804b08d40b989a2803311ec23e8060802f009400c84bf031e005a012c4cf002d00663a48641004619f400b801901721d1200cc19711d6158409d84c10d9d005e01189d9003219f4358801713d21d1200ec0230cfa0804320401793b2006400b86eb004619f4358861702721c3405f81d911b207ea00bc01913b2190430b80230cfa014400b873f0d620cb40ec88f504f60074386839b088607d4306401d817e07ec0c989d7084600a200bc9d90032185c011867d0d6207640c1826d0e1a02fc0fd8193073e01940dc8017083a06d200cc01d00322184459841f05260a340c9803d009d0076011801d0c5218c42f589930c7100765688019803a008c33c86ad0c2a07644c5870b004a006403540258046009433c406b8e3a266439c405193b2) (ReplayFast.packedGroup 5 0xcc0f9804f03fa064c003806900ed001e0ed800b03f2004c02780068017004c0ed800b00c6262c028400b8052011c00580b2804f004c0f98085019223b40304013804e05840094015803201e2009c02711b2009c0f980010052005428280130ac2031426380ac804f00f4014801f11d60314013818b002b01ac4968014807b0aac013801f032e01dc042808100c60182014c055000200a403d803d016223b405e88dd018d015601e8075005201ec03180b0805301540118057005201d202bc0d50021015601e809f0046004402a805700ea076c032801f018207da032c03d013e008c008805500ae01d405c816d00c9015e000809700ae02c2034c8b300d1018e559801a8087010c47680ac80af02fc1ae403b815201bc01d882680ab09ec13e8861003d005e0c98197002d014e2c280a6807702a405f809a8057029c4da80a2800b00ec04b800515a222cc090803c800b020c00f805300ea001401540538106246c00f403b80a600ec00f4053800201d448d80828077000401d8074809b0874008804d006e0094067808c809b0aac07840198032077a024c0f30139010e03180bf00cd00fe02480368003009c20f80011166064c0d1819b038e06ec0668477109e2182013c2ab004e010c1558005007e029c0578065065a27c41e880ca80870aac0028079007f007c0008943007e010a024c0d70021010e02182ab003e008c02d80ab017603ba021c2ab004f0094013402b9286019200bc8b3003d00061558001002e00fc0428081005602da000c081002e0f6c01f8085008602941e98a070001010e00b80810086007c4f2817d083e01f41c188b3087a0a3402a4043807e021404089bb00c100fe00283d0804f0f4c00080f9002e009c00180b51201009e07c801701ee005c1ed800501f2009c04384cb09ea0eb4016c47b08fa0b04069402b87a62804000401781be005a013c0f9121e037a000c9c9046a01cc016817d153224cc013803f14ce134c0218053005600041358056804f299c013402d846a299c0718a99026e299c03f804d004f12c402485ce802f036400b806d0112022c07582ab07d9005e11a80d9004e00b4047807301ba005c06d81750055005e11a80d901ba01cc00b84091532010c015408f81c20394075402d81b200b407280eb01d20ca40ff402d81b2037411a8073011e2a6411685cf005608bc23a802c811f023c43280ea811f036411a8093111a055c047801681c705cc04940dd81ba038c07440f787b6240401e40eb81be0364075400d884a01ec05880fb05822adc2384009803e013c01180f70012003413380c101f903de011801f009e03dc09880c481ef)) (q (ReplayFast.packedGroup 4 0x1c4ba400b803e000c5058021073609ec020804b001e05a4040800b0801004600b80230002000c008803700ba016401880a28037005c00d8001004d00c63f18021004900a641d83dd00bd009e013827b005202dc030808101060294172802d12e900a60118005006200a4212809d00720262018c01f032e034401f80f4805300640028425005200e4028809712ea00b42bd4029800a109401180030142027c0158975017a11ec003839b003a080c22b40278006008439340258e4e000a010c39b05760c6419e401b800a28f400140198316001200bc0250005002600b80aa800b000c568800900060094568801f0046031400c80c308c2001200cc0230032020c0d780108033008c246803f035e02da00bc03701222acc04a400b81020f7403040038016008c022800301561324046803700b600041ee89f300b213d401f807101d9002e0018023011a02ac1a080950016007c02680a3124a016c009c031046d002e0118003012a00a405c80190121001e23d847d01a5000e001800b004e0202001c017000e002c00980290036000c02380b3098e25d4062847b0982109404381d903f6008445282c10ffe039a010c013001607cc014802100760b9c49e81ca8037004c4c48051001602642c2801a800f001c005803500ce004c021400b846e) (ReplayFast.packedGroup 3 0x9d90026001400180b5000200640068009000e2ac40574007803200140018001016a003400480070029002605a8035015a001e4ba802d0ff9000e00180010032008c004839b01fe0072000c0170002000c008800715a2002c05b801f032e0064029832d039a025a005c0b7003e065c04e81cd0131001e0018ad10022005c0008019000e02c403d8083012e027c4f888f5070609ec00582be800f007c0088017003612a4011800104620064001800b004a09ec007800701420344014802b0736139c511400785ca0bac1608007005d003e0248098800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15799 : (runProg 6 (evenMask 217) (s15799,get4 s15799 0) p15799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h88 h96 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15799 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1336 u92 92),(R (R (R Z2478 u46 46) u64 64) u176 176),Z4977⟩,⟨(R (R Z297 u72 72) u86 86),(R Z1734 u36 36),(R u63 Z2834 63),Z5398⟩,⟨Z628,(R Z1976 u118 118),(R u126 (R u96 Z3306 96) 126),(R Z5755 u107 107)⟩,⟨(R u96 Z800 96),(R Z2215 u171 171),Z3823,(R (R (R Z6808 u28 28) u68 68) u92 92)⟩⟩,⟨⟨(R u65 Z28 65),Z1461,(R u121 Z2541 121),Z5045⟩,⟨Z387,Z1765,(R u121 Z2951 121),(R Z5470 u120 120)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u71 Z2018 71),Z3386,(R (R Z5793 u107 107) u120 120)⟩,⟨(R u84 Z905 84),(R u76 Z2287 76),Z4306,(R (R Z7097 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z1569 63),(R Z2611 u118 118),(R Z5290 u86 86)⟩,⟨(R Z461 u12 12),Z1871,(R u57 Z3020 57),(R Z5542 u107 107)⟩,⟨(R u7 Z710 7),(R u57 Z2086 57),Z3472,Z5823⟩,⟨(R Z1049 u53 53),(R u126 Z2377 126),Z4582,(R (R Z7528 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u1 Z1666 1),Z2667,Z5374⟩,⟨(R u76 Z522 76),Z1931,(R Z3120 u92 92),Z5712⟩,⟨(R u71 Z748 71),Z2171,Z3649,(R (R Z6194 u28 28) u92 92)⟩,⟨(R u121 Z1265 121),Z2423,Z4687,(R (R Z7742 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z1341,Z2490,(R Z5018 u120 120)⟩,⟨(R u71 Z324 71),(R u100 Z1739 100),(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z5405 u120 120)⟩,⟨Z638,(R u7 Z1986 7),Z3326,Z5761⟩,⟨(R u65 Z845 65),Z2248,Z4114,(R (R (R Z6847 u28 28) u68 68) u92 92)⟩⟩,⟨⟨(R u65 Z33 65),(R Z1495 u125 125),(R u121 Z2548 121),(R Z5200 u86 86)⟩,⟨(R u1 Z401 1),(R u100 Z1792 100),(R u121 Z2956 121),(R (R Z5478 u107 107) u120 120)⟩,⟨Z682,(R u71 Z2023 71),Z3413,(R (R Z5799 u107 107) u120 120)⟩,⟨Z917,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4337,(R (R Z7254 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1585 96),Z2620,(R (R Z5304 u86 86) u120 120)⟩,⟨(R u76 Z469 76),Z1899,(R u63 (R u57 Z3030 57) 63),(R Z5553 u107 107)⟩,⟨(R u7 Z719 7),(R u121 Z2115 121),Z3517,(R Z5835 u120 120)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R u126 Z2386 126),(R Z4595 u107 107),(R (R Z7588 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u65 Z1692 65),(R (R Z2691 u20 20) u36 36),(R Z5379 u120 120)⟩,⟨(R u76 Z576 76),(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 Z3203 126),(R Z5723 u107 107)⟩,⟨Z758,Z2185,Z3670,(R (R Z6410 u28 28) u92 92)⟩,⟨(R u121 Z1274 121),(R Z2449 u107 107),(R Z4723 u120 120),(R (R Z7751 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1386,Z2503,(R (R Z5026 u107 107) u120 120)⟩,⟨(R u71 Z331 71),(R u100 Z1749 100),(R (R (R (R Z2902 u24 24) u54 54) u64 64) u184 184),(R Z5415 u120 120)⟩,⟨Z650,(R u7 Z1995 7),Z3355,Z5769⟩,⟨(R u65 Z856 65),(R (R Z2267 u12 12) u36 36),(R Z4235 u86 86),(R (R Z6936 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z38 1),(R u126 (R u96 Z1530 96) 126),Z2576,(R Z5214 u86 86)⟩,⟨(R u65 Z422 65),(R u100 Z1845 100),(R u121 Z2963 121),Z5486⟩,⟨Z699,(R Z2053 u36 36),Z3427,(R Z5805 u107 107)⟩,⟨(R u84 Z952 84),Z2325,Z4394,Z7378⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1635 96),Z2651,Z5333⟩,⟨(R u76 Z479 76),(R u117 Z1905 117),(R u121 Z3059 121),Z5566⟩,⟨(R u7 Z725 7),(R u121 Z2128 121),Z3613,(R Z5844 u120 120)⟩,⟨(R u7 Z1145 7),(R u126 Z2393 126),(R Z4615 u107 107),(R (R Z7592 u28 28) u92 92)⟩⟩,⟨⟨Z265,(R u65 Z1700 65),(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5384 u107 107)⟩,⟨(R (R u76 Z595 76) u92 92),Z1954,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z5738⟩,⟨(R (R Z783 u12 12) u32 32),Z2191,Z3696,(R (R Z6558 u28 28) u92 92)⟩,⟨(R u121 Z1280 121),(R (R Z2453 u107 107) u127 127),(R Z4935 u86 86),(R (R Z7756 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1391 u92 92),(R u57 Z2509 57),Z5036⟩,⟨(R u7 Z338 7),(R u100 Z1754 100),(R u57 Z2941 57),Z5462⟩,⟨Z654,(R u71 Z2010 71),Z3375,Z5781⟩,⟨(R u84 Z892 84),(R u100 Z2282 100),(R Z4278 u107 107),(R (R Z6996 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z44 1),(R u126 (R u96 Z1542 96) 126),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5269 u86 86)⟩,⟨(R u65 Z431 65),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u126 (R u121 Z2997 121) 126),Z5497⟩,⟨Z703,(R u100 Z2061 100),Z3445,Z5817⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z2344 u125 125),Z4547,(R (R Z7450 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 (R u88 Z1646 88) 96),(R Z2661 u116 116),Z5367⟩,⟨Z491,Z1919,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5579⟩,⟨(R u71 Z740 71),(R (R (R Z2157 u46 46) u58 58) u170 170),Z3642,(R Z5860 u120 120)⟩,⟨(R u57 Z1239 57),Z2402,Z4644,(R (R Z7596 u28 28) u92 92)⟩⟩,⟨⟨Z291,Z1706,(R (R u117 Z2771 117) u125 125),Z5391⟩,⟨Z599,(R Z1971 u118 118),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5745⟩,⟨(R u76 Z791 76),Z2198,Z3750,Z6662⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2463,(R Z4949 u120 120),(R (R Z7767 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1337 u92 92),Z2485,Z5010⟩,⟨(R u7 Z304 7),(R Z1735 u36 36),(R u63 Z2843 63),(R Z5400 u120 120)⟩,⟨Z631,Z1977,Z3317,(R Z5756 u107 107)⟩,⟨(R u96 (R u76 Z803 76) 96),Z2242,Z3854,(R (R (R Z6839 u28 28) u68 68) u92 92)⟩⟩,⟨⟨(R u65 Z30 65),(R (R (R Z1469 u30 30) u61 61) u157 157),(R u121 Z2542 121),Z5049⟩,⟨(R u1 Z389 1),(R Z1787 u36 36),(R u121 Z2952 121),Z5471⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u71 Z2019 71),Z3388,(R Z5794 u107 107)⟩,⟨(R u84 Z906 84),(R u100 (R u76 Z2288 76) 100),Z4307,Z7183⟩⟩,⟨⟨(R u65 Z70 65),(R Z1574 u32 32),(R (R Z2612 u116 116) u118 118),(R Z5292 u86 86)⟩,⟨(R Z462 u12 12),Z1893,(R u57 Z3021 57),Z5544⟩,⟨(R u7 Z713 7),(R u57 Z2089 57),Z3475,(R Z5825 u120 120)⟩,⟨(R u117 Z1067 117),(R u126 Z2380 126),Z4583,(R (R (R Z7529 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u1 Z1672 1),Z2668,Z5375⟩,⟨(R u76 Z525 76),Z1937,(R (R Z3123 u92 92) u116 116),(R Z5714 u120 120)⟩,⟨(R u71 Z749 71),Z2177,Z3651,Z6282⟩,⟨(R u121 Z1268 121),Z2429,Z4688,(R (R Z7743 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1358,Z2498,Z5019⟩,⟨(R u71 Z326 71),(R u100 Z1740 100),Z2884,Z5406⟩,⟨Z641,(R u7 Z1987 7),Z3351,Z5762⟩,⟨(R u65 Z847 65),Z2254,Z4115,(R Z6864 u68 68)⟩⟩,⟨⟨(R u65 Z34 65),(R Z1496 u125 125),(R u121 (R u117 Z2550 117) 121),(R Z5201 u86 86)⟩,⟨(R u65 Z415 65),(R u100 Z1794 100),(R u121 Z2957 121),(R Z5479 u107 107)⟩,⟨Z683,Z2030,Z3422,(R Z5800 u107 107)⟩,⟨(R Z940 u20 20),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4342,Z7273⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1591,Z2623,(R Z5305 u86 86)⟩,⟨(R u76 Z470 76),(R u117 Z1900 117),(R u63 (R u57 Z3031 57) 63),(R Z5557 u107 107)⟩,⟨(R u7 Z720 7),(R u121 Z2117 121),Z3519,Z5838⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u126 Z2388 126),(R Z4598 u107 107),(R (R Z7589 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u65 Z1694 65),(R (R Z2692 u20 20) u36 36),Z5380⟩,⟨(R u76 Z579 76),(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 Z3205 126),Z5730⟩,⟨Z773,Z2186,Z3689,(R (R Z6534 u28 28) u92 92)⟩,⟨(R u121 Z1276 121),(R (R Z2450 u107 107) u127 127),(R Z4929 u86 86),(R (R (R Z7752 u28 28) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1388 u92 92),Z2504,(R Z5027 u107 107)⟩,⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R u100 Z1750 100),(R (R (R (R Z2904 u24 24) u54 54) u64 64) u184 184),Z5424⟩,⟨Z651,(R u7 Z1996 7),Z3357,(R Z5771 u120 120)⟩,⟨Z864,(R (R Z2268 u12 12) u36 36),(R Z4246 u86 86),(R (R Z6961 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u126 Z1533 126),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5228 u86 86)⟩,⟨(R u65 Z424 65),(R u100 Z1846 100),(R (R u121 Z2964 121) u125 125),Z5488⟩,⟨Z700,(R Z2055 u36 36),Z3430,(R (R Z5808 u107 107) u120 120)⟩,⟨Z958,Z2334,Z4414,Z7383⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 (R u88 Z1640 88) 96),Z2656,Z5338⟩,⟨(R u76 Z480 76),(R u117 Z1909 117),(R (R Z3069 u107 107) u127 127),(R Z5569 u120 120)⟩,⟨(R u71 Z733 71),(R Z2131 u107 107),Z3632,(R Z5850 u120 120)⟩,⟨(R u7 Z1146 7),(R u126 Z2394 126),Z4623,(R (R Z7593 u28 28) u92 92)⟩⟩,⟨⟨Z267,(R u65 Z1701 65),(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5385 u107 107)⟩,⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z1957,(R u63 Z3231 63),(R Z5740 u120 120)⟩,⟨(R u96 Z787 96),Z2194,Z3725,(R (R (R Z6562 u28 28) u92 92) u116 116)⟩,⟨Z1288,Z2454,Z4942,(R (R Z7760 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),(R u57 Z2522 57),Z5037⟩,⟨(R u7 Z339 7),Z1755,(R u57 Z2946 57),(R Z5464 u107 107)⟩,⟨Z657,(R u71 Z2012 71),Z3382,(R Z5786 u120 120)⟩,⟨(R u84 Z894 84),(R u100 (R u76 Z2283 76) 100),Z4286,(R (R Z6998 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u126 Z1545 126),Z2596,(R (R Z5274 u86 86) u120 120)⟩,⟨Z436,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R u126 (R u121 Z2998 121) 126),(R Z5500 u120 120)⟩,⟨Z704,(R u100 Z2067 100),Z3469,Z5818⟩,⟨Z1023,(R Z2345 u125 125),(R Z4554 u107 107),(R (R Z7452 u28 28) u92 92)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u96 (R u88 Z1652 88) 96),(R Z2662 u116 116),(R Z5370 u120 120)⟩,⟨Z493,Z1924,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5584 u120 120)⟩,⟨(R u71 Z742 71),(R (R (R Z2159 u46 46) u58 58) u170 170),Z3644,(R (R (R Z5990 u28 28) u68 68) u92 92)⟩,⟨(R u57 Z1242 57),(R u63 Z2404 63),Z4666,(R (R Z7733 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z1712,Z2825,(R Z5394 u120 120)⟩,⟨Z609,(R Z1973 u118 118),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5750 u120 120)⟩,⟨(R u96 Z794 96),Z2204,Z3756,Z6678⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2472,Z4950,(R (R (R Z7768 u28 28) u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1338 u92 92),Z2487,(R Z5012 u107 107)⟩,⟨(R u7 Z305 7),(R Z1736 u36 36),(R Z2848 u53 53),Z5401⟩,⟨Z632,(R u7 Z1981 7),Z3318,(R (R Z5758 u107 107) u120 120)⟩,⟨Z811,Z2243,Z3866,(R (R (R Z6845 u28 28) u68 68) u92 92)⟩⟩,⟨⟨(R u65 Z31 65),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 (R u117 Z2544 117) 121),(R Z5054 u120 120)⟩,⟨(R u1 Z392 1),(R Z1788 u36 36),(R u121 Z2953 121),(R Z5474 u107 107)⟩,⟨Z679,(R u71 Z2021 71),Z3390,(R Z5796 u107 107)⟩,⟨Z910,Z2295,(R Z4334 u107 107),(R (R Z7217 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1580 96),Z2613,(R Z5296 u86 86)⟩,⟨(R Z464 u12 12),(R Z1894 u53 53),(R u57 Z3022 57),Z5549⟩,⟨(R u7 Z714 7),(R u57 Z2095 57),Z3498,Z5826⟩,⟨(R (R Z1070 u86 86) u87 87),(R u126 Z2382 126),(R Z4590 u107 107),(R (R Z7530 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u1 Z1675 1),Z2671,Z5376⟩,⟨(R Z545 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 Z3200 126),Z5715⟩,⟨(R u71 Z751 71),Z2180,Z3661,Z6338⟩,⟨(R u121 Z1270 121),Z2431,Z4702,(R (R Z7745 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1364 u28 28) u155 155),Z2501,(R Z5022 u107 107)⟩,⟨(R u71 Z327 71),(R u100 Z1741 100),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5409 u120 120)⟩,⟨Z646,(R u7 Z1990 7),Z3352,Z5766⟩,⟨(R u65 Z849 65),(R (R Z2264 u12 12) u36 36),(R Z4191 u86 86),(R (R Z6891 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z36 1),(R Z1497 u125 125),(R u121 (R u117 Z2551 117) 121),(R Z5202 u86 86)⟩,⟨(R u65 Z418 65),(R u100 Z1797 100),(R u121 Z2961 121),Z5482⟩,⟨Z685,Z2044,Z3424,(R Z5802 u107 107)⟩,⟨(R u84 Z945 84),(R (R (R Z2319 u46 46) u61 61) u173 173),Z4362,Z7278⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1605 u87 87) u127 127),Z2630,(R (R Z5310 u86 86) u120 120)⟩,⟨(R u76 Z477 76),Z1902,(R u121 Z3046 121),Z5560⟩,⟨(R u7 Z722 7),(R u121 Z2119 121),Z3524,(R Z5840 u120 120)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R u126 Z2390 126),(R Z4602 u107 107),(R (R Z7590 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1695 65),(R u117 Z2761 117),(R Z5382 u107 107)⟩,⟨(R u76 Z585 76),Z1951,(R u126 Z3206 126),Z5732⟩,⟨(R (R Z779 u12 12) u32 32),Z2187,Z3690,(R (R Z6542 u28 28) u92 92)⟩,⟨(R u121 Z1277 121),(R Z2451 u127 127),(R Z4930 u86 86),(R (R Z7753 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1389 u92 92),Z2505,Z5030⟩,⟨(R u7 Z335 7),(R u100 Z1752 100),(R u57 Z2939 57),(R Z5428 u120 120)⟩,⟨Z652,(R u7 Z1997 7),Z3359,Z5772⟩,⟨Z873,(R u100 Z2279 100),(R Z4247 u86 86),(R (R Z6993 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z40 1),(R u126 Z1536 126),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5233 u86 86)⟩,⟨(R u65 Z428 65),(R u100 Z1849 100),(R u126 (R u121 Z2992 121) 126),(R Z5491 u120 120)⟩,⟨Z701,(R u100 Z2057 100),Z3441,(R Z5809 u107 107)⟩,⟨(R Z969 u87 87),Z2336,Z4415,(R (R Z7413 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u96 (R u88 Z1641 88) 96),Z2658,Z5363⟩,⟨(R u76 Z481 76),(R u117 Z1911 117),Z3079,Z5570⟩,⟨(R u71 Z736 71),Z2136,Z3633,(R Z5854 u120 120)⟩,⟨(R u7 Z1148 7),Z2396,Z4641,(R (R Z7594 u28 28) u92 92)⟩⟩,⟨⟨Z268,(R u65 Z1703 65),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5387 u107 107) u120 120)⟩,⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z1961,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5741⟩,⟨Z788,Z2196,Z3729,(R (R Z6566 u28 28) u92 92)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z2459,Z4945,(R (R Z7763 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,(R u121 Z2535 121),(R Z5039 u120 120)⟩,⟨(R u7 Z341 7),Z1756,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5466⟩,⟨Z663,(R u71 Z2013 71),Z3384,(R Z5790 u107 107)⟩,⟨Z899,(R u76 Z2284 76),Z4288,(R (R (R Z6999 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z67 65),Z1553,(R (R Z2607 u116 116) u118 118),(R Z5275 u86 86)⟩,⟨Z440,(R (R u100 (R Z1869 u68 68) 100) u116 116),Z3018,Z5501⟩,⟨Z705,(R (R Z2080 u72 72) u120 120),Z3470,(R Z5820 u120 120)⟩,⟨Z1028,(R Z2346 u125 125),Z4557,(R (R Z7491 u28 28) u92 92)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R u96 (R Z1655 u92 92) 96),(R Z2663 u116 116),Z5371⟩,⟨(R Z514 u12 12),Z1925,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5708 u107 107)⟩,⟨(R u71 Z745 71),(R (R (R Z2161 u46 46) u58 58) u170 170),Z3645,(R Z6018 u68 68)⟩,⟨(R u57 Z1244 57),(R u63 Z2407 63),Z4667,(R (R Z7738 u28 28) u92 92)⟩⟩,⟨⟨(R Z295 u72 72),Z1729,(R u63 Z2830 63),Z5395⟩,⟨Z620,(R Z1974 u118 118),(R u126 Z3302 126),(R Z5753 u107 107)⟩,⟨(R u96 (R u76 Z796 76) 96),Z2207,Z3799,(R Z6761 u68 68)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2475 u46 46) u64 64) u176 176),Z4959,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1340 u92 92),Z2489,Z5014⟩,⟨(R u7 Z317 7),(R Z1738 u36 36),(R u117 Z2863 117),Z5403⟩,⟨Z635,(R u7 Z1984 7),Z3319,(R Z5759 u107 107)⟩,⟨(R u65 Z843 65),Z2245,Z3868,(R (R (R (R Z6846 u28 28) u68 68) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z32 65),Z1485,(R u121 Z2547 121),(R Z5198 u86 86)⟩,⟨(R u1 Z398 1),(R Z1790 u36 36),(R u121 Z2955 121),(R Z5475 u107 107)⟩,⟨Z680,(R u71 Z2022 71),Z3412,(R Z5797 u107 107)⟩,⟨(R Z915 u86 86),Z2310,(R Z4335 u107 107),(R (R Z7253 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1582 96),Z2619,(R Z5301 u86 86)⟩,⟨(R u76 Z467 76),(R Z1897 u53 53),(R u63 (R u57 Z3029 57) 63),(R Z5552 u107 107)⟩,⟨(R u7 Z716 7),(R u57 Z2097 57),Z3505,Z5830⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R u126 Z2384 126),(R Z4594 u107 107),(R (R Z7568 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u65 Z1689 65),Z2677,Z5377⟩,⟨(R u76 Z573 76),(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 Z3202 126),(R Z5718 u107 107)⟩,⟨Z754,Z2183,Z3663,Z6390⟩,⟨(R u121 Z1271 121),(R (R Z2448 u107 107) u127 127),(R Z4722 u120 120),(R (R Z7747 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1365 u28 28) u155 155),Z2502,(R Z5024 u107 107)⟩,⟨(R u71 Z329 71),Z1743,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),Z5410⟩,⟨Z647,(R u7 Z1992 7),Z3353,Z5768⟩,⟨(R u65 Z854 65),(R (R Z2266 u12 12) u36 36),(R Z4231 u86 86),Z6912⟩⟩,⟨⟨(R u1 Z37 1),(R Z1498 u125 125),Z2560,(R Z5206 u86 86)⟩,⟨(R u65 Z421 65),(R Z1817 u107 107),(R u121 Z2962 121),(R Z5485 u120 120)⟩,⟨Z689,(R Z2052 u36 36),Z3425,(R (R Z5804 u107 107) u120 120)⟩,⟨(R u84 Z947 84),(R (R Z2321 u61 61) u173 173),(R Z4386 u107 107),(R (R Z7322 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 (R u88 Z1634 88) 96),Z2632,Z5325⟩,⟨(R u76 Z478 76),(R u117 Z1903 117),(R u121 Z3048 121),Z5564⟩,⟨(R u7 Z723 7),(R u121 Z2126 121),Z3609,Z5841⟩,⟨(R u7 Z1143 7),(R u126 Z2391 126),(R Z4614 u107 107),(R (R Z7591 u28 28) u92 92)⟩⟩,⟨⟨Z247,(R u65 Z1698 65),(R u117 Z2764 117),(R Z5383 u107 107)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1952,(R u126 Z3209 126),Z5736⟩,⟨(R Z780 u12 12),Z2188,Z3691,(R (R Z6550 u28 28) u92 92)⟩,⟨(R u121 Z1279 121),(R (R Z2452 u107 107) u127 127),(R (R Z4934 u86 86) u120 120),(R (R Z7754 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1390 u92 92),Z2506,Z5034⟩,⟨(R u7 Z336 7),(R u100 Z1753 100),(R u57 Z2940 57),Z5429⟩,⟨Z653,(R u71 Z2007 71),Z3373,Z5777⟩,⟨Z882,(R u76 Z2281 76),(R Z4248 u86 86),(R (R Z6995 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z42 1),(R u126 (R u96 Z1539 96) 126),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5266 u86 86)⟩,⟨(R u65 Z430 65),(R u100 Z1855 100),(R u126 (R u121 Z2996 121) 126),Z5492⟩,⟨Z702,Z2058,Z3443,(R (R Z5814 u107 107) u120 120)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z2342 u125 125),Z4546,(R (R Z7444 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u96 Z1642 96),(R Z2660 u116 116),Z5366⟩,⟨(R u76 Z482 76),(R u117 Z1914 117),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5575⟩,⟨(R u71 Z739 71),Z2151,Z3641,Z5855⟩,⟨(R u7 Z1149 7),Z2401,Z4643,(R (R (R Z7595 u28 28) u92 92) u116 116)⟩⟩,⟨⟨Z269,(R u65 Z1704 65),(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5388 u107 107)⟩,⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z1963,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5744 u120 120)⟩,⟨(R u96 (R u76 Z790 76) 96),Z2197,Z3732,Z6642⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2461,Z4946,(R (R (R Z7766 u28 28) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1459,(R u121 (R u117 Z2538 117) 121),Z5040⟩,⟨(R u7 Z343 7),Z1763,(R u121 Z2949 121),Z5467⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u71 Z2016 71),Z3385,(R Z5791 u107 107)⟩,⟨(R u84 Z904 84),(R u100 (R u76 Z2286 76) 100),Z4291,Z7048⟩⟩,⟨⟨(R u65 Z68 65),(R u63 Z1566 63),(R (R Z2608 u116 116) u118 118),(R (R Z5283 u86 86) u107 107)⟩,⟨Z459,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R u63 (R u57 Z3019 57) 63),(R Z5506 u120 120)⟩,⟨(R u7 Z707 7),Z2083,Z3471,Z5821⟩,⟨(R Z1046 u53 53),(R Z2347 u125 125),Z4562,(R (R Z7522 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u1 Z1663 1),(R Z2664 u116 116),(R Z5373 u107 107)⟩,⟨(R Z515 u12 12),Z1928,(R (R Z3119 u92 92) u116 116),Z5710⟩,⟨(R u71 Z746 71),(R (R (R Z2162 u46 46) u58 58) u170 170),Z3647,Z6090⟩,⟨(R u57 Z1248 57),(R u63 Z2413 63),Z4686,(R (R (R Z7739 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z1733 u36 36),(R u63 Z2833 63),Z5397⟩,⟨Z621,(R Z1975 u118 118),(R u126 (R u96 Z3303 96) 126),(R Z5754 u107 107)⟩,⟨(R u76 Z797 76),(R Z2212 u171 171),Z3818,(R Z6776 u68 68)⟩,⟨Z1322,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4963 u120 120),Z1322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15799 ok15799)
