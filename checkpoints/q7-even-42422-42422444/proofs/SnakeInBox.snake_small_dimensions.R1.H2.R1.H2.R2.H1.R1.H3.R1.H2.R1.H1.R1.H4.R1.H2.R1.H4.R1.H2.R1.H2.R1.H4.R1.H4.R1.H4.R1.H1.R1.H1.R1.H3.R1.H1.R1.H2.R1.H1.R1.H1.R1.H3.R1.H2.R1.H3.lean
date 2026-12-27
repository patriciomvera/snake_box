import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20109 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053941275965440052) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8781559980984648679432) (lf 2886000675) (lf 2886000675)) (lf 13826056326) (lf 3162411)) (node (node (lf 1400971) (lf 102261024538682) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 891813891221798932) (lf 26941055131661) (lf 26941055131661)) (lf 62127843434573) (lf 98962489376779)) (node (node (lf 10134659219) (lf 6845890632) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 828753601236353050) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610245001371) (lf 7517011979)) (node (node (lf 6862900449933387776138) (lf 7674512142180183867400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 828759099599880230) (lf 12819292335) (lf 12819292335)) (lf 131407344681134) (lf 94563771940908))) (node (node (node (lf 1335435) (lf 837769593094619190) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 828747003226963980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 99739700883462732043010058) (lf 3342661)) (node (node (lf 7526974222789667537028) (lf 918839882871832640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 6493974572352735019030) (lf 3288719399) (lf 3288719399)) (lf 5839167571) (lf 102263910301754)) (node (node (lf 46732801187861) (lf 112157703045196) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 7969732118148251156512) (lf 101717107957911) (lf 101717107957911)) (lf 53332622901328) (lf 837755297430192156)) (node (node (lf 88521223348365) (lf 828747002958528520) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 7453277332776530870314) (lf 106115624206496) (lf 106115624206496)) (lf 1777849) (lf 981879283209945132))) (node (node (node (lf 4630814725) (lf 100063074910262) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 891813890684928012) (lf 12282290339) (lf 12282290339)) (lf 43985633099844) (lf 3342703)) (node (node (lf 1695903) (lf 105559962189888) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 7674593214670058078230) (lf 16040452263) (lf 16040452263)) (lf 119311307530389) (lf 9060515912)) (node (node (lf 3691241495) (lf 6711672918) (lf 3691241495) (lf 3691241495)) (node (lf 12953526453) (lf 7453340377673756033056) (lf 12953526453) (lf 12953526453)) (lf 6778552356) (lf 918820092333621276)) (node (node (lf 6375858207) (lf 7969732104954111623176) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 909828291610361904) (lf 1613893) (lf 1613893)) (lf 3326217) (lf 837768491569725492))) (node (node (node (lf 581639) (lf 100062404050998) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 7969669061156398088212) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 837764098019508268)) (node (node (lf 11879456909) (lf 116554675683400) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 7453367393773962166294) (lf 12953460881) (lf 12953460881)) (lf 5973401673) (lf 119856096297046)) (node (node (lf 5972959253) (lf 7517012064) (lf 5972959253) (lf 5972959253)) (node (lf 1564735) (lf 828755800930730020) (lf 1564735) (lf 1564735)) (lf 131407411962059) (lf 7084369473998944649260)) (node (node (lf 6509830173) (lf 936849886690279432) (lf 6509830173) (lf 6509830173)) (node (lf 116561924366468) (lf 1071965575314260038) (lf 116561924366468) (lf 116561924366468)) (lf 3293463) (lf 981883680853655604)))) (node (node (node (node (lf 548899) (lf 98962758172724) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 8781623031379431981064) (lf 12013838499) (lf 12013838499)) (lf 48933703852103) (lf 3309867)) (node (node (lf 24740957888517) (lf 102262098395194) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741830492172) (lf 1071957876316946452) (lf 24741830492172) (lf 24741830492172)) (lf 62128917192781) (lf 98963563118603)) (node (node (lf 10403111059) (lf 128649974808648) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 882806692369694746) (lf 29140413874196) (lf 29140413874196)) (lf 120410617757850) (lf 128652189499498)) (node (node (lf 8043618172539877081226) (lf 6051207670890045292552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 891813892429758502) (lf 35738356162593) (lf 35738356162593)) (lf 7583957040) (lf 94564845682732))) (node (node (node (lf 1597603) (lf 864791190456238134) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 828752500785184780) (lf 99517413499043) (lf 99517413499043)) (lf 120410282221763) (lf 3293511)) (node (node (lf 1187979) (lf 981890277923536960) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 7453205264187376533526) (lf 4228243499) (lf 4228243499)) (lf 14295916739) (lf 105557948629003)) (node (node (lf 117110136283283) (lf 116554944135252) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 7969741125347505913888) (lf 105015642742935) (lf 105015642742935)) (lf 53332220182560) (lf 864776897073512476)) (node (node (lf 86321998758028) (lf 6493974564656153624584) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 936849888971980842) (lf 5033730115) (lf 5033730115)) (lf 1949886) (lf 94564845879340))) (node (node (node (lf 13221568645) (lf 954863184077553718) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 7453340366678639755276) (lf 1368229) (lf 1368229)) (lf 13758980237) (lf 112159246352395)) (node (node (lf 1140957193) (lf 105560633294912) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 7453250300183650320406) (lf 62126769446959) (lf 62126769446959)) (lf 118761551708308) (lf 7516782599)) (node (node (lf 819742003734659206) (lf 6845923414) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 8781532972581023940640) (lf 1531963) (lf 1531963)) (lf 531485236082262086) (lf 85768618639388)) (node (node (lf 14966595743) (lf 7969741112153366380552) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 7969885249331675054128) (lf 46734412161093) (lf 46734412161093)) (lf 3260685) (lf 864790089333997620))) (node (node (node (lf 1630343) (lf 864793387868880954) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 7453205263087864905748) (lf 58827831894059) (lf 58827831894059)) (lf 14027448523) (lf 918828891312324652)) (node (node (lf 14026940553) (lf 116555749425224) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 7674737329858134196246) (lf 3959857203) (lf 3959857203)) (lf 6510288969) (lf 9060532310)) (node (node (lf 48380659269640) (lf 7517028452) (lf 48380659269640) (lf 48380659269640)) (node (lf 11732417495893935505438) (lf 7453277329477995986980) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1925325) (lf 819749696892747820)) (node (node (lf 6510092321) (lf 7453340364479616499720) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 999913478834339920) (lf 47834058006599) (lf 47834058006599)) (lf 3277083) (lf 1053941275965325364)))) (node (node (node (node (lf 1204357) (lf 98963563511860) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 6051207673089068548108) (lf 15235080355) (lf 15235080355)) (lf 44535120437257) (lf 3309873)) (node (node (lf 81000834017446539126980612) (lf 105558888218688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 7674755343157132083220) (lf 11879686315) (lf 11879686315)) (lf 101553901350691461298487312) (lf 954863185889493046)) (node (node (lf 14161240211) (lf 954875277631717452) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 999900282681540634) (lf 101167217918116) (lf 101167217918116)) (lf 53332690034767) (lf 774704905331245084)) (node (node (lf 15944730714125) (lf 828744803935240200) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 999900283486847014) (lf 4362469408) (lf 4362469408)) (lf 64877763379250) (lf 918828889500385324))) (node (node (node (lf 1409359877) (lf 918834384642572342) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 7453232280287582666764) (lf 99517413499013) (lf 99517413499013)) (lf 8634004080183119200394) (lf 3244363)) (node (node (lf 1695889) (lf 1053947873035206720) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 6272631657866327261206) (lf 7449600047) (lf 7449600047)) (lf 981901281160872082) (lf 116557561364552)) (node (node (lf 810733704834072708) (lf 1053958868151566420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855785096552431766) (lf 7969786161343779700768) (lf 855785096552431766) (lf 855785096552431766)) (lf 6778806339) (lf 918820090991411228)) (node (node (lf 2214846487) (lf 7453205256490795139080) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 7453376411968333201450) (lf 14161584323) (lf 14161584323)) (lf 3227907) (lf 1053936878321745964))) (node (node (node (lf 11074183301) (lf 981884780768084022) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 8191264172823892541452) (lf 1450149) (lf 1450149)) (lf 936861435992506508) (lf 819740903416971292)) (node (node (lf 2214731785) (lf 981896874993221704) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 855785094336987158) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 52232641372183) (lf 954875280517398604)) (node (node (lf 819742003734659206) (lf 119853479100506) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34088820228122) (lf 8781541979780278698016) (lf 34088820228122) (lf 34088820228122)) (lf 60480320979018) (lf 85769423978524)) (node (node (lf 12819095703) (lf 7674611221371986198536) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 909834889216999492) (lf 55531042021381) (lf 55531042021381)) (lf 3211535) (lf 864790090944610356))) (node (node (node (lf 79174032212100) (lf 981886979388538938) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 828753600833699860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 13893198023) (lf 94567328907308)) (node (node (lf 7674638256168252833928) (lf 128649974693960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 8191264178321450680342) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 119856096477274)) (node (node (lf 85231410240267290920763402) (lf 828739306377019400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 909828290805055524) (lf 106115691405471) (lf 106115691405471)) (lf 1957999) (lf 864785691287486508)) (node (node (lf 864779649745649808) (lf 7674728314962298044424) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151012419) (lf 7969903271426765963326) (lf 56630151012419) (lf 56630151012419)) (lf 3211553) (lf 918833286741590068)))) (node (node (node (node (lf 1204359) (lf 837769591081353270) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7231799293808627335180) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 3309887)) (node (node (lf 95118293049477) (lf 105559961960512) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686285) (lf 7453178242589612261398) (lf 11879686285) (lf 11879686285)) (lf 114912791199888) (lf 100064887046198)) (node (node (lf 3557007381) (lf 112157031841868) (lf 3557007381) (lf 3557007381)) (node (lf 101167217803412) (lf 8191264180520473935898) (lf 101167217803412) (lf 101167217803412)) (lf 14967070879) (lf 810733702350274588)) (node (node (lf 17594132365324) (lf 7674521149379438624776) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115288670369) (lf 7969885243834116915238) (lf 106115288670369) (lf 106115288670369)) (lf 15168323762) (lf 94564443144236))) (node (node (node (lf 2483134469) (lf 100062001168438) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 828759097855049740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388921925) (lf 3244369)) (node (node (lf 1302663) (lf 105559827939392) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 7969732112650693017622) (lf 11745452199) (lf 11745452199)) (lf 48384216547348) (lf 6443040775)) (node (node (lf 7822230220957683957892) (lf 119853210615894) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 909828290536620064) (lf 12416639157) (lf 12416639157)) (lf 128658095751330) (lf 85768350007324)) (node (node (lf 4228112411) (lf 6272631650169745866760) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 8781559999676346351658) (lf 15235342531) (lf 15235342531)) (lf 3178761) (lf 819754094670823476))) (node (node (node (lf 1105927) (lf 100062269800502) (lf 1105927) (lf 1105927)) (node (lf 1515697) (lf 6051207677487115059220) (lf 1515697) (lf 1515697)) (lf 6376005711) (lf 85771235803164)) (node (node (lf 5436088337) (lf 1053954470104891464) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 936849887629803542) (lf 106114751783085) (lf 106114751783085)) (lf 48934106603593) (lf 1053954470104891403)) (node (node (lf 2214780937) (lf 119854284456026) (lf 2214780937) (lf 2214780937)) (node (lf 104466155454634) (lf 7969930276531855818784) (lf 104466155454634) (lf 104466155454634)) (lf 16040943843) (lf 810742497637990444)) (node (node (lf 1318945) (lf 855785093397463048) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 909835988728627270) (lf 116561924366530) (lf 116561924366530)) (lf 3326223) (lf 864790092018352180))) (node (node (node (lf 352267) (lf 1053944574500208698) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 828759098391920660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 16040714439) (lf 98965106786356)) (node (node (lf 1812127763) (lf 119853613269064) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 828750302701420570) (lf 12282388643) (lf 12282388643)) (lf 51683154018330) (lf 6845890571)) (node (node (lf 102815008792731) (lf 5903624711100845686792) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 7969885242734605287460) (lf 12953575583) (lf 12953575583)) (lf 62129856897071) (lf 8633941012189639344172)) (node (node (lf 105563922071696) (lf 7969885227341442498568) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217785703672605851654) (lf 7969930296323065118788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3211559) (lf 954862084565925940))))) (node (node (node (node (node (lf 548869) (lf 98963563397172) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 7969930263337716285448) (lf 3422871587) (lf 3422871587)) (lf 44535120453701) (lf 3195179)) (node (node (lf 1663115) (lf 102262098280506) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 909828289731313684) (lf 24741897609229) (lf 24741897609229)) (lf 62127843434569) (lf 98965375418420)) (node (node (lf 10403094675) (lf 128649974775880) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7453232287984164061210) (lf 1482805) (lf 1482805)) (lf 122060489244874) (lf 128649974824971)) (node (node (lf 8043492070650799079562) (lf 7969660047360073564168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 7453277330577507614758) (lf 12819292319) (lf 12819292319)) (lf 62129856716849) (lf 981879282807144492))) (node (node (node (lf 1597579) (lf 837769593765707830) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 7453178237092054122508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 99740291179273090748661770) (lf 3162439)) (node (node (lf 7527046280383705464964) (lf 954868679890862144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 828750302432985110) (lf 4228259887) (lf 4228259887)) (lf 6107603027) (lf 102263910432826)) (node (node (lf 83418980840616371454885892) (lf 1053954470507790412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091735) (lf 828753601639006240) (lf 105015777091735) (lf 105015777091735)) (lf 436900846807679008) (lf 837755298369716252)) (node (node (lf 720662262378037388) (lf 7453178234893030866952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 7969786166841337839658) (lf 106115221553312) (lf 106115221553312)) (lf 1769656) (lf 981879283612598316))) (node (node (node (lf 9463472261) (lf 918834387058524214) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 909828289194442764) (lf 12282355879) (lf 12282355879)) (lf 43985633099788) (lf 3252619)) (node (node (lf 1695919) (lf 1053947873035321408) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 7969741119849947774998) (lf 16040583343) (lf 16040583343)) (lf 117112149942421) (lf 9328951368)) (node (node (lf 5838921751) (lf 6845890646) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 7305793446681575456800) (lf 12953526453) (lf 12953526453)) (lf 56631493189671) (lf 954848889621086236)) (node (node (lf 10805829787) (lf 828753600028393480) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 936849889374634032) (lf 42336097181763) (lf 42336097181763)) (lf 3178765) (lf 837768493180338228))) (node (node (node (lf 1122439) (lf 100063075139638) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 828747003763834900) (lf 32438747504683) (lf 32438747504683)) (lf 6375989319) (lf 94562832187399)) (node (node (lf 14026940557) (lf 116554944118856) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 7674728322658879438870) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332287332425) (lf 9060483158)) (node (node (lf 5972860937) (lf 128649974825056) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244535) (lf 7453250307880231714852) (lf 35738356244535) (lf 35738356244535)) (lf 131407411962027) (lf 819749695013699628)) (node (node (lf 53330676293661) (lf 972878683709308936) (lf 53330676293661) (lf 53330676293661)) (node (lf 43435608825923) (lf 936859785516154954) (lf 43435608825923) (lf 43435608825923)) (lf 3162395) (lf 98962489540660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962892390452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 828743704692031500) (lf 15235063971) (lf 15235063971)) (lf 44535120453641) (lf 3326251)) (node (node (lf 42334217805837) (lf 102262098411578) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299260428) (lf 7453340371076686266388) (lf 26391299260428) (lf 26391299260428)) (lf 62128917192777) (lf 864791193073483830)) (node (node (lf 12013723795) (lf 7517012040) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 891813891624452122) (lf 3557064724) (lf 3557064724)) (lf 999919527894007962) (lf 774704902646890524)) (node (node (lf 1286173) (lf 6124994647185017716744) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 909828290939273254) (lf 4362584112) (lf 4362584112)) (lf 811091) (lf 1053936877918814252))) (node (node (node (lf 7158066364012550996100) (lf 864791190724673590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 7453223273088327909388) (lf 12148121765) (lf 12148121765)) (lf 129207314784459) (lf 3342663)) (node (node (lf 1187975) (lf 105559559422016) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 7674566193072293806102) (lf 7449468971) (lf 7449468971)) (lf 14295916691) (lf 981890281211904064)) (node (node (lf 117108525670533) (lf 116555749441620) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530086) (lf 6494019613846566944800) (lf 855785096552530086) (lf 855785096552530086)) (lf 1859683) (lf 864776897207730204)) (node (node (lf 87971467526284) (lf 828750301493461000) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 1071957877793341482) (lf 5033746499) (lf 5033746499)) (lf 1818814) (lf 1053936877919010860))) (node (node (node (lf 10000375941) (lf 981884780365398070) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 7674728317161321299980) (lf 1450151) (lf 1450151)) (lf 14027432133) (lf 9060401163)) (node (node (lf 2214731789) (lf 1053947873438023744) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 828759098526138390) (lf 35737416605713) (lf 35737416605713)) (lf 117112082825364) (lf 9060614216)) (node (node (lf 86871553228934) (lf 7517012054) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 7453376406470775062560) (lf 34638576050203) (lf 34638576050203)) (lf 531485236082262054) (lf 1053928081825988636)) (node (node (lf 10671579287) (lf 6494019600652427411464) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 7969930285327948841008) (lf 55530505183301) (lf 55530505183301)) (lf 3293453) (lf 7822284277342989189172))) (node (node (node (lf 1122313) (lf 918836583665827898) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 7969714097152671875092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14027448519) (lf 94567328825388)) (node (node (lf 11879587985) (lf 119852807929928) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 7969885235038023893014) (lf 3557187603) (lf 3557187603)) (lf 1777876) (lf 9328967766)) (node (node (lf 1269787) (lf 6051162634893771505672) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 7969786163542802956324) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1925293) (lf 819749697026965548)) (node (node (lf 87046201075363972919820304) (lf 7969849198544423469064) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 7453367415764194721854) (lf 56630151028807) (lf 56630151028807)) (lf 3293467) (lf 98963563282484)))) (node (node (node (node (lf 1335429) (lf 98963563528244) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 6272568601973985820684) (lf 12013887651) (lf 12013887651)) (lf 48933166948361) (lf 3211583)) (node (node (lf 81000834017453136398098442) (lf 981890277923422272) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 8191264177221939052564) (lf 95119232770189) (lf 95119232770189)) (lf 14027440332) (lf 100064886964278)) (node (node (lf 1220629) (lf 954875278705459276) (lf 1220629) (lf 1220629)) (node (lf 101167217918100) (lf 7453340374375221149722) (lf 101167217918100) (lf 101167217918100)) (lf 53332690001999) (lf 810733699665920028)) (node (node (lf 18143888187405) (lf 7231799291609604079624) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1071957877524906022) (lf 106115691389105) (lf 106115691389105)) (lf 1859795) (lf 954857685445673004))) (node (node (node (lf 2483101701) (lf 954863182198407222) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 828755799320117260) (lf 810742502000967812) (lf 810742502000967812)) (lf 8634058124478226456714) (lf 3342667)) (node (node (lf 1302667) (lf 105560633163840) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 6493992586751244533782) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 9060401224)) (node (node (lf 954848892909928580) (lf 116555078467668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 8781442900588476366880) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181492323) (lf 954848888547246108)) (node (node (lf 4228128799) (lf 7674566185375712411656) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 7674755355251759988778) (lf 15235326147) (lf 15235326147)) (lf 3293443) (lf 7084369478396991160372))) (node (node (node (lf 13221666949) (lf 981884781170737206) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 8781559983183671934988) (lf 12416491657) (lf 12416491657)) (lf 1695823) (lf 85770967253020)) (node (node (lf 3288473609) (lf 112156629106760) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 882806692101259286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 4353854988144777773078) (lf 112159514869836)) (node (node (lf 2214780949) (lf 119853613318234) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276715) (lf 7674755349754201849888) (lf 105015911276715) (lf 105015911276715)) (lf 60480320978986) (lf 1053928082228723740)) (node (node (lf 14966579351) (lf 828759097586614280) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 936856486981271620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3244303) (lf 864790091213045812))) (node (node (node (lf 1138699) (lf 102261024423994) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 7453232284685629177876) (lf 129205167022243) (lf 129205167022243)) (lf 14966972619) (lf 1053936877918584843)) (node (node (lf 1204243) (lf 7516897352) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8781559988681230073878) (lf 12148170915) (lf 12148170915)) (lf 50033349713947) (lf 6711672843)) (node (node (lf 85232590831888008332066826) (lf 7453115184498247565320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 936849888569327652) (lf 12953575611) (lf 12953575611)) (lf 62129856929895) (lf 7822284272944942678060)) (node (node (lf 88521290514576) (lf 7969876220142187741192) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687883331) (lf 8191264200311683235902) (lf 56630687883331) (lf 56630687883331)) (lf 3195173) (lf 918833287546896436)))) (node (node (node (node (lf 1335431) (lf 8043618185729653817398) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 7453160222693544607756) (lf 55528894275619) (lf 55528894275619)) (lf 58829979623499) (lf 3350935)) (node (node (lf 112710479093893) (lf 1053947873035092032) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185293) (lf 7969687076654419230742) (lf 11611185293) (lf 11611185293)) (lf 14027440272) (lf 100064618741814)) (node (node (lf 5704491029) (lf 112157702930508) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 7969930273233320935450) (lf 1499191) (lf 1499191)) (lf 122610177917086) (lf 819740898920677404)) (node (node (lf 88521223397525) (lf 7969669054559328321544) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 8191264187117543702566) (lf 869299194036617376) (lf 869299194036617376)) (lf 7986798679) (lf 94564711579692))) (node (node (node (lf 4630618117) (lf 100062269603894) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7453277316283856453644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535388921869) (lf 3342673)) (node (node (lf 1433735) (lf 105559962157120) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 828753600967917590) (lf 12819226795) (lf 12819226795)) (lf 46734747664404) (lf 9060483144)) (node (node (lf 954862087519248516) (lf 119853479051350) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526455) (lf 936849888300892192) (lf 12953526455) (lf 12953526455)) (lf 6778798148) (lf 85768618442780)) (node (node (lf 6375596059) (lf 6493992579054663139336) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 7969930282029413957674) (lf 14161633475) (lf 14161633475)) (lf 3211529) (lf 819754095073476660))) (node (node (node (lf 73735) (lf 100062404018230) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 828744804740546580) (lf 1450121) (lf 1450121)) (lf 7449747535) (lf 981870490002604060)) (node (node (lf 5436219409) (lf 112157702848584) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 999900282413105174) (lf 12953460909) (lf 12953460909)) (lf 5973401685) (lf 116557561380948)) (node (node (lf 5972959255) (lf 1053962167089184858) (lf 5972959255) (lf 5972959255)) (node (lf 104466155454618) (lf 8781623044573571514400) (lf 104466155454618) (lf 104466155454618)) (lf 16040943819) (lf 8633886968994110799916)) (node (node (lf 4362346527) (lf 882806691161735176) (lf 4362346527) (lf 4362346527)) (node (lf 954875284410613892) (lf 936857586492899398) (lf 954875284410613892) (lf 954875284410613892)) (lf 3195157) (lf 918833285130944564))) (node (node (node (lf 614411) (lf 102262098165818) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 7453277320681902964756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16040845519) (lf 918833285130780683)) (node (node (lf 3422740499) (lf 1053962166686400584) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 7453205266386399789082) (lf 12282388627) (lf 12282388627)) (lf 50033282596890) (lf 128649974775819)) (node (node (lf 120407194837147) (lf 828743704423596040) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 7969930278730879074340) (lf 12819325111) (lf 12819325111)) (lf 13503521126143666798638) (lf 864785693971841068)) (node (node (lf 1335331) (lf 7674755336560062316552) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 7969930297422576746566) (lf 113263053914246) (lf 113263053914246)) (lf 3227943) (lf 981883680853770292))))) (node (node (node (node (node (lf 286727) (lf 981883681256456244) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 8781587002582412951560) (lf 6644097059) (lf 6644097059)) (lf 48933166964805) (lf 3244331)) (node (node (lf 1155085) (lf 102261427273786) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 936849887495585812) (lf 26941055082509) (lf 26941055082509)) (lf 53331750395977) (lf 98962757812235)) (node (node (lf 12013707411) (lf 7516979272) (lf 12013707411) (lf 12013707411)) (node (lf 3557179428) (lf 7453250302382673575962) (lf 3557179428) (lf 3557179428)) (lf 122060489244826) (lf 7517028363)) (node (node (lf 8043618172539944263818) (lf 5682272789415183171592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084410014100092207262) (lf 855785095410728998) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7584202832) (lf 94564443029548))) (node (node (node (lf 1335443) (lf 864791188845625398) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 828750301761896460) (lf 11611185315) (lf 11611185315)) (lf 99740291233317385788735498) (lf 3211591)) (node (node (lf 7527046286980775231620) (lf 954868680830386240) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7231844335302459260950) (lf 7449485359) (lf 7449485359)) (lf 6107619411) (lf 105557948628999)) (node (node (lf 99516339626131) (lf 981901273039814740) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 7453232291282698944544) (lf 105015642841255) (lf 105015642841255)) (lf 53332622901280) (lf 864776895194464284)) (node (node (lf 87971467575444) (lf 7969687068957837836296) (lf 87971467575444) (lf 87971467575444)) (node (lf 1597507) (lf 891813892698193962) (lf 1597507) (lf 1597507)) (lf 16040845503) (lf 981879284283686956))) (node (node (node (lf 10000343173) (lf 954863183003811894) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 936849886958714892) (lf 819750800901554310) (lf 819750800901554310)) (lf 13758980293) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 105560633278528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 6494019608349008805910) (lf 1450033) (lf 1450033)) (lf 119311307415701) (lf 9060532296)) (node (node (lf 47832447049751) (lf 128649974775894) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515701) (lf 7453367399271520305184) (lf 1515701) (lf 1515701)) (lf 61029808136231) (lf 8634031075386093895708)) (node (node (lf 10805829783) (lf 7305658325498614562824) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 7453340386469849055280) (lf 55530236715075) (lf 55530236715075)) (lf 3195149) (lf 8633913994989921583156))) (node (node (node (lf 1237127) (lf 100063075156022) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 7453178241490100633620) (lf 32438613270563) (lf 32438613270563)) (lf 7449731143) (lf 94567060275244)) (node (node (lf 10805715081) (lf 116555078336584) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 7969876227838769135638) (lf 1466419) (lf 1466419)) (lf 6510288981) (lf 9328918614)) (node (node (lf 5972959241) (lf 7517028448) (lf 5972959241) (lf 5972959241)) (node (lf 35738356211743) (lf 7969759141945038684196) (lf 35738356211743) (lf 35738356211743)) (lf 131407411765419) (lf 8043600165833586163756)) (node (node (lf 4362346513) (lf 999900281473581064) (lf 4362346513) (lf 4362346513)) (node (lf 47833655337027) (lf 999910180299456586) (lf 47833655337027) (lf 47833655337027)) (lf 3195163) (lf 98962757976116)))) (node (node (node (node (lf 1106053) (lf 1053941275965521972) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 7453151215494289850380) (lf 11476983971) (lf 11476983971)) (lf 48933166964745) (lf 3178801)) (node (node (lf 80999653353768227677749252) (lf 918839882200711232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 7674737328758622568468) (lf 97318390292645) (lf 97318390292645)) (lf 101553310987325458780586000) (lf 100060390408199)) (node (node (lf 14161207443) (lf 128649974825032) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 909828290133966874) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 774704903586414620)) (node (node (lf 18143888236565) (lf 6272568599774962565128) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 936849888703545382) (lf 4362584096) (lf 4362584096)) (lf 811059) (lf 94565516771372))) (node (node (node (lf 1089541) (lf 864791190858891318) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 7969732107153134878732) (lf 11611185285) (lf 11611185285)) (lf 129207314768067) (lf 3162443)) (node (node (lf 1302673) (lf 105559827857472) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 7969714098252183502870) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 112159246352456)) (node (node (lf 117110136348821) (lf 116554944217172) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096552530070) (lf 7453250305681208459296) (lf 855785096552530070) (lf 855785096552530070)) (lf 6913040483) (lf 8633941003393546321948)) (node (node (lf 1302559) (lf 7231844327605877866504) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 7453340383171314171946) (lf 13356277955) (lf 13356277955)) (lf 15973728446) (lf 94565516967980))) (node (node (node (lf 11074117765) (lf 100062001283126) (lf 11074117765) (lf 11074117765)) (node (lf 1515687) (lf 7969885229540465754124) (lf 1515687) (lf 1515687)) (lf 14027432077) (lf 119856096296967)) (node (node (lf 3288473613) (lf 954875276826345544) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 7453277321781414592534) (lf 62126769446957) (lf 62126769446957)) (lf 118761551593620) (lf 7516782603)) (node (node (lf 100065692762246) (lf 7517028438) (lf 100065692762246) (lf 100065692762246)) (node (lf 34088820293674) (lf 7674737335355692335136) (lf 34088820293674) (lf 34088820293674)) (lf 1925227) (lf 85769423945756)) (node (node (lf 12819095707) (lf 828755799051681800) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 909831590682116158) (lf 55531042054213) (lf 55531042054213)) (lf 3326221) (lf 864790090273521716))) (node (node (node (lf 4899020805) (lf 954865381221662778) (lf 4899020805) (lf 4899020805)) (node (lf 90068884478223274941366282) (lf 828752501322055700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14966989007) (lf 981879286095626284)) (node (node (lf 14027071633) (lf 6443155528) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 7674755344256643710998) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 9060614230)) (node (node (lf 32437539397651) (lf 6272523563778688778248) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732412989545260630046) (lf 882806693040783396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1679533) (lf 819749697698054188)) (node (node (lf 106113677910173) (lf 7305793433487435923464) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 7453376422963449479230) (lf 56630687899719) (lf 56630687899719)) (lf 3326235) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597573) (lf 1053941276368257076) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 6493929530858903093260) (lf 15235113123) (lf 15235113123)) (lf 48933703852041) (lf 3244351)) (node (node (lf 95118293082253) (lf 105559559307328) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234469) (lf 7969930269934786052116) (lf 11611234469) (lf 11611234469)) (lf 114912791199888) (lf 981884783653765174)) (node (node (lf 3556941843) (lf 981896874993303628) (lf 3556941843) (lf 3556941843)) (node (lf 828761849185206420) (lf 7453376403172240179226) (lf 828761849185206420) (lf 828761849185206420)) (lf 52232909938767) (lf 7822230220953321111580)) (node (node (lf 17594132414484) (lf 7305586267904576503816) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389089) (lf 7453340380972290916390) (lf 106115691389089) (lf 106115691389089)) (lf 1859763) (lf 954857686519414828))) (node (node (node (lf 4630585349) (lf 100061330079798) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7453250294686092181516) (lf 1368103) (lf 1368103)) (lf 8634058124478159274122) (lf 3178833)) (node (node (lf 1433739) (lf 981890278326222912) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 828752501456273430) (lf 12819243183) (lf 12819243183)) (lf 46734814781461) (lf 9328836680)) (node (node (lf 954862087519248530) (lf 116555749556308) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 882806692772347936) (lf 106115288719541) (lf 106115288719541)) (lf 15772442819) (lf 85767678918684)) (node (node (lf 6375612447) (lf 7969714090555602108424) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 7969903260431649685546) (lf 13624729795) (lf 13624729795)) (lf 3318163) (lf 819754093060210740))) (node (node (node (lf 13221798021) (lf 8634058111277509328950) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 7969930265536739541004) (lf 1515685) (lf 1515685)) (lf 5436465227) (lf 85771235688476)) (node (node (lf 5435957257) (lf 112156897542216) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 891813891356016662) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1777753) (lf 112156897542155)) (node (node (lf 1543675913) (lf 119854284406874) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276699) (lf 8191264183819008819232) (lf 105015911276699) (lf 105015911276699)) (lf 60480320782378) (lf 810742495758942252)) (node (node (lf 14966841503) (lf 7453277314084833198088) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 999906881764573252) (lf 117111747289283) (lf 117111747289283)) (lf 3260687) (lf 864790091347263540))) (node (node (node (lf 106507) (lf 102261292859450) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 828755799856988180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040714443) (lf 94565516541963)) (node (node (lf 1543675923) (lf 119853210615880) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7969930271034297679894) (lf 12148170899) (lf 12148170899)) (lf 51683154083914) (lf 9328951392)) (node (node (lf 85232590957989897477251082) (lf 5534689829625983565832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575607) (lf 7453340379872779288612) (lf 12953575607) (lf 12953575607)) (lf 62129856929839) (lf 864785692227010604)) (node (node (lf 105563922088092) (lf 7453376393276635529224) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687948871) (lf 7674737355146901635140) (lf 56630687948871) (lf 56630687948871)) (lf 3227941) (lf 954862083492184116)))) (node (node (node (node (lf 1597575) (lf 837769592691966006) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 7674521151578461880332) (lf 55528894341157) (lf 55528894341157)) (lf 58829979639883) (lf 3195205)) (node (node (lf 112711552966797) (lf 105560633049152) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 6051252714582900473878) (lf 792728653582860428) (lf 792728653582860428)) (lf 14027423888) (lf 102263641669690)) (node (node (lf 3556941829) (lf 981896876469731404) (lf 3556941829) (lf 3556941829)) (node (lf 34638307581975) (lf 828752502127362080) (lf 34638307581975) (lf 34638307581975)) (lf 53332690018385) (lf 819740900933943324)) (node (node (lf 88521223397517) (lf 8191029983444245594120) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 7969930279830390702118) (lf 106115624272048) (lf 106115624272048)) (lf 7986798647) (lf 94564845797420))) (node (node (node (lf 2483200005) (lf 100062403821622) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 7969786150348663422988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 42336231399437) (lf 3318163)) (node (node (lf 1695879) (lf 1053947873035288640) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 7305658333195195957270) (lf 16040452267) (lf 16040452267)) (lf 48384216432660) (lf 6443040779)) (node (node (lf 3691175955) (lf 119853613269078) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 999900283084193824) (lf 12953526455) (lf 12953526455)) (lf 6778798116) (lf 1053928081825792028)) (node (node (lf 4228112407) (lf 828752500516749320) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 882806693846089776) (lf 15235375299) (lf 15235375299)) (lf 3227913) (lf 8633895980591412068404))) (node (node (node (lf 188423) (lf 1053942375477149750) (lf 188423) (lf 188423)) (node (lf 1515657) (lf 7231799298206673846292) (lf 1515657) (lf 1515657)) (lf 5302214727) (lf 85771235885084)) (node (node (lf 9731940489) (lf 116554004594760) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1071957876451164182) (lf 11879686289) (lf 11879686289)) (lf 53332287348809) (lf 116557561462868)) (node (node (lf 5972877321) (lf 6845923424) (lf 5972877321) (lf 5972877321)) (node (lf 104466155389082) (lf 828753601907441700) (lf 104466155389082) (lf 104466155389082)) (lf 16040943787) (lf 810742498443296812)) (node (node (lf 6509830175) (lf 891813890416492552) (lf 6509830175) (lf 6509830175)) (node (lf 112163408068740) (lf 972886383511928902) (lf 112163408068740) (lf 112163408068740)) (lf 3227927) (lf 954862082686779444))) (node (node (node (lf 1155211) (lf 918836586081779770) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 855785094202769428) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 918833289358835764)) (node (node (lf 5570224147) (lf 119854284357704) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 828752501724708890) (lf 12550824099) (lf 12550824099)) (lf 122610245066955) (lf 6845923339)) (node (node (lf 102814874558611) (lf 7305577260705321746440) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 828755801064947750) (lf 12819325103) (lf 12819325103)) (lf 16040943823) (lf 918828887084433452)) (node (node (lf 2617548835) (lf 7969903241739952013320) (lf 2617548835) (lf 2617548835)) (node (lf 113263053914246) (lf 8191327255104513048646) (lf 113263053914246) (lf 113263053914246)) (lf 3260711) (lf 98962489655348))))) (node (node (node (node (node (lf 286739) (lf 981883682330198068) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8191327221019652587528) (lf 11476967587) (lf 11476967587)) (lf 40136939708425) (lf 3260715)) (node (node (lf 24740957921293) (lf 1053944574500405306) (lf 24740957921293) (lf 24740957921293)) (node (lf 26391299309580) (lf 999900282278887444) (lf 26391299309580) (lf 26391299309580)) (lf 62127843418185) (lf 1053941275965161483)) (node (node (lf 14161191059) (lf 6845923400) (lf 14161191059) (lf 14161191059)) (node (lf 3557179412) (lf 7453277323980437848090) (lf 3557179412) (lf 3557179412)) (lf 122060489179290) (lf 128650377510923)) (node (node (lf 8043618171440365453450) (lf 5903633718300100444168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 882806693175001126) (lf 1581121) (lf 1581121)) (lf 7584202800) (lf 94564711465004))) (node (node (node (lf 1597587) (lf 8043645207327418089526) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 7453205258689818394636) (lf 12148056227) (lf 12148056227)) (lf 120410416455883) (lf 3227975)) (node (node (lf 81605370723245044590002182) (lf 954868680964603968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 7305631311597431685142) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 105562176553024)) (node (node (lf 117108525670547) (lf 116554675699796) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 7674593220167616217120) (lf 105015642841239) (lf 105015642841239)) (lf 53332622835744) (lf 864776896805077020)) (node (node (lf 87971467575436) (lf 6051252706886319079432) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 909828291207708714) (lf 4765294659) (lf 4765294659)) (lf 1949918) (lf 94564711661612))) (node (node (node (lf 11074084997) (lf 954863183272247350) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 999900281742016524) (lf 11879637157) (lf 11879637157)) (lf 112713566560397) (lf 3219847)) (node (node (lf 1187857) (lf 1053947873035337792) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 828755799991205910) (lf 35737416622125) (lf 35737416622125)) (lf 118761551708356) (lf 128651921014856)) (node (node (lf 84023517546408279781031942) (lf 7516979286) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581241) (lf 7674728328156437577760) (lf 1581241) (lf 1581241)) (lf 65427854647335) (lf 85768752775196)) (node (node (lf 12819112095) (lf 7453232278088559411208) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 7453376415266868084784) (lf 55530505150531) (lf 55530505150531)) (lf 3244301) (lf 837768494254080052))) (node (node (node (lf 1368199) (lf 1053942375879884854) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 828750302298767380) (lf 58827831877675) (lf 58827831877675)) (lf 7449862223) (lf 918828887084204043)) (node (node (lf 11879456905) (lf 1053958868151468104) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 7453376400973216923670) (lf 3691421747) (lf 3691421747)) (lf 5973385289) (lf 9328951382)) (node (node (lf 48380659286036) (lf 128650377511008) (lf 48380659286036) (lf 48380659286036)) (node (lf 96111964126363120197550110) (lf 828759099465662500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1071985919098699946) (lf 819749696624312364)) (node (node (lf 6509830161) (lf 1071957875511640072) (lf 6509830161) (lf 6509830161)) (node (lf 56629748359235) (lf 972891881070067792) (lf 56629748359235) (lf 56629748359235)) (lf 3244315) (lf 98962892193844)))) (node (node (node (node (lf 1138821) (lf 98963563479092) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 5903633720499123699724) (lf 12013854883) (lf 12013854883)) (lf 48933703852101) (lf 3211569)) (node (node (lf 81000833945388945089052676) (lf 954868679756546112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 7969885233938512265236) (lf 97318390292621) (lf 97318390292621)) (lf 101553901283135817486237712) (lf 100064618414134)) (node (node (lf 12013756563) (lf 128650377510984) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 936849887898239002) (lf 101716973625493) (lf 101716973625493)) (lf 53332690034775) (lf 774704904525938716)) (node (node (lf 18143888236557) (lf 6493929528659879837704) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738289045536) (lf 972878685722574886) (lf 35738289045536) (lf 35738289045536)) (lf 679987) (lf 918828888426643500))) (node (node (node (lf 872488965) (lf 864791191529979958) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 828753600296828940) (lf 12148056197) (lf 12148056197)) (lf 8043708269824413548682) (lf 3195211)) (node (node (lf 1433745) (lf 105559962075200) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8781370837496880168982) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 112159514787912)) (node (node (lf 117110136283269) (lf 116555078434900) (lf 117110136283269) (lf 117110136283269)) (node (lf 828762948696850582) (lf 7453277327278972731424) (lf 828762948696850582) (lf 828762948696850582)) (lf 7181475939) (lf 864776897878818844)) (node (node (lf 2214846491) (lf 7305631303900850290696) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 7453367404769078444074) (lf 13624713411) (lf 13624713411)) (lf 3195139) (lf 94565517017132))) (node (node (node (lf 13221601413) (lf 100063075024950) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 7674755338759085572108) (lf 1368201) (lf 1368201)) (lf 13758931085) (lf 810733704162213916)) (node (node (lf 5435957261) (lf 112155958018120) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 7969786155846221561878) (lf 62126769446929) (lf 62126769446929)) (lf 52232775720983) (lf 9329049672)) (node (node (lf 100066162565254) (lf 128650377510998) (lf 100066162565254) (lf 100066162565254)) (node (lf 34088820293658) (lf 7969885240535582031904) (lf 34088820293658) (lf 34088820293658)) (lf 61030076604459) (lf 1053928081826021404)) (node (node (lf 14966579355) (lf 7453250292487068925960) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 891820490707484740) (lf 55531042086981) (lf 55531042086981)) (lf 3162383) (lf 8043645206227906461748))) (node (node (node (lf 9740205138888510980100) (lf 102260353335354) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 7453223277486374420500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 16040730831) (lf 94564442800139)) (node (node (lf 14027202705) (lf 6711590984) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 7969903249436533407766) (lf 12282405043) (lf 12282405043)) (lf 52232909905995) (lf 119856096346202)) (node (node (lf 50031738724379) (lf 6493884492663606050824) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 891813892295540772) (lf 106115691405487) (lf 106115691405487)) (lf 15705145516) (lf 837764093523214380)) (node (node (lf 106113677893777) (lf 7453367386077380771848) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834057990211) (lf 7674755366246876266558) (lf 47834057990211) (lf 47834057990211)) (lf 3178785) (lf 918833286473154612)))) (node (node (node (node (lf 1138823) (lf 7084387493895012302902) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 828744804203675660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 396360752573235268) (lf 3277119)) (node (node (lf 112710479126669) (lf 105559827742784) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234445) (lf 828747003898052630) (lf 11611234445) (lf 11611234445)) (lf 114912791199888) (lf 100064618610742)) (node (node (lf 29139004465171) (lf 112156629188684) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517749035156) (lf 7674755346455666966554) (lf 99517749035156) (lf 99517749035156)) (lf 14967070927) (lf 810733701544968220)) (node (node (lf 17594132414476) (lf 7453160220494521352200) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691323553) (lf 7674737338654227218470) (lf 106115691323553) (lf 106115691323553)) (lf 1728691) (lf 981879282807259180))) (node (node (node (lf 1409392645) (lf 981884780365283382) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 7969759128750899150860) (lf 56628540203047) (lf 56628540203047)) (lf 1679437) (lf 3211601)) (node (node (lf 1695883) (lf 981890278728876096) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 7453223278585886048278) (lf 16040468655) (lf 16040468655)) (lf 48384216547396) (lf 119855827861576)) (node (node (lf 954862087049461892) (lf 116555749572692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 891813892027105312) (lf 12416639157) (lf 12416639157)) (lf 15772442787) (lf 981870486714122268)) (node (node (lf 2080595991) (lf 8781370829800298774536) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8191264189316566958122) (lf 14161600707) (lf 14161600707)) (lf 3350935) (lf 8043600170231632674868))) (node (node (node (lf 7231862348606289805445) (lf 981884781841825846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351817) (lf 5903633724897170210836) (lf 1351817) (lf 1351817)) (lf 5436465223) (lf 954848892238331932)) (node (node (lf 3288604689) (lf 112157031759944) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 909828289865531414) (lf 11879702701) (lf 11879702701)) (lf 53332287348821) (lf 112157031759883)) (node (node (lf 5972877333) (lf 119854284439642) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 8781559994178788212768) (lf 105015911211163) (lf 105015911211163)) (lf 58830449360938) (lf 810742497369554988)) (node (node (lf 8191210140627843104918) (lf 7969786148149640167432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1071964475802632260) (lf 117111747289221) (lf 117111747289221)) (lf 3293455) (lf 8633941016587685855284))) (node (node (node (lf 221195) (lf 102261427077178) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 7453250299084138692628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966972615) (lf 94567329038380)) (node (node (lf 1812111379) (lf 119853479051336) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8781623039076013375510) (lf 12550856883) (lf 12550856883)) (lf 51683154083866) (lf 6845890567)) (node (node (lf 85232590957989897410068490) (lf 5682263782215928414216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 7674737337554715590692) (lf 12953575599) (lf 12953575599)) (lf 62129856897103) (lf 8043645201829859950636)) (node (node (lf 105563922088080) (lf 7674737322161552801800) (lf 105563922088080) (lf 105563922088080)) (node (lf 98530627489893313900199942) (lf 7969885260326791331908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162407) (lf 954862083760619572)))) (node (node (node (node (lf 1204363) (lf 837769592960401462) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 6272586616372495335436) (lf 55528894275589) (lf 55528894275589)) (lf 58829979607107) (lf 3227973)) (node (node (lf 6346382602072256233604) (lf 7822338327135587500096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 6272613643467817746454) (lf 3288719403) (lf 3288719403)) (lf 1728595) (lf 102263910105146)) (node (node (lf 5704687637) (lf 112156897706060) (lf 5704687637) (lf 5704687637)) (node (lf 531458844581576726) (lf 7453223284083444187168) (lf 531458844581576726) (lf 531458844581576726)) (lf 53332689952801) (lf 819740901605031964)) (node (node (lf 86322065875085) (lf 8781325793804024987656) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 828759099868315690) (lf 106115624272032) (lf 106115624272032)) (lf 7986667575) (lf 94565516886060))) (node (node (node (lf 4630683653) (lf 1053942375476953142) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 882806691430170636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388872717) (lf 3285391)) (node (node (lf 1433759) (lf 105560633245760) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 7453232285785140805654) (lf 12819226791) (lf 12819226791)) (lf 119311307530437) (lf 9328918600)) (node (node (lf 5838659603) (lf 119854284357718) (lf 5838659603) (lf 5838659603)) (node (lf 1515703) (lf 1071957877122252832) (lf 1515703) (lf 1515703)) (lf 55531914428452) (lf 85769423749148)) (node (node (lf 6375596055) (lf 7453223270889304653832) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 891813893100847152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3293449) (lf 819754095744565300))) (node (node (node (lf 319495) (lf 100063075106870) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 7453160227091591118868) (lf 828759099600830600) (lf 828759099600830600)) (lf 6375989323) (lf 810742494416699403)) (node (node (lf 10805715085) (lf 981901273039798344) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 7453340372176197894166) (lf 106114751766673) (lf 106114751766673)) (lf 6510288983) (lf 116557561495636)) (node (node (lf 2214764553) (lf 128649974808672) (lf 2214764553) (lf 2214764553)) (node (lf 102816283967642) (lf 7453232293481722200100) (lf 102816283967642) (lf 102816283967642)) (lf 15772246187) (lf 6863008545114027376684)) (node (node (lf 4362346525) (lf 909828288926007304) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 999907981276201030) (lf 116561454579844) (lf 116561454579844)) (lf 3277079) (lf 98961818452020))) (node (node (node (lf 1269899) (lf 981886979388653626) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 882806691967041556) (lf 26941055131685) (lf 26941055131685)) (lf 44535523156041) (lf 954862086377865268)) (node (node (lf 5570256915) (lf 6711672904) (lf 5570256915) (lf 5570256915)) (node (lf 12550824083) (lf 7453223280784909303834) (lf 12550824083) (lf 12550824083)) (lf 122610245066907) (lf 128649974808587)) (node (node (lf 120409073885339) (lf 7453151213295266594824) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 7453250308979743342630) (lf 12819325087) (lf 12819325087)) (lf 16040943791) (lf 954857684640268332)) (node (node (lf 2885984291) (lf 8191264170624869285896) (lf 2885984291) (lf 2885984291)) (node (lf 13356253318) (lf 7969930299621600002122) (lf 13356253318) (lf 13356253318)) (lf 3309863) (lf 98962892308532))))))
set_option maxRecDepth 524288 in
private def p20109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc02f82ad090627545d08acd14760d2c10080f9019200bc13886050c06190c32385b10bf61744005823f014e0e941f8845307f62f1a241c2ad00be01dc24185cf8696080413886050c8617ec6304483855a06e403b84ed1592273c51a815901a62cb430885dd01a60564596802f176e120c156805f037201dc0fa818b0b9e31e4229845917661856076849a8b9f145428780a70b9e191442f85c3059a0232308c2ad037201dc276838709062edc2eec1c90c22146a241c0f9055a017c0dc807706d6185430c86430c7a17742eb81470a2a029a1e1cb95178a2c4c5d689e915be292402f82a100ee080406981b701f200bc140826d0c0a180c30486430c8e18f42d885bd0ba2183c2e5800b00de029c169809107860f8c2418beb17da30545f745e39a06178c40bcb03160e288c582805f055a01d41408c908bc7340c67c8077037234040dc8077055a178c5d08acd0696080407c87b782ee179665d82708bc70ab42f183870bca33dc647815d0b422ed2308c05f08a611dc23d8611176215145dc45e786ba141c40d834118561eda2f2c1b900ee273c4cb834b199e03e466281768bc70ab40dc807710aa178c2f38cf7191e03e40ac8b2d03ea062c0b985e50c8e184c1b545e7939e0d2c1ae88168bc70ab402f81b900ee0e2464780f91986273c51a8b2d01a600bc0e481f503ee062c07681731766179c2f285e30c86191c32285bd0ba2170c03780a708fe023a661c2ad00be06e403b834b1985323e156805f00ee2b2450d834b18c20a04647826e90ab141c42a882710ae0b342b587649a07340c581831d1531340e03b81b919fe34065c18b7f157e28c4151834b01f20a040bb826f197732ec2f44cff837201dc02f82ad063a2b344cb8ac91436034c1a58201005e0a0413886050c06182432186470c7a16f42e8860f0b9601bc05382d305a2023404881df08a6120c21b8aa915da33f6076849699f32c345e68cf519f22e2a67dc63d0c3133de156805f0372333c67b8c6099f30ab402f81b900ee2e9c56b834b01f2330e6308177198617fa67bc5fb0c86185267acb8b19e70c7456b46338c3618ca678c6450bc532ce15080cd18c20a046594cef80ea033414280390119328e6518270981702046054c118092304262dc0a70b06316a11dc05f047533b606d8459014d33ae077846b018933a6077846d0189339e268891499a7002c66985c699cb160c2474ce38c4616e2670c18b03e1184630880a699bf0a9c6304cdd8c4a18be323862e8867020c2194cdb81d607ca63cc1b900ee03e418e8c7899ab167c2c8443599aa10d266cc02f0121335e31a848e99ab007406245d98bb2029a669c6430b6133462e780a698b7316c16a4c6598ca08ea2eac5d5014d32ce0468cb30bfd333e1a583668c23184411e45d58baa185e31f861698db002c0538c6d0b5d333631e8608999704046634cc98186126a663c06503a6052a30fc6430c3d32a60808ca8998b1864661c63d0bd5322664480a6998317440534c6f8696029c637817084d70d2c1354cbf894a143c27b4cbd80f209aa65dc63f0c0d32e631d861b0b9932de0468cb58c1232ce31e85ca9963175c0534c2b85d20c1a300c60118560b42648c20119223182123c247065532be06f8c76995b0ba41a74cab81ba321a108c0ad01660842654c06503a20c8c0a44ca7872a03940f84ca585d20c12651c0a718da180a650c6450c01327e32185fa993b190c2de4c7980ba029c63c8146993703b40fb4c998c0631f41694c97808a306a2e2c6470b89317662e82d2992b013404f4c9380f2017c1008c81192309b4647c5f9191b191c30146118c2217ea645c1af031e029c0478c898b9e19142e14c8780fa010c04f462b808601140d445b78c56029c2db85d88ba7174c05346278c86189a642c1d119070194191814e8c5317fc31e86289903080411d488b84ce222a63fc08d05a2171463ec6470c1d31ee0418469018931e62ee86118c86174a2dac5b50c2131de03e81a1042131d631f85e898e719142fb4c718c8e1792311c6450c4531be2f28c6d8c8e17420c2c07f030931ae08081488bb7191c2ed4c638102318a634c5b50bfd319e297855098cb17fc05385b50bad318e15d827898c3080411c4c5f85a231760538c5b8c1a19142e742118096027a0c4c07f0311083e10782110b313166245852098af07842924c55858a0e2a629c2ef0625314626f8c4c989f0cf42d14c4d83d21492625c209005531260f4838c988f078c1c64c4582860c7a621c3470b4531060878598987f0d6c1ae82fd04ed30f62cc8c3b804a009c29c4c39842a0af413b4c378b3e137c0a184d2986b0aec13a41e5859e07941c8449d857209da249c4930162127226cc4d91867128425b4c318022009c1ed4c2f86b60d7c0408207057609da60ec477183930b61b9835a985719143064c29815a02c428d4c27816203040f943fb80d20fea612c0e500e1177e31f85de98470bc4188420b816e02f401542098412082c2cc447180d211c41fd4c2180c603b40384c1f81ca07140f84c1d8392146a60dc0e503f3018c03841f583f202b40fa4c1988da126a60bc1c903e530562358c1380d20eb41fe4c1180c603a40384c0f88d60fea606c41b09e9302e15e82789813106c27d4c07895212ac0154c05859a1622601c2ed06c60d32600c4a509e9) (ReplayFast.packedGroup 6 0x9b20b9c07702e50fe603083f8811b01d4046442380f6108a1fbc06107ed05d603b8174847b017c11e414780ba051a210c07b0841023e03a808e812701d4049461d89121102138c07904e1109603d842484df01e413745b18c8616c230dc64519a11846322862c8c13186c32046018c3618ea2ffc61b0c4116be32385ae8be7191c30e45b38c8e17ca005c5b3001516c62d8800a8b5f16bc00545fb869606e415483668bef017c66f45f5861e014409845f1838e329a24ec081187111c6040849c8863020461a442f81da3062200c083085d029603e80a4814701f405143ff810610c2122c067048909ee040827a84eb020413a4277810209da13cc08104f105460328150814301f4050409f80fa027a0a5c0650295060e03f8182830301fc0c0418780fe061a11fc06907fd0536034840082930ed423840718092306a000c23f00022e545e28b13175a0a8403b820117362d0406b807114920a040c7826d0c1218f42e5808d005e00e42fb89e880e32e6c5a0807113d2057c2de8a8a814f18041364071808603740328070800308fc00080a7029a2c1c5c18ba1147601dc0dc82ad0696080413886090c7a17ac5f58c0f029105361518b9b029a2c0c5118b0515f601d414082010be105362ff814d0bf6273a0a6c2a300ca08042fa814c8bff01dc1518b7f138e2c94518834b01a6063c01782810bfd180e0e280f380ca31aa053c23f014e2c1c5c18ba100ee06e41a582ad040209c4304863d0bd603cc0a4cb2f029216f453d414980ee03dc0c6817081e701940e2814901e63182053c001047e029c4e78b9b0bf72cb40af85bd14ed174629a802a8b7b04041fec0650299029e000823f182e019463e80a713462bec0af8c7914c90846056804b00fa08442b680a0814f01940538c790c21029e151807904020d2c13886030c8e174430286430bf616f42d881b900be03dc2f2818d1362034c01880a71902002c0378453074a0f9c1fe8b4a8c230a8c03c8201069609c430186470c2606e43088a6898fb01944e38b2502be29cc63cc101029931de1a0823298c3037c2f28c25831607ca60bcb9b047d053e032814e8bbb037c0f9400180021772607c065038a05225f5c07701e604040b8819114f5177612e8bc0800308fc2ee8001102d14461298b6280030a8c03c8201173614440008a2315f60a042f8c26d0c06191c3078bea8003080415185f114862ce40668281031e00022fac0f3020217942fa818f031a28322faca27032229a22f8c2010be20a0413f8253145517c61518079069609c430186470c1e181432185f517d6289c0668001032217c40228a68800301e41a582710c1218f42e585e5000202325f5c2a317d517c60c58a27032229a4080813106060c3c58f803904411446288825d16191446100807900be0a8c0dc834b04e2180c30486470c7a17442f885eb181e17940ba80f304ba0a8c0328b3901ae0e240f58149014e074c2888be4981f03740c58c8704fa097430186470c1e0a8c59c8beb81ae0e241684bc784da180c30486470c7a183c2e582d1011a0e1c6704b9b80ca07140a745e580f206e41a585e502e117765bf8b030bba2c941c480d706960a8c5c5807904a62d7c0ff827f0c0209c242acc7d0c05177603281c5029200442ee45ff996e09ba2eec065184908fe11f85dd0bc117de5ba82531799178612e8bcc8bbb17745838b8317422b3403b81b906960ab4100831d07e209c22ebcb6304a62e9a1f7c0cd00be018c0fe8285007208e42ff85f70c7a19142eb85b30b96178430680a7001602440a382d3074a0fbc2408bb1181e2eca2eec3c30bba205e12e8ba68bbb0a8c2ee8a99063a080403c805f18c217ec321860504da09fc3dbcaff04a62c322eec20100f20a8c1a582710c0a190c2fd805f0546318412e8cf4878709745c5423f847e0f0c5ca8bc516262eb44f48adf054201dc10080d302b205545a08a8b01be17722f1c029046517760d08c7704fa09b430186470c1e1774168448380ee1eda1e1c23f07862e0c5bf89c716062afc1518079069606e407c817719ea120c0b885e3164a0e2440b881b8c06191c3098368902f01e4151827103fe18fe12a8b5e8bc7062c15180df0b9e180c32386130bc5173e03c807d04e209bc0ff827d192a2d7a241c34b00f20a8c241417781f206e4069805b069601e415185cf02ee05c40c586191736056459280df182d18662ea81470bc217a667d836c8bab14542ea836c8b9f01e4241c5e90c7e181c137815902aa09f45928caf14e50f0e11f805f055a0f0c18e8a99159a265c564807703720d2c10082710c061824323863d0ba2184c2f5848315e2173c554861187120da22e7c1b901be07242e7838703e2179e03b818b034205c407b8a5e8b9f0ab41b4448381a6029c2298ced15da038c24d43c3855a017c1e189a3160a2a6403c820102b2318457d85fb02aa190c5328605195e09f413643c3855a017c03b85cf17422b244e7815901a62cb406f8ba702aa29dc0d08c17078618440fa43c38bce07d211fc3c3047e120c5c18b7f138e2c0c51882a300f20d2c06981b9005e0a0413786030c12191c31e86130b9602340c5818f164a178e15183690bbb0e1c0fa4483863a33fc54c423f8786205c1e185e300ee06e411f8b8316fe28c4151834b050209bc1f8c6030c8e184c1b6423f8372)) (q (ReplayFast.packedGroup 6 0x1e422c8cb10ba6333464e826d04fe2c7c1918b45006a1044037409d8402017c14f807904fa02741368c8d1982116424b8b52828f32a455480f9036e012c069820100be0a7c03c8635063617dc2fc85fd18d231c464685df196209b40a3845304fa027c0c5817309da145428d8b548c6b32a4554807d01a628c40c586350bc709fc2f1463581f206dc100805f053e01e4310826d014e18fc3038c8d070e31d466081710c6a0d2405d83849463012c04f856d014126c60aa8aa9190a2ce2322c1d1029d178e12a8b1e8bc32d4c22d83e388b22d5c2d28b54809b16fc0698177040201e400081c701be178c32280df038e034c10083611506055456b83e316e207dc0e3804d00f20e1c053827d0bc2052a323c209046518a664e806e8b7f05dc00085bf0c5203344b9825d148518a6100807906c2191c11e89728b7f18a400089b10b7d27a616185a687c70e341f149b1936227a2515c1c7144f0e540fb49e993be0e540e380c703ed271e06183849363010c06381f8902f289c11ec2810479191e1b0864704a6290c140820100f208f2323c36104020e3403c83e3014e0a045154645995e068413e80a7070e07c2314c629136118fe14f8c9904d918d62298577018a0b0c5ab462984ba2ce22dfc0010b7e178c4ef460d8c6a12322fac27f04aa26fa2f1c3950bc517ae4ff85a51401178e06f85cf838e07da2dfc5bf04fe09742e745e1804a042c18982328bb70b0c06245bf800216fc0bb45cf84ae2dc22dfc20100f2029c1e1c361071905de0bb8b2500020f0c4e38b8b02be29cc6548159157d1446025847f826200941194441807207fc1f7c08d196a09b21f1c07904fe07fc0534177800205dc5c58361146218fc066828103b201e40ff823d871a029a0bbc177000208f45c5436b87660ec42cc4323809a0a6c22780a2847b071c19185dd157e29cc12e8155138d05de1e189c70002071c0bb85dd14e505de0e38155029e2afa003c2e7060900060008177000e2c1c5d08bc504020aa4102c34b0636178a101c1910c31001e1b58177000e0f8c5d68ba7146a2cb41c48b05031e048c5b18203139e05640af8ac914ee0404028830f034e04c2101ca35165a0e24582818f0a22048e150800b819a00e41428644800f00040bb83e3160a0dac51a800b175a0c6c1f789cf174e00bc06681b900ee0a8402f80070bf231a42e285bf196201bc229812316c6173c047843708fe33f45d94123805e033463485bf00de31cc30685f90b66171415081fd050a088c31682d30796121c2204007838a06e4150831b047208f40038205040607f45b185cf024629dc2ebc1010295048e01780cd00ee0a8402f85d71982174c2e285db18e23274047817102e601bc0b18ca50246128c1e484b68baf00bc06684530bae16e42dd8cf10bb605c40b98ca50246128c2c8854713d1175e581806e8b9f062c0c885cf14ed0fbe2eb80cd054200e40fe8285047217e463985c50c1a0234168818b070e307a005cbad06622b2418d80cd054206e403b80f907de273c017864700be08e42fe8c690bbe16fc658814708a601bc00583e9074a205a1f7c2a104a60fbc5b145cf820217d21f1c17704020a841b5800106360f8c511828104da181464f85f687c7080415085e104e209b41a5828114910dae0bb8001063617ac2e78177000218a45828bad139e06e41f18b2d06362eb41508ba706d608e4323c1fd04aa2d8a1b5c3890bfa185c1b543e38c8e07145d681b900ee0c6c2ee8a7701ee0f8c0fe8b6304aa2e9a581c45307d627a60a68bb087c707142ee8a770062034c150805f047217e463485bf1962114c03785af074a0f8c40bc3fb176117760d085dc8c8f2b240aa8a770423068410885dc8c5305dc15085cf00be000418d8079040218a432389e916262d040698159035e057c2fb8adf151617e46348c8d196209b413f8b750202012c03e816517e2331c5f9846317da2f34080806506420c3c09b84c10b3208241dc802a8f6f09c464686128c8f0804150831b0bee17e42fe8c8d0c2e09c41a58afb071206cc1b5462984020a8418d80df0c5227a42fb85f9191a09b413e827f195e2dd4545804d02aa2b7c5e681c50c8d18a618d8629038a037c10082a10bee17e4646827104da0d2c13e827f15fe013458686478296009463b81f68c53080415085f70bf23234138826d069609f44d18a99195e0554532461981ee17922e7c17700020c6c2e785eb978a2c1c5d085e985520d2c10085e384e217863028c9f0471173e2e7881687f318a41fc45cf82ee0a84000831b040217dc2fc8c8d04e209b413f85e106961eda0bbc00106362c0c5ca8b7f17060d2c15481b902ee28c414083f104dd05de5818b9503722dfc154834b1706000418d807d0786271c0bb8abf00ca173c592838906ce057c3098a73191a012c080827104de07ec0ff827d00562d7c2f1830f1715173e5818177157e07140dc834b0b9e17a40d08a728bd32c0c1a581b902ee2afc0e285e90b9f037c15481f10b9e0e1c303861706cd17a658180f703720aa41a5818b02e217a42f541c183821862053c29f014d178e00a85e28c8b01d463f464380ea32ca320c05f18c918f60658c8a8bcb0aa42f2426b80f209aa31dc06919d518b603a8cd88c430a9c649406f80b601ba0b8c07702e108e602f8238812301d4048426d80f2) (q (ReplayFast.packedGroup 6 0x17be5a9845916a9094e541815f167103de00085ef000203ac40b817101ee094c2e7800102e2205c07b825304b227d40d681c503922f34153820100be01e41a58cf517ca1edc56b43f187e209c2129c2a704020e5c12949cf8a7216624d1c39713e9178e576845b15e5094e1cc8253179907c614c8cae81ef03ac07b89d5038a07c4101c39703ed07c607b89d5038a273c07582a70402017c5e6834b0372181413884530c0e31d41b389ef03e2080a1b3c20106ce080a07bc0eb0732173c1cc89f5040206b40e281c9134603dc0aa8adf0bc617924d1c2a70402017c03c8a8b14be268c54947b781f21eda4fac0eb03ed27be07589e9817e07da4eac9cf15ad0d9e10082a7069609c4303861703720e1c1b38cf31506071407b8c60939f055454145e795da116457841f180fa07c406280650bcd26fe07c81550bca2a2a40bc001102e09644ef49b1856a0b8a4d1c34b12e703e418e87b78382120a129c34b0f6e094a40bc25b00010c8619083b987720edc2cc4635838a07da310c079055231ba302c07905520d2c65145fd84b22e9a2fdc39903e917d612c8b388be30bbc18845ef84b22c32101ca4304062a0a2f5c57d0b4d177e0d781b715511456153820100f2017c2e98cb1193e333428a45778bee120618d83fc88830b6c65543e3837206bc5a043718a5a14fa129c387073217ec18d860319e905de0ea838482e32e2c12c8000813b0dc40624093856a07546744001813a2f0404e8001174d013623b814c80030274586817104020a84000828104da33342e580cd00f2017c04e804d035e063c1f18cb102ee024c01d89df17a230445f184810c7d000604e8b0d013a290c026809d0002038c4ef815f02b22a0c56b81eb83a2175a071c0dd008607e204ec00101c602745c18ba103d62cbc129857713a9094e51d8b83054e2c1c597818f01960c3c1298b68861f0a0c22041eb974208041538a3b072a09744ea81f5031605dc14181ea82ef00bc06483ee813b038c0008171054202741878b05144608040bb8a6519522a6412e8159134505de06b8193006e05da187c30f0bbe057c0ac8a7719522b222efc2a10402177c01783e28bbf057c5068ca902b2286a187c30f04ba273a2edc43f011d0c3e2ed85df0bb600b410080d70542054c0ad825d12e625fc4fe8281031e110401d826d137e27bc666830f098a172c09b8093004e10dc1ed45df84ba25cc4cb8037195225fa2edc20105420f8c12e897287c7035c0c7817785020fba04ec1710542038c0008177160a288c57d8201050203340e3826d0c0a333464e85cb07c6268c017806f0c5a18fc243809d01da2c5a1f1c2530be22bfc0c5844082ef05c4150805f01c600040268a35165a03340e3825d139e05dc1ca81c700ee06dc0aa815d14ee2ed464d8a35005e2ecc1f1861b0b7201bc208840b175e2ec402983ad0b7f13141ef417799062b220b8c17716fd038e000825d01c627540b88577165d16c623583fa8aef057c0ac8a7b19522b320f5c25516d105c60b88577159a055453d40e384ba000407189cf03d629dc6548ac90aee05645964577838e17720f5c1eb02be2cb21f1c45b08b22ee42d28bb683d705c40aa8ac882e3071c64140e384ba00040b883e302e2000407181eb195205940ac85a115dd144601483dc87c7268c0af8a651952056454c42d585da0d3a0f5c15f02b2321452f417184ba000402689a315f6071c2ee8a651906055454c41478c36335a071c04d02ee00040a383e3015e02b406e80e313f6035c0d7820100be0a7c03c85771962186c6348ccd0b6a17bc11c826d04e20c6c13e827f069226fc1c2830f070e144416a818b0b0607ac500851f02e115de22c845b0bd50f8e0008177009a051c12e804b01ae06bc100805f053e01e41f189fb0aee32c466685bf04d915de1f189fb1952265c07c804b0b6226fc2df84530402188431f857714020b0c2c0829b0ad2028a2d8c4530402017c14f807904fe1884136863f0c0a15dc50085a513fe118c4fa8c1513de0fec02083a50b610f8e03e820100be0a7c03c83e3196233342fa826c8b7f09f422680a287c7114c22c845708b627fc4fa8a0103aa01a42ed41718b4a27fa0a3c201053e051c136827f02e225fc0a98c85132d08f64f4838482e3094c5378153190a2ada0a3c201053e181464f8239063609744bf81530c8a265a026c177040201e400083610b7e034c0268817009a16fc0bb800107c602bc07680d304020a7c0a38be314860a04017826d0c7e18146668c9d0b9601bc243862c828f177c0698201053e01e41b08395195208f40e3820100be01e45278a1b036e03e40b88349070a0c6c2fb8c691962116422d814714a105c6138860718ea05c42f1c18b03e9177e100829f0bbe290c14085e3194209b22efc1c704020a7c1ca85df0bc628340aa8c831435178e2dc85c301a60a04017862d011a18fc0378191090e2a422efc20118e6328428ac23904e20c6c1a4838487c701342df81770002071c100809d1456290a0a3c5a514a50276069829f00f20a040178bc6809b16fc0698177000201344d88a69167202740718b5319522aa40db85e30402017c14f807904da18fc646858307c6330204ec04d000205dc2df89b114d232a455481b7028e03040ea8b550096034c518809d014614542268b528a2b034c100805f053e) (ReplayFast.packedGroup 6 0x1ce03983470cc21a8c35080b701521a7c24d848b00fa02045228ba905020a0c5e1825116e5098e1b085a881170a14519407380e6098c04586e504ca01f403f8a6f0a4909961a384d50b45022e1318073068e022c33f82650cb1022e039865900e6022a132c0b7016601fc370851b0d21022e1a3807d0046003c33586db0d6a1a54369808b07920f6c51f4263810601fc286850700e61434328826305da1b8437586e709de16742fd42638cd202dc05a8083010201fc000854d02db16042d34089810601fc2834087810e287421c8a18810f10ec21e8ae280e701cc1a380b70166168c043851b0b4e13ac041807d003e008403f81a90ce21304262812d08a20c042cc85590add021e2d1867f09d501ce05b80b3092a146c328834713fa02a4011807f07f607cc34c8143152e01cc32e850f0cb501ce0dd808300fa01cc040816f02da19b432686ef0a26078454f8a0f15522a9c1318265010e02241d58c6c8d33050c56d469182de2c4233bc48b0b0919c605b80a9093519a605a8021048912563288347010601fc33f85a309aa141c284850d093e165c34a84950ce219a433b86578912148224ac695016e02a403e8023001e12541ed86910cae1b7436886b10116121452583cb0dbd1a463488a3a8d2b02dc054808300fa008c00783df0d27126c22846918bfa044c189864e8ca30d1c041807f0d3229a434a867f0d221a4c328850d0a0d194603e807f09ae128429281d90972044c0d18651031a2802534c69900fa01fc5348651034e1a4c0ec850f09be1492534c16f14d21a6253bca2105062bf2539c3cf0a7529be0ec81a694d332fc3494a0b94ce298c0c78a0a94cb0b9c52c4a5f85ce0c1a52ec07d00fe06a252cc119060d294e10e8ca494a313944f7467f810601fc511464f8c9e046c08c867e8c9f193c08f8656949f167c6224a3b94761b92524c4a109b612e251dc59f0286136c2694a3582260c1a518c11f097128ae03e807f034d288e2538508941b14bc29e4a0180fa01fc57c8a210326298a4ffc363071927f600f80b302a127be25184b88b6f16dc1fb421584ce0d32109c213042a16624eac599042a0d7a4dfc07b08be186a4b9c1c701892156075881b8392031240bc4c509d51ede23c814c8e0b071c15a839707091c0e02381f88dfb128c27b46f9859a0e2a07bc54f01ed1b5e017843b011d18fe27884208c7710542088ae4861f153c1874635806600d452c832314b9186608781888c2f01540154607853e0b4442a8cbc8c0b072c08481508c070ce42d140e18532038405145fd8942135c25c45fb8a5a16422fac52d0a7917be16d83a28bd30d1418945e784560c4209dc103030104d609d80110269179619c832c8bc7129c26345e180ea01e41f0c21d05110f661ec801507c1177e24585888ba3129c264457785e20d7a2abc4a709950c5e178831689f70bbc18a448382fe1412240c2e5060d119e2f9863687e307a429443ef878214ea1f1c12b09950e662538502872704b418b43698df20da4382436d840e09da1b4c3210dae15a438182710df90c8603d8075064109c603d807904e10d9e16d839c86431224221419783c6065a138c52f0aad094e25184fa840b01f406f80c484070d2c1b641f1832602320b8c1030386066c0c040ff854e08041f740f784fe07fc31f4001800217f4000817101ee031c40b80d1019217d407f8b0d01fe080c0f88a42840703fc4ea81c503d62f341b381f683d7071410140ff873203fc51181eb14ca055431a8a9881ff0e64153820101fe07ac1298a1b1952180c1028a4884a703e40fb81f5038e062c2f28a4883d706842fd40ff840218d40fb81f5038e062c4df8a5f0c322b7a07bc171054e017c03c881701ee03fc57d815f02b22c345328a99020232a46638b13163206cc0f58b1704a62c54231857684a70ff419085b083d72c340af8a6502b22a646548b13036604046638b19054e017c03c85e881ff03dc40b800104a603fc0f5848283af07440a540ff800205c440b80f701fe094c153805f00f20f8c1b482710182075c080839317e615dc231814d17d90e4e07f825304e2075c08083e309020e4a138c5d704e10e4e153820106960fc2138c3e301de0a9c100805f10360d2c302827108a633342e5839302b22bc4233846315e62b9c15b863b00fa125c50d8437005e063c047439386960a9c100805f00f22aa44b98b5486d303dc1f1800102e2205c07f825306d2074c40d89ef02b2074c1c945158a6e17421b4c5d708da0f8c153820110360d2c138860718ea185c4f7836903be05d40e0c4ed0a3503fe07f81c103a2120e2fa81590727096456b41c181fe094c0e085d7056a177c241815915ae179c1c94483856a17bc24141c184a6332c07f82b50bbe070428a815907262b5a28ac2b509072ce41c9c3930a2907062f081590b4a178a07fc253054e017c03c83e301fe070408081d309062fbc5f985e988b215de6588c690aed120e24085e88383094c07f80c107c6080402f881b0c0a27bc0ac8aed08ae053457340ff8bae0f8c153820100be01e440d834b0c0a03fc2f380f902b20c7424181c116a903fe10082a710360d2c138860718ea0f8c28687b713de077c2f2817501fe13d24f7c201054e0d2c13886070c2e2aa418e836c90372d040ac8ade8f6f0a9c100834b103609c2129c25904a5)))) (q (q (ReplayFast.packedGroup 6 0x286201ec06d02aa00f403180690d5a100c37089e0807b019c031806d02aa270c37089e1017626f40fe803d003a00341ee806d02aa10dc32480f502261a6c03480b90156018c02c81f30316113c222897113be033c04783ab19a502ee03681130ca6003400e806d02aa0f7421b8063040225c4067806908ae00f403389c301ea02ec00d83870ada15a4222827713be09444e68547075602f44e982810c1e0b42100c0ab064500f6031806d02aa02ac01b803f007a25c44ed8323137902f603a806700c6270c05d8059003618bc2e285af0402108c0fe89cd0a9a26f413b827d051a024406689d280d302f4338806900da0194371c15515a919c62d0806d017a0554034806502c62baa2a1c2cd072103ee0c980fa840301e410085ae81f7032c04740bd80c601a403689dd00c601a40328995017202ac0a98a01135d01b605e80ab093601b407d806900c6150c4ee89db08062782320c9ad1366100c4d7454785420a9c4e5406d8dc21904208854700da01a42d08bda8c970a1404846418a8e03ec03680690b422f3a2a3c40b01f601b42d080690dc21baa07dc0fb0a871684036451d83fa08e2267c267180503ee37080fa81fb25ec540840b150903ee03680fb13fa2a1207dc0fb00c601b420589fd12f503ee036806913fa2a02036c52300ce01940318a6f0dc2278c07e806d01f6118c53489d71406266c4e480db0542134432582550ce2270463481fd04720c744f580b90156289c52640fb80d2018c03289f713f2265428e84cf0dc501b64f1806900ca01b407d84150247057457440fb80d2151c0328bc915d609542a1812314f501b64f1806700ca118c206840b173a2bd45e58255037e13440698b7b0c9601b40fe864107ce03ea07ec06901fa2a2c547841515192a2e206840b152903f6034806301fa25f2537c2590dc2278e03489e314de10342058be694df2f7420a8bda949b019403189b51406266c28f84d10dc50c2e10e830a946702f4055844b092d278e034806313ba278c20489e093fb131450349c59676102c59b47439686102c5a34123817202ac03481f303ee062c0d08387024629322a3c06900ce2e644e28b968a872de420a8b7681fb260c204898081f70a8402c8cc10c8216bc2a3854301f603f42c8463d80ee18f238bcad302b22cd2375cbdb0dbb101c5e946c787561082345c4a3096d199610e85408ca702e405581f70d351926031807500f619244b8844713bd148e05c80ab00c6148c34586650b42194c36381f70dba102c20189db098a1a6a36ec5a10e2d1b1e0348063003a003436389dd07be188a363c063003a003420584030d8d1b2e31189dc8d2f2a2c34b46538d16168433280b90156019c03281f70d36044c32986eb065e0bdc34e8c2b0cf11b1e1ef89da8d5b018c4ed469b80ca018c51946658d16168436e868b0b42148c3a1869b0ca6102c208806900ca2b545e78155098a2a02329c68b0e86168429180bd0172019435d868f0d66050c3608adb0a36129c32986650d5a122436546658cf201944fe856d156a087433246538ca604b436346538d7602e4055806503e6194c376c1e115451b1e05d8065003a003400d84cb06260c641ee82f1045615a434e866504ee1b1c1338ac68d371a6c3478a910d651a6e34585a10a4629bc24586ed0d362a460a1868b0b420194031899094df1a5c53786e29517122c34d4a6f80ca018c0a189909497050409e8c6c8c47102c2088bce8b7316e431183f6940f007400683de8e8713ac34546e9823e12f2345ca690a461d0c37485a3068e0cfc34546e980d2018c503840b17f91a2e05c80ab03ee01940318a6f1516266c4da868b02860c744f585a514961ba2545c06900ca102c5758a7b82b22d3a3a1ca69017202ac03285a3068e0cfc0fb87430d1e2ab40a186b28dd70ce437549c580d2019c0318409082a2712525c06900c628242a289f88a47148c52580bd017202ac032806303ee126c5348a0315ea05645ac4a6f80ce019403189c9158605645944a6994d21b8c27486b294d3137c27086ba94970d1c29185a294672874519897b00ca018c51dc153132128ce0328a1d00c626aa50eca1d02b2057c52d4a1d94ce05545514a1982aa2b62507c159167928061a381f68a47168429149fd801a006c2b682328d171a5c0f4868a8e871aec0f486a68dcf0dcc1d045238a4602f405c80ab00d20194031849b15b22f6c4f086e702aa2a142628bd303ee101c36e86b302861a3a38bc06900ca018c56a89dd02b22cda291c4d50a451bae033806505de0cba291c0bd01560074006849b07be1b9c0ec80bd0156126c034806317b627845e984070a461aea373c06500c62b644f0815916751b962cd85fa8dc302f4055849a8dbb019c032837506611b6e08f85fc8c830a8432046d38396052a368c3a7080a0fda157c2af047518a631486388d6b115421c842107a6187c31846a384160fea34cc47907f51a4606080b103ed13fe27f81888ce301740df8cb08cdb0ef42cc466b82960cca334c6690232047c3a146698e2e046c3fb44f782de13da330c33f0b4519761e6865b8a5e14ea29fc3750b5512d62c584b50a7d19660d381a50096028a328c52d0a7514ce2b985330aa1193616285868ab32f5c4f3840717c113be4e18b87080e2e2224ac07300fa020416d83db84560a72132c22b0631) (ReplayFast.packedGroup 6 0x2f426986db112e20ac24584e905ce14a418381d902be054c08981ab034a1134071817d07fa266236dc65d0eee1dc424584e90eea143c290465d843a1636182858d0a79134e17f8303158615bc0bf801b0b2e0bf428484830852112428681a90a462afc09584d3114a1b6c45644d389a61de43b9865d0ee1134e37288c685ff02f417f875b09a61f3c3f58bb589d22e5e0f48b95972e14923e7c4d3176629bc3aa44d38f921f3c3d984e90f9a167c0a1850f094a134a3adc75b16af0bc45aac12d0bd11d6e17f8baf16aa2d5c3ad88110fd62e54403475b97661d6c3aa865d0eb12ece16686f917630d8450cca190b512ebe1a28bad89d6168a5b1c2fd06a62d8a5abc7dd0ff229be2458a6e96ab1f243eb87d30cba1f2a2a9c52f0aa50bfe2b7817f05fe129c233867f0a120f8c28685190852148c54c8aa9025a006a17fc17f156e2b8c17f4ab785e205fc5ab467b8b52141e23d85aa884f30fc1bf816d8a3605b200dc42715f6278c1af835b0026006c01282bb04260dfc06284a70cf5109e28b84270a0d0bfe57e82ff16aa07642cb8ab709052bf657e89e2974f11cc28d44b1805212c25d0c37d0b520af41904b9982d632fa511c17f14452e5e28683c3878616aa5cac4e3079a1a2a5c1c11f14bd2dfe1b583dc96f32a4c5bbc17f15d12dd617384a519a92da64f1835f004a2da25b8c3b907f52da601484b104252d8e2d482bd04ed2d7e1788b57985e0d146114675822619d2592c2f106862c925aac1a5034e012c09b4b5389d2137c46e4b4b89ce136c4764b478a1a134a5a2c4e70fc52d0e2b8850d0b4d2d061668b028933030424c4b2d89ca3132594c36105a12c966178310962305fc5884b1f8912121444e4b19891212144744b178a1a0d842d54b1595fe2c4e02781a8960b12942878c368aa3121453744f98836302427c858b0a1a2c142a84afd8026009457e4b118b2e12bc4f1801315f902f61bd80bc95270dcc5494b0d88e60ffa583c50d0a412c162b885a6960707a41c84aff834a06a406f80a295fb04dc56f4afb80fe00844f14af382960cc2578c48909161f6a574c373151616a423d851b016619aa219c43315cb11cc23a85a695c713a426f87de95bf2a641ad8acd838e0692564c07f01020d72561c0a9016607dc5154abf955200ac0be89e2956f14342924aa985fa0bfc0154a9386ba02045494a9f86e60e7a54cc1a50352037c0fb466b839e19aa549c373187e0d7415e85a89523030c28d4a8b86e616aa53dc489090a23f2537c4e907e129a62448485121d29362448584948f2f945ea843d148d19ae05f81d5187d02f617b835906b602f40bc817d0cd528ce17b837b06b5289e17b837b06b128662b88586940f0b342c34a0189121622463c8c713fb08742fa49eb8dfe16624f1c35f06b60aec13b49ad894e131c2e888d9875e1c1e02983dc8e030fb40a18ad48dff044c24046fb80aa1bce02884ca8dd70f3c1e688d88cf7025c33d419783c6065c140838e86e308741b846e5843a2832370c21d000d19b61dd866c8db305ac28246d58a5e29ca369c3bd0a711b461b0838a8977192425d46bb89420f3c25b46b58386071c1ae46ad807a1aea353c48b16751a6e0f0852889ff020c015813109fd1a5e0f0872887c70f5c1f14689820604c2149c03d0d4d0a3e149828f04bd1a1e17486e48d0b044c615468183b20e3233dc137035119e60138015026d19d626a84b88243048461542638ae2098a339c5a1135519c626a8c4e89b30f3426c466f83860312333c03d0cf1197e24585288ca7078c0ca42b989c6135c448420d841a0ae413d464b897219262c783068c6b078c2944031806218d2321c05507b918860dc86208c5b017c32140a780f2029a313c3a90d69183e1e5865084070aa410141eb81d607aa2f0c0390c95176e06785da83e300dc0f8426b855209aa07dc03701f5158e0e2814a893b04243694333819218b2190c2f106b104460e781108513158c24e427184e20c8438083330ad619d410e807500f20a2433a455588660ffc25384ff875e132a138c3210e0e0c84138444388f60af4062436988ee304a138c2710e010c86199844306d20c8403a80790df615ac33783e10de5119e0bf828c88870da413883210de50da622186d50ad21c0437f807b0a660da2221c5e108ce15ac2b6844288cf199c2b48466891b0bdc1954471823e2922233c2710ce5110e13886d88667119c03d807508861a24199867b09121a02199c3330d12160c03d80790ad2155434344678cf615a4233433386661a22233c68704e21a12199c36906661a1c03d8532866701d403c856b050e197a18ec3750b510b46178835a855f11d415e85650b01044608884fe851b129c2824201839e04ea05ec20d08e102ee207843f0076033c22b83a701761b4431286270be618e41e984e5091902ee207843f0076033c26d84df07a6119c246406d80ee03e40db8c6c80d301240fc40598a8a0aba01ec06500d2016401e806d081a102c3708af480db0194031899b08121b844cc405980b200f62d0803c803b17e411c400d803a003422283dc80b301b40aa806d02ae018c034805913e6100c3708a0280b3018c0368153136a019c4e4803d022602e40558a33140607dc1ca89eb063a019c0328a0709921a5c2cb8332807b01b4031806900ca00f44c8840b0dc2)) (q (ReplayFast.packedGroup 6 0x8ea607c24504bd2f1e06d8bc698130d0c5a04bfd83922a2a5a0c3730cf616ac5a085a897e70d1c1b34b4196822a7a5f8c36307152c46192859894730cac19781d11472052a510c3730739080628482010a051fce3f98bf88a23004c288485581ca07ca2f8c47b10a90d6e0e7835a878f016c1e3453181a6035c06d89b2878f0174030899480170e24151800a8127169c04985a88087010c588422380a6131a0c8cbf103222882004c2850012000c2fc85c50b6603341118531078e14ea19bc3370be12fc60c98a2097df032403745078a0e16025f6c2bd04f511ae235814c97d72c942d54a21944a0634510419183222be2567cbeb02ca05645674beb97d6263a4e0cc7102e5199e4e081650ccd2fae0ad89d6938327040ad898897cb00940984bdd80460f72082c10502612f5e1098274979b13b40c14a9b842610c24d2cbcd134a056454d4bcd82ca056c4c24bc580222f1250fc1cf0301074e0e9814e80f301e403b8a1e978f0a9462d460783fe09fc3034bc5804e0f725e0c029004e0c041b54bb980f20a7c13f8c5e976f2a640e281a4976b03940fb4ba3829e0ff40568b9f802207e25bcc42b0a112dde22a848e96eb0154119460b825a314a304c5930a0a14241de8b0c817b0bbc05e45d9885a140a2bdc3350be10aae06d845918bd09b606d8ce4800b160c06d854f0556115403b80050c1215ea002c60b0bb200141364ab988ba0eac1fb43c387862daa333c15915710f0e1e186670286148c28685ab06c2167c173831e941f0bb418f43c38786143429143c3807a0f0c29f868e87870a4c35681e90785119656d8a0f13c9016623281fd00b12dae01e86b294b7046452d45e1843217d2101c595065d07c60dc8202819b03342f040cb819607c2525c1010ac50fe602e8a4a80b315141fc805885b30b7c16c80c496d3014c618813296cb169c16185aa96c701140fc4b61858a16225afc5710b092d5617a831296a70b341c74a5985d229625a3c11b09712d061ce8855856e2152592c37906ee0312588c0dd01452bf660d81aa95f728dc2844037806e18b2574c4a709560622530c1cd034d27a605789e8947b070c0c44a3b80a604da0d1c1c7034504960d581a7024a28f250eca1d135628ec4bd4a3d80fe00aa045cb9f01162d8251bc08314c10d6e0ea835a945b28b45d18a3d05062daa516ca2d04fe0a1451b4a2d945a0a045b24ad3856609d224cc0ad0931176e01d85da95870bc41894abf839a0622530c3af0055260e55f8a6b130605645304abf956e266c0af8aac956f054c0aa89b487770eec2004a93865e075c19549c5938a26aa0bdc17b0a0928e6197810d821a16624eac2f305ea00aa463c2f905f600aa422c845153122d60968318820f13945a94105820a041c2cc48ab85f60caa451cbc1087628e2422c1c90349201617482e710391fce2d08bd28f9f1fcc24287ea86df122c53d88d0813b0dbc04e47ab8f2e13843c144e78f9e139c3d547cf9146138444747ab89b622423d0c891028620923bcc3cb0cc911d61d6823e883b11d420e4767884e0c42184c21d0611124665c84908dff0d1c1d146f586fe05e41ad4681879e1a02368c5a115a51a061e688d08cd715cc1c8448382fe0d6a233c3d5099510d60a18aa2884f089c117802a87c318442e14391941a161c13f8552860b036c2c182a518b90c0e24483f085ff0f3c1e688da82fb11b428d401b96f2006a05ec3390d01006e00d80bd11721e9c4b082cd02fa1bd4368837d0cd616aa05ec01b017a0bfc40687ab043a17d44b142ff85fe2ddc59242ff817a006c45e87ab1766259a05ec30315d20bfc181817906fa0d8405e801b060a0e4429787570f421d9c5ba879887230e4437c885f0dc2203a1c8c52f105222d44558b750fa10c1617f830302f20df41aa8b5506090df62d5867b0a350c1600d852f060602f45d7830506fa120c3ab437d80361b943e88bb3101d0c1623387f485ff02f4181801b060a10d417f82e516c60d74561839106c2044c18387b9149e1ff217fc0bd13c600941ad837f02a200a41af826106fa0bfc57d843515be13042d18259084e08fc05881f7034e021437f83e10ece1e643c287a9028613843bbc3ed15d51bfe3e887b90eae1ff43f1880f028613841668ace886b0bc40968ade860b02f4181852f00362da417282f1086a119c182821d09071e843b3879909461bfa233c7930dc2211221ac8050f721ff43fa84a319a910760418434860705fc549817d82fe119c0be830302fe107457e417d82fe05f4233c4a708ce19fc284850d0722148c17f812b155210a42b7417d817a05fc00d8777156e05f43fe87b90906167c0a184a109b62d1a3bbcb5f0fe91d6e26b85248dff0b9c66a44e389c6316236dc4d70d751a0609683128cc7143c628464b891214a2269c4e5083f047c325441d95861bfc1c8c1a5153202fc0e38c3e85ff27544f1417d894e2c4200dcb790ade02f417f817d00360e4420f841d176a242a20fcbb50f19107610e80070dca219a1c8c391168229bc3c34391860609c41c8848b0b0a15c42d384e9160d0e465d987830f161d8c33181e905ce0c1c08a811d060a0e341c881e504360d8415183650b5215c4633841d083e31b200dc30302fe006c2cb8b630a120d7422483610d02069a0bec2ff017a05f4462877b0dc220ba0bec2ff0ade) (q (ReplayFast.packedGroup 6 0x129c2d385ab051a0e642b08c1f0b3107fe389821d0e7505ee2cc810d801a145205cc00d0ecd02ae0bd823c80c728f40d5403d80720a0c0ff808d196a09aa00cc10d0295003603183c3068600342918c2318f20c6435684eb025a006401e850f0d650036031834716d6018c1e18bad017202ac0068ac3025a07cc54f400d975a1ab4291850f0a1a0f0c05c80ab003204b40328313064600340d483990c310066291850d017200640c0803d051a1ada516c0e1035526a61d383d28d8b0e9c02c46c1894a17ea34ec9ab13ca147c4f0468f880e2d3226dc4db186517864d48aa102ba2cc2149c96b145a057413f406380c60d141e1406789a22cda032c12d0996165c1894063852617840328067007a0cc41b080630d821b142fa821918aa097a2f0c3c300c6019c149803d0d1e1b1436085e104be0b146118bf10d392a9e4c38407154d09ce139835e9627014c5894c4b86e62b245a04aed8a2e0a32570cb25122521f648482150f0d1fde1b089128fe31fc4435848910f51fc6242848b10f919be0e986450b5518de03f866e8c2731bc3fb83c90fe103de2c180db01ed13f627e8473077507c62c180db0c6d036628f80d88373301c2654175837207c41a5861318e205d250dc59913b312bc256802a810f021c5708a1b087e2bb2075c0eb072e0b8a4dfc89d0e7e078c482496f82ba2d6a306c1bf055511564b789d88887020422140d988aa03644df860c983f07341aa8c1e981302b4060849a8a6b14d4216856697f303940e381f297ef16a42f885aa97eb02bc05f81f297df2b640a98b3a97bb0c6412b89e116560c4c17a8c53150a057c0a881c516752ae6077849a8d8f1b1c66e8ab8866b14fc1ba833518e50e4e2cb84a90956109c1c94b4597ba2d143fa4bdd89d213943ee49ef823e27ba5a5c00f17b92ade08c872494df04643904a1f82b625d23a5c01f02610896112822d005516e61b182d4855b307c61e8180841b092c106829c85530ab41548b7c80832cd459b89ab163a2cec4e283a7008216e2396c72d117a077c3a549f78e4a07a439c49f38b2e084a400c569100127c62148a1e93db15dc604426d88b609b2363c45d0d8d25ce0778c44902b00bc5f7480d8342319203cc07500f10c1622d830480db017403647e982ae2ada3ebc4e516950eb61d68bf88a0314044b9456580a2312a223c131026a014c2f14413809e0ebc22383dc880b0af42b2836c844308844f9840d081210144f8422184421f5c209840f13ed1f5e5fa841513d908861108bf68d971b2c5ed472d83c207a43964579859215e42c347bd8fd220343de87d714de2052545c3630b6520062b6801a8f8b2b942c047bd9002203440a84df0f7a1434290848b0fd11ef654587c50f7a16aa643c48b16c316145a1852086770cec48947bd90020d841ba87bc95f70b84562c1ef07452ac62d08b3a941f168456c47bd8b661ef22f6cb61074516ce2cf8143141d08862f68bfa822f165c17b82f903022bea02fcb3f15ba05644f3400983fa017c142803900ea17e400485c50b6616bc67781170441249e28b85ea820f041c5a588e109c2249a509c4c5158916fe02985be84ff2ac413f8a12990b305c1dc41678286059a10bc273042d320e66385aa99032c8c55d8159138531fe12f82bf857e091263ec363189131e61a185a298ef14b4539424786ea091a489cc730b550e3e1c78b170a490bfe17f88e90796244a63acb2f0a7230ec009813098e70e7c1ce85f10b51061e0c08187039e140a570c08715c12b16029867907bd2ac6042827f15620a145624c6f8fca31ae3ed83cf0fb908f611e85aa98b321cc0f488688c7f117c31f45b998b2115c2dc4c69868a179a0c1c1030305319606f804b0141059e08c816694f70ce4629491d877208fa1b7c36f14f62472608cc110ff931861eb84ca974f077c1c64b3384560cda123c2ef0af60cd4123839c8c9b19341cd4b2f804e0054098481b810611cc40d4b2b95b22a140aa89e092e7073c5d3463384ce0fb45d245ed93e610444fc45c981de3062210c1df059a2cbc599854f16550b0e0158c0708cd05ce161897280071164067843b09e205cc2f68c750c6617242108003011d31762788ce6834707340d14c5b806a104450a4c5988162852628c0ed188b11bc24d49bf836a26fa61fc56517d930e622d82b10ba530de00a81f88427084c13d4bf9876e132a559c4550752108a52bc2c30d3211e401180c4821b042c08642d38b060b4a0d9c1b30546186a30bc36b0c2d285606a806e812b02540d549f3942a27cc2058bf8942b100c2038a0294170bb410a41918322282a508c15d02c6059452b427f94220a0c13f8a14942328441408ab296ef06445334629806a03543148b768c6f10e45bb854f0c6e18bc2114b7788722dda61ac35f039a0d62618c3bb0802305c2cc4c1f821e060253ec0e916c529b6009802907bd181e0968a5c824b2a145368a7914ea036c30340178cfe005c03e8023003e003c0108133024a04da4e5c4d70cad26ee0178ce317dd12562bb849492df055453e496d816e02cc33f851a92d725b44dd896b04fe25ba4ddc281050626ea4dcc0b5016601cc1c24577810201fc2bb496d92da26e414289ca982f00a40138300982b2ab42d08aa2943f009c25682eb8a12287c281411785d6045c1834c119006122c3ef423b8542) (ReplayFast.packedGroup 6 0x9ec14381210d9a1b2444e8905137e1cfc2b6878d069a168c26a8529071e149416582c70a1a11642d5814706c206ec0cb835082432eb4143827b05761c9409083450f910a1e1438905175a0d3626983450fd50a1e000827b050e0aec5d6856d0ee20d1452987c8857700041a6856d05760d842d5850d165a23b21a6c0010ada0d3428682bb06c216a42b88a070b0e1e141c4875a869b16ac1b082bb8df231243c242878ada225c47f8787059a23bc2b6878709ae17f41c7811303b215a40d58909010a099c143400185720002131c6bb11e6098c47642b989d6310a000c2bb000223a446d89050db623ca000c0010a1a0ae446688e1020e195a15cc2bb069a223444a82b90d7622421a6c27b0576000428687d7069a233c469852507220d841c48a18869b1aec32b88ec8003169c2b88001119a29344704001820e09ec15d85ab06c2000444686a5112a0f3c50086570c9612dc25e861d01ae06d42c784b508be2ee41a64001800209ec15d85ab06c20e4446785ab06c20f3c25b849f0b1e1b641a743918df21aec3be86bb0942106446b86870fb50aee13d88e31216235415d850d11fe272c47742bb8b560d8447784a108e21f941c885b3107509ee43a887b10da09ec435856d07a109ee43984e504c7195c5a18a4c84a709ec5f682bb0b510006000825304c621b44718309877a00343588343066a244c419836105da15b43bf82150ad2239a131c2530002098c485887b0ada1e3420d83090fd5098e1dd80010802118425c82630fc21e0c184c2e9023e0c22131c00104a60eec20084610972133c00685a309aa1a542b4891306ea128c26d82ed13de1d5413187bc89b728c43da44cf868e094a25cc7e508e223ba230c41b04a50b5616a871a88370d0c5d6440190ea0f462b488790ede19ac43b43bb8ada000216ac2d509ee20e4287883484a7094c1dd88e8877b1f742b6877f043a17d447243bb800215b43bf8bb3111d094e00083bb04a615b41de88f70fc21e0c372856911f50ef61de890b0f1a19743f543bd877a0f443b8865d0f910f465d984a30eaa0ba43c485fb0b361e021dec8970f0e1f9450382e90ae216a41b0856910f90b560b782d509ed094e1e8825311ee23f44498783077a20dc1b186f8877b0bbc19c83110ad2086450688fa84a7106c129889d0f1a0ef442084cf0ad2243a1dec60309aa0ce425184b90226314a129c25305da15a41de877104c6226a1dec2ed09460d8c37c878b0a5e16442cf878084a7128c1c884a3086e20941de868d140e0b34200857108c215a42d485a7107e0d8428682670cb615d45a982530df9106e485889717661e1a1e8c27d07a2128c20c42d5962e0b521ddc87510e221ec434841b0f8215b43b7821d077512c626a86608837128c20c8bb30edd106611584f48723180c33a8a7a867700341ba833a84c70e44131821487a315b43c143bd8ada1d8a1ddc5f510ed0b66601883284a70a1c1e8863c80030004468886b04a62332145c00d12260de457082d91589000600083bd0776237c340828a87770ef420c86d50836319c2b883bb0b4d10661de800111ce1bac328890c877b000448488f70836242c2998906866b003419a43bb8a1a300446e428b8cb623ea000c3bb0002233446882538946148a000c0010776094c1de888f11c623940b5807f068e00342fa821905161fdc1a743bd84a6238c00088e511d2237c1dd816b0ad61dfc27e8a070b1e15c425885a884a7094c1e783bd04a60f3c26d84191885136e12983cf077600040b584db0ca2226226dc3cf0ca21a2c26a85b90cc220f2129c00102d623dc48584db112e310c26a86fd0d16143412985610b4d12c61b0834e877713cc435428b85ca0ba418887dc80030a2c24f8001119a148c435400185160eec000856b096113f63288c0508721002258c55d0b5210c401284b089b7242c26d856b0f0d13ce43a84f310d90eee1dd84fd0bd5148e46a88d70a5a17d410c84f50fb60ba42c8859b119d13d61a283190cea168a20cc4d50d150ef632888f885170a2c20c83bd11a22334251855b0b4e143427a4401940e2d0c27a43bd801a2b9420083bd0106148c474856b0efe156c2d485a706c214342ce888f063a2c94618834305c223841d1848903b2149a2cec6f911d1148e29185d911ed148e291859d079e15ac3b3459d95ca10041de890b0ad61e1c26d88970ab61adc18e8c308a4721d4279cc7710ed0a2e291856b0002234446d88cd0efa235c251828b111a310c26a88d5119a12e408985f5043208741a383190fb50a2e46a8a070bea15c410c821d0ace2a843ed40018ad61ab42a686710fce21b4474877f0516223c00688e50d6217d410c821d068e1f74188833505ca0bcc489883306c20afc2ce834f000213cc2fd428b91ca0b346028651087e0a2c5038219043a15c43ee856715430d142ca83108fcf0f3c3b3c7670ca21e2433287e68ecf1a2c26a86c3868a168a338c87511c61e1c48584db112e1adc3f284a3170628c4338883a8d6f00343618335068620ec2d1891305da13541b084a30972044c1a7831902de08bc57f873a89b730142518a070ae2169c28688ef09ea10e426d45238a461ace2ae85a88d5b23dc46f85d991f21a04328456188722d7a291c2bb0ad62f5a1aec5a90aba0d7228ac8ff10721b843c243c3801a27642ec802a84d7))))) (q (q (q (ReplayFast.packedGroup 6 0xac0fd80f7014e279c4d089df139a274c0db8004814f03540aa8a8314ea29e4544854f014d03de56b8acb15ba2ad407b8ac681b7001c071849315ca114c52e83870b4e11e42be83c70ade09f404c829b052e00ac0fd80db046a049406980d5178504960aa8a83024a29d45438a79150a01ec05382690c1908d64f089e513ba277c4ed843918ba268206dc3c715962b6c56c8ab5152e2b1c06d81bb177108a626582290356013c1ee80e106d60e841d183750686305a114c4cb178a144452e81ef045206a41188a3d0a2e11841a6845f0b520cf41a1857f17820c044e742318b4e0d6c572857d02d230ec620422983da07bc209804f0646067428483dd06fa0dac1ba83950632305a0b4c1690b55079e1ba89b90699018e03181a883cb174426484cd095612a41ee84bd009e018a0b4c399157d021655f81a6800f000400388010926021444b8895111a2c7c0b4877103ce209444a88910f42137c0f286e10f9107960968ac30942168457a4169800220040f38895112205a43d084df0b7a079457a41e785ee0dec37a848306f907963d085bd141d05a644a8169046a2e644494085810a001c40081e50ade0a1c0f382290156145411883030912301426f878084631df437088308453001c5ab800083cf001c40081e683cb0004003880103ca08a41f188010462234c467866311a108c640080ab04c608c418b43e3935a288a131c8f506de098a118c56b046205ac51982350226297c41c84df106908a640084d504520c5c5cb88d2862f15ac400831707c605fc25381690c1227aa1f1c30311e90c5e2b5823102d628cc11a811314be13d2118c4f9046223c211ac1a91532069414b86b4846313e465f89028453135440087db06061f8a0f3c8ff051223520f2c2f1025a08a418b41dd8fbe23ac46788f10c9230320b4c17f14462bb42b58554817b04b45614007817a08c400387c902d21dc410e8ca510d105a61188007113a225435286a910d209f42b6856b111a226c4488b1f09be14a429081dd03ce14342898a010b4e317c2b882690aa5001e0038085920a23cc26f8b96800f001c258823102d202145cb8785043a17d44804169817a1f8c0f480850a861d52042c0070962001c19f85a3017a08c4000856d015615ac0038085063616841f184a702d207a432588d70d0a14b41f784ca83b7169c5b287c5073105a635c86bd11da2404481859b0a5a17d42b982190436087c0f2854b0a92161c2bc82350a3a0fd41f982c50bf2327c12f85af0ba601ac08a81db02d10f8e17484cf0606235c46883e3119d133e476890111ea0f8e2cd86c081571f8c3ed8ae30605021643984b1172d001e00080bd0462135c26d8007010a129c05583e30a1a0004253856d0ad613cc26a84cf02d618242848599182e2c32267c4cf0cae134a042c0bd0462135c26d800707c6000405e823109ae136c174856d0ad6021451a88450222132c4228bc107ba073c008818889eb20e4181883089e71324263812b09cf2f041ee40858b4e2d94042823c89b71f8c63e87b489af1f044398c5910ee17d410e876f0ada1fc40cc4007843a001c2fa883c87c71d8c54587808463225c47f81e911de137c5ca40bd800204b405e82310a1a211408883e3025a132426a84d7113a223432b889489af04b426484d502d6313426743e38c0e04b41f18467061217a2269c5b91061133e43985b9107108c62d58231047912f658983dc8973302c63185ac896b083c12282bf058216b2251c0e703f112863028bb6893f305c5b84231839a2b32114c607025a15b4118822916fe0032042c0c10b010006000808506e70dcc5648347077906e62928b17188d003600681b8888700342214461801a18da22fc00d15c1109e0068a1a883300344ec4401801a312a1e8c00d0ac90e4e0068392879f00345fb4225801a08921dec00d1681045e0068116877700344894391801a206a1c7c00d14ad0e260068c7a86ff003430b4173801a05ca161c00d05850d6e0068bea812700340494351801a27b21a6c00d16490ce600685f0865b003451b409d801a0272184c00d13a90b6600688c68597003421342c7801a2aa215dc00d09fd08160068204818b0034062402b801a00aa156c00d180d021604288e9111e2384156873303c6066458c88cd03c6150c2b6877e855b23a400088e110022334144c48904c707a40cc414785e20dec2f2411b828e2bba042c08504c61c9408d8a491121098e00088971002224427386bb1119065e52f8840810b098c0cb80848333149c5a18584810b07d409a828903be046c0ca819902d6021415684d309ca294462b8b470fc2143424f8504855b077c3f18a5f10720cfc5bb42898e26134c39c419784c600040cb890b0e7e24144df811b09ca0ab4272811b05e2194c2928b4702d6143424f835f0b4e16642b68288855b0bfc25e419780020ab40cb81df0236150c0ca878502d62ca462342ad84c600044fb81970a861c2a13dc2f106fe0d6c2d54263975e000440082ad020e098c13d42ad8002200448588ff11aa122447784d716c10a1e1bd86b3144d09ee46784710fb5065e1788c68830328cc24e832c828f168456b4121839a060425782ac800309ec000812111c60c2409088e3000209ec2b6877f0ad2239c0a386e50fb9051e2b6877f04ce223c5d6833905b1048615c8001086e) (ReplayFast.packedGroup 6 0x16cc39a400180de0004018800506a20d0c07b809701b619fc1dd80d50a1a0d0c2d184d518ae0d0c1dd83610b6623b206dc2ed06360d0c2d1866f09aa0d4406d81e10d36149428685ab06c20d3c0b7836f0ada15a43c1821511f5036e35f88ed11ea0eec0a1816f06f2061454b409781ee00c41a180010b4613541a880050d3e21cc1dd80db012e315a07bc031068601bc18d80010b4619bc26a8351000a195439c87350e420eec0a182ed06c22c1439b80d50a1a03dc3858657042a1cc42b4873c81ef1ce41a1856d0e62124c2448ad881b703542868c5681ab09ac090828c80df01bc01886cf06762102043c375077501be03780010062001404380d501b30cf41ba853f12da0eea06ac8390f6a078408c819502d6296440c84811859021e39c871b067a313c1ba853f063a135428685710a4a0764326406f800200c40028351068601bc2d184d5015620e40f088411072021c32588370a4a20c4286856903b502ae29f896d0669021e40c8835094a0b52037c655066a1c6a02cc5070b5100c6018800500b2168c39280d90f920cfc532882480b300c400285a300b21cfc1a280f680b3000400280310b4604440b480d9067e021c2b680590ba2178c5e2844680b3016401885a3000a04440b480d9067e01bc043c1df0a86021a037c5a3067e15b42b5806f0156036c08c8a6509be03540ee41698e7227dc36187130332163424481ff0e6215b438541118e760d1419f87e514ca20ea07bc7eb02320cfc0cb40878eaa29943b1405980b221a400280d90f922adc61540598062168c19f80d9000a021c39080590e35036601886c2810f021c06c8363174d036652c87b4810f1f0440c806794de297a02fc2ad099100c6002800109aa019c01880d9000a135402f808700df01bc06dc1df071a0d842a185a90f0a15c42b589030aa609845138321107229943f1405f800a017a06cc0050e7623fc0ef84d5037100c626a8005000200c4033c725112222540f085250a1a143c449826b03b500c62d080050062019a06ac8350a1e20da04bc86f0a1e21c2033c4d500be019c043c9bf03722412033c05f09aa01bc439806703be150c3c28b3314b21f8a033c66f00cd01be0f18b9480cf23b441c81df0869017e26a873913ee2e5202cc4db06c60ba41c6830713ee0634656404183aa2a441c2403585ae0b740624031800a07d2003c04f01c100160038373000e0014621400d8cce0034590815d1539003633389a6800b001c0008005001a13140188035034e010428084510b921bfa020c001006200d40d3800d000a049c2b485ab03b62afa01fca17156a0a0c56340358002001c006812d006228ac002856d0256130432384c5024e10dc259809708921134071803f198e036c1d1839f08be169423b824b006a0104640805f13ba276c36289bc8083056438b8b39163a2cdc59f8c810752016201ac035132a265c4cf898913160eac02c403f80020034260819f000a001c224850901c6113404b812d006228ac2b6812b0c8e13142b484370966169c2d5853f09720d6c3228479096a0d1c232803f00821a744ef89a109e223d2020c15900ce010201fc3c7006a26644c38997131a262c15380d8806b1c5c01a80f70bfe170462d806f01a22aaa018c00d000e0004002856d098a15a40f781ed02e21774018842f12da1144572834708bd00c62d38b650b560a3420e81e708de1142006c0050002297401881ab034a026c2278449001a132c012811102d100c60008007000a29742b68569086e0e1c25981ef03da029c0438593094e12ac25f8ae900320df4031839518c6079c224844d01c6114c595803f183a16941e3803101aa26844e989e700ee06dc5e340d582aa2a2453c8a7f1506160c31440318062264c4ca898f132e267c4c683ab03e100fe0008007000a021c0f684a706fa0e54255806301c6113422481ef0b26006457484bf095210dc25985a70d322cac0df81fb13ca276c01f897712fa07944bf403f807e268406a89de83f705545418a8714c62a040f2c4f109a21b1a0dfc03112ea264c4ce8985132e00fc06ac4f10c4d00c601880d500de16ec2f986d101ef0f4c4d483a915cd029e1cb83ce810f00040038a5d03de0014265844f035208c40f68569068e117c28b80630c3230f2002c007188600040038005010e28ac09581270982029c0d380db07460e7c1bb8abf01ee14042d28517051615bc5eb8125821a159a07bc5a7046205a416f855b0add036e1a38006814f000400280870256001c07086fe810f0004002812d000e07b40438c4f0b4613cc1ca84a706f9021e043800709260004002880d03de04b408984c512da0d1c1dd845f06ea2b9404c883114be1f6a04cc0db013210ec21c8a3e81332f4421f8a42810f001c2498001000a292c64b880d02e207b40f7812d024e169c2d58395072e168c26284c1071e0f1c043856f0afa079a043c001051a14fc5b2838704fa15ac1098433053a01e410c820906021664124852b0132021c52381bf014e036e5228be3087a2f4a053c8a305560a8414f8b7c813314f446a4005800e000411484a7095600140d28111157e16aa002c001000e08a425584a700c6038c0f284bf0952164c2498a5d070e07bc0f68563147a0df41bb8395072e0d345728b2b01b61694002856f0146159c0098274800b09f404c829b052e)) (q (ReplayFast.packedGroup 6 0x8541a283150c86155a040c345175a17a41a28129025e098c17082df1526008404080a90166082c127800116960492131c5e9025e04a41a285e70b4613042cc810d016626e41be4245848a0afc13141cf870a01620e6c55d05b906160c281cd039e16aa181c1f903490bb65ad8a0902b22bda175ca93187628e215ac41905690b861c0824306550b7e08685991472090415641718cfe05c216eca9b0b5105c60868170859719043a184110d1d04ce262813284ff09fc0aa896a8147028c0278062826704cc14b420b8772082c5b8408981121064282423b935608ec59a42c1954e2a9215bcb4916a2101c4db4235856e08d4160825e81470bd4031856915fe028c0568188824b04940d2404380862bf215bc2b705c50ad621683be83f719fc10a81fa854f2af4206898a8477101c59b41ef83de038c07380af03cd08560138214846b0b8c6074215885a0baa109c5350b4a0f0a0f7c70303f2011418c41e7853a15ac1094099810601f404c86ae830f11545684121925a0f2448f411b87960f3448840db80fa020c05480b70d2502ae26281a4813b102c56a4079898a2da2039c07318f20d0c03c809789d6181c08d806480f301cc1a18c7909d6181c0968065116a02f41898bc50a22165403c80ab03de0c8c031809704a208ec1ce8927013902ae1a1812d00ca085451682a6814b2bd431d899a80e70d0420d8073046a0b8407283a280f3085404183af024101ce15a841b00e60c642628c7880e70ad410a841b00e615a45e28b4b03ce14441968475070e08ac124825101560294153839d01b601e42d140a18812265203cc3c7038e2f14262849317ea309c5618bd7030e0bac03c851b00022f740b982cb081627944e98971132227342a380a085972efc5ef8ad5174a290415080a0856b01cc2b482b50af60c44611859505e6124c133856b15a60b440a482ca856b01cc2b48251054e124c613814d05a105ce15a89c281430a04306407388360e1c050807282430c24090409d813a10c42b3817307450b565c7815d15750b460d28000824b125c2378389016e0492165c7b70acd0ad65c4840b17190a9e1a183a2852f014c1ef428396ba28bc1418b7c850f2efc5de840713a504ce0138015026509ae2bb82f1084d099e63f839c848f28144fd854f13a108ee08d856e846b1c0c0fc812f0631069636582470dba278208dc4c507aa08d206fc1fd001208ea050c0df00020d0c2d182a7068602ac06d83510142125415583bb03ce0ddc0d28c63023609ac2b982670b022b9461383a304b6094415a8a1c84cf169c5d5850d050e1c341338722850f0a1c440848b03c2149a143c267052e1e62135c943052e1d1a08dc3bb18c60ddc135811b02860a1c2c085a5184e11bc1d1825b08ca2714268815913b90a1e5f08bab07da2084133876a82372b5454b8add07da16042d28ae515da11bc56d811b15b213c4245895284d715cc135814310b6122c34d871c84d715c41dd8ac70a9e2b5c572826b069a0b8414342b5825e131418883090b2a0efa090c12106250a9e1a180ab01b60d44050849507760d8463182ab054e213c4418a0b0f3d0a9e15a8143158e2b541f682a6856b208c43286330ed90aae02687b70b4d0a9e44587ae84d72ae430a83a2848f188c20189da83730adc2c0407384d601cc06fc4d518f101ce1358073048e0d0c4a7875312ce078438480db10ce050c60a8c270c2a2b6453489230ada1ec40dc83bb014e117c6318acb01be2b1c1408a168547309c30a40738002091c03980a1054501ce1a181b900e60eec1b082ab06860a9a155c85d110e16cc4a242a7891617b40ec865e85470a8c3a28931052e239a151c00105460f3415386771686138a153c65112c50a8e4af874f052f122c34d428b896e162c29d428795ba2b642c18aca84d709ac44d84e1116109ae44d88cb117a122c45e872d0a5109a633989b484c70b042d44261859e31b20a2c365028a0c7a0c1c35f186a060a11ac1f1062508c615182aa8453122c3c742238916247a0efc72f03d21d320cac19503be1a5c45c420d847e0edc26341f18b2e07c2075c2b501d506ee2548466822f0bec08b41b381ae06ca001c1bb0005065639481e90e91036e2de8b5507f9028606d856d05b6025c1a0822b116a04bc0ca820d0142037c1d141958bce08ac12f80e303f20f6c05789f2827706041ff80c10276065204dc09b00ad08561178053063107fe2cb846703e107ee09082cb063107c6179812118c20c220f3c3410b2e12ac25480b883cb0ff42de84ab0991077623681bf88de169a0dcca9f14422ff466d41a5983e073409d8312833302fc00c41978832140a0cac28d08e60602082cc7502090606253820082e3129c2cc416f808a132a090c12f024105a656c815913c1059e11184c8828f14fc23d831c824304a4015411186f6060207bc101065d036e17883410bcd03563038392812f0d04132406f86f6051c24e82d0806314642d581cd0519001628d823c800301bc00280010e7e241401887eb11e6019e0f084df02cd00c601880010d9e01bc1a8834310f60eec47983610b6500060028001006201bc04b80db00ce03dc1b085ab0a1a035435f8347077503de2d98a650fbd036e1b9803081ab07842928a6515c5019e03387c0812f00040378031000a1c4c1b98721194a07fc3858bf306c2) (q (ReplayFast.packedGroup 6 0xea421e863f07c2023a052c4c51475027618d81430b42029404e825d173616f44fc8b4f02be2a3a052c03508ea08fc235802707fa029204ec5a115d5026e3e8880f059a1d5a04bc7d503d2202a04ac4bf07bd024e0098be4811713945cb4065801e019200dc01b04f102164ef89e509e22682040c49f07f501be05780ad0709015e1aa830080a3071c0e485aa8083260c50880410fd205844c340419422287c4bc403f8d22185201ac14d047e02c461b403182f608fa00cc001003200d4018818b024a000400c8129063604cc2d182ab00de13ac5098383070204ac09385d70056080c1df8ae50082038c53e8c9704b6095c028808509da020412981db053a015c28080ab050600fc04585f714ee17e40db80f91381015e18d8b8d17862f4c5228ba9007618b2028c02b0ad210a40b64041800206942498ab90ada04b412f403180620aac028804500a6097c0d2803792e6024a01ac5a300320cec0378383006a00dc0718bb5035500de00c813309d600d4265806f07020e0c1558125000204a419d8041178a052c54c8abf006e013c0ce80970a2e0384062825f012a060201bc49301fa05cc0c5831b00ae06041288295013625c44e980371399026e24980fd02aa0274595405784be27d40d54041826604946308041058500d600c806f070604cc2758125013600d42ab80d700922f1408b8a92806b026c19d80190266049402b803480df01bc2d54035892604a40fa80e3030a06442758001099605bc0248bc5015a30a40a582bb0b4e15c407a81df006a161207ac19109aa299c60a8a2515622cf457c8b3901ea000a02bc13300ae13aa06bc17118c200ac16c8197025e0cba04dc4eb003204cc265833b03ea026c5e28a93143a0c9c641409b8266049402bc17118c200ac020c569032d00c6597813105b203da00cc2430676006408880010b460aac275824f049609242b68493034a2f1450984bf00ae2874348856b03ce010410240198b4613ac12182410676093c12582490002168c1558019092606945e28a1301fa015c50e869103ea044413a809b00620814595827f015702ac24284870f5902ae11487908137044451e8b1480af0ca464140198556000402b818b0136044415682750372132c0d28287024e30242b4802b0032326c02c823b064a035c336817d03b614242d2819f0ab20a9405581bb0e2e05642038ad4815702ac5b641bb92e2273418789de82fb05f40df816c8373026c15683d50371015e2d181bb055a130425f81a5089a015a0ddc171037315a402c85391621026e095809a832f0bec61e41879712118c5c8416f83f201a40b740a38146169a0c1c22505390606092813304662dd4379417b965e0eb200cc0191876052a0b8cb2f037504ee4558af281e704ac07941338b26165c51c410d879a1fb2040c5570256049c086808081370f5c04d412f893a2de2096c0510465044617b811082530dec2464125804a0be41208a928243014423f411b8a222dd205ec2fd017903ce024855681ab13240b384c7178a04c205ec537042d02e60028646815726f42038b6e813f046c0904099834a026204bc32d032d018e008812b00c501be4558cc70661005e1b58016808302fc1c18058802f08244e74005800a01bc1a280051586308c117822705e231a42bb801700e62e842d1827b05560004128825709aa03cc0558c2f00b20db408180b906fe19b44008183095a09ac281852b0b4a308c10c81f50082025c459872f105e22fc0a186ec812f14f40fa8195118623042b982b68083308c10c853d03ea065416082cb08fa010443181431295010602086350bbe0b3438740418e92257c21087a6800b005c0028345012e168a002c0ab000a0d1417782eb04920cda002c3450b4613ac1a285a30156005c039856d01aa02f4094812f026613040968227061a0f44092866d0082001404f8c4508a104b6039834501aa02f409780170ada0c4417981f113e2010400281f904690356059896d047902f600b834503fe0c4a055c569002d010e1f68ad4802f005c1a28043017a2eb2021c043002e0d1403980ab166608ac2f3859705e607bc122825f05320b5c02c83850e0a2982055c0430add028e5b2858080cb02a40fc4043975e005c1a28073116a04b4032860701aa089c115822f06262f1400083dd0086028c0e68535042615c4305812d00ca2c5430283c1116a08642a08187015622244318363118902ae2c284870445005e09d8345002e308c155825707b202ac000413b868a005c611822f044e0bc42f38ac30ade0bc42bb8129055a05ea092c2010da61662055c493034901062d380410b51020615a802a806b122c2438740802f0d1404080ab002e0bbc0b88bad027619b40c04017815602041a2807302e2168c0fa84eb002e129c09d818100522b943368245061a15bc0f7825f006a06e428c85a6815702041a281fb05de04942d182ab05d6124c1278001015613aa092c34503f60bbc040812509f507ee1a28bad02e201cc1a2812f0b460aac2498001098a00141814171868a0994040856e824b09241754081975e020417a82f30b2e0d140fd808105de0bcc1a28073048a0494186812f0ad600140fc823504be26c42d44005815a02c4002412580e60d140fa808105de0bd41fe831904ae2872040c345175a02040928129025e05c2092c081094e) (ReplayFast.packedGroup 6 0x26c40580750b461ff415583ed09c209645e440758d0601d403bc33f003101d6155880b0ffa0fb426a87b90cde050c04e8ad480d71a0c19d83470fc6202c3dc87fd07da050c155866f15a9018654285a1152901562d089d2807b001401e833f0d42006201ec0050f8621cc442881d110200f4023c3ed09c2027201ec0470079012e238800a807b220440e81430b56074c01e85a8808f201440e888106c2293a01ec8730f6e2b541f6888480732f04383402f87da0272013c6e90792000200dc0050f7d002e496892f000a1fd42c68651043a1e4c470856d013d000e0058b23004e270c02a800b164600e40018b8d007a062c0058b23008e066c5808817170e006c5178027138600bc0648003171a00e460c849b172211a40254047804e270c53881551576000c5c6801b0072011c08481a8804f006c0018b8d00162c8c01c802714fa3084008803d008f306424d8c09092611a40d4880103120e64275403d981207ca013cb8f00062e340058b23007229f40fc8a710022055c03d401b80062e34226800309262e32001c03d00362e24030800300162c8c01c81f303ea06b40e181c9038e0e1c5808b91170a01dc0138cab088209f41188b80804f002c5918039007a07cc0e28abb0006270c0aa8026807b000c0058b2300720684538803d1386055455d81c503ee071403e833b029d00f607180028037000c071800300162c8c00d8027842229c200dc9c300162c8c0aa8abb0ac6009c11f4003807a2e1c00180c11826006c23e81730001006e01e806b170d000e023800b164601e455d8039007a2e1c03489c302aa29c44d18b85037a017451780cf03e6062c0cd8b0101f201d45c88459000618845c58b7d0abe0acc148801a80eb033c03a803906d22e2422b862116fa0acc221839117262e2c1588c890dad01e6023800b164607140a781eb027501ae01c806880b704040524047807a2e1c01c806900162c8c4e1804700ab2e3c16a8163149629c2023c03d170e097c02a89c3008e0014517800b164600e45098a7102aa2aec0e280cb005e28542dd85c5019e3094047404788fa00e4034847502e500f651780cf007210fc01e840308222e244e1825703f2096c5ae801517020a1406686990b962e4c2da82a505a500f6517843f00760f0423e804700d601e401e8083171611441d483d3000a12cc00f800f0cfa04dc08f8a70807b0b144e1805b087e033c03a800b164600f462d85bb0b8232742e286010bb60ccc247818b04fa336c07581ad170a30e42c34079808e270c51785ff011101ae02389c3170228bc048843f0b8e18c431c8333019a09b413e828116ba2e4c5be8207080a0af413b8b8b0a9a2aca023ca2f00d60054023807916b901ee2b18aba80f310fc01d825b170203342e385cd0c3e18041368b930d322e2405d89a9171e12cc275403d88b611645c983391721002e01c803d1386002c55d815316c629c2005c49d007a270c01c8079173e29c401c8b01031a1c0c0718b5d145e096c5c0800b03ae2e1203cc03d13860114035c03903f100f601e806b03b2057c5388c8102022a4c1fe404b81562e2a01ec06b03b205945c780dd1722057c5388c81020203442ca804b145e00bc070831b064e0bdc17c82ef014a2e1c07380791712061c0cc807b005e2e440da80d1031e02ac5c5808302d62e140178b9100b600f40468b7d055203d2046c07504ea30fc13e8b93011a0ac46444079893a2c040c780ab00f1039e08080a5170e00bc03584ef082205245c685b1093a2e2c5978b01031602aa070c06b03b2057c53885bd190100f65808b85172203845c38053098a04dc18682f106122d741d283af007a0fdc5c58b7d0c4a13c44f9862f0a9a1092070c3a713760fda044c5c11029012e03581d902ca2e3c06e815f14e23204068805b01c216f40e58b0100ee07445c280bf009601f45c881b502020c6c17b82f905de0b640988137074a062c04484c501ce2df4154834b01ea21fc2788b8b076a2e240c384ef0b6d03d61a580770baa05d2073c28f04e90386640810b0295037659180fb138500e601c80008123327440a407b893a2c0203cc149171500e607b8b8d016200e45c7840f08122e1c6098b88807300e43db803901622e4c03c8c13170d01e603d8b9101ee2e3422d80c70822270c07380dd01ca2e045178b230b0610fc03c851f092101ee07b8b8d08b600e406380b1015a0da40a48b8717160fec208807b0872009c00a89c31836039c06e814b16462e045178abb00f20a9402e81b1191100e607b8b8d018e05cc5c480e701ba0394030845708062e045178b23170e01d404885c500722e4c15280f5198100e60738b8100c203dc5c6845701ca2c8c06e8a2f00ea02442e181b3170a03f40728b23036a00e2065c43708762e2c1d783dc8123012403c843b17160ebc0704079819a095c5ae403981ee2e3422b806102222e2c06e8a2f00ea039459180e71702031c12b8b5d00720a1408b85c30122032c677843714e2062c03c4117818e186c14f82af16f9044606e8a2f01ce2e0407b8b8d08ae02c4057843b0756095c5ae80cd0b861844211854d0b0103f62d28b9081ef03a44e180ed164602b407b40fb9902057c6658a7081ef32040af85d714e103d60d781b11602127455d40e187ba16fc21b80fb14e1035e2d381770b51031602881f68157)))) (q (q (ReplayFast.packedGroup 6 0x26f2038c4d500c201c45f74037822e03d43d64031988600c412d85a1000e0e8c5fc839c8063310c2d08007006e00c41518c0901ee2872018cc430b42001c039803105a100de0528c4300e6001c597823f0196024c2d085ef0676048404c803705a102966218073000e2cbc11f85a10149029e090811b04bd029615182d0813331fc1cd40859002124a003cc430b422bec003806501c605bc12d81f916c6032431583bd15d1001e62185a115f6001c034c1dd093501360428108800f026462180070b422bec026806900e60b4411f891d190a0eb440080a5073e17bc1aa8658814b0b440a4819b029e043a04ccc430b42001c19d8125001e007c01180b701b628ac3518615013101a662185a115f601a2026cc19009a0b42034c111025e05cc572835a802f04c40174007988616842628a5d097e01cc57d833b00d2005c0c080a70356029400340179886131452e833b0b4212fc03980b9045a0a6c2b5856d06ce139c0d48355002d06060c08266830f066c0fa4085810a058c0c34133847a05ec4e381c0825f01fc099409f813e0c1a096c4e501e60a2a015c12f005e04b4015410f8982066c024810e831f055c3718a80829f04240a78084831b05545a6416b84d226cc0b589ae831301240428157030f2f7c58584f117b1061638384c683072b645f3815d02b6278464b8b3a8303083c12f417f97a627840b18bda8267020c017412f825e04cc017417d8b5605ee33d81c0809305ec5f1403d800a284c03480e50092038c12b84a300d60c2c10e8ca5007a06ac373825d16ce28a458e8193059a1c9a0bdcbe909e22c3a05fc5ab0cf6016405f81c0813f044404f417782221322048c09105d905d60e481c082e704440874001882e00020b8c3e5000105b61f4800082d710240004163880e00020abc40b000105562068000829f1044000414d878a00020a3c48b0001051620a800082831384000413d87da0002017c509005d04ee285802e826f10ac0174133885a00ba098c17f005d04be256802e825b12bc017410b8762042a094c60f0001049e09a81f5032a19a4535411f966e16845a7411b841e091208bc485000103260d180c88223129c017410f8a0600ba086c28d005d042e261829682132f545e884f1161103f6110800081f70dac38340f9800a1f3445680f90cba1dd207cc0f90ada228207cc8ad000a1f3400083cb0cb622c43bc856b0ee903de2eb814b0956132a05cc6fb017102362748000805f00bc4ab89510002023449d40f5890e0002079c3cd000103ae0f180e98002122c274852881cf03a460c40b581d23112043cbb10715015602a806a803b0a8400e406380c6002c4238933125219bc26f8143000213ac155877680c71b7c044401585fa09ca008c373188613ac1a3808705b600440738015009a124c028806301d5021e073856e802b051c18e8087016a1602008c5a70b560e54628853f0e0a039c051847901d6039c05180b1016e16ac29f870501c607e40098011002a094c0c1856e81d7000400281a50a222f04321826681cf0d1c1558001080201446218005092613ac03181a50a222d2c19d80a70ad6091408d825e80c7038c07281f910aa03cc03140a181ce22bc4a180a112320a244a640a18ada02843ce865d1291039e62184d50002250c643894c81a3229406888a7000a15b43e589fd0ee5034645388a5111e183c44f401d81a20072066c0cd18d90386066830481bb03341fc40d1819a16ba04ec0cd1981026e1eb82ac811f2b3c2f0405595e21f3a021cc6b07960432017c0d1005e0004021800b011a2492021c043008f00041e6808e8087001400084d90ff500be01780d1000a1fec002806b011a0002017c00101a200bc021804700fa19bc155809b00aa22a44138701116d026e49c88510e02254a02ac0d1000200bc2d184d50086011c03e866f0556122c0f48b0301360b3402a80dd01ce1e5a02acbdb007e2cda023c001015202dc35586ef018a126c0f486a68087036401785a309aa03440008043190e24e2021c66f0002011c42881430556010c4a940478002168c26a8c86805f0d1c19f80550b420004070866f01a209641558047013a039c0758851005e254a075c48b03d203ac1f6885302862bd401f8aac81d72fec01f8b4e81cf000449c85510ada2452070c4e109d224e2023c8a9104e011c45b409d813a105460287aa813b027416687970eca00bc3d1409d9792102c2c44055867e09742d0834701a2000412682590cde0aac07080010cde0aac49e884b115217d410f821b00aa039c1538995013a15142c240e782ae297a02ac0cd078e266c4fc89c900aa04f40a083eb07ce08dc13040e189c2266c4fc80dd82860fb442940d18de20224068893f12aa215c337814301ba124c1b78a0e81bb0014403856d0f4a1b942b4895a81a3168c000893f09c20cfc42b802f12b1015602a89d6812302440ad8165133d033e1f58000814b113c0d381ab02060292066c00504e1032e007874a80e301c459540c983da0e8205dc0af1991012e033804a8157112c24940a1800a1ffa04fc1130991027620a80a081372b6401f8c14812b01445da4091936e25bc557408f823e12ea046c4dd190d022619f807d800a006203dcb2f0e0d01e61d8809480af043c02b40758b3e0512035c80b10121f8c035860f0fdd01ae2b687e300d6) (ReplayFast.packedGroup 6 0x1140358ae3000e03140348009078200dc00c809703d203a400080c88073003c06180c101ba19ea003c005001e02c4040800700920022003c005001e02c405780d7000e00e42b48580800f003c05680070085012600781dd017601642c080d6808b0aac01b80030092011407e83c10092003c3378003006e15b4026805d00a228d4020405d801e01242b6804d006e001c04f404d85ce0ba440f86650ebd01160078c0901760112024c00f0cde000c01b82ab000a012401c8177000e01440204049801e131c07e81110932001a011c04b0006008c0044043806e05da001c25d000500fe12a8002806f1684001402380a60014011819b0d11008e01184c3006e1114017403780461984062805102fa0364400806e804700fc011402984b2000a011c003004a09640114025849a000a011c0030986001406a88d904aa066c5258023005e040402881c10b4d008e46c880d192e044c01e810d020216042b5855d05260072010c47101d100660368118801f0cfc00140098006168407e4003800600842d1807f001e008c04180a9016e126c03c83df12da00641fd80088043000c5d6807f0046020c05b896d00ca05cc1fd804c800701f4001401d806e00a200cc003000a019400c4009831204ea001c66f0b460014012800305560084004801d007e010c4a381e9143a284c0384043975a001400180210012124c01f801d0176010c400856d009228742d180050982029a021c0050006008400480bb16be035a010cc110042051c07a8941109a245c370856d0f3100864a3884f1296045c48d86e10ada1e7a00ec0e7016a169a001c2ab004204f401285a309aa00142758ad500ba04fc0a180670086054c0f48159150201ac42c89dd142617d4127825b179e087c10d8003177e053400e40678b4601cc01f89dd00120b44262818e80b703cc3744021804a0284010805b12ba21844b481e90286051c0334021800a1eec04b80210286019e551803f0011016e15580a100b61bdc4b2885b02860b9c56a83070b1a021c0b8816d022a047410d82c9059e01d4066405b8b4613545cb4025804a03a202cc5690925009600280250156016c04c80950112051c004849313fa15b40524025800a050c1558ad5027a03dc067802500ce00240758493181202ec0428044809303bc06f40298f1e051c3c840258166051c07b402180d6051c40940158ad6028a009c0b1015a00a4012801307f6034c01080490ad2005400f83dd179a021407e40498042034c00280b1015a00a405181c102ee007c400809280430084058802907f629b407e80d3000a0124056802500260dec249880100ed008601480130042034c1638059040e0d6202cc0d3015e168c02c824d0179034e33080b100520fec00980d307ba124c07e40d3815a02bc022407782720544020406d82d605140ab811e809303b407280b1015a02bc0148021002600141fd80fd07ba01dc06c8801008b15a4084403d801209542b88585007a05040468946807b002412c8a0317962dec06980338066011402481fd054200f40aa8122807b01145ff8af517f605641d5845d16b201b401e8b1a823326cc0c68b58800f001c099410f800e049a086c00713d1031600380c481af001c06b403f800e00fa04bc007012d01be003806e8213001c0e74101800e1a4207cc00715bd03de00388ba81d7001c39540e9800e03e2068c00701a1038e00388c481bf001c17140dd800e0e1206dc00703ed036600381f4819f001c3ea40c9800e1f6205cc0070fa502ce00388c88157001c41640a5800e1d8204cc0070f650256003882a8113001c4174061800e1dea02dc007105101265ce816502ba2c9c5258ac0808b00242d0806104ba041c4c0804b02aa2a3201ec007030d00ee00385ce806b00f438a401f822206140bb4009800a002400f8b2b030600d40a48a1302fd00d600380351676007c0048b2b030613ac0fa86910982043c0cd8175005d007e01a8b3b038a052c5cd801f011100d6002800913c205940af816917ce2a1402d810105a2331c0a4849d0bae0124060810d0cf20fea004c07301322fbc542804509462f0c0718a4516c6031c56c809509d613145e9803b049e095c01a800316e62f6c0fe80df054200241d380cf01ba08e204cc06501122e8a04ac00500e62cec5f3815b02c22b6454285d70b7a02cc03b4073800e0252038c4d50b42047c13481631669012e23a820c80870aac09e811e807b001c00280d10016078c021803d01d21fe402588488087001c068800b03c6001c19f8005026a07d4533864f00ed00f60058007125603ac068403181e61942008c0430c25001e15c8347000e15b400885ee800f00c4055800700e600f403880a501321d7408c8710814b001c039876d0f3e1eb43ae80670e2101c601e80d900e1000609e8147000101c66218031098a001c03980710f4e1d643b4870f00ce1e6a038c3c100e219443d4407189aa051c03080711736074c5d18ab102be1a7201ec0d900790266621803108ea13145428a810676055c032897a807b01cc0188475000e00f404c80a50e32006c409880303c204f40a18b3717362b52052c0a510c61d44033894a814b1b8418581190e3d0266035885f0dc2258201ecc4300e600c423a84c5097e001c33780b900e2051c0c7806b007a250442c87490286296a01ec03d043a)) (q (ReplayFast.packedGroup 4 0x1ac00080b901a203cc00080d109ca0a2c05c4009960e16aa003c0110003000c01b804b001a02a405b849b00022d2c0044001801a001400088010196001a006c0370096000c0028013001a005400c801702061a245e680531812002200cc07b0926002200bc0010ada004c002800d0126005c2cb856913c5005e01b8005002600340b38569020900560028013001a2cbc04980370222007c0b381050d1204dc015400d802600dc025800300020214400800911b2042c00a800d002e00040bd80bf02f20d72006c0150002000c01b804b010a0024009880101f604ac1ee83b30046006408588d90a22044c00781e5078e00fc0128029000a0d241a980570b4a07540178567038215bc229827d001a023c4d280910a620a940d780e1013a00cc64689d1048e09ba00ac001000600dc02580850012004c40080fb05ca2364089800f03ca00940028015007a169a00ac30700a9004e0018037099a1324020801300be026c01b817701621334027802d018e02b40148003092603c406c818b1626124c0e08037001e079401f80250052000c000817d002a028c1ab854d05260074021808d02821e62021ca55173a03fc5dd4041806e13242548597099a0004003880101f20f740bc804f01b606aa003c037001e079400180d90081000600180050556) (q (ReplayFast.packedGroup 3 0x4068802100050026000800f000600240068863109214b40798a7306e2210c2b6876c801b00240038003001a004407186e10ada0182008c0110dc2016c000856d0f290046000893501162582006c00100060024003800d126a009c490400d80061b8400083d9000e002417f84930fe6196c094801d0ad6248a004c00700120004001841f00c50026000803101a2002c0a383f0800f0004083400380d60004001800f001a2d140f4800700720204004801b13fe1f1a004c039006e051c004806f0076126c08c400780022d1401b8011021e001c408401180022d1409680350ff2001e400814707b2124c00387f2801b) (ReplayFast.packedGroup 1 0xa0024001800d0002003c0a3800707e1000e00680090006022c4ae4003808e000a000c0010015003e0008936801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20109 : (runProg 6 (evenMask 217) (s20109,get4 s20109 0) p20109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h112 h116 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s20109 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5386 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z6873,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3517⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5552 u107 107) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z7130 u28 28),Z1079,Z1079⟩,Z2033,(R Z4287 u112 112)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,(R Z7322 u28 28),Z1282,Z1282⟩,Z2336,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z646,Z6743,Z646,Z646⟩,⟨(R u127 Z1597 127),(R Z7578 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2874 u115 115) u120 120),(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5426 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z6922 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1893,Z3641⟩,⟨⟨Z295,(R Z5599 u107 107),Z295,Z295⟩,⟨(R u7 Z1135 7),Z7191,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2086 57),(R Z4396 u112 112)⟩,⟨⟨Z459,(R (R Z5740 u114 114) u120 120),Z459,Z459⟩,⟨Z1370,Z7407,Z1370,Z1370⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4967 u100 100)⟩,⟨⟨Z689,(R Z6769 u28 28),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),Z7637,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u124 (R u116 Z3117 116) 124),(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5451 u100 100) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R Z6994 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3825⟩,⟨⟨(R u71 Z331 71),(R (R Z5638 u114 114) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z7222,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2166,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1431 84),Z7455,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z5005 u112 112)⟩,⟨⟨(R u7 Z725 7),Z6802,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z7691 u28 28),Z1712,Z1712⟩,Z3359,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5494 u114 114) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z7049,Z1023,Z1023⟩,(R u7 Z1993 7),Z4200⟩,⟨⟨(R u71 Z363 71),(R (R Z5665 u100 100) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z7266,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u12 Z2251 12),(R Z4592 u107 107)⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1553,(R Z7502 u28 28),Z1553,Z1553⟩,Z2757,Z5209⟩,⟨⟨(R u12 Z771 12),(R Z6843 u28 28),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7753 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3428,(R Z5355 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5397 u112 112) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z6880,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1823,Z3524⟩,⟨⟨Z264,(R (R Z5574 u114 114) u120 120),Z264,Z264⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7136 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2044,(R Z4303 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5694 u100 100) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7354 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2346 u110 110) u125 125),(R Z4712 u120 120)⟩,⟨⟨Z651,Z6750,Z651,Z651⟩,⟨Z1614,(R Z7590 u28 28),Z1614,Z1614⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z5253 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5436 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z6949 u28 28),Z895,Z895⟩,Z1902,Z3649⟩,⟨⟨(R u71 Z318 71),(R Z5617 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z7196,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2117 121),(R Z4423 u100 100)⟩,⟨⟨Z476,(R (R Z5755 u107 107) u114 114),Z476,Z476⟩,⟨Z1384,Z7419,Z1384,Z1384⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4985 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6782,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z7647 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z5293 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5470 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z7003,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u118 Z1960 118),Z3931⟩,⟨⟨(R u7 Z335 7),(R (R Z5644 u115 115) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,Z7232,Z1191,Z1191⟩,(R (R Z2185 u110 110) u122 122),(R (R Z4501 u100 100) u120 120)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5802 u107 107) u114 114) u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,Z7467,Z1447,Z1447⟩,(R (R Z2634 u52 52) u179 179),(R (R Z5036 u112 112) u114 114)⟩,⟨⟨(R u71 Z740 71),Z6814,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z7714,Z1723,Z1723⟩,Z3376,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5509 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,Z7076,Z1038,Z1038⟩,(R u71 Z2007 71),Z4212⟩,⟨⟨(R u71 Z367 71),(R (R Z5669 u100 100) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z7273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u12 Z2260 12),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R Z1577 u63 63),Z7516,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 (R u118 Z2806 118) 126),(R Z5216 u114 114)⟩,⟨⟨(R u12 Z777 12),Z6850,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1770,(R Z7760 u28 28),Z1770,Z1770⟩,Z3446,(R Z5359 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5405 u114 114) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z6903,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1831,Z3550⟩,⟨⟨Z270,(R (R Z5589 u100 100) u107 107),Z270,Z270⟩,⟨(R u118 Z1106 118),Z7158,(R u118 Z1106 118),(R u118 Z1106 118)⟩,Z2054,Z4332⟩,⟨⟨(R u65 Z431 65),(R Z5710 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7359 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2403,(R Z4934 u120 120)⟩,⟨⟨Z657,(R Z6754 u28 28),Z657,Z657⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7594 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5443 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z6965,Z907,Z907⟩,Z1920,Z3665⟩,⟨⟨(R u71 Z322 71),(R Z5621 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z7203,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2131 u107 107),(R Z4476 u100 100)⟩,⟨⟨(R Z487 u76 76),(R Z5770 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1392 u123 123),Z7440,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u57 Z2515 57),(R Z4991 u100 100)⟩,⟨⟨(R u7 Z710 7),Z6787,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z7667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3321,(R Z5307 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5481 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7024,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R Z1972 u110 110),Z4064⟩,⟨⟨(R u7 Z339 7),(R Z5655 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z7248 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2207,Z4516⟩,⟨⟨(R Z545 u107 107),(R (R Z5817 u112 112) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7473,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5044 u114 114) u120 120)⟩,⟨⟨(R u71 Z748 71),Z6824,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z7742 u28 28),Z1732,Z1732⟩,Z3384,(R Z5345 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5524 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R Z7097 u28 28),Z1049,Z1049⟩,(R u71 Z2016 71),(R Z4228 u112 112)⟩,⟨⟨Z386,(R (R Z5676 u100 100) u107 107),Z386,Z386⟩,⟨(R u121 Z1268 121),Z7280,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,(R Z4640 u120 120)⟩,⟨⟨Z620,(R Z6721 u28 28),Z620,Z620⟩,⟨Z1582,(R Z7525 u28 28),Z1582,Z1582⟩,Z2825,(R Z5235 u100 100)⟩,⟨⟨(R Z805 u76 76),Z6858,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1777,Z7783,Z1777,Z1777⟩,Z3470,(R Z5367 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5419 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z6909,Z864,Z864⟩,Z1871,Z3611⟩,⟨⟨Z290,(R (R Z5593 u100 100) u115 115),Z290,Z290⟩,⟨(R u118 Z1118 118),Z7182,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R (R Z2080 u112 112) u120 120),(R Z4344 u112 112)⟩,⟨⟨(R u12 Z452 12),(R (R Z5720 u107 107) u115 115),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7385,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u127 Z2443 127),(R Z4949 u120 120)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6759,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z7614,Z1649,Z1649⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5278 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5447 u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z6982 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1925,Z3691⟩,⟨⟨(R u71 Z327 71),(R (R Z5632 u112 112) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z7211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨Z491,(R (R Z5789 u107 107) u112 112),Z491,Z491⟩,⟨(R u124 Z1424 124),(R Z7447 u28 28),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R (R Z2556 u114 114) u115 115),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u7 Z719 7),Z6794,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z7677,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3351,(R Z5320 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5488 u112 112) u114 114),Z88,Z88⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7039,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1986 7),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z343 7),(R Z5659 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z7252 u28 28),Z1210,Z1210⟩,Z2244,Z4539⟩,⟨⟨(R u12 Z551 12),(R (R Z5829 u115 115) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7479,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u118 Z2746 118),(R Z5202 u114 114)⟩,⟨⟨Z758,(R Z6839 u28 28),Z758,Z758⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7748 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3390,(R Z5349 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5528 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R Z7118 u28 28),Z1073,Z1073⟩,(R u71 Z2022 71),(R Z4266 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5682 u100 100) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z7297 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z4655 u112 112) u115 115)⟩,⟨⟨Z628,Z6733,Z628,Z628⟩,⟨(R u127 Z1589 127),Z7548,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2832,Z5243⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6865,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1788,Z7808,Z1788,Z1788⟩,Z3500,(R Z5379 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5387 u107 107) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z6874,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1819,Z3519⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5556 u107 107) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z7131 u28 28),Z1082,Z1082⟩,Z2036,(R Z4288 u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R Z5689 u100 100) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z7326,Z1288,Z1288⟩,(R (R Z2342 u110 110) u125 125),(R Z4695 u115 115)⟩,⟨⟨Z647,Z6744,Z647,Z647⟩,⟨(R u127 Z1598 127),Z7582,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2888,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5428 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z6926,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1894,Z3642⟩,⟨⟨Z296,(R Z5608 u107 107),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z7192 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2089 57),(R Z4412 u120 120)⟩,⟨⟨Z465,(R Z5747 u120 120),Z465,Z465⟩,⟨Z1373,(R Z7413 u28 28),Z1373,Z1373⟩,(R (R Z2476 u46 46) u176 176),(R Z4970 u107 107)⟩,⟨⟨(R Z699 u94 94),Z6773,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7639,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5461 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z6995 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3854⟩,⟨⟨(R u71 Z332 71),(R Z5639 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z7223,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2171,(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5797 u107 107) u112 112) u115 115),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u124 Z1433 124),Z7461,(R u124 Z1433 124),(R u124 Z1433 124)⟩,Z2629,(R Z5015 u114 114)⟩,⟨⟨(R u71 Z733 71),(R Z6808 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R Z7692 u28 28),Z1713,Z1713⟩,Z3372,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5496 u114 114) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z7058 u28 28),Z1025,Z1025⟩,(R u7 Z1995 7),(R Z4205 u100 100)⟩,⟨⟨(R u71 Z364 71),(R (R Z5666 u100 100) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),Z7267,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2253,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u12 Z561 12),(R (R Z5843 u112 112) u115 115),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1554,Z7506,Z1554,Z1554⟩,Z2758,(R Z5210 u100 100)⟩,⟨⟨Z774,(R Z6844 u28 28),Z774,Z774⟩,⟨Z1766,(R Z7754 u28 28),Z1766,Z1766⟩,Z3441,(R (R Z5356 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5398 u112 112) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z6891 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1825,Z3525⟩,⟨⟨Z267,(R (R Z5578 u115 115) u120 120),Z267,Z267⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7139,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2047,Z4318⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7355 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2347 u125 125),(R Z4925 u100 100)⟩,⟨⟨Z652,Z6751,Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7591 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2945 57),(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5437 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z6953,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1905,Z3651⟩,⟨⟨(R u71 Z319 71),(R (R Z5618 u107 107) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z7197,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2119 121),Z4440⟩,⟨⟨Z484,(R (R Z5758 u107 107) u120 120),Z484,Z484⟩,⟨(R Z1389 u123 123),Z7423,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2507,(R Z4986 u115 115)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6783 u28 28),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z7651 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5473 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z7011,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u118 Z1962 118),(R Z3939 u107 107)⟩,⟨⟨(R u7 Z336 7),(R Z5647 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R Z7238 u28 28),Z1196,Z1196⟩,(R (R Z2187 u110 110) u122 122),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5804 u107 107) u114 114) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,Z7468,Z1461,Z1461⟩,(R (R Z2635 u52 52) u179 179),(R Z5038 u112 112)⟩,⟨⟨(R u71 Z742 71),Z6818,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z7723,Z1724,Z1724⟩,Z3378,Z5342⟩⟩,⟨⟨⟨Z141,(R Z5521 u100 100),Z141,Z141⟩,⟨Z1044,Z7078,Z1044,Z1044⟩,(R u71 Z2010 71),(R Z4220 u107 107)⟩,⟨⟨(R u71 Z368 71),(R (R Z5672 u100 100) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z7274,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R Z4604 u107 107) u115 115)⟩,⟨⟨Z599,Z6717,Z599,Z599⟩,⟨(R Z1578 u63 63),Z7518,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 (R u118 Z2807 118) 126),(R Z5217 u115 115)⟩,⟨⟨Z782,Z6852,Z782,Z782⟩,⟨Z1771,Z7770,Z1771,Z1771⟩,Z3447,(R (R Z5360 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5409 u115 115) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z6905,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1833,Z3608⟩,⟨⟨Z271,(R Z5590 u100 100),Z271,Z271⟩,⟨Z1108,Z7160,Z1108,Z1108⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z4336 u107 107)⟩,⟨⟨Z440,(R Z5714 u120 120),Z440,Z440⟩,⟨(R (R Z1337 u94 94) u122 122),Z7364,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2406,(R Z4940 u100 100)⟩,⟨⟨Z663,Z6756,Z663,Z663⟩,⟨Z1637,(R Z7596 u28 28),Z1637,Z1637⟩,(R u121 Z2961 121),(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5444 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u114 114),(R Z6972 u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1921,Z3670⟩,⟨⟨(R u71 Z324 71),(R (R Z5622 u107 107) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z7204,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z488 u76 76),(R (R Z5774 u114 114) u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1393 u123 123),Z7443,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u57 Z2518 57),(R Z4992 u100 100)⟩,⟨⟨(R u7 Z713 7),Z6788,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z7673,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3325,Z5314⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5483 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z7026,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1977,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z340 7),(R (R Z5656 u100 100) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z7249 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2212 u171 171),(R Z4520 u107 107)⟩,⟨⟨(R u12 Z547 12),(R (R Z5818 u112 112) u115 115),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1484,Z7474,Z1484,Z1484⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5051 u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z6829 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z7743 u28 28),Z1734,Z1734⟩,Z3385,(R Z5346 u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z5525 u100 100) u112 112),Z194,Z194⟩,⟨Z1067,Z7101,Z1067,Z1067⟩,(R u71 Z2018 71),Z4239⟩,⟨⟨Z387,(R (R (R Z5677 u100 100) u107 107) u120 120),Z387,Z387⟩,⟨(R u121 Z1270 121),Z7282,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2313,(R (R Z4651 u112 112) u114 114)⟩,⟨⟨Z621,Z6725,Z621,Z621⟩,⟨(R u127 Z1583 127),(R Z7526 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2826,Z5237⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6859,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1779,Z7784,Z1779,Z1779⟩,Z3489,(R Z5370 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5423,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z6911,Z873,Z873⟩,Z1879,Z3613⟩,⟨⟨Z291,(R Z5594 u100 100),Z291,Z291⟩,⟨(R u118 Z1121 118),Z7184,(R u118 Z1121 118),(R u118 Z1121 118)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z4358 u120 120)⟩,⟨⟨(R u12 Z453 12),(R (R Z5722 u107 107) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1341,Z7388,Z1341,Z1341⟩,(R (R Z2449 u107 107) u112 112),(R Z4954 u100 100)⟩,⟨⟨Z679,Z6760,Z679,Z679⟩,⟨(R Z1653 u94 94),Z7620,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u57 Z3032 57),(R (R Z5279 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5448 u100 100) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z6986,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1928,Z3696⟩,⟨⟨(R u71 Z328 71),(R (R Z5633 u112 112) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z7217 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R Z492 u76 76),(R (R Z5790 u107 107) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1425 84),(R Z7448 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u7 Z720 7),Z6795,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z7678,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3352,(R Z5322 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5489 u112 112) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7043 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u7 Z1987 7),Z4092⟩,⟨⟨(R u7 Z344 7),(R (R Z5660 u100 100) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R Z7254 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u12 Z2246 12),(R Z4556 u107 107)⟩,⟨⟨(R u12 Z553 12),(R Z5832 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7485,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u118 Z2748 118),Z5204⟩,⟨⟨(R u12 Z764 12),(R Z6840 u28 28),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1760 u100 100),(R Z7749 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3413,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5529 u100 100) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z7122,Z1075,Z1075⟩,(R u71 Z2023 71),Z4271⟩,⟨⟨(R u1 Z401 1),(R Z5683 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),Z7301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4659 u112 112)⟩,⟨⟨Z629,(R Z6738 u28 28),Z629,Z629⟩,⟨(R u127 Z1592 127),Z7557,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2849 u63 63),(R Z5244 u120 120)⟩,⟨⟨Z811,Z6869,Z811,Z811⟩,⟨(R (R Z1813 u100 100) u107 107),Z7823,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3501,(R Z5382 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5390 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z827 1),Z6877,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1820,Z3521⟩,⟨⟨Z247,(R (R Z5567 u112 112) u115 115),Z247,Z247⟩,⟨Z1088,(R Z7132 u28 28),Z1088,Z1088⟩,Z2041,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7337,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4699 u115 115) u120 120)⟩,⟨⟨Z649,Z6748,Z649,Z649⟩,⟨Z1600,(R Z7588 u28 28),Z1600,Z1600⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5431 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R Z6936 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1897,Z3644⟩,⟨⟨Z298,(R Z5611 u114 114),Z298,Z298⟩,⟨(R u7 Z1139 7),Z7194,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2095 57),(R Z4421 u100 100)⟩,⟨⟨Z472,(R Z5753 u107 107),Z472,Z472⟩,⟨Z1378,Z7417,Z1378,Z1378⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4979 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6775,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1659,(R Z7645 u28 28),Z1659,Z1659⟩,(R u127 Z3257 127),(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5466 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u115 115),(R Z6996 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u118 Z1956 118),Z3866⟩,⟨⟨(R u71 Z333 71),(R (R Z5640 u114 114) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z7227,Z1182,Z1182⟩,Z2177,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨Z512,(R (R Z5798 u107 107) u112 112),Z512,Z512⟩,⟨(R u124 (R u84 Z1435 84) 124),Z7462,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,Z2632,Z5017⟩,⟨⟨(R u71 Z736 71),Z6811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,Z7699,Z1715,Z1715⟩,Z3373,Z5336⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5500 u115 115) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,Z7062,Z1028,Z1028⟩,(R u7 Z1996 7),(R Z4206 u100 100)⟩,⟨⟨(R u71 Z365 71),(R (R Z5667 u100 100) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z7268,Z1235,Z1235⟩,(R u12 Z2255 12),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5844 u112 112) u115 115) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1559,Z7508,Z1559,Z1559⟩,Z2761,Z5214⟩,⟨⟨(R u12 Z775 12),(R Z6845 u28 28),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1767,(R Z7756 u28 28),Z1767,Z1767⟩,Z3443,(R (R Z5357 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5399 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z6895,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1827,Z3545⟩,⟨⟨Z268,(R Z5587 u100 100),Z268,Z268⟩,⟨Z1103,Z7153,Z1103,Z1103⟩,Z2052,(R Z4321 u100 100)⟩,⟨⟨(R u65 Z428 65),(R (R Z5698 u100 100) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R Z7356 u28 28),Z1322,Z1322⟩,Z2401,(R Z4928 u107 107)⟩,⟨⟨Z653,Z6752,Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7592 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2946 57),(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5438 u115 115),Z35,Z35⟩,⟨(R u84 Z902 84),Z6955,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1914,Z3661⟩,⟨⟨(R u71 Z320 71),(R (R Z5619 u107 107) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z7198,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),(R Z4470 u100 100)⟩,⟨⟨Z485,(R (R Z5768 u112 112) u114 114),Z485,Z485⟩,⟨(R Z1390 u123 123),Z7428,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u57 Z2509 57),Z4987⟩,⟨⟨Z705,Z6785,Z705,Z705⟩,⟨(R u65 Z1689 65),Z7654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z5295 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5474 u107 107) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z7018,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u118 Z1966 118),Z3942⟩,⟨⟨(R u7 Z337 7),(R Z5653 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z7242,Z1197,Z1197⟩,(R (R Z2188 u110 110) u122 122),(R (R Z4503 u100 100) u120 120)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5808 u107 107) u115 115) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7469,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2719,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z6819 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z7735 u28 28),Z1726,Z1726⟩,Z3380,(R Z5343 u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5522 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1046,(R Z7085 u28 28),Z1046,Z1046⟩,(R u71 Z2012 71),Z4224⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z7278,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨Z605,Z6719,Z605,Z605⟩,⟨(R Z1579 u63 63),(R Z7523 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 (R u118 Z2818 118) 126),(R Z5219 u120 120)⟩,⟨⟨Z787,Z6856,Z787,Z787⟩,⟨Z1773,Z7776,Z1773,Z1773⟩,Z3449,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5412 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z6906,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1836,Z3609⟩,⟨⟨Z287,(R (R Z5591 u100 100) u112 112),Z287,Z287⟩,⟨(R u118 Z1109 118),Z7163,(R u118 Z1109 118),(R u118 Z1109 118)⟩,(R (R Z2078 u100 100) u112 112),Z4340⟩,⟨⟨(R u12 Z443 12),(R Z5717 u107 107),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1338 u122 122),Z7377,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2412,Z4942⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6757,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z7599,Z1638,Z1638⟩,(R u121 Z2962 121),(R Z5274 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5445 u100 100) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z6976,Z917,Z917⟩,Z1923,Z3689⟩,⟨⟨(R u71 Z325 71),(R Z5625 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z7205 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2145,(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R Z489 u76 76),(R (R Z5776 u114 114) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,(R Z7445 u28 28),Z1421,Z1421⟩,(R u121 Z2550 121),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u7 Z714 7),Z6789,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z7674,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3326,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5484,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7027,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1981 7),(R Z4076 u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R Z5657 u100 100) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z7250 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2242,(R Z4531 u114 114)⟩,⟨⟨(R u12 Z548 12),(R (R Z5820 u112 112) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1485,Z7476,Z1485,Z1485⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5196 u100 100)⟩,⟨⟨(R u71 Z751 71),Z6833,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z7745 u28 28),Z1743,Z1743⟩,Z3386,(R Z5347 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5526 u100 100) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z7108 u28 28),Z1070,Z1070⟩,(R u71 Z2019 71),(R Z4243 u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z5680 u100 100) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z7283,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨Z623,Z6731,Z623,Z623⟩,⟨(R u127 Z1586 127),Z7533,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2829,(R Z5238 u107 107)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z6863,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1782,Z7798,Z1782,Z1782⟩,Z3491,(R Z5375 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5424 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z6912,Z882,Z882⟩,Z1885,Z3633⟩,⟨⟨Z293,(R (R Z5595 u100 100) u120 120),Z293,Z293⟩,⟨(R Z1123 u94 94),Z7188,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z4374 u100 100)⟩,⟨⟨(R u12 Z454 12),(R Z5729 u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1358,(R Z7401 u28 28),Z1358,Z1358⟩,Z2459,(R Z4961 u115 115)⟩,⟨⟨Z680,Z6761,Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),Z7623,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z3033 57),(R (R Z5280 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5449 u100 100) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z6988,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1931,Z3756⟩,⟨⟨(R u71 Z329 71),(R Z5634 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z7220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R u12 Z496 12),(R (R Z5791 u107 107) u115 115),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u124 Z1427 124),(R Z7450 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4998 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z6796 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z7689 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3353,Z5323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5490 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7045,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1990 7),(R Z4096 u112 112)⟩,⟨⟨(R u71 Z361 71),(R (R Z5663 u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R Z7256 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2247,(R Z4564 u112 112)⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5838 u112 112) u114 114) u115 115),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7491 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u118 Z2749 118),(R Z5205 u120 120)⟩,⟨⟨(R u12 Z765 12),(R Z6841 u28 28),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7750 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3425,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5539 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z7128 u28 28),Z1076,Z1076⟩,Z2030,Z4272⟩,⟨⟨(R u1 Z402 1),(R (R Z5684 u100 100) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R Z7310 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2332,(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z631,Z6741,Z631,Z631⟩,⟨(R u127 Z1594 127),(R Z7568 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2865 127),(R Z5247 u100 100)⟩,⟨⟨(R u1 Z814 1),Z6870,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7827,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3503,(R (R Z5383 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5394 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z6878,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1822,Z3522⟩,⟨⟨Z261,(R Z5568 u112 112),Z261,Z261⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7134 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2042,Z4299⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7347,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2345 u110 110) u125 125),(R Z4711 u120 120)⟩,⟨⟨Z650,Z6749,Z650,Z650⟩,⟨Z1606,(R Z7589 u28 28),Z1606,Z1606⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5435,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z6940,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1899,Z3645⟩,⟨⟨(R u7 Z317 7),(R Z5612 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z7195,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),(R Z4422 u100 100)⟩,⟨⟨Z473,(R (R Z5754 u107 107) u112 112),Z473,Z473⟩,⟨Z1379,Z7418,Z1379,Z1379⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4984 u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6779,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z7646 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z5292 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5467 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z6998 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1957,Z3868⟩,⟨⟨Z334,(R Z5643 u115 115),Z334,Z334⟩,⟨Z1184,(R Z7228 u28 28),Z1184,Z1184⟩,(R (R Z2183 u110 110) u122 122),(R Z4498 u100 100)⟩,⟨⟨Z519,(R (R (R Z5799 u107 107) u112 112) u120 120),Z519,Z519⟩,⟨(R u124 (R u84 Z1438 84) 124),Z7463,(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,Z2633,(R (R Z5024 u107 107) u115 115)⟩,⟨⟨(R u71 Z739 71),Z6812,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,Z7712,Z1718,Z1718⟩,Z3375,(R Z5337 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5503 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z7072 u28 28),Z1032,Z1032⟩,(R u7 Z1997 7),Z4211⟩,⟨⟨(R u71 Z366 71),(R Z5668 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z7272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u12 Z2257 12),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R (R Z5847 u112 112) u120 120),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1574,(R Z7512 u28 28),Z1574,Z1574⟩,(R Z2771 u125 125),(R Z5215 u112 112)⟩,⟨⟨(R u12 Z776 12),(R Z6847 u28 28),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1768,(R Z7759 u28 28),Z1768,Z1768⟩,Z3445,(R (R Z5358 u100 100) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5400 u112 112) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z6902,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1829,Z3546⟩,⟨⟨Z269,(R Z5588 u100 100),Z269,Z269⟩,⟨Z1105,Z7154,Z1105,Z1105⟩,Z2053,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z430 65),(R (R Z5702 u100 100) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z7357 u28 28),Z1328,Z1328⟩,Z2402,(R Z4931 u114 114)⟩,⟨⟨Z654,Z6753,Z654,Z654⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7593 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2947 57),(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5440 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R Z6961 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1919,Z3663⟩,⟨⟨(R u71 Z321 71),(R (R Z5620 u107 107) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z7201,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),(R Z4472 u100 100)⟩,⟨⟨Z486,(R (R Z5769 u112 112) u115 115),Z486,Z486⟩,⟨(R Z1391 u123 123),Z7438,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u57 Z2512 57),(R Z4988 u120 120)⟩,⟨⟨(R u7 Z707 7),Z6786,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z7661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3319,(R (R Z5304 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5478 u107 107) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7022,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u118 Z1969 118),Z4060⟩,⟨⟨(R u7 Z338 7),(R (R Z5654 u100 100) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,Z7244,Z1202,Z1202⟩,Z2196,(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5811 u107 107) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7470,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2735,(R Z5043 u114 114)⟩,⟨⟨(R u71 Z746 71),Z6823,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z7741 u28 28),Z1729,Z1729⟩,Z3382,Z5344⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5523 u100 100) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1047,Z7089,Z1047,Z1047⟩,(R u71 Z2013 71),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z7279,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2306,(R Z4624 u112 112)⟩,⟨⟨Z609,Z6720,Z609,Z609⟩,⟨Z1581,(R Z7524 u28 28),Z1581,Z1581⟩,(R (R u118 (R Z2821 u114 114) 118) u120 120),(R Z5223 u100 100)⟩,⟨⟨Z798,Z6857,Z798,Z798⟩,⟨Z1776,Z7782,Z1776,Z1776⟩,Z3469,(R Z5366 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5418,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,(R Z6907 u28 28),Z859,Z859⟩,(R (R Z1839 u52 52) u164 164),Z3610⟩,⟨⟨Z288,(R (R Z5592 u100 100) u114 114),Z288,Z288⟩,⟨(R u118 Z1112 118),(R Z7178 u28 28),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R (R Z2079 u100 100) u120 120),(R Z4342 u112 112)⟩,⟨⟨Z446,(R (R Z5718 u107 107) u112 112),Z446,Z446⟩,⟨(R (R Z1339 u94 94) u122 122),Z7383,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u127 Z2441 127),(R Z4946 u114 114)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6758,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z7613,Z1640,Z1640⟩,(R u121 Z2963 121),(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5446 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z6978,Z935,Z935⟩,Z1924,Z3690⟩,⟨⟨(R u71 Z326 71),(R Z5627 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z7209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4482 u100 100)⟩,⟨⟨(R Z490 u76 76),(R (R Z5780 u115 115) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1422 84),(R Z7446 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2551 121),(R Z4994 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6792,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z7675,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3328,Z5319⟩⟩,⟨⟨⟨Z87,(R Z5485 u120 120),Z87,Z87⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7038,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1984 7),Z4084⟩,⟨⟨(R u7 Z342 7),(R (R Z5658 u100 100) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z7251 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2243,(R Z4535 u115 115)⟩,⟨⟨(R u12 Z550 12),(R (R Z5825 u114 114) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,Z7478,Z1487,Z1487⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5201 u112 112)⟩,⟨⟨Z754,Z6835,Z754,Z754⟩,⟨Z1756,(R Z7747 u28 28),Z1756,Z1756⟩,Z3388,Z5348⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5527 u100 100) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z7112,Z1072,Z1072⟩,(R u71 Z2021 71),(R Z4244 u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z5681 u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z7289,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4653 u112 112) u115 115)⟩,⟨⟨Z625,Z6732,Z625,Z625⟩,⟨(R u127 Z1588 127),Z7547,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2831,Z5239⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6864,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1787,Z7799,Z1787,Z1787⟩,Z3498,(R Z5376 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5425 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,Z6920,Z884,Z884⟩,Z1888,Z3635⟩,⟨⟨Z294,Z5598,Z294,Z294⟩,⟨(R u7 Z1132 7),Z7190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2083,(R Z4376 u100 100)⟩,⟨⟨(R u12 Z456 12),(R (R Z5732 u112 112) u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7405,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2463,(R Z4963 u120 120)⟩,⟨⟨Z683,Z6763,Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7633 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z3034 57),(R (R Z5282 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5450 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z6993 u28 28),Z943,Z943⟩,Z1937,Z3823⟩,⟨⟨(R u71 Z330 71),(R (R Z5635 u112 112) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z7221,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2164,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u12 Z497 12),(R (R Z5793 u107 107) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z7452 u28 28),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4999 u100 100) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6800,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z7690 u28 28),Z1706,Z1706⟩,Z3357,(R Z5324 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5491 u112 112) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z7047,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1992 7),Z4191⟩,⟨⟨(R u71 Z362 71),(R Z5664 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z7259,Z1222,Z1222⟩,(R u12 Z2249 12),(R Z4568 u114 114)⟩,⟨⟨(R u12 Z557 12),(R (R Z5839 u112 112) u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7495,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u118 Z2755 118),Z5208⟩,⟨⟨(R u12 Z770 12),(R Z6842 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7751 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3427,(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5551 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z7129 u28 28),Z1077,Z1077⟩,Z2031,Z4276⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z7314,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2334,(R Z4679 u114 114)⟩,⟨⟨Z635,Z6742,Z635,Z635⟩,⟨(R u127 Z1595 127),Z7572,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2866 127),(R Z5248 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6871,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7833,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z3505,(R (R Z5385 u107 107) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20109 ok20109)
