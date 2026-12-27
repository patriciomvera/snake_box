import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s13205 : Store4 := (node (node (node (node (node (lf 286725) (lf 57730333745161) (lf 3162407) (lf 1035940071595622476)) (node (lf 1745043) (lf 1728707) (lf 8855446045267516456984) (lf 126451891093604)) (node (lf 106113677910169) (lf 15101321377) (lf 112158239719468) (lf 16845717546)) (node (lf 137451504222362) (lf 62129856913457) (lf 105560230625344) (lf 137451504222362))) (node (node (lf 1122439) (lf 119860593516738) (lf 3219847) (lf 1008922871877861460)) (node (lf 87971199107208) (lf 53332287332425) (lf 1035913683047645212) (lf 139646433427562)) (node (lf 1892519) (lf 57731273252903) (lf 7822320309438543102010) (lf 1130514570432561222)) (node (lf 532512) (lf 2056419) (lf 918844283200045128) (lf 532512))) (node (node (lf 139271) (lf 1827023) (lf 7379400274593406222360) (lf 9372026969911710318676)) (node (lf 17594132414476) (lf 9224371956933029675210) (lf 8486421093999130017820) (lf 16845471756)) (node (lf 3288719403) (lf 57731273498697) (lf 8486511182484352008250) (lf 87971265249306)) (node (lf 1613893) (lf 2056429) (lf 8486511190180933402696) (lf 1613893))) (node (node (lf 3288604689) (lf 16175079629) (lf 8486403077401597247512) (lf 9372026973210245202010)) (node (lf 1319071) (lf 69825498701855) (lf 8855473069064303984668) (lf 1130514567479771162)) (node (lf 11215908654132681342992) (lf 69826572574827) (lf 918839883811356736) (lf 11215908654132681342992)) (node (lf 13490512067) (lf 17248952513) (lf 1080973869785677896) (lf 13490512067)))) (node (node (node (lf 548883) (lf 110514207752328) (lf 3162411) (lf 112158239965260)) (node (lf 1745053) (lf 1744981) (lf 1080947480969642008) (lf 139646433312868)) (node (lf 106113677861009) (lf 7181475939) (lf 123153356161068) (lf 138000118513706)) (node (lf 1581215) (lf 7584153648) (lf 8855473088855513284672) (lf 1581215))) (node (node (lf 9740205138888510980100) (lf 15906480325) (lf 1080976069815566412) (lf 1035944469373681748)) (node (lf 50031738724379) (lf 48933972287513) (lf 8486367050803601473564) (lf 1130491476527284232)) (node (lf 11812520072) (lf 65428391780391) (lf 8486403096093294919738) (lf 1130525565817438282)) (node (lf 140750441808032) (lf 8523817079) (lf 954873078876897352) (lf 140750441808032))) (node (node (lf 1302673) (lf 16040714443) (lf 9371648634557661675544) (lf 1008926171352268890)) (node (lf 10537361549) (lf 15101305051) (lf 981870487385358364) (lf 1130488178931875862)) (node (lf 7449468967) (lf 66528037642341) (lf 1035930176930496570) (lf 10738270240)) (node (lf 55531042086981) (lf 1941725) (lf 1035937872303915080) (lf 55531042086981))) (node (node (lf 10805715081) (lf 15101141137) (lf 918817894920978456) (lf 1080987063388242016)) (node (lf 14966579355) (lf 17114603743) (lf 900822184887795756) (lf 16845635616)) (node (lf 132504104607919) (lf 69826438324303) (lf 8486457142587358347328) (lf 132504104607919)) (node (lf 15503777987) (lf 3227907) (lf 954875278302806092) (lf 15503777987)))) (node (node (node (lf 1597575) (lf 58829979623499) (lf 3162439) (lf 1144026463994839116)) (node (lf 1253527) (lf 5906276420) (lf 8855473066865280729112) (lf 1080990361923174502)) (node (lf 8265006124671624773784) (lf 57181383442500) (lf 1080990361923141676) (lf 1130514568956166192)) (node (lf 2089147) (lf 1153054011731837104) (lf 1080969471739166784) (lf 2089147))) (node (node (lf 900803498022609030) (lf 5302214727) (lf 1080983764853276679) (lf 1035944469642133588)) (node (lf 102814874558611) (lf 66526963769369) (lf 7822320292945868685340) (lf 1130514566271811592)) (node (lf 58827831861283) (lf 131407143297191) (lf 8855355991966666555450) (lf 1130534363252768862)) (node (lf 13356277955) (lf 66528373178456) (lf 954873080219074632) (lf 13356277955))) (node (node (lf 1433759) (lf 15101190349) (lf 864774698050256920) (lf 119854821310554)) (node (lf 2214846491) (lf 15101305045) (lf 8486511165991677591580) (lf 1130512368188047382)) (node (lf 11745452199) (lf 61030076604459) (lf 7527172407557188288576) (lf 882798991359115306)) (node (lf 117111747322053) (lf 8523792478) (lf 1144024264971419720) (lf 117111747322053))) (node (node (lf 1812127763) (lf 1080977173958426768) (lf 8486457120597125791768) (lf 8855473106447699329120)) (node (lf 1318945) (lf 17114587355) (lf 918844280247222316) (lf 137999447556128)) (node (lf 1080969475564880016) (lf 140203907735759) (lf 8486484164185122619456) (lf 1080969475564880016)) (node (lf 57729259987013) (lf 3178761) (lf 8855419052257054507084) (lf 57729259987013)))) (node (node (node (lf 73735) (lf 120410416455883) (lf 3318163) (lf 981901275053113428)) (node (lf 18143619768329) (lf 14899888278) (lf 83570937643032) (lf 9372026979807314968678)) (node (lf 10847144907794593103878) (lf 1892455) (lf 139646433427500) (lf 2056296)) (node (lf 2089119) (lf 811091) (lf 918844281857867848) (lf 2089119))) (node (node (lf 42334217805837) (lf 7449731143) (lf 123154362826848) (lf 1080980466318524500)) (node (lf 981886983952629915) (lf 50033349713947) (lf 8486403079600620503068) (lf 1130488178260787212)) (node (lf 1523883) (lf 130857387475110) (lf 8855392020763685584954) (lf 882780300735184904)) (node (lf 14161600707) (lf 2089211) (lf 981894677043822664) (lf 14161600707))) (node (node (lf 1187857) (lf 16175079631) (lf 7822320290746845429784) (lf 1080983764853407834)) (node (lf 6375596059) (lf 14832803997) (lf 85769021325340) (lf 1130494776270176282)) (node (lf 1958063) (lf 16175177933) (lf 900825485301841984) (lf 107759119564868)) (node (lf 116561924391109) (lf 1153061709118554334) (lf 9371981927318366765128) (lf 116561924391109))) (node (node (lf 10403111059) (lf 14698586323) (lf 9371927857734559154200) (lf 1080987063925211232)) (node (lf 53330676293661) (lf 53332690018337) (lf 1035937872303685676) (lf 1130514568285077542)) (node (lf 3959832618) (lf 1080995317645164718) (lf 8486511185782886891584) (lf 3959832618)) (node (lf 57729259986953) (lf 3293455) (lf 8486511192379956658252) (lf 57729259986953))))) (node (node (node (node (lf 548869) (lf 13490512069) (lf 3211559) (lf 8855473095452583051340)) (node (lf 1286297) (lf 1728659) (lf 1008889887468552216) (lf 1144040757645852772)) (node (lf 123705863954585) (lf 1153045214564941984) (lf 116556286296108) (lf 1130511270018580522)) (node (lf 1581243) (lf 7584202856) (lf 1080969471202197568) (lf 1581243))) (node (node (lf 1237127) (lf 1679437) (lf 1008889888475185176) (lf 8855446078252865290324)) (node (lf 1269787) (lf 66526963769429) (lf 7379535384781250838556) (lf 1144046255204139120)) (node (lf 1450151) (lf 61029808365639) (lf 8043681238323460374586) (lf 1130525565549002822)) (node (lf 4362469408) (lf 2056403) (lf 9371864833728054919240) (lf 4362469408))) (node (node (lf 647185) (lf 1958095) (lf 702645111464624152) (lf 1144030862041350228)) (node (lf 1946370060) (lf 9224371956933029675162) (lf 8855355975473992138780) (lf 1130512367516958732)) (node (lf 3288719399) (lf 66528037642343) (lf 102262635266106) (lf 7453205266386399789082)) (node (lf 46734412161093) (lf 2056413) (lf 1008916274808094792) (lf 46734412161093))) (node (node (lf 9731940489) (lf 15101173905) (lf 8855337958876459368472) (lf 1144034160576233562)) (node (lf 14966595743) (lf 69825364451359) (lf 1035913684256079900) (lf 1130525562596212762)) (node (lf 11216124826914795126800) (lf 69826572574823) (lf 8486421113790339317824) (lf 11216124826914795126800)) (node (lf 127007083520195) (lf 17248821441) (lf 9372026963314640552008) (lf 127007083520195)))) (node (node (node (lf 548899) (lf 1663051) (lf 3195179) (lf 1144026463994724428)) (node (lf 116558702772370) (lf 48384216547396) (lf 83570937593880) (lf 131949449314404)) (node (lf 123708011454617) (lf 7181492323) (lf 126450683117612) (lf 1130525563669954602)) (node (lf 2089153) (lf 16175194289) (lf 1035933475465379904) (lf 2089153))) (node (node (lf 10268844169) (lf 13758931085) (lf 1008922873824018516) (lf 1080980466318475348)) (node (lf 50031738740763) (lf 66526426865689) (lf 864776898415689756) (lf 1130496974085505032)) (node (lf 1400875) (lf 61029808136231) (lf 900822187169611834) (lf 138002266128458)) (node (lf 4765294659) (lf 8121147495) (lf 8486457146985404858440) (lf 4765294659))) (node (node (lf 1433745) (lf 14966972615) (lf 83570937135128) (lf 9371954915616207143002)) (node (lf 10805813389) (lf 14832853205) (lf 8486484144393913319452) (lf 1130491477466808342)) (node (lf 11879702695) (lf 62129454227529) (lf 9371981919621785370682) (lf 909815091565248544)) (node (lf 46734412128261) (lf 140754267504860) (lf 109958277136456) (lf 46734412128261))) (node (node (lf 1187977) (lf 16174882961) (lf 8043735262827291246616) (lf 123153356193888)) (node (lf 1302679) (lf 15101321375) (lf 1035930175722176556) (lf 1130512368859136032)) (node (lf 12953460881) (lf 110620845065368920025317422) (lf 954868682172563520) (lf 12953460881)) (node (lf 8486430125394151096454) (lf 3252619) (lf 8855392030659290234956) (lf 8486430125394151096454)))) (node (node (node (lf 1597587) (lf 99739700883462732043010058) (lf 3293511) (lf 8486484175180238897236)) (node (lf 1237139) (lf 120960574963908) (lf 1035911485232824344) (lf 126451891126374)) (node (lf 8265006124671490523280) (lf 6980149346) (lf 1144040757645852716) (lf 1130525564072607792)) (node (lf 17114292399) (lf 974947) (lf 7822338331533634011208) (lf 17114292399))) (node (node (lf 221195) (lf 6375989323) (lf 1080983766396960858) (lf 8855473099850629562452)) (node (lf 120409073885339) (lf 66526426767385) (lf 8043681221830785957916) (lf 137997836812296)) (node (lf 90068884478223274941366282) (lf 130857387704518) (lf 918836586618650682) (lf 138004682096744)) (node (lf 14161584323) (lf 8121139304) (lf 8265123239698251857992) (lf 14161584323))) (node (node (lf 1695903) (lf 16174932173) (lf 8486367048604578218008) (lf 1035947768177016922)) (node (lf 2214846487) (lf 15101305037) (lf 1008892086491807772) (lf 1130514567211335702)) (node (lf 1433771) (lf 60480320979018) (lf 7822320312737077985344) (lf 1071950177185366058)) (node (lf 112163609419970) (lf 8523726942) (lf 1035937872572366920) (lf 112163609419970))) (node (node (lf 1237139) (lf 1080987069563076752) (lf 8855392002071987912728) (lf 1035951067651424352)) (node (lf 53328528793629) (lf 17114587343) (lf 954873077803057196) (lf 1130496976098770982)) (node (lf 1368215) (lf 140203907735727) (lf 981890278997311552) (lf 1368215)) (node (lf 40136939708425) (lf 3162383) (lf 981896877006602316) (lf 40136939708425)))) (node (node (node (lf 188423) (lf 120410282221763) (lf 3244399) (lf 9371927890719907987540)) (node (lf 10805780631) (lf 14094483606) (lf 1143997876692402200) (lf 1144040757646000230)) (node (lf 1324114368627269638) (lf 65428391796839) (lf 7379562422871689527354) (lf 16846274670)) (node (lf 1144019870952046750) (lf 811059) (lf 8486421118188385828936) (lf 1144019870952046750))) (node (node (lf 10470162573) (lf 7449862223) (lf 123154362990688) (lf 116556286476372)) (node (lf 981886983952621714) (lf 51683154083914) (lf 8855337961075482624028) (lf 1130491476795719692)) (node (lf 12483674283) (lf 1071983720075411622) (lf 954865383637680186) (lf 891787498916200456)) (node (lf 15235342531) (lf 2056411) (lf 8855419050058031251528) (lf 15235342531))) (node (node (lf 3288473613) (lf 15101173961) (lf 8043681219631762702360) (lf 119854821359706)) (node (lf 6375596055) (lf 14832738461) (lf 1080949679992897564) (lf 1130496975293464602)) (node (lf 1450033) (lf 16108069068) (lf 8486403099391829803072) (lf 1071964470836527172)) (node (lf 1630279) (lf 17249067249) (lf 1080973869248757832) (lf 1630279))) (node (node (lf 1253523) (lf 14295916739) (lf 1008889886126374936) (lf 1144037459111116896)) (node (lf 53330676293657) (lf 6510329944) (lf 109958276907052) (lf 137999850078246)) (node (lf 3959832602) (lf 1144046262788145326) (lf 1008911877701107776) (lf 3959832602)) (node (lf 57730333745221) (lf 3326223) (lf 1008918474770874444) (lf 57730333745221))))) (node (node (node (node (lf 286727) (lf 13490512009) (lf 3227943) (lf 1035940072535146572)) (node (lf 14295474329) (lf 14698569923) (lf 9371954879332323426328) (lf 131948912394340)) (node (lf 123705863938193) (lf 1859683) (lf 1035947767908483116) (lf 1130512369530224682)) (node (lf 12953542831) (lf 62129789796400) (lf 105561170149440) (lf 12953542831))) (node (node (lf 1368199) (lf 5167988804) (lf 83571944390680) (lf 1008922872817385556)) (node (lf 32437673631771) (lf 53332287332377) (lf 7379562406379015110684) (lf 1130480481410842632)) (node (lf 1368201) (lf 61029808365607) (lf 8265042167208377647162) (lf 138001997692998)) (node (lf 4362469408) (lf 1859795) (lf 8043735289215570313288) (lf 4362469408))) (node (node (lf 647215) (lf 13893198023) (lf 8486204919017992585240) (lf 1008926170010091610)) (node (lf 2147721228) (lf 9224362949183415074970) (lf 918820093944234012) (lf 1130514566540247052)) (node (lf 7449485359) (lf 62129454243913) (lf 1035930175990972474) (lf 93469226123296)) (node (lf 55530505183301) (lf 2105581) (lf 8855446071655795523656) (lf 55530505183301))) (node (node (lf 10805715085) (lf 16174915729) (lf 900803496411463704) (lf 1035951066443448416)) (node (lf 10671579287) (lf 15101321435) (lf 1080949679992946716) (lf 137999044902938)) (node (lf 11216124835161333678096) (lf 69826572574799) (lf 918839885153534016) (lf 11216124835161333678096)) (node (lf 13893181639) (lf 3187075) (lf 1144024264971583560) (lf 13893181639)))) (node (node (node (lf 77978150488493595035746308) (lf 58829174317131) (lf 3178801) (lf 1080976068808933452)) (node (lf 10256524826167014998022) (lf 5906276434) (lf 1143997876692353048) (lf 1144046255204073572)) (node (lf 123708011454609) (lf 15504007363) (lf 8053882924) (lf 138000118644778)) (node (lf 1532079) (lf 16175177905) (lf 9371981922920320254016) (lf 1532079))) (node (node (lf 13490069641) (lf 8707854107422429315212) (lf 1080980467862077524) (lf 116556286427220)) (node (lf 85232590831888008332066826) (lf 66526963769417) (lf 9371810766343270563868) (lf 1130500272620437512)) (node (lf 58827831877675) (lf 131407143526599) (lf 8855337977568157040698) (lf 1130534361910591562)) (node (lf 5033730115) (lf 8523800679) (lf 954873079279550536) (lf 5033730115))) (node (node (lf 1695889) (lf 16040845519) (lf 7379535382582227583000) (lf 1035947767908565082)) (node (lf 990879889489084556) (lf 14832853197) (lf 8855419025868775440412) (lf 1130496975025029142)) (node (lf 1450159) (lf 66527500738633) (lf 1080966172667363386) (lf 87967910264864)) (node (lf 117111478853827) (lf 69826908110942) (lf 1080973869248708680) (lf 117111478853827))) (node (node (lf 1319057) (lf 16175079569) (lf 8265096191712208519192) (lf 1144037459110953056)) (node (lf 14966579351) (lf 140202833862863) (lf 105559827677228) (lf 1130514567882424352)) (node (lf 16174817457) (lf 110621361574202983892762670) (lf 9371900858127027437632) (lf 16174817457)) (node (lf 1646665) (lf 3318163) (lf 954875279242330188) (lf 1646665)))) (node (node (node (lf 13020315782) (lf 99740291179273090748661770) (lf 3342663) (lf 981901274113589332)) (node (lf 1302679) (lf 14966907031) (lf 9371981900930087698456) (lf 1144040757645885542)) (node (lf 2886000675) (lf 6778798148) (lf 131948912394284) (lf 16845946950)) (node (lf 17114292383) (lf 974931) (lf 8043699260418551283784) (lf 17114292383))) (node (node (lf 352267) (lf 7449731147) (lf 1080983764853276683) (lf 1035944470581657684)) (node (lf 837756402579759250) (lf 1794139) (lf 8265042150715703230492) (lf 1130525561388253192)) (node (lf 1425579) (lf 130857387704486) (lf 8265096210403906191418) (lf 7305793433487435923464)) (node (lf 15235326147) (lf 8121139288) (lf 981894676641169480) (lf 15235326147))) (node (node (lf 1695919) (lf 15101190345) (lf 864774699392434200) (lf 8855473103149164445786)) (node (lf 6375612447) (lf 15101304989) (lf 9371954881531346681884) (lf 1130525562327777302)) (node (lf 16040452267) (lf 60480320978986) (lf 8043681241621995257920) (lf 891820484265033796)) (node (lf 116561655931074) (lf 17249067247) (lf 8855473093253559795784) (lf 116561655931074))) (node (node (lf 1269907) (lf 6107603027) (lf 954846691940007960) (lf 9371981940512506298464)) (node (lf 35736342732825) (lf 17114587295) (lf 1008916274136809516) (lf 16845684774)) (node (lf 1360022) (lf 140203773452495) (lf 9371927879724791709760) (lf 1360022)) (node (lf 57730333745223) (lf 3211535) (lf 9371927886321861476428) (lf 57730333745223)))) (node (node (node (lf 319495) (lf 113263389532354) (lf 3252619) (lf 1008922871475208276)) (node (lf 10268893321) (lf 14899789974) (lf 1080947481506611224) (lf 131949449314410)) (node (lf 1433767) (lf 61029942616135) (lf 864793389747929146) (lf 1130525565414785092)) (node (lf 1581121) (lf 679987) (lf 918844282260521032) (lf 1581121))) (node (node (lf 13691388045) (lf 1695947) (lf 131948912394247) (lf 1144030862041235540)) (node (lf 1286173) (lf 51683154083866) (lf 900805695434719260) (lf 1130494775330652172)) (node (lf 26941055131661) (lf 62129454243941) (lf 8855419042361449857082) (lf 891787499989942280)) (node (lf 15235375299) (lf 2056379) (lf 981894677983346760) (lf 15235375299))) (node (node (lf 2214731785) (lf 16174915785) (lf 8265042148516679974936) (lf 1144034160576118874)) (node (lf 10805829787) (lf 1826911) (lf 85769960849436) (lf 16845586458)) (node (lf 62126769446957) (lf 1957999) (lf 8855337980866691924032) (lf 108858631192646)) (node (lf 98531217785703672605851654) (lf 17249067233) (lf 109959216709704) (lf 98531217785703672605851654))) (node (node (lf 14295441555) (lf 14295916691) (lf 8486511163792654336024) (lf 126450951569508)) (node (lf 88521357631641) (lf 53332622901280) (lf 1080973869248479276) (lf 1130525563401519142)) (node (lf 3959767066) (lf 1144045712428351662) (lf 9371954901322555981888) (lf 3959767066)) (node (lf 48933166948361) (lf 3227927) (lf 1035940071327170636) (lf 48933166948361))))) (node (node (node (node (lf 286739) (lf 13490495625) (lf 3309863) (lf 1080976068272013388)) (node (lf 1745049) (lf 14698569875) (lf 1035911484024848408) (lf 8053932132)) (node (lf 123708011454621) (lf 6913040483) (lf 1035951066443415596) (lf 1130514568553513002)) (node (lf 1581231) (lf 7584202800) (lf 1035933474525855808) (lf 1581231))) (node (node (lf 1630343) (lf 13758980237) (lf 1080966174210916410) (lf 9371954912317672259668)) (node (lf 32437539397651) (lf 66526426865737) (lf 864776897073512476) (lf 1130488177992351752)) (node (lf 1450121) (lf 65428391780423) (lf 900822186766958650) (lf 1130534361642156102)) (node (lf 12953460897) (lf 16779067602) (lf 8265096218100487585864) (lf 12953460897))) (node (node (lf 81605370723245044590002182) (lf 14966972619) (lf 702645112806801432) (lf 1008926170412744794)) (node (lf 10805813403) (lf 9224371956382669815962) (lf 8486457122796149047324) (lf 1130525561656688652)) (node (lf 7449468971) (lf 66527500755017) (lf 8855473085556978401338) (lf 10738139168)) (node (lf 55531042054213) (lf 2105565) (lf 1008916275747618888) (lf 55531042054213))) (node (node (lf 1187981) (lf 16175079625) (lf 8486421091800106762264) (lf 123152416669792)) (node (lf 1302683) (lf 140202833862875) (lf 1144000075715772444) (lf 1130496975696117792)) (node (lf 16174686383) (lf 69826438324327) (lf 8265096213702441074752) (lf 16174686383)) (node (lf 15503794375) (lf 3219847) (lf 8265096220299510841420) (lf 15503794375)))) (node (node (node (lf 1204359) (lf 58829040083011) (lf 3244337) (lf 9372026965513663807564)) (node (lf 10256524826167014998022) (lf 5704925252) (lf 1035911484293300248) (lf 139646433427556)) (node (lf 8264866511433774596240) (lf 15436898498) (lf 126450951569452) (lf 16845766704)) (node (lf 1532063) (lf 17248952497) (lf 105561170198592) (lf 1532063))) (node (node (lf 13490135177) (lf 1695823) (lf 119853881704455) (lf 1144030862041186388)) (node (lf 102815008792731) (lf 53332287234073) (lf 7527172387765978988572) (lf 16845438984)) (node (lf 58827831894059) (lf 127008828350631) (lf 900822188109135930) (lf 16845176920)) (node (lf 5033746499) (lf 66528440295513) (lf 8855392028460266979400) (lf 5033746499))) (node (node (lf 1695879) (lf 13893214409) (lf 7379562404179991855128) (lf 1080983764853358682)) (node (lf 1302559) (lf 14832853149) (lf 1008892085149630492) (lf 16845553686)) (node (lf 16040468655) (lf 66528037642313) (lf 1144016568390074426) (lf 1071944679627227168)) (node (lf 117111747289283) (lf 8523792494) (lf 109959216660552) (lf 117111747289283))) (node (node (lf 1450129) (lf 1080987069697327304) (lf 954846690597830680) (lf 1035951066711900256)) (node (lf 1826975) (lf 14967070927) (lf 105561169854508) (lf 1130525562998865952)) (node (lf 132504104607889) (lf 140203907735783) (lf 981890278594658368) (lf 132504104607889)) (node (lf 48933166964805) (lf 3350935) (lf 9371900864724097204300) (lf 48933166964805)))) (node (node (node (lf 872488965) (lf 99740291233317385788735498) (lf 3195211) (lf 8855419056655101018196)) (node (lf 1253401) (lf 14899888326) (lf 1080947480969691160) (lf 1080990362460094566)) (node (lf 1324083581831888902) (lf 6980149316) (lf 1144046255204073516) (lf 16846143582)) (node (lf 2089135) (lf 974899) (lf 8265060189303468556360) (lf 2089135))) (node (node (lf 614411) (lf 6375989319) (lf 119855828107354) (lf 9371981933915436531796)) (node (lf 981871590655615122) (lf 52232909840411) (lf 900805694092541980) (lf 137997836943368)) (node (lf 12483674283) (lf 127008761233574) (lf 8486457139288823463994) (lf 882780299661443080)) (node (lf 13624729795) (lf 8121024600) (lf 8486484168583169130568) (lf 13624729795))) (node (node (lf 927837191354318982) (lf 16174932169) (lf 9371810764144247308312) (lf 1035947769116541018)) (node (lf 2080595991) (lf 14832804045) (lf 1035913683048103964) (lf 1130491477735243802)) (node (lf 1433767) (lf 58830449360938) (lf 8265042170506912530496) (lf 891820485338775620)) (node (lf 116561924366530) (lf 17114718431) (lf 1035937873511891016) (lf 116561924366530))) (node (node (lf 1728659) (lf 1745107) (lf 9371900836136794882072) (lf 123153356243040)) (node (lf 53328528777241) (lf 9371954918371161129118) (lf 109957874253868) (lf 1130512369261789222)) (node (lf 32439015923739) (lf 1144046262788341934) (lf 1008911876358930496) (lf 32439015923739)) (node (lf 48933166964745) (lf 3244303) (lf 1008918473428697164) (lf 48933166964745)))) (node (node (node (lf 581639) (lf 119860593524939) (lf 3187075) (lf 8486511196778003169364)) (node (lf 88520954929289) (lf 122059885166742) (lf 1143997876692516888) (lf 1144046255204073578)) (node (lf 15503581351) (lf 61029942616103) (lf 7527172404258653405242) (lf 138001863475268)) (node (lf 532528) (lf 64877763379250) (lf 8855355999663247949896) (lf 532528))) (node (node (lf 13691486349) (lf 1695943) (lf 131950455947370) (lf 1080980466855444564)) (node (lf 2147721242) (lf 50033282596890) (lf 918820092602056732) (lf 1130496974353940492)) (node (lf 3221594154) (lf 66527500755045) (lf 1008908577824047162) (lf 74773770731528)) (node (lf 8338874188302428700867) (lf 2105595) (lf 1008916274405441608) (lf 8338874188302428700867))) (node (node (lf 3288473609) (lf 13758963857) (lf 900803495069286424) (lf 1080983765390327898)) (node (lf 10805829783) (lf 69825498701915) (lf 1035913683316555804) (lf 1130512368456482842)) (node (lf 62125695672337) (lf 62129856929895) (lf 900825486644019264) (lf 130849266532440)) (node (lf 12027736546106405347334) (lf 17248952545) (lf 1144024264971468872) (lf 12027736546106405347334))) (node (node (lf 1286291) (lf 1794259) (lf 1008889886529028120) (lf 1080990361923141732)) (node (lf 123705863954589) (lf 6510280736) (lf 109959216431148) (lf 137999850209318)) (node (lf 12550758555) (lf 1974385) (lf 1035933474257403968) (lf 12550758555)) (node (lf 57729259970569) (lf 3195163) (lf 112158239916108) (lf 57729259970569))))))
set_option maxRecDepth 524288 in
private def p13205 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f432c81df002f0adc36c4003827a00d41dd8763028a1b1437c801d03be10141f583f707761d8c3c086e1028a019c14a872904760364023806101961bb2000c0eb0f021c6c387800507820efc1d0833b0002000c00b80290722006a014c035003e05141dd83b9070201040af812d0d2a194c1b28067044e00a402380ab0dc900a601a801f07ea0fdc1f383eb082e10140ef86f70df206bc204821480370ef40ab8690802f000c0008035002e00141d0833b01d61e04387871b077a0eec1dc850509d6143c289813106a20da403382270df21b8405583f900c2017c01482030dd9000e0008035000a007c1d0833b01d61e0438d870f028a0f0c1de83bb00c6033404e8119027a016c28284eb0a1e000c250813100aa02a400d86d90dae141c07983f8823300d435e86b90d76077c03080d10f0d006e1de83bb0a0a13ac287801b09420d4413080a9043e1b8204ec3bb077208bc11d823907de1b0c391821f027a0bdc130801b8772143c28983610035018e1dd83b907460c0414b4043806a1af435c86c70a2e077a001c145077a0eec1dc850509d6143c289836100c50006002801f0e361c3c0a280430f0a1bcc38286ab0472017c00086bf013a000a000c0430f0a1aac382800103e61c0c033822b007902760fb87088087005c035802880830ef41dc854b06c21512014c023013a00c200bc005003e0e8419d871b0e1e05140f680430f0a010435f86f30e0a016c11c80030d5600bc1e183c1077e0e8c10383910e1a1c2414983810c66124415586968007005c001802902320fc400583e508220772020c0eb0f02010c3c2879d03da00141d0833b0e361c3c0a283bb077201040a983ed047a087c12e83fb027a143c28983610a210fee00f86bd0d861a940ef82390005054e0178152808707b400283a1067603ac3c0870f0e36010c3c2879d00020fb4113c23d044d0fb60a283bb07de0fb4030805f0d521a9c358820306a2194a1f7c23504721c821f6c01f077a0eec1f686f70dbe1c840ef8351080a151432983eb015610621f6c3ef03be101c00183ed0d62104c28a43ef877a0eec36c86f906a206bc2a2865303ba02ac20a804707de0fea001c401080e0f941f683f10826000a000c0050f0a007c38d870f028a1bcc38286ab0472017c03386cd00aa089c38381af03ba104420983e507da0fc4203802900020462366c0eb0f021b6c3ce802300ae0904360c11b0e16145e20280d907d610661fb80468007000c0144043800a1c6c387802f0086054c366406381d61e041de83b9033606740b2840d07ca0fcc20080470236018a0d5c2f7052d054e0f6801f07420cec0a283c307820efc1d1820707220a4c0d583810922054c3198697081a0aac1f286fb0802077a0d5c01f0e4a1c7c37f82390356077c0ee84070832104a0a9c3bd0d22151c0968162803f007400f86f680c702ac36c404380c600141d0833b0e361c3c030804302a60f041df83bb077209041808391044e1bc4376838106a21a420a9c0eb00460eec1dc82410602015c0a986e680870e8c14b40418082051402186f503bf045408c40438086010420383ed08261c540f681de8a2b06bc0ee4409844600f2113c3bb044d055e0968546800b0ef41dc8157000a033c0cd8173077e06a406783bb07720c0406d80c70f25006e1dc85110a2e1452002c71b0d9a10243c28157004a0ef41dc801b01c2066c0b9870f0d820674002822f00da015a28bc3670a2d006e0ab83bf077a0ee40d4819b02e603bc3878147006a1b0409e805b0e2e1b3c11d801b008e0fcc1f2840d02c60e0438c4005806a04f402d80048d9b1e14380440982ae1e5c38d8409019e03bc07580e701c20494367870f0f3a1abc00d814500be1ba436e8799013201c43c6440982ae1de41df83bd0772066c06581a881b7102437180db0d91102606b80d90da9000e00181dc800b05141dd81610efe1034002801b003e0f9436686d108121d8c09983510da51e7601980350db5032e065803a8f37105c10a478f80361e3a3ccc6cf0e2e006c11d80468ef30efc1de83b9009201943bc4797877a04ea1fcc143003a0fe4023479582ae05d23c5c0e1077a0ee40a681a703350fe63c583f88f270ef41dd80b88f23008c01281748f1f01c4023878d87ee0fac1fe808e8eeb039c3ba4227844e087a3c5c11707da101a3c4c30906a51e1e203804707da0fe23c0c3bd07761e023c2c3bd026f054c09b4783822a045a3c0c07901751dfe0b080470efb103420f83f28ef70eec11b82330e4e1d8c39647798352066a3bbc3ad079d1dd61de83bb01751dce1d483b28ee30ef41dc815906fa014c0cd476f87820efc1dc818702da0e44121837c83a307443b6c2d7052505ae0b581a8805700ac050476b812205d205fc0a9017d1da61d483d08ecf09d415e427381f606820b7c0f9034105a60b7816900ad09be009830e826b054409a404d84de013413947658302054c09a4763848a06dc11046b58802107c2064181877a0602087c04d00a6043a027c04f00290ad6126805684070ad41dc83010405026e04d811380e6022a088c113009204422a7c3b9077a153a101c6b1056e1ad20d8c23f004e080c0d881ea8603038c180876184820bda15dc2db079509f610882ba84d3084415f425584aa09a402b427b84f609f400a438982ba0e2209fc15d027d) (ReplayFast.packedGroup 6 0x7aa018c021006101161dd82c68007000c359404380061ab201ac0030d5500ce00186a48053000c35b402587ba0f2a00dc2f704fe0b1200cc1270023000c3574009875a0f32003c06f000b090402b4003805200140018059000e00040ac82430139001e001805d01a9000e0018001003608bc001800507720ef41ae815903360df41bd819d06fe00240088121008a033c0128019000e1bf200cc019011d009638882330e2500260ac835d000a002400887070466033c385401b800600041dc815904860df409083b902b2000c00283bd004a006c0a0803504860dec1bf819b033a0d740198019019e1bf406c809e806b009400d8141000a0ee41de81590336067400c87830802107c206816506fe090c1bd401b82b2090c0568025000a000c0ac82430f0a0ee41be831900221c1c1ae8033014600641d086f3019e0cdc021801b006a036a012c70f0007001402880250296000c117809880070144023878b0005011e028814b00ca0094038878b02e601a40198019011a02ac0a3804707ee10741fe823f00c502ae121823f0e4d023611f870480e301440ed80ba80d3001404c40638da201a43754051800a05d40388063029a1c6c046823500a2032c14a872880e301c40a68005015501c63c5807104820342038c071047e1c5206ac78b0dd101c6121871b0dea00cc00c814900e1034606c80d10ddd018e1178062819f1c6c1dc8159000a0ef40cd83bb077e0c040d440638772018a001c0a302e6000a05dc3a302e60a6a055c06f013b1e4402b409980de015a031c14f00c501461dd823d00de014411040718656006a008c2490776088400883b900e20dea047c1650d6a1e0a038c3bb0016087a028c01100ad002e132805680130ef40aa813a800b001407180df07460a62002c00500ba1ba2002c02901c203bc0558065000a02ec38d81470e01001605d80ab000a03cc02880eb0e36039c05580650f3a033c00c804707ea108420b800b0776026404e8763011e002403881150da5023e37480e7015601943ce80cf0032011c1fb841d07fa023a04ec0f30e29026605580650e01002e07080ef01e6001407380ab00ca1e7406780190016014407580bb0e36051c02383f7083a0ff404c86d500d21bba04cc0ab00ca03cc00580e701d602ec38d8147000a01443ce80cf07760adc04e87630dda0264369409d81e6039c05580650f3a033c37586d1013302643c7405180a601441dd80d7011a1c8c04e80d48017002c15b870a81e703bc07580f2811f1b3c00c8099011d04561a8821681e7076c1d1829e81af0ee403140d58ec61ca2069c177073d0016055805300a20ee4069837b0009034e1df83c101760e42034c09900d1032e1f7872704621cb205dc0ab00a60144056c3b902420df204fc09f008d02ae0758174813f1df40b2409d80a601441dc8231046a1c8c398833106f9001e1dd8006811b08ec3bd406980e20232032c3bd02a204ea031c38b06f5018613a805f85560a3202dc12302e9015603a80ba805300a436e404182b20534000401f80ca032a00bc7850082056c00081590f220ee41df83bd02ea03ac0cd819d0352007c0948069002d007e021801f00b2090c02b40438282050c379401f803e0584207841d080a010c3c186f48087007c379870502360c84386404182b600040ac83b9007a04843b78376807b04843b84007846e08cc003402980ea1dd200ec0490075000e00186c901a21b2a005c3bb0e0e1d8c38240078df21d8c37b400381a6035c36b4001800a05d43c28001000a000c00386f9000a1c6c1dd87630dee0c7437f40078e36000400183bb063e001c3b1872a800f1c6c195831f0e49000e07587810002001438d80030db20c7c37240038e36000c0008005003a0d4400586fd052a1bdc193832306a2001a00ec71b00060d440008329064a0074003c00705720f441cf81770a9d001e1e083bf07760ee4003401d80021c6c001835100170f041df83bb07720adc003c65d06c60e4432c400381d61e043ce80010e361c3c0a2800507761bcc36d801d06561c143b1829500521c1c385823501b20adc02383f507ee0f9c1f583ff082e1014001811707760cac38287630e0e08d4003800b015a084c05e80390d7e00de033803a8007007411a8145008e0fd41f3841707e60f9420683f902c6002c1af8216800303ac3c0871b0e1e051400283bb00021d8c14a80030f0a1bcc38586db0e0e08ec01ac0370052007414a86c08037006c023402980460164030805f0dce005c355401b87ee0fac202811a800703ac00082950f021c6c3878145000a000c00d8351006a1b6401486fc806b00d400e811503be04cc2018421081500a638d80050e1e000400d835107760e8415b83350ca5006e01a80eb052a0eec3b1878100461b8437c872901b2045411d83f900b2018402f86ed0d62005e04f82050061000e01a829507761d8c3c08145027a000c1c0815d02be005c37086f90e52036400e81df04761e1a00bc3bb046a0d4400d8029003a005c2174029846a0d4400d8035008600a41f5840503be1bfa014c3bb07ee106c023836d01b20b8406a82e30c8e1b5c2b98067020e00ea00dc0350d8e1bf400e8067007a077c111822b08061c741f381ad0f35000e14a8781028a000c11a835106d6106c1f5840500361bf400e81de80370f041df83910776)) (q (ReplayFast.packedGroup 6 0xf360f383cc870f0b7c25041bf81ae0334140808d061a06fa1a8c13f06a20e1a289c30906a9097e127825e8a230d040b2450f838e009a282c1c9049113ae14c829b04960bda272c2af0b6111fe155808308fd133615282fa89430a9425044c385020e9a250c0fb05f90e160ae838487f708441fd443f86c20e1a21ec27f074d10d6123821c88670b7416044238bf6108c32482690ced0c96108832488630a8c217c3b5072a0a2a101c2750405109e213841e88530a8c15382ab08b9109e15282a90b8d10862108566884b190c31d81df0c69108e32482750c4910861568552883f120c23282a108e90cce185835f06a9047e19b8333023e0dea20ec015016302c43b2441b8422089220cc2af02810d4e108836106a60e4c1e740c58d1207243054039807203121ffc15d07fd0e1e0ae8386818700e40614417882e0d241a785ca882f1a141a685da882b0b7c1e841b3824206ca209c27905960a4a208c1c50621103e0e48026881b07240e3859c881707241454409877a0aea203c3ab076910161b380088807070c150802688030a8c2d94155875205521ffc0f903490ff60f3829683470d3412440c181f2030409e81a287f70c2c1b3835287f30d7419c42b9867e0ae21fbc121066d0fd60de830e848b0a5c0dbc1b7048a08721f9c35d0f110fc607c80f508f50fbe1a4834d09750fb607b82fe865b0cb425343eb855a0ac422f43e986920d2c2ee43e785460eda1f2c3a902a1097e12f805687b30a0400a40fd80da03f402b43cd82420ce21e0c3a9054e0ed21d6c34907050c96192835687430a8c15385c287330a8c15385c4871f09d4151828c871b071c1c5c25b0bb90e06048829c818b03e40624379874a0a5a1bbc307067a0c421b6c36106ce17521b5c283074d0da61418093053d0a3e14785da86cb0d8c3bb4345868e199219dc2a10546173a196c0f708a10a561a58294865701e414c405585aa0152194c33f03fd08d613f814c83e7071411a41cb83e6072a0edc33f03b508161ee8204864f0cf40b2411b859e046a160c3db05810c961cc82be86470c2c1ab432186920eda18fc2f100c90c7613f82f1052d0466178811886030d241a1867c85c707240dc42e186960d141a78680858f0a3c2ec835f0bbd0a3e1b183610ba5086631a81c90c09085e19e834b0692175a0eac5cf03aa1722107c27900c508360748160840f023400a420185460ec20ffc3ab076507f621182a3084900961dc802483f70f6c03241f982ba06920fbc0f905fd07d60fa81fb0e69072e0e5875504021d5a0e5c1fd039507ce0f981f903ee1d620f7c73d03de1ce20f8c73b0e6e07c439f41cb83fe1d720d7c3a5053504c61d483cc804f09d41454023804e008c097c2770535037e0278046819f0f6c06740cd850202960de83a680d30b3410c80de801b0eac03882e902b2003405280db0322151c213853906ea066402b80590a5a0a9c03482630a61029e07881a080d30e5403440a585a60b240c8835d0a6214f410b854c80b306bc12a400d87560034348800d058e0e5c32c8059040e139202cc07102b20dd421f82e907ba0b5407f8302801b0b1c038815906ba0eac1cb83950726066417082d105a60b54066830105c60c741ba831f086210d42f8805700b205e40bd8353026204bc05280a7041e083420c800d03960a3a18fc2d305aa0b8c1cb8206863b195410b860285c301c412182e900e20564163819905c201c40ac835d0602015c17483dd063301b418143018852085c21940cd8c2e085c2f5405580aa0332177c0f503410b8e266821709850b8613181af00ad0b1e1748397059204640d8c0a302f5036e1748071077209dc14b829301b606c210bc393042d0b1601c80c485870ef41e542c186de019215cc3ab07610ade13b83a6856b0d243b94295838e09261848310847b0e4c1d9423b87721c6c11cc15906ed08de1d483b0846b0d04119c307062108c61af830b06a508be08581a8845700bc050422783920c42111c309062508861518144842f08441a94215854a07aa109c30b025a0d52103c0a902f50816174830284070b7c15e41ed84fe01720f5c2750519077e1b3877683bb087411082cd0231076e1a683490ba907561a18347067e17320e8c1e1002906be01181ae83730c2418a41b3874a0cda0d7c027053906b6070805682e30f740324157848a055a0b2c3070625058e168829282c301d405a415f86c20f3a0abc1b7008d001e00381a882ab0ab41da415385460ed20a8c2ab0769053e1518148829b024414c414b85620ed20a4c3a90769051e1f0816d035105161468143872a0ed20a0c0fb05fd04ee1c98310826709e4028411b8166046613f8062820b0dcc02b40ff820a03fc02b411782b20de2060c0f901810456136805681e70c241ab40eb84ea0afa072c2cd00b9038e071806d0009037e177827f00a101e607280790169037613f82c905ca0142063c07501ba031c05a40db865a0e9a06cc14d02e1035e0dd81b9074d035611f804681a309dc14940cf86e20192065c02301d6015a05dc38f071a0f2a056c2d70795001e0a680ef000d02660778098815709dc0e8409f811a075204cc1590569023e03f8014811b06d40d983a680e30f74174806480d3070c145400d883a0fa4006406587720f62031c3bb058501761dd82c480a30eec1604047804e) (q (ReplayFast.packedGroup 6 0xa8603a80b684c704443a341d582421daa051c1d505c2028c1a683470cfd028e170868b05c2028a0b3c3db02ce098a04cc0910ed60cc404c829c80af0bd402b421785420aa2020c3bd077201040cd41db878e0f1401b822c835b05640d641d583aa076c10b85e083c70cbc1d34195832a078c21482b3055a11b20c2c3cf075206121b8c2ab0562187210cc2190d0101ae035803086a703e405f435181521d0a012c2d500490b7e0968512808b09fc02240b580260a1407280b500a10b660838302820b041403840cf85e6033a15fc62d067619aa153c2a7057d0b0e2df833b0b510afe156861c856b025414c42a98c3e0ac423842a185460aac23e429585460aac240426386e60e42094c167023a04a209fc12d027d0836106805084b30dac00a425184ee00d20a6c2770299093612680e8849f0d9424f424b86920922074c15906f50126024805304e102d607480b48457134422280fb095103b60768760841f199431482a30d0107a60f4857d08ae03dc25641e983d2135407a848483d303ec07c8448837b0b2c08c40a181220282077c1e707ed018e18681e9066d01761d2806300ba06f421a402185e202ba002c06b004203bc00242038596083a0f8c1a7025104161b8810481b70b4406d413d874216b41568620808f072c0f8404381260a6c0238298806b024414d403381de066a00bc04300661e1400b813d006903260648525054e14d2064c2a3019107f60ac837c808f092c02340c9855a1482025c04b0092066a057c27f015d006e064801a83c7078c22c82b10b4d078e15582a308b90656213841f09ca18920c9c091029a0a741408046830b0f4c3bb865705be19ca095c12b0abe15ac150857a8257108415382a30aad0456070819a815f0b3c0284057812a0a7a011c1830162098402b80b10eca008c057405780ae04540958191030a0aac0418497056a126a0c2c639056a18f208ac057022a04aa0c0c0910455045608a82ab054e020c29c818508c504560588539085a0452095c0570162020c095850308960aa4161412b8162020c095863b09320aa41c5412b810604ac0c28263032610fc0c04115831e04520c9c55f055211520c2c25b016104ae0c880b10106190c12d812a83031784154849c8257127c15485e4815f02bc08ac18d01d5031612c8114816700c409440a386821a5a02bc0890322061402b80a3025602c41ef84090166052432e80c5004d04ae0a4863c8147015c0c28191014602c41ef840901660b8c0958027038e0ed41d482670b4504ae17181490be9028e0c8818500ae02c4059819307be1024184819504220d5c09581810146050c15f4195829217ba0c9c1490c35061602b80b105aa0ef4059819306b60f2c1ee818506420654303840f0cb106560ca840f0292183a0cac2e30be1064e0c98191064202c40ca83b50752096c1014195829219820c9c191030b0c840a48640823707240fe405985d20b0202bc0b1049e046c14a80570cb609d40f14057852a093c0ca8351052a093c058811b00b20f8c16a83bd086e064c12c826d0eca02bc0c28056832b02c4127829500b20f8c16a83bd04ce064e1ad83ca80b302c408d835304ce016412882d9081e14042b2843f0c1901661748195032601621a9c0b102360b641a8c40f0a1e168216cc2e30be50a5612780b10c7617b408d861904220a5432183530c7e099c11281c50b610a561f9807082370b9408d424f816202cc131824f0cb60e34013424f849e02cc14a82628587096c27f42958162096c0f5865f052a16f2131c0b10c76098412d863f0b620d2c11142518cc6103c308424f86b202c41ef82d50585080e28785e283fb071c2d041df8392077a0f1c63b081618220efc1c70b29047e19e822281d7098c1288056816303ac08f8439077a02c40ef82d904ee081c14941df83c603ac08f86670cd6064430e866d054e0aac1d485bf08f6077c33281e701220f4414e41bf8752052a0b4c3e102d206a20d9c30d002905fe0d9829681d7022408f81bf0c4203ac0bf847f029106fe0f180eb023e02c41de808304460cfc10182ab03fa06fc23e42038856187c0dfc1bf0029078e0bf814901d505fe044817f01d6047c0c886270556020c242417f811205fc08f819103d6189a0bfc11f032202cc32540eb811203aa09ac2dd05f9047e04480eb02fe053c08f413182420c340f18336823f02cc075817f0752047c20a8614823f02cc075817f0106052415882ad08d6116416f84a103be04c409a811f08e105fe0c180eb032202cc0bf80830546080c0f5827308f1080e2ba821508ad05fe2b6808304e611da075c0eb03221a3c335862d0166080c328411f83ce0fe2075c17f03220e1c1a880b30eca028c07586790a7a108a075c765014602cc324867708760dfc14a80eb0446171c108833d0bf619cc20e830d03c6093c08f4351870e19dc284817f0af602cc32485310eca06e405181c701d6171c1a8825d0cf10e1e0c1817f0322020c05985450a8e163c32d83870931151e1de81df0a8e080e10180a30ec9151e21b8657037e023a2a2c6630106085424f453d87c210220bfc6250322190c05986190eca05fc25040b381661d920a0c2b1028114e61a482228a6319dc17185fa88130d6420445178392071c2cf45158392071c2cb43d185ba0f42250c2df0302028c1e883950579) (ReplayFast.packedGroup 6 0x19e3c8825480cb1e4413d40498f2206b2006c1910019009e2df81f7096d00360068027059a06dc006804904fe0bc401082c100b3055c14b402780920f6c013800d00b216a42d6831f06ba03fc2894059831601241ed8027001a019c04c80c105e20c7c1ae82c100b2019416f85dc80cb019415c81fa818315642df84b7033a07da04cc067001a0b240db4067801a09fc17882450041016627f84f109f613e40e4836080ab03040be4049804e0034033804900aa0bc427f82cd04fe01442ee820b025a03ca02ac027001a01241668055072e06c408c405580b2012400685af00aa054c2e240598132003403280588193057427a4099801a015402440598642019a024c18b00ce003402485af0b620d2402c8065076d01260338099009203242f082e1073210ba064c00d0192168408d85c7044a082c01084bd00ca07da064c32100cb08d40ca40498aa2157c02480650aad026602c800c80cf16a4013800d00ce062c2ac406780ce16fc0ce82ff03ee03ec25b808308bd019e173817702e10166164838c804f149c0068027031614bc28d805900ce147a02cc3db0a42072402c852500ca0cfc1cd852880cb072409d820080b30b9c160852906c214aa013c18b004e146a02ac791034a05640cc80ea804f14bc02a84e9071214b2006c18b004e00341ac83db077201942d285210b5216c415d84b100b202a416082dd02f60af2032c00d004e032404c820d00ca034c20085bc81a705e4109406580ca16d42de85550b6603e4259406581a60192109c5c705d612f20fdc2c103f613e42e9835d05bd01961ed84f7096e02a43b382dd05821724032835d0426172a106c027001a077e1ac83db07720aea0cec33b0b7d03e607c82fd05ba0ae416085b682f3033c0ca8275054612d41b382dd0582064a069c3b907b60d6415d80d30abe12f40fb85c681a70ee41ed83590576034c25280a90ece04ae16e82c10572156a069c27507720d641ed82bb0572034c1b381f705ba0b042e040d3896a12e421982fa8193009c00685270a5e019c28d4099804e0984006406784c20324292835907b60ee415d84a301f20bf416e82b90339015629383490a5900360c5800d0b5e16a42d88349044616b2006c00d0b6a16ec2de85390b7100360338055001a0a1c02480990bc204fc27f40998f22028c1848349024213f4096817d06aa02a41ae80d3070d00360338055001a088c2ee400d804e019c02a800d0aba0ca42ad879106420aac095844f07ba0b4c038809905d20c62006c17907660edc006839882f3019c02a817906420a8c03882230b8505e61ae8385044613ea02ac27502ee015414641778b9613dc09683d5049a05e2033c5270a5a14bc29c852a809315741a4855e804f012401385930b2a09d428f806706de0b0416e8367095e1e4409080d3841a0cd2033c5a10b32166c19f82230b39016619485aa804f012401385b50b4a16f40ef85b904920cfc2db8059086216ca013c0270092034c03385ad04220c241ab80ff825a13ca033c06705820b7413a827d05820b742ee837d00b2170a033c27501fe019c2ee85d7061208441ab878904d205dc18d839e80cf019c1ba40ff8392092411985d281a7009c02485a90b9e09d42e5821104d209f416e82c10b920eac18580d30645015619d80710b7d009e293852f0a4614840e4852b0422009c11e8788809301242d0859f0b3a164c2cc824b06920eb41ae807107ce1452024c0490b4a16b42d482110f120d74038804c809308c41bb804900aa16ec2ed85e100cf0c24108827503920a2c124826901e60ebc069405584620ddc02481c900aa16f412585b880ab08c41bb80490392015420d828680ab072412482270bb901262e585cf0b6a09d4134827d01520b7425b8049071e16fa024c79102e20aa40ac80ff009209c4033805486ef14ac293852d0a5e0d24282423d86ba0e82118c231039208f42ed85e106c2175211ec1c906ee174c12585d6846316d42e585cd0b9208441184227847a089a1d0c071019106b60d68070873b07241bb439b86de0c7a08dc5b10236173a02ec2cb00b90e363c881ad03490e0e03d8014834b0b9c0b840158f2200520cec2c10a5105e6032835d02f20e6c1aa4163833a025c0d280f50266058c258408f8f22023a056c3590159002e129800a86bf0d7c1c1400f8026003c0474287882e1a1c1f4869c835f0a6c0d783a304b3130c12c4285850e0a1400a438b8aba12ec07c85c486c30cfc124434b84fe0a6219ec69b0d460cf4347432b8c860a9433d42f986c20d2a175c27501521d9c14682f9017d0ad617582b4840b09dc0b141ad835a08120dec6730cee101433d41b784fe0bc419581188267110425280fb096901e613f82f1037a04cc03c81b7053d0e1e1f784da835b01b40d640b5843602d216cc3e305b109361eb824c85530f741544133859604ca1bfc3bb08790df615182fa86eb0cfc2e9417b873a05ea18ec2f105960c740db813286e70b7417d400787c6001a1b3c0a905790b6616a82d8835b090c0d6436385ba1da21b0c3610d2e0d9c34e436186c20d8c349434b8d361a8c1af86a08663048c1c8423585e208d2197c76902920be40d042ed86960d242f242e18a2e16bc0e285ea85530bb41ba806483a30a6414b809303a1083603f81b2821301dc1ec402b821200aa0f6c20d03d9)))) (q (q (ReplayFast.packedGroup 6 0x14401380630afe135c10781f682030d640b38199019e099404e405180da009c031833f069a0034080866f0af2134409a861f00fa11f408880f50a0e064409b80510a8104d619f8063001e01b41a6800d0cde097417185f88203009c09a8111020201b41a6800d067e018c00780cf01560c7410f8145088a08ac26084cb09be0ac40a0414582de0d34006833f001e009c031845309520ac407b80cf0156158c2c3831d0ae2087c0a0c2110e9504d6080806d069a01f4006410180c601b4080812b8772042e045810384de0daa080c06d069a003400780bd805e04a404cc199015901b60808089013201b40138577017a133c177847a817b026403680bd068e040c2df406d817a0eac04c806d0216052c246410b813201b405e83470ba2040e03e810080db0cbc03681010132009c044845105620fb4253406d80da040605e83470132003c08081030b7e04ac058810b0115040e04c8135020604c61b881308217024c3ca810a826b040405e83470132003c09585d105860522080c0bd068e0264013800f02060dc41618101026711ec098c2a308dd040e20380bc820300bc0948100817b02640318665017a040c15882ad090e01f42e441038132018c0a48682817b026403180bc8133026419f802700c6040c2bc867508fa052410b82ef01121342081c099067e009c0318103092a05042c64103865e0cfc0138063037e114a04cc099001e040c095c02f0252042e0c780ac8207003c04c802f0252009c080c02f022a028204cc063067e0d342e085d9013206fc230409980c60d3419f85c1069a0cfc0318149054616ac036c3630299009e0078189030e05b401380c107c206a404c806d020202cc0b9829c8203003c0b68189030e0f840d48099004e0e02078c203048e03a2013c23f004e0272074c279059607b2060c189030e02b612b805e814f0f241e3839080c3074c102405f84d60272028c12d0e89003e028833f0692018c051800f0182017c2c48061021618ca030c349067e001c24882890556022c049828d015a09d432a405f867e0d24060849100be18cc04482ef09c1017e19f8349018212441558144801f018c051805106920cfc33880610056124400782b10c6609dc04484e101ee04d407c400f80a20cfc1a480630146018401584910ce20a24151800f09c203dc045801300ea017c17e827505ba19541b4804503ca0772007c06300a20cfc1a486710546003c00a80a703d61952053c3bb019a0dcc057402b812200bc0c3802b0142040404e81e501320e02030c33f069219c42c480610c6601f424882b101f60224131407d84a201f40f0801480c30d2419f82210ce1014602880a700c2028c060810b091219fc1d581510c55030601780a10206019c08e876a80c3029c03085cd01d2075424482b30266136c0c582ef0b05029e02880630146029c06080f102170b44083c0d101fb073402a40f18686062c341848707ca18a2060c34300c6029c24380c105de15fa053c34300c60144051802f0142042c053857e80c70484031812a81830d0c02880c109ae0b54024868301820ea40af830081830d3c03080e9096d018602880c103ce0ba40bf405581020052028c05500a219a41a180e90cc9014602a80510106122404780890c56053c030868d0c9e0ee4066802081d30484031808e80a301540418343011e02240748629042e0a04146827505f6193416e83bb059e033402840e98242018a060c3cd048603a2039c12102ea01cc00a80fd01ae0cda02ac05509b60d0c26b834f096e03bc1e683a5049a0ff202ac055018219a41a1866481830154060867f07560ed415182b10c56021c24440c18686142c06083ff0afd03061a1818b0d06030404381bf090d015602a80f10cd205bc2c140f180aa0d3c09880f102de156202ac0550cd204c42e6818b020d04ce0a4868c80ab04841a7813100aa05243b5813a82630484098812b802a01cc0ba410782aa1a32078c5bf069e19a2060c343017b1a0c1078148817301d404540ad85ca0d2a04bc1a101e20f44181407987c608ba003c107000e0b6202ac00d0ba20bb42f1402780da0302006c18b02b200340ab8027089e05bc22e400d804e056400680890881009e0c8813302ae025c2e3855f017a009c1ed800d077213fc03c852f0b7a02a402a4097812e04cc0ab8027015a155c07b82b102560bf2056c2ef0265025e09980bd012e055c088802707b600341dc855901ea066405c8079815a01e205cc527017a16d405c80a90e8104ce0ab8097001a02240bb811102661d1a013c18b03220564013844f0aba1564006855f01b6155c1588320804f009c0acc0870019032616581b6804f05640ab8111004e17841c585c508c60ac43a3402782ae0564006802704ee04ec0bb80c908ca03d40ae40c982d20a241d983930622070420980c9089a11741a9845a81930ac4064816282ef12f422082b1096904ee2e783eb0b7d009e0ab8159004e04ec190846501ea0c840ae413b82b204ec25b417185e602720b4c34908c60ac42e2415d83f213fa0acc0890019055e06d800c827712f419084ba82331e440d7400b8f22002a084c791050904163c88258800f1e4400340ff8f22042207ec791036503e63c881d081e71e4410340eb8f220412071c79101f903163c880c481a71e4412f40c18f2205a204cc79101c5) (ReplayFast.packedGroup 6 0x30c05980f2818709dc209820505260f0c15b801101ae03b41bc4085810a0004044800f000a0ee406d82b7060a019418e81910626039c0d0851d0262030a046c081002a02340684085810e000603180cb010a000403b40b584460c4c3b983070d2901de0078076812f02d4187837e81271dcc04b4001810600041de8383018e042406b80348003021411c8005012201ec02580d90232005400080d6810b021404980cb0772003c047810501ae0c141bc82e9062601f2049c12b010b032c03d83b9001e005404680d701ca1daa03bc1ff0ee60212021c0770126010c07c879500650396092814504120032010c37f07ea0082070c28d098e184c2b4853706a6187a06fc0fb01ea134a06ac6870bfe1a0434783fb0ca100be09d82b3005d031e3b2818f054100ee22a803b0955026e08f858e80df026c03740bb852202ea060c543025a143205ec49908d2122c1718474817718ec09a853a816f0b0c15382be80bb028c17c82390eb5016e02d805d0c590286345868f06ca1a0203cc223062e103405b407380b614440dc869280bb070c0e385fe80b707140e385ec809f127412784928013002419e403b81ee03d42bd402f89160fac23d400583160012015c223064e1a4a00fc073076d001e34e82230d150016002802b000d002605e834306921a0a002c007000a06240c38066800b001c060801f00fe001c0c3804f0012003c07f80f90176001402d4009800e007c03f8187009e062404480c7074a03e416e80d3007600bc04d807905f20022017c05d005d00ee050823701aa0c8417d803a81ab1a7c346864105c6183a063c007003e01fc0c3804f0166041205dc2f9047502ce11c8001024e00a2027c1e701de048419c830d009e0dea02dc0b3000d007e02d808b022605d40918125024202ec00f8017020502ee04581a9077e040a050c2fb014219e202dc00704ee02ec087818900b603e416582f68177020405d81a9078e016a05dc007024e0054023c1cd008d02ce00a80f3008d028631285fb0cd60e74339409f8ca219ac10a862c80c3018428c409b892618d4152867280f30cac24f407380fa0ca410b406f8c6a07ac32b406189ce050c162861080bb01f4193821680b7041c003404d8c7e197c24e82150cf1011e0f08208800f001c092876b00d5004606b829a800f004400380110106000c023814703e205cc05d40478022022404f818b0106023c03980d7047206540518047026500ee33582370cd900660e281c70bcd004600883e3009a00ec00c4059840a0234030404d8022013402d817500f2048402e8059011501761028081025e023406f405b87c606a4086807902e602ca026c1a700220f8c02680a10226016a026c2d1040a013411483ca809b0b4403740118022013200cc019002d0136039818b009a0174081808b0122060c0c4806d020a03fc1fa80e509d50176032804d809a05b402e8091017501761f081a901c2043c0c58183018e02ec04d809304ee0adc00a81bb00ba06aa05dc175023203fc06b81e301a9000e0448195000501be181806f017609041384047808e072c0fa814482671d7c0a081328027004c0454141858e05020a2c1cb03dd00ee00f816b00750196032876d039e01520a1c49f0cf603dc273414186da178a09ac12d0a0504ce14785de8263129c054856e8187129c27680c30ac1045e0738748816f18c42f481f30b5901c60388243016d03c617a817081cf039c1f8832d0aed02d616680b481d709fc0f640e7894e110c07d84ce80a703a410e805302c203c2071c08d03ad032e00783b6817b1a3419f8698816f045c03840a784ae09ac13b809d01960bd414c40978c5e0aac24640858c6e0aac24a407d86e204ca036c0e702c1017e0cc80cf032e017a02cc0130506010a017c2950c460ac4239402784ee0ad2007c027005e003c028c19904da03aa013c02f00a2003c013826704ee081415a826103a606d402083a680a301440078267005d0146031802700a20164007802f07be01b41a383ab0ba20f3c0cf809706ba056c053406d80c6014434185c9078218a202cc57f068e1562028c34d00c60cfc2d5800f005e174c13082e30b3500be0288089001e01b402c80bd001e01b402c8063067e187c03e800d00a2033c080802f0bf2085c0a1840a80fb0d341a2405980a2022403e805900a2003c03680cf005e04c4203806300fa0884314407d867e0164028800f00da018c0678101005e01f410b80850c6218040e48290810b018c19f827308e20b8c233407d801e01b4031833f0202009c2b4858705c6158a017c02f0252038c050405980a201b40138063001a0d341a3857f00b2021420c848680b3018c036800d069a003c1a380510c52003408085fd0806193401082f104fe0162028c00f00da009c0318051026a05043328347001a199c267857707720664067807d0156040c18e847b022217dc05b8645043e03d40c8821106a214fa0a0c06d00a2018c0a484d7068e003400784d9028a04d401380cf00fa02ac18e821f0222110c25f84c9056203ec0a0414982de05160288027001e01b4031857f068e00342c084a7026a033c03e80ab063a044422885610ade087c15880f7028104d609a8051001e01b405ec0630cca0d1c00683ab017a11ec1b883b4826b003c0368135068e00341d58051017a054c0a5846e826b)) (q (ReplayFast.packedGroup 5 0xee4071808300a606543a880730085003e005802500a20d6a005c00b077a009c08481050eca0c3c06b800f00160ef401382cb011900b60ec805300b9009e063800b80160eec0168027020600ec3b5811d006500ee02080b2804f002c1dd803a801700b4013800b005f00143b58181023a0452005c02d001600ba014c11302e9009e000802d0016014c01b400b805a09dc005808101fa034410283c3002a004407680f8801700b404380050002035402a8027001600a403080df00b60c1c02c8341008d016e2a484e3017e195a02cc5dd0b420fec2de405584720be405180190e660164088802901be1d3a029c05b023500de01b80d4808b01ac050402d877200b4067805305e209fc0368045014a0772029c02d032e0664056800100aa014c039c07300190156016819700aa029c006405587720adc182800501b6021c000802900a601540238341083219ca02ac58b03e61592023c4110bf6131429983530be500b6000805f04ee01d40cb805501f203c4016804680ef00ac0034075800203241dc82b7060a014c00680a308221834302835f0c11017e02f806b806e0864193869d0c1a0b8c31f405f8d0e1a2c34080430665014e2ff86870a861374328804301520c92021c0c10d0d00ee02980cd01d100e604f848a806f0c540dc83070d2500a622a844b08d2111c01c8482803316442c2809b0b15002e27784ab0aca00ec162400180c6002c3b28075077a000400f80c701e6104c00c401f831a063c06280b08033002c1de876500ea005406b80ff001f00d405c400b801e000400c800b010e022405582d706b202040358037002a073c11680290199002e000800f00320984005825d016e088c09e400b80020064007801f010601fc00a80ff04ba1cbc008809500d604a400540418786042a017c0050026010a00fc019012e00140078084803300640448001000a007c0438027005e003c0208111022d0106007822302ca123c158866e804f009c133804100b100be0438089001e0014088874d046e07a200fc019001e00041dc8197019e066415b80db060a021c065809d04d60c4c01740198032007c0418077019500fe1bf83f501b9007e00c800f000200fc00b801f04ce003c1db80790125007e1db80b500f9005e3b5811d0246049400b81030065006600780010032020c028801e80330ee4081800100be022c067801905d2064a00cc00d0772040c007800500320dfc13f82f1002a06ec14b405f80be0002019c005012200cc08280ff002a06ec14f40b386fe0fd40754019810a04f405b82ad0032068a042c3b1072a0eac07040438086022a000c06300020214040800f00aa) (q (ReplayFast.packedGroup 4 0x35c0ed81fd07960d6417c8019006a004c088804f0156037c051874e8007002c002800d05b6003c041807f000e0d64004808f01fe09740128003020a03cc06680d700220de41168253012a006a004c2610015001e006800f001600040028015011e005c10d80af05ba0be400c800707a6002200bc2f90032001c0c28008802b00140008019002e001e003802b0029005e005825b0145003e000800b001a077c1dc800f05b6065c04180210092023c08280ff01ae0c1402b80390626034c05140158a86143409f8686801f0224006c005001a003c00a80270ed6005c08e801d0335009e0058359000a042c01483bf007a0cc200ac0650015003e006800104720be400780a100ee028c017871b0215003e006813700020be411c800b0156028c3998753056e010c1828312801b002c08083b9001a024403d80ff00220052006c00d007600340008071004d003600083b9001602ac06d82b7001a028c182831309ba122c007866a804f013401c832700dd003e15783ec8017002c00780890002009c058818f003e0634033802c804f06440074025809600c2007c00f001604e40448083000202f4012802701fe03e416e81bd099a1092013c2670089009602981d9006e00fc0ca80bb0ea1003e0058001032e022402f80990016003c0008089026e) (ReplayFast.packedGroup 1 0x630016000400180050322007c01180a0800b000c1de810501fe002c00080050322040c063830f07ea03cc1668069007e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13205 : (runProg 5 (evenMask 217) (s13205,get4 s13205 0) p13205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h90 h91 h94 h95 h104 h107 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u124 := (R (R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122) u123 123)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have good : Claims4 f s13205 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1838,Z3498,(R Z5743 u117 117)⟩,⟨(R u90 (R u74 Z476 74) 90),(R u121 (R u107 Z2123 107) 121),Z4886,(R (R Z5855 u114 114) u124 124)⟩,⟨Z790,(R u104 Z2489 104),(R (R Z5266 u86 86) u124 124),(R (R Z6456 u28 28) u92 92)⟩,⟨(R (R Z1498 u89 89) u94 94),Z2885,(R (R Z5639 u114 114) u117 117),(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1923 u69 69) u117 117),Z3868,(R Z5770 u117 117)⟩,⟨(R (R Z597 u92 92) u108 108),Z2253,(R Z4932 u86 86),(R (R Z5871 u117 117) u124 124)⟩,⟨(R u91 (R u84 Z952 84) 91),Z2623,Z5522,Z6632⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2958 121),(R Z5661 u124 124),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z303 7),(R u104 (R u71 Z2012 71) 104),Z4739,Z5787⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z2342,Z5007,(R (R Z6064 u28 28) u92 92)⟩,⟨(R u7 Z1132 7),Z2669,Z5567,(R (R Z7297 u28 28) u92 92)⟩,⟨Z1712,(R u126 Z3197 126),Z5688,Z1712⟩⟩,⟨⟨(R u7 Z342 7),(R u104 Z2070 104),Z4844,Z5836⟩,⟨(R u95 (R u71 Z739 71) 95),Z2411,Z5048,Z6272⟩,⟨(R Z1203 u20 20),Z2827,(R Z5602 u114 114),(R Z1203 u20 20)⟩,⟨(R u107 Z1793 107),(R u126 Z3305 126),(R Z5705 u124 124),(R u107 Z1793 107)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1868 u108 108) u116 116),Z3517,(R (R Z5748 u117 117) u124 124)⟩,⟨(R u90 (R u74 Z485 74) 90),Z2136,(R Z4891 u114 114),(R (R Z5859 u114 114) u117 117)⟩,⟨Z801,(R u57 Z2512 57),(R (R Z5296 u86 86) u124 124),(R Z6480 u108 108)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5644,(R u95 (R u91 Z1585 91) 95)⟩⟩,⟨⟨(R Z164 u20 20),(R u104 Z1962 104),Z4542,(R Z5774 u114 114)⟩,⟨Z609,Z2257,Z4986,Z5972⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2631,Z5527,Z6664⟩,⟨(R (R Z1658 u92 92) u94 94),(R u57 Z3019 57),(R Z5666 u114 114),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2019 71),Z4750,(R Z5821 u124 124)⟩,⟨(R u74 Z683 74),(R u126 Z2377 126),(R Z5030 u114 114),Z6172⟩,⟨(R u7 Z1148 7),Z2677,(R Z5579 u124 124),(R (R (R Z7451 u28 28) u92 92) u116 116)⟩,⟨Z1729,(R u126 Z3207 126),(R Z5693 u114 114),Z1729⟩⟩,⟨⟨(R u71 Z365 71),(R u104 Z2074 104),(R Z4857 u124 124),(R Z5840 u114 114)⟩,⟨(R u71 Z746 71),(R u107 Z2433 107),(R Z5223 u86 86),(R (R Z6312 u28 28) u92 92)⟩,⟨Z1217,Z2839,Z5612,Z1217⟩,⟨(R u107 Z1805 107),Z3321,(R Z5713 u117 117),(R u107 Z1805 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1879,Z3642,(R Z5752 u124 124)⟩,⟨(R u107 (R u91 Z529 91) 107),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z4895,(R Z5863 u117 117)⟩,⟨Z807,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5304 u86 86),Z6512⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z2926 u116 116),(R Z5650 u124 124),(R u95 (R u91 Z1592 91) 95)⟩⟩,⟨⟨(R Z189 u66 66),(R u7 Z1990 7),Z4637,(R Z5779 u117 117)⟩,⟨Z631,Z2261,Z4992,Z6008⟩,⟨Z1041,Z2658,Z5539,Z6708⟩,⟨(R u65 Z1689 65),(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5670 u124 124),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u104 Z2058 104),(R Z4832 u114 114),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u7 Z707 7),(R u126 Z2386 126),Z5037,Z6208⟩,⟨(R u71 Z1167 71),Z2735,Z5587,(R Z7663 u108 108)⟩,⟨Z1749,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191),(R Z5697 u114 114),Z1749⟩⟩,⟨⟨(R u1 Z398 1),(R u104 Z2079 104),Z4863,Z5844⟩,⟨Z758,(R u107 Z2439 107),(R Z5247 u86 86),(R Z6344 u116 116)⟩,⟨(R Z1232 u86 86),Z2859,Z5627,(R Z1232 u86 86)⟩,⟨Z1821,Z3351,Z5729,Z1821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1899,Z3756,(R Z5766 u124 124)⟩,⟨Z551,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z4899 u117 117) u124 124),Z5867⟩,⟨(R Z940 u20 20),Z2613,(R (R Z5312 u86 86) u124 124),(R (R (R Z6564 u28 28) u92 92) u116 116)⟩,⟨(R u95 (R u91 Z1598 91) 95),(R u57 Z2945 57),(R Z5657 u114 114),(R u95 (R u91 Z1598 91) 95)⟩⟩,⟨⟨Z267,(R u7 Z1996 7),(R Z4650 u114 114),(R Z5783 u117 117)⟩,⟨(R Z649 u69 69),Z2313,Z4997,Z6040⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R Z2664 u116 116) u123 123),Z5548,(R Z6861 u116 116)⟩,⟨(R u65 Z1700 65),(R u126 (R u121 Z3151 121) 126),(R Z5683 u117 117),(R u65 Z1700 65)⟩⟩,⟨⟨Z334,(R u104 Z2064 104),Z4839,(R Z5832 u117 117)⟩,⟨(R u7 Z720 7),(R u126 Z2393 126),(R (R Z5043 u114 114) u117 117),Z6244⟩,⟨(R u95 (R u71 Z1175 71) 95),(R u126 Z2812 126),(R Z5592 u114 114),(R (R Z7813 u108 108) u116 116)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z3258 u123 123),Z5701,(R (R Z1764 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2115 121),Z4882,(R Z5850 u124 124)⟩,⟨Z774,Z2461,(R Z5253 u86 86),Z6428⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z2874 u117 117),Z5633,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z1828,Z3388,Z5733,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u104 Z1845 104),Z3500,Z5744⟩,⟨(R u90 (R u74 Z478 74) 90),(R u121 (R u107 Z2125 107) 121),(R Z4887 u124 124),(R Z5856 u114 114)⟩,⟨Z791,(R Z2503 u108 108),(R (R Z5275 u86 86) u124 124),Z6464⟩,⟨(R u95 (R u91 Z1580 91) 95),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z5640 u114 114),(R u95 (R u91 Z1580 91) 95)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1924,Z4022,Z5771⟩,⟨Z599,Z2254,Z4967,(R Z5872 u124 124)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2625,Z5524,Z6644⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R u121 Z2959 121),Z5662,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z306 7),(R u104 (R u71 Z2013 71) 104),(R Z4745 u114 114),(R Z5788 u124 124)⟩,⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z2344,Z5009,Z6076⟩,⟨(R u7 Z1135 7),Z2671,(R (R Z5575 u114 114) u124 124),Z7301⟩,⟨Z1723,(R u126 Z3198 126),(R Z5689 u117 117),Z1723⟩⟩,⟨⟨(R u71 Z361 71),(R u104 Z2071 104),Z4846,(R Z5837 u124 124)⟩,⟨(R u71 Z740 71),Z2417,(R Z5049 u124 124),Z6284⟩,⟨(R Z1205 u20 20),Z2830,Z5603,(R Z1205 u20 20)⟩,⟨Z1794,(R u126 Z3306 126),Z5706,Z1794⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1871,Z3519,(R Z5749 u117 117)⟩,⟨(R u74 (R Z488 u66 66) 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4892 u114 114) u124 124),(R (R Z5860 u114 114) u124 124)⟩,⟨Z803,(R u57 Z2518 57),(R (R Z5298 u86 86) u114 114),Z6484⟩,⟨(R u95 (R u91 Z1586 91) 95),(R u104 Z2914 104),(R Z5645 u124 124),(R u95 (R u91 Z1586 91) 95)⟩⟩,⟨⟨(R u84 Z184 84),(R u104 Z1963 104),Z4562,(R Z5776 u114 114)⟩,⟨Z615,Z2258,(R Z4989 u124 124),Z5984⟩,⟨Z1023,Z2632,(R Z5528 u117 117),(R Z6668 u116 116)⟩,⟨(R u1 Z1663 1),(R u57 Z3020 57),Z5667,(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2021 71),(R (R Z4782 u86 86) u124 124),Z5822⟩,⟨(R u74 Z689 74),(R u126 Z2380 126),Z5031,Z6176⟩,⟨(R u71 Z1161 71),Z2678,Z5580,(R Z7475 u108 108)⟩,⟨Z1730,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5694 u114 114) u117 117),Z1730⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R u104 Z2075 104),Z4860,(R (R Z5841 u114 114) u124 124)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u107 Z2434 107),(R Z5230 u86 86),Z6324⟩,⟨(R u84 Z1225 84),Z2848,(R Z5615 u124 124),(R u84 Z1225 84)⟩,⟨Z1814,Z3322,Z5714,Z1814⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1893,Z3649,Z5763⟩,⟨(R u107 (R u91 Z535 91) 107),(R (R Z2183 u108 108) u122 122),(R Z4896 u124 124),(R (R Z5864 u117 117) u124 124)⟩,⟨Z810,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R Z5306 u86 86),Z6524⟩,⟨(R u95 Z1594 95),(R u57 Z2939 57),Z5653,(R u95 Z1594 95)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u7 Z1992 7),Z4638,Z5780⟩,⟨Z635,Z2262,Z4994,(R Z6016 u108 108)⟩,⟨Z1046,(R (R Z2660 u116 116) u123 123),(R Z5540 u124 124),(R Z6712 u116 116)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5680,(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z331 71),(R u104 Z2059 104),Z4833,(R Z5828 u117 117)⟩,⟨(R u7 Z710 7),(R u126 Z2388 126),(R Z5040 u124 124),Z6212⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z2740 u54 54) u61 61) u181 181),Z5588,(R Z7687 u116 116)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191),(R Z5698 u117 117),(R (R Z1761 u66 66) u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u104 Z2082 104),Z4865,(R Z5845 u124 124)⟩,⟨Z762,(R u107 Z2444 107),(R Z5248 u86 86),Z6404⟩,⟨(R u95 (R u91 Z1384 91) 95),Z2860,(R Z5628 u117 117),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z1822,Z3382,(R Z5730 u124 124),Z1822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1902,Z3821,Z5767⟩,⟨(R u74 Z573 74),(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z4900 u117 117),(R Z5868 u124 124)⟩,⟨(R (R Z942 u20 20) u27 27),Z2618,Z5509,(R (R Z6568 u28 28) u92 92)⟩,⟨(R u95 Z1603 95),(R u57 Z2946 57),Z5658,(R u95 Z1603 95)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R u7 Z1997 7),(R Z4666 u124 124),(R (R Z5784 u117 117) u124 124)⟩,⟨(R Z651 u69 69),(R (R (R Z2316 u46 46) u61 61) u173 173),Z4999,Z6044⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R Z2665 u123 123),(R Z5549 u124 124),(R Z6865 u108 108)⟩,⟨(R u65 Z1701 65),(R u126 (R u121 Z3156 121) 126),Z5684,(R u65 Z1701 65)⟩⟩,⟨⟨(R u7 Z337 7),(R u104 Z2067 104),Z4841,(R (R Z5833 u117 117) u124 124)⟩,⟨(R u7 Z723 7),(R u126 Z2394 126),(R Z5044 u114 114),Z6248⟩,⟨Z1182,(R (R (R Z2821 u86 86) u114 114) u117 117),Z5593,(R Z7817 u116 116)⟩,⟨Z1765,(R u126 Z3292 126),(R Z5702 u117 117),Z1765⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R u121 Z2117 121),(R Z4883 u114 114),(R Z5852 u124 124)⟩,⟨Z777,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z5254 u86 86) u117 117),(R Z6436 u108 108)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z2875 u117 117),(R Z5636 u124 124),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z1832,Z3390,(R Z5736 u124 124),Z1832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u104 Z1851 104),Z3501,(R Z5745 u124 124)⟩,⟨(R u74 Z479 74),(R u121 Z2126 121),Z4888,(R (R Z5857 u114 114) u117 117)⟩,⟨Z799,Z2507,(R Z5287 u86 86),Z6468⟩,⟨(R u95 Z1581 95),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5641 u114 114) u124 124),(R u95 Z1581 95)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z4042 u124 124),(R Z5772 u124 124)⟩,⟨Z602,Z2255,Z4979,Z5956⟩,⟨(R u84 (R u82 Z999 82) 84),Z2626,Z5525,(R Z6648 u116 116)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2961 121),Z5664,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z2016 71),Z4746,(R Z5817 u114 114)⟩,⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z2346,(R Z5010 u124 124),Z6080⟩,⟨(R u7 Z1139 7),Z2672,(R Z5577 u117 117),(R (R Z7424 u28 28) u92 92)⟩,⟨Z1724,(R u126 Z3201 126),Z5690,Z1724⟩⟩,⟨⟨(R u71 Z362 71),(R u104 Z2072 104),(R Z4847 u124 124),(R Z5838 u114 114)⟩,⟨(R u71 Z742 71),(R u107 Z2428 107),(R Z5051 u117 117),(R Z6288 u116 116)⟩,⟨(R Z1207 u20 20),Z2833,(R Z5606 u124 124),(R Z1207 u20 20)⟩,⟨(R u107 Z1796 107),Z3318,(R Z5707 u124 124),(R u107 Z1796 107)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1874,Z3545,(R Z5750 u124 124)⟩,⟨(R Z514 u27 27),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z4893 u114 114),(R Z5861 u114 114)⟩,⟨Z804,(R u121 Z2547 121),(R (R (R Z5301 u86 86) u114 114) u124 124),(R Z6488 u116 116)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R u104 Z2920 104),Z5646,(R u95 (R u91 Z1590 91) 95)⟩⟩,⟨⟨(R u84 Z186 84),Z1975,Z4578,(R (R Z5777 u114 114) u124 124)⟩,⟨Z621,Z2259,Z4990,Z5988⟩,⟨Z1032,Z2651,Z5529,Z6672⟩,⟨(R u1 Z1666 1),(R u57 Z3029 57),(R Z5668 u117 117),(R u1 Z1666 1)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2023 71),Z4814,(R Z5823 u114 114)⟩,⟨(R Z702 u94 94),(R u126 Z2382 126),Z5033,Z6188⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2680,(R Z5581 u117 117),(R (R Z7484 u108 108) u116 116)⟩,⟨Z1740,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5695 u114 114),Z1740⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R u104 Z2076 104),Z4861,(R Z5842 u114 114)⟩,⟨(R u71 Z749 71),Z2435,(R (R Z5241 u86 86) u114 114),Z6328⟩,⟨(R u84 Z1226 84),Z2851,Z5616,(R u84 Z1226 84)⟩,⟨Z1818,Z3326,(R Z5715 u124 124),Z1818⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1894,Z3651,(R Z5764 u117 117)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u107 Z2233 107),Z4897,(R Z5865 u117 117)⟩,⟨(R u1 Z823 1),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R Z5307 u86 86) u117 117),(R (R Z6544 u28 28) u92 92)⟩,⟨(R u95 Z1595 95),(R u57 Z2940 57),Z5655,(R u95 Z1595 95)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1993 7),Z4639,(R Z5781 u124 124)⟩,⟨(R Z646 u69 69),Z2295,Z4995,Z6020⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R Z2661 u116 116) u123 123),Z5544,Z6856⟩,⟨(R u65 Z1695 65),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5681 u114 114),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z332 71),(R u104 Z2061 104),(R Z4836 u124 124),Z5829⟩,⟨(R u7 Z714 7),(R u126 Z2390 126),Z5041,Z6224⟩,⟨(R u71 Z1171 71),(R (R (R Z2741 u54 54) u61 61) u181 181),Z5590,(R Z7799 u108 108)⟩,⟨(R (R Z1762 u66 66) u114 114),(R u95 Z3246 95),Z5699,(R (R Z1762 u66 66) u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u57 Z2089 57),(R Z4866 u124 124),Z5846⟩,⟨Z770,(R u107 Z2446 107),(R Z5251 u86 86),(R (R Z6412 u28 28) u92 92)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2868,Z5631,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨Z1826,Z3384,Z5731,Z1826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1920 u69 69) u117 117),Z3854,(R Z5768 u114 114)⟩,⟨(R u74 Z574 74),(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z4901 u124 124),(R (R Z5869 u117 117) u124 124)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2619,(R Z5515 u114 114),Z6620⟩,⟨Z1606,(R u57 Z2947 57),(R Z5659 u117 117),Z1606⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u104 (R u71 Z2007 71) 104),(R Z4709 u117 117),(R Z5785 u117 117)⟩,⟨Z652,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5000 u124 124),Z6052⟩,⟨Z1079,Z2667,Z5563,(R Z6867 u116 116)⟩,⟨(R u65 Z1704 65),(R u126 (R u121 Z3157 121) 126),(R Z5685 u124 124),(R u65 Z1704 65)⟩⟩,⟨⟨(R u7 Z339 7),(R u104 Z2068 104),Z4842,(R Z5834 u117 117)⟩,⟨(R u71 Z733 71),Z2401,(R (R Z5045 u114 114) u124 124),(R (R Z6256 u28 28) u92 92)⟩,⟨Z1197,Z2825,Z5595,(R (R Z7828 u108 108) u116 116)⟩,⟨Z1788,(R u126 Z3293 126),(R (R Z5703 u117 117) u124 124),Z1788⟩⟩,⟨⟨(R u74 Z470 74),(R u121 Z2119 121),Z4884,(R (R Z5853 u114 114) u117 117)⟩,⟨Z785,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5255 u86 86),Z6440⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z2877 u117 117),Z5637,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z1833,Z3425,(R Z5738 u114 114),Z1833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u104 Z1857 104),Z3505,(R Z5747 u117 117)⟩,⟨(R u90 (R u74 Z482 74) 90),(R u121 Z2128 121),(R Z4889 u114 114),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨Z800,(R u57 Z2509 57),(R Z5293 u86 86),Z6472⟩,⟨(R u95 (R u91 Z1584 91) 95),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z5643 u117 117),(R u95 (R u91 Z1584 91) 95)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u104 Z1954 104),Z4410,Z5773⟩,⟨Z605,Z2256,(R Z4985 u114 114),Z5968⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2630,(R Z5526 u114 114),Z6652⟩,⟨(R u95 Z1640 95),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123),Z5665,(R u95 Z1640 95)⟩⟩,⟨⟨(R u7 Z317 7),(R u71 Z2018 71),(R Z4749 u124 124),(R Z5819 u117 117)⟩,⟨(R u74 Z679 74),Z2347,Z5016,Z6092⟩,⟨(R u7 Z1145 7),Z2674,Z5578,(R (R (R Z7449 u28 28) u92 92) u108 108)⟩,⟨Z1726,(R u126 Z3202 126),(R Z5691 u124 124),Z1726⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R u104 Z2073 104),Z4854,(R (R Z5839 u114 114) u117 117)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2430,(R Z5056 u124 124),Z6304⟩,⟨(R u84 Z1215 84),Z2836,Z5610,(R u84 Z1215 84)⟩,⟨(R u107 Z1799 107),Z3320,Z5710,(R u107 Z1799 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1877,Z3547,Z5751⟩,⟨(R Z515 u43 43),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z4894 u117 117),(R (R Z5862 u114 114) u124 124)⟩,⟨Z806,(R (R (R Z2556 u81 81) u114 114) u117 117),(R (R Z5303 u86 86) u117 117),(R (R Z6496 u28 28) u92 92)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R u104 Z2924 104),(R (R Z5648 u117 117) u124 124),(R u95 (R u91 Z1591 91) 95)⟩⟩,⟨⟨(R u84 Z187 84),Z1977,(R Z4633 u117 117),(R Z5778 u114 114)⟩,⟨Z628,Z2260,Z4991,(R (R Z5992 u28 28) u92 92)⟩,⟨Z1038,Z2655,(R Z5530 u124 124),(R (R Z6696 u108 108) u116 116)⟩,⟨(R u1 Z1672 1),Z3079,Z5669,(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 Z329 71),(R u104 Z2057 104),Z4826,(R Z5825 u114 114)⟩,⟨Z705,(R u126 Z2384 126),(R Z5036 u114 114),(R (R Z6196 u28 28) u92 92)⟩,⟨(R u71 Z1165 71),Z2683,(R Z5583 u117 117),(R Z7488 u116 116)⟩,⟨Z1743,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191),(R (R Z5696 u114 114) u124 124),Z1743⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R u104 Z2077 104),(R Z4862 u114 114),(R Z5843 u117 117)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u107 Z2438 107),(R (R Z5245 u86 86) u124 124),Z6340⟩,⟨Z1228,Z2856,(R Z5626 u114 114),Z1228⟩,⟨Z1820,Z3328,Z5716,Z1820⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1897,Z3663,Z5765⟩,⟨Z546,(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z4898 u117 117),(R Z5866 u124 124)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R Z5311 u86 86),(R (R Z6560 u28 28) u92 92)⟩,⟨(R u95 (R u91 Z1597 91) 95),(R u57 Z2941 57),Z5656,(R u95 (R u91 Z1597 91) 95)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1995 7),(R Z4642 u124 124),Z5782⟩,⟨(R Z647 u69 69),Z2310,(R Z4996 u114 114),(R Z6024 u116 116)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R Z2663 u116 116) u123 123),Z5546,(R Z6859 u108 108)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5682,(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u104 Z2062 104),Z4837,(R Z5830 u124 124)⟩,⟨(R u7 Z716 7),(R u126 Z2391 126),(R Z5042 u114 114),Z6236⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5591,(R Z7801 u116 116)⟩,⟨(R (R Z1763 u66 66) u114 114),(R u95 Z3257 95),(R Z5700 u124 124),(R (R Z1763 u66 66) u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u121 (R u107 Z2112 107) 121),Z4867,(R (R Z5848 u117 117) u124 124)⟩,⟨Z771,Z2451,(R (R Z5252 u86 86) u114 114),Z6424⟩,⟨Z1464,(R Z2873 u117 117),(R Z5632 u114 114),Z1464⟩,⟨Z1827,Z3385,(R Z5732 u114 114),Z1827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1921 u69 69) u117 117),Z3866,Z5769⟩,⟨Z577,(R (R u107 Z2241 107) u123 123),(R Z4903 u124 124),(R Z5870 u117 117)⟩,⟨(R u84 Z950 84),Z2620,Z5521,(R Z6624 u116 116)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5660,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u104 (R u71 Z2010 71) 104),(R Z4710 u117 117),(R Z5786 u124 124)⟩,⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5006 u114 114),Z6056⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z2668,(R Z5566 u114 114),(R (R Z6879 u108 108) u116 116)⟩,⟨Z1706,(R u126 Z3195 126),(R Z5687 u114 114),Z1706⟩⟩,⟨⟨(R u7 Z340 7),(R u104 Z2069 104),(R Z4843 u114 114),(R Z5835 u124 124)⟩,⟨(R u71 Z736 71),Z2404,(R Z5047 u117 117),Z6268⟩,⟨Z1198,Z2826,(R Z5596 u124 124),(R (R Z7851 u108 108) u116 116)⟩,⟨(R Z1790 u43 43),(R u126 Z3304 126),(R Z5704 u117 117),(R Z1790 u43 43)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R u121 (R u107 Z2121 107) 121),(R Z4885 u117 117),(R Z5854 u114 114)⟩,⟨Z788,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z5256 u86 86) u124 124),(R Z6444 u116 116)⟩,⟨(R u95 Z1487 95),Z2878,(R Z5638 u114 114),(R u95 Z1487 95)⟩,⟨Z1834,Z3443,(R (R Z5741 u114 114) u124 124),Z1834⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13205 ok13205)
