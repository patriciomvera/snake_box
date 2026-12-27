import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136350985707640) (lf 96768163708966) (lf 90117)) (node (lf 8265006124671624741008) (lf 112162267037748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12175256455500754599946) (lf 9150539933640156676168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 1103509463195516966) (lf 2007251) (lf 2007251))) (node (node (lf 106507) (lf 1008926172627337306) (lf 8560289153779092930622) (lf 106507)) (node (lf 97318390292621) (lf 98964502691892) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 981902374967394390) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 134703328313412) (lf 3227907) (lf 3227907))) (node (node (lf 14027071633) (lf 10201022488) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1130525561388253192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211569) (lf 855758700689211400) (lf 3211569) (lf 3211569))) (node (node (lf 50029725442067) (lf 1116991671687872540) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 117656200593466) (lf 6644392003) (lf 6644392003)) (node (lf 1053968771877191842) (lf 1130507970409906202) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3342687) (lf 13959299092) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 112162400985142) (lf 11409080362) (lf 1335431)) (node (lf 1315079680977813508) (lf 1008911881190768704) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912724082885) (lf 15705112648) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 16643981323) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 1117004869854494772) (lf 7449485359) (lf 7449485359)) (node (lf 134155184283858) (lf 136354072559706) (lf 134155184283858) (lf 134155184283858)) (node (lf 3244301) (lf 138004279394374) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 9150485864056349065240) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 963870384271835190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 134699570216972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 6125012663782550487052) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 136347495383068) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 15704506426) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1130500274231050272) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 107762206408726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 15703949319) (lf 114361960628286) (lf 4630618117)) (node (lf 15503581351) (lf 1117010366875762774) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1117015866581385312) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1103509463866605616) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 10200776728) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150566944242804670516) (lf 16040583343) (lf 16040583343)) (node (lf 6510272597) (lf 16644915320) (lf 6510272597) (lf 6510272597)) (node (lf 3227927) (lf 1130531064717836382) (lf 3227927) (lf 3227927))) (node (node (lf 118207768879251) (lf 8486466127796380549144) (lf 118207768879251) (lf 118207768879251)) (node (lf 96114251527134608588390430) (lf 128655075295286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245099727) (lf 134704133701652) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162439) (lf 122055186694156) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 13422362652) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1053958873922830400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1130496975964553252) (lf 1957999) (lf 1957999)) (node (lf 11543863324) (lf 7010528444612839030810) (lf 11543863324) (lf 11543863324)))) (node (node (node (lf 1237127) (lf 116561923440651) (lf 122059750096976) (lf 1237127)) (node (lf 1044931881714614408) (lf 7084369478396991160372) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912858317001) (lf 119860995244116) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 16846225512) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 7822230218754297856024) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 12214288438) (lf 3959873587) (lf 3959873587)) (node (lf 8120967241) (lf 1130494775062216712) (lf 8120967241) (lf 8120967241)) (node (lf 3277089) (lf 5903633718300100444168) (lf 3277089) (lf 3277089))) (node (node (lf 2214797335) (lf 1116976278928293912) (lf 2214797335) (lf 2214797335)) (node (lf 106115691421873) (lf 116561923440698) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890896033) (lf 1103489670912180246) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391829) (lf 747685501624123412) (lf 3391829) (lf 3391829))) (node (node (lf 87045020344130017658339344) (lf 14630469660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899512329) (lf 12885934144) (lf 4899512329) (lf 4899512329)) (node (lf 7449944113) (lf 1103475378334548006) (lf 7449944113) (lf 7449944113)) (node (lf 1138716) (lf 111061412429856) (lf 1138716) (lf 1138716))))) (node (node (node (node (lf 286727) (lf 112162266054667) (lf 111061815083046) (lf 286727)) (node (lf 2885984291) (lf 100067101327414) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 117661166649416) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 1130500274902138922) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 119855828156506) (lf 8560226106682844512324) (lf 1155211)) (node (lf 97318390243469) (lf 8043645206227906461748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1103503967650562116) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 7822284261949826400280) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 963882482657837110) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 137998104690700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 8781505937789120135176) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 954863182198259740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 128657490919482) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1103492969715548186) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424615) (lf 104458302767124) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 1008906381418037302) (lf 8560145027595900534826) (lf 1597579)) (node (lf 11611185285) (lf 13423181896) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 1008922878454530132) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 1130534359763107882) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828891447050372) (lf 136355146457208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 128657491214426) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 1130517869235929162) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 13691453464) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814563866) (lf 9150566945342316298294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451415) (lf 1130517865075179532) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 693631313126834188) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 963875879145439260) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 8043681241621995257920) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 1130511269347491872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 127553416003606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 112163072073792) (lf 13153910852) (lf 9463472261)) (node (lf 11879637157) (lf 15033794656) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 16644669560) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284712) (lf 16443228222) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1433739) (lf 810742501127651352) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 1008905281033994292) (lf 4362477585) (lf 4362477585)) (node (lf 6510272585) (lf 128658296520806) (lf 6510272585) (lf 6510272585)) (node (lf 3195163) (lf 630578715964833800) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550638) (lf 954868679756480570) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 138004279394324) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 8781505939988143390732) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 136353133035548) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 963875881829974080) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411994831) (lf 16845668388) (lf 131407411994831) (lf 131407411994831)) (node (lf 3892543499) (lf 122056126218266) (lf 3892543499) (lf 3892543499)))) (node (node (node (lf 79791760533807327459983364) (lf 963886877550231636) (lf 130856782774366) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 1053965472334872660) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438225983) (lf 1130511271360757822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 100064014319670) (lf 12282388643) (lf 12282388643)) (node (lf 12691792315561036808216) (lf 16442785800) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3309861) (lf 7010456377123196321800) (lf 3309861) (lf 3309861))) (node (node (lf 1677893641) (lf 109962706092060) (lf 1677893641) (lf 1677893641)) (node (lf 141300197630113) (lf 126457528238138) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 1130517865746268182) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178841) (lf 936836688792256532) (lf 3178841) (lf 3178841))) (node (node (lf 87046201075363972785569808) (lf 1035951066443415580) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729796874249) (lf 1116998269160849472) (lf 57729796874249) (lf 57729796874249)) (node (lf 663601) (lf 16443031590) (lf 663601) (lf 663601)) (node (lf 9329164316) (lf 130852622024736) (lf 9329164316) (lf 9329164316))))) (node (node (node (node (lf 548883) (lf 1008905281906409524) (lf 130853024677926) (lf 548883)) (node (lf 12013838499) (lf 100067101884470) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 8265123239698251857992) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056371) (lf 1103489672254357546) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 15033524320) (lf 8781695136252470034526) (lf 1155085)) (node (lf 792728653582860428) (lf 9150449850652492824628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 9150621006130030886998) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 8486367048604578218008) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 1130493675819008012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 1044909887320539144) (lf 3522869) (lf 3522869))) (node (node (lf 86871821664394) (lf 1035927976698888220) (lf 86871821664394) (lf 86871821664394)) (node (lf 1459205866317692932) (lf 1117015860944044090) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118569510) (lf 1103503964831989786) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424627) (lf 999913472794427412) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 100064887291958) (lf 114361021104176) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 963886880033259604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 116561923784788) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798679) (lf 1130507971886301232) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 810731499300290584) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8043744285419708792884) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 136354475212896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 1103512764146368586) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 8265096191712208519192) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 9150593966940080570422) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 137999044263956) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440961) (lf 7231844329804901122060) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 1035933474257109020) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 981896881838440512) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093896) (lf 1130517866417356832) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539327) (lf 1071939182068809750) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 130855037943876) (lf 13221601413)) (node (lf 15637815463) (lf 16644407416) (lf 15637815463) (lf 15637815463)) (node (lf 14966972619) (lf 8043744303011894837332) (lf 14966972619) (lf 14966972619)) (node (lf 2056427) (lf 2056262) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 963864888458526744) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 12080627764) (lf 12953460909) (lf 12953460909)) (node (lf 5839069209) (lf 134699301371912) (lf 5839069209) (lf 5839069209)) (node (lf 3375389) (lf 693629111150739464) (lf 3375389) (lf 3375389))) (node (node (lf 7896026202252887867526) (lf 9150593950447406153752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015575691422) (lf 12885426234) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338129) (lf 1130493676490096662) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 999881586956746772) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 1035944469373550620) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 981890280339488832) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 137999715713060) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 117656804573212) (lf 8191210137324945391642) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 9731907717) (lf 14227767307) (lf 8560172060188781084734) (lf 9731907717)) (node (lf 10994520702000933650442) (lf 819754096684089396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8265082710607389065360) (lf 15705210964) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884026638398) (lf 1130514569895690302) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 9731940489) (lf 819738698957897752) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 8043645207327418089526) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 104462731952136) (lf 3260711) (lf 3260711))) (node (node (lf 87971199107208) (lf 819754091852234780) (lf 87971199107208) (lf 87971199107208)) (node (lf 9445602264933595480224) (lf 981901273039798330) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 1130534358420930582) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 11408850964) (lf 3391835) (lf 3391835))) (node (node (lf 106113677861009) (lf 1916956) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595131529) (lf 1035940077903855688) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 1130511269750145062) (lf 974899) (lf 974899)) (node (lf 109962706640968) (lf 8560226086891635212320) (lf 109962706640968) (lf 109962706640968))))) (node (node (node (node (lf 1204357) (lf 100059450884107) (lf 8781505954281794551846) (lf 1204357)) (node (lf 15235113123) (lf 119858310889530) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 1053965471529566280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056518695862450) (lf 1103492970789290026) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1206980094371930122) (lf 15435874315) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1433647) (lf 8265042163909842763828) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 9150593986731289870426) (lf 5704818709) (lf 5704818709)) (node (lf 3293449) (lf 138002668585030) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 7822320290746845429784) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161190) (lf 954863185017077814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 16442818572) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 9395404812) (lf 3522871) (lf 3522871))) (node (node (lf 981871590588432522) (lf 109955995090972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 16643981370) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071984270166999206) (lf 1130493677161185312) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408249) (lf 91269531746326) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 119855827861562) (lf 8560289146082511536176) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1117009267364134996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 14631403610) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 1130514568956166192) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 954846689523630104) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 9150548929844295155764) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 1117015861346893920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227925) (lf 1103509466014089296) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279848181766) (lf 954846692342661144) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195735) (lf 134701985955860) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178821) (lf 96766418878476) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 112163608395804) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 112163071967296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498763946) (lf 1130534359092019232) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 94568201674776) (lf 720660607472500762) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 188423) (lf 105561572507659) (lf 15570108486) (lf 188423)) (node (lf 15637717129) (lf 136355146727544) (lf 15637717129) (lf 15637717129)) (node (lf 5436465225) (lf 1053959974776651860) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 16846028880) (lf 2056381) (lf 2056381))) (node (node (lf 7600842271574581133446) (lf 1116987275789402136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 954863182198292534) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 1130491476527284232) (lf 6510256153) (lf 6510256153)) (node (lf 3522845) (lf 74771488473096) (lf 3522845) (lf 3522845))) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 105561572507706) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 1130500273559961622) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 882790193923571732) (lf 3211601) (lf 3211601))) (node (node (lf 53328528777241) (lf 14362001436) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 1008911878103760960) (lf 5436416069) (lf 5436416069)) (node (lf 909417) (lf 1130525563267301412) (lf 909417) (lf 909417)) (node (lf 119856096296988) (lf 96767761055776) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 13490069641) (lf 14362001419) (lf 1044939574134489150) (lf 13490069641)) (node (lf 1053937981860438154) (lf 954862082686664756) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1008921229187940496) (lf 1117009264277127252) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 1103509464806129726) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 864774695634288664) (lf 10805715081) (lf 10805715081)) (node (lf 1098981675319574692) (lf 1053947878135300150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154224275482) (lf 1130514566271811592) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 114358336749576) (lf 3244331) (lf 3244331))) (node (node (lf 10738671752) (lf 981883680853491740) (lf 10738671752) (lf 10738671752)) (node (lf 4765294659) (lf 116556688949306) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 12751192084) (lf 3162463) (lf 3162463))) (node (node (lf 864779649745617040) (lf 126452293746716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1044949476249731208) (lf 8265096218100487585864) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1666396739890462770) (lf 1130514568285077542) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119858311290970) (lf 114360215797796) (lf 119858311290970) (lf 119858311290970)))))) (node (node (node (node (node (lf 155653) (lf 11543863422) (lf 104464745218086) (lf 155653)) (node (lf 1008911880453030032) (lf 954862088592457780) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1486230763019452426) (lf 954873080621727816) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007219) (lf 1130531060959739942) (lf 2007219) (lf 2007219))) (node (node (lf 221195) (lf 14630469643) (lf 8781695118660283990078) (lf 221195)) (node (lf 103915460059301) (lf 7379562419573154644020) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586579) (lf 123159664394326) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 138001863196740) (lf 3252619) (lf 3252619))) (node (node (lf 14027202705) (lf 128653061472280) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1103509461182251016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7674701293364533772296) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 98964502642716) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1008926169741606970) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 14898937876) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 954863182198259723) (lf 114360618450986) (lf 1597575)) (node (lf 11611185315) (lf 12886310976) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 136352864600136) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 1103509463463952426) (lf 8523817079) (lf 8523817079))) (node (node (lf 918813498284261508) (lf 16644137080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497220) (lf 14630764634) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260685) (lf 134706147213382) (lf 3260685) (lf 3260685))) (node (node (lf 29139004465157) (lf 900803496814116888) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576050203) (lf 8265123229802647207990) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 137998105100300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522875) (lf 84671790792716) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635348) (lf 8456192028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289221) (lf 136347898544186) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032807) (lf 16442982432) (lf 8121032807) (lf 8121032807)) (node (lf 3219847) (lf 10066903062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 15704612922) (lf 122058542137406) (lf 2483200005)) (node (lf 15503646887) (lf 1008926174841929818) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 123158993551456) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 1130531061630828592) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433745) (lf 1035911484024258584) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 981883683269722164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167561) (lf 1917054) (lf 5839167561) (lf 5839167561)) (node (lf 3277079) (lf 1103512765488545886) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 9150548914451132366872) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691372719) (lf 1116992771602710582) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973774) (lf 138002668584980) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211591) (lf 127552744914956) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 123158993305628) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 1103478676735262756) (lf 8523735143) (lf 8523735143)) (node (lf 100059182235655) (lf 104463939911706) (lf 100059182235655) (lf 100059182235655)))) (node (node (node (lf 1368199) (lf 119860458373131) (lf 127557308317776) (lf 1368199)) (node (lf 127554490237064) (lf 7379517383576880857140) (lf 127554490237064) (lf 127554490237064)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 16443621486) (lf 2007229) (lf 2007229))) (node (node (lf 5435957261) (lf 7896017195049270280216) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 1035927976698921014) (lf 12282405043) (lf 12282405043)) (node (lf 6510157849) (lf 1130496974085505032) (lf 6510157849) (lf 6510157849)) (node (lf 3178789) (lf 82472499068936) (lf 3178789) (lf 3178789))) (node (node (lf 1677910025) (lf 98967589650460) (lf 1677910025) (lf 1677910025)) (node (lf 106115691421857) (lf 119860458373178) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 1130511268676403222) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424597) (lf 10737680404) (lf 3424597) (lf 3424597))) (node (node (lf 87046200935750735069642768) (lf 1117012562409111580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 1053968769527627840) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449747505) (lf 1130496976098770982) (lf 7449747505) (lf 7449747505)) (node (lf 15704612892) (lf 114359947362336) (lf 15704612892) (lf 15704612892))))) (node (node (node (node (lf 155659) (lf 963869285364187188) (lf 114360350015526) (lf 155659)) (node (lf 2886000675) (lf 864791195556511798) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 1053959973971345480) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 16443064362) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 119855223881739) (lf 1044949469739221062) (lf 1269899)) (node (lf 103915728511117) (lf 8265006135112823734324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 15705227350) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 1130525565414785092) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 7896071238244798824472) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 981896881167351862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 1130485979237498892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 7674728314962298044424) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 981884780365135900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1017928978064244931) (lf 1117012562409111610) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 909831583300042772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 12214951990) (lf 107763951239216) (lf 1335443)) (node (lf 12148056197) (lf 1117002670294368328) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 14228750420) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 16443113520) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 15704612990) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 6376054855) (lf 1117012562812010586) (lf 6376054855) (lf 6376054855)) (node (lf 3211535) (lf 1103503968053215306) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 1117004867975446552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414162721943142426) (lf 981884782781349942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 1130525561656688652) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 981890277923356700) (lf 2214846491) (lf 2214846491)) (node (lf 954873085387358340) (lf 109964048269376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016103) (lf 137999447277600) (lf 16712016103) (lf 16712016103)) (node (lf 3408255) (lf 130851950936086) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 954868679756480523) (lf 111063828348996) (lf 11074084997)) (node (lf 11208532105) (lf 1117015864433901664) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1671294) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477940) (lf 16845881406) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1695883) (lf 864785696656195608) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430800) (lf 126455917625396) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120967255) (lf 136355146350712) (lf 8120967255) (lf 8120967255)) (node (lf 3244315) (lf 5682227753418909384712) (lf 3244315) (lf 3244315))) (node (node (lf 118209782210711) (lf 981868290106933272) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 963875879145439290) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926440472734) (lf 138004682096660) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 693636807732150292) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 981901273039798300) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 8265123235300205346880) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 1130507971080994852) (lf 131407411994799) (lf 131407411994799)) (node (lf 105557411463179) (lf 127553684439066) (lf 105557411463179) (lf 105557411463179)))) (node (node (node (lf 9740205138888510980100) (lf 963886877818667092) (lf 130857453863016) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 8264961099116549947444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085556881) (lf 9150593983432754987092) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640414) (lf 134702925660222) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288604689) (lf 8486313005409049673752) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449786155032) (lf 16845438984) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3162407) (lf 8559982879317617229832) (lf 3162407) (lf 3162407))) (node (node (lf 2214797321) (lf 116559775957020) (lf 2214797321) (lf 2214797321)) (node (lf 869299194305052832) (lf 15705145402) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9445746397716005126304) (lf 1103503964563554326) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277145) (lf 11006148628) (lf 3277145) (lf 3277145))) (node (node (lf 106113677910169) (lf 1117015860944044060) (lf 106113677910169) (lf 106113677910169)) (node (lf 7047028745) (lf 954875284611039304) (lf 7047028745) (lf 7047028745)) (node (lf 7047094321) (lf 16845684774) (lf 7047094321) (lf 7047094321)) (node (lf 98967590363188) (lf 7674701306558673305632) (lf 98967590363188) (lf 98967590363188))))) (node (node (node (node (lf 548899) (lf 12080021515) (lf 7231979452087373643814) (lf 548899)) (node (lf 15235063971) (lf 105564659515450) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 119860189937736) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 1130511270018580522) (lf 1859795) (lf 1859795))) (node (node (lf 9887580933094851559428) (lf 128657893974112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123788) (lf 864790092957876276) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 134703730999366) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 9150449835259330035736) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 1130494775330652172) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 8560226073697495678984) (lf 3359031) (lf 3359031))) (node (node (lf 981871590588432522) (lf 1116992771199516700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953868501719538221060) (lf 123153758814266) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 1130525562596212762) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539315) (lf 84672461881366) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1089541) (lf 105557411708939) (lf 122057602613296) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008922876307046484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989720716) (lf 981902380201885782) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986667575) (lf 1103489672657010736) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 83566776254488) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038389123694614) (lf 15033417824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326223) (lf 1130534361910591562) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 116558433779736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 137999446966292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506497) (lf 720652910891106316) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 128655745875996) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 1008918479602712640) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 1103503965234642976) (lf 131407411765419) (lf 131407411765419)) (node (lf 9328361479) (lf 87971265249306) (lf 9328361479) (lf 9328361479)))) (node (node (node (lf 13221798021) (lf 981890281211904064) (lf 13556596806) (lf 13221798021)) (node (lf 15637733513) (lf 1409150) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 16443326538) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 1008900884732313624) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 1116991672091082804) (lf 11879686289) (lf 11879686289)) (node (lf 8120885273) (lf 1130485978969063432) (lf 8120885273) (lf 8120885273)) (node (lf 3391773) (lf 720650709317615624) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551489900678) (lf 1008889887871205400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581121) (lf 1035933474257109050) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1130494776001740822) (lf 6510338081) (lf 6510338081)) (node (lf 3293515) (lf 747682203089190932) (lf 3293515) (lf 3293515))) (node (node (lf 8191210140627843104918) (lf 1117009263874179100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 123158187999296) (lf 7047028807) (lf 7047028807)) (node (lf 131407344681134) (lf 1103492970386636836) (lf 131407344681134) (lf 131407344681134)) (node (lf 117653515763723) (lf 8781505947684724785178) (lf 117653515763723) (lf 117653515763723)))) (node (node (node (lf 10268778629) (lf 14228217940) (lf 8781532989073698357310) (lf 10268778629)) (node (lf 129204361732267) (lf 864790088797077556) (lf 129204361732267) (lf 129204361732267)) (node (lf 941365585509941392) (lf 136353669906516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 1130517868430622782) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715085) (lf 7084369463003828371480) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 8265006136212335362102) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909905947) (lf 134699301781512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 107761266884616) (lf 3309863) (lf 3309863))) (node (node (lf 10738671766) (lf 98959939239964) (lf 10738671766) (lf 10738671766)) (node (lf 1153027620231053472) (lf 1008922871206674490) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913024067) (lf 1130491477735243802) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 11811553300) (lf 3440987) (lf 3440987))) (node (node (lf 123705863905425) (lf 16643981340) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035209) (lf 1117004871196672072) (lf 128107132035209) (lf 128107132035209)) (node (lf 811091) (lf 134701315047462) (lf 811091) (lf 811091)) (node (lf 13691617419) (lf 91270471270436) (lf 13691617419) (lf 13691617419))))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 999890383050162214) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1409082) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 9150593976835685220424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040053) (lf 1130514568553513002) (lf 2040053) (lf 2040053))) (node (node (lf 95117487743109) (lf 15436177510) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1008926171754922074) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 134705073340486) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 7896107267041817853976) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220161174) (lf 8043744286519220420662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 16845471756) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 855760899175251980) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 116553870163996) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1032250) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 1130494776672829472) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424633) (lf 747680006213517334) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 119856096297018) (lf 107764890763326) (lf 4630585349)) (node (lf 12282290339) (lf 116559776301140) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 119860458668122) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 1130517867491098672) (lf 16577781975) (lf 16577781975))) (node (node (lf 647215) (lf 963853888912588824) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 963869284760207412) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342678) (lf 15705358438) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326229) (lf 1130531063778312272) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546408279781031942) (lf 8043744270026546003992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 12214845494) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 2007060) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 104463000387596) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 954873077803057180) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764498567338) (lf 1103473179177041956) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 83572212318232) (lf 7674566195271317061658) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 319495) (lf 105562445430848) (lf 15972810822) (lf 319495)) (node (lf 15637815433) (lf 15704883326) (lf 15637815433) (lf 15637815433)) (node (lf 6510223433) (lf 9150548947436481200212) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 16443490398) (lf 2105589) (lf 2105589))) (node (node (lf 1187857) (lf 810731499703140376) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 963870381587251254) (lf 3691421747) (lf 3691421747)) (node (lf 8120868937) (lf 1103472077786349576) (lf 8120868937) (lf 8120868937)) (node (lf 3178785) (lf 909801896485748744) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 10201579544) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 981894675969933370) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212113) (lf 16442900502) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244369) (lf 84667093172244) (lf 3244369) (lf 3244369))) (node (node (lf 35736342732817) (lf 1035945568885194780) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874309) (lf 126456722931776) (lf 57729796874309) (lf 57729796874309)) (node (lf 909393) (lf 1103509463061299236) (lf 909393) (lf 909393)) (node (lf 123151744991243) (lf 104464342564896) (lf 123151744991243) (lf 123151744991243)))) (node (node (node (lf 13490135177) (lf 14362435670) (lf 1071961172301365310) (lf 13490135177)) (node (lf 1053936882281627786) (lf 1008905279020417076) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 1130531062570352702) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 954846689523875864) (lf 11879456905) (lf 11879456905)) (node (lf 134153036538034) (lf 9150449851752004452406) (lf 134153036538034) (lf 134153036538034)) (node (lf 1558297154224209946) (lf 1103496267042521096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 122054918258696) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 1008905279020367900) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 981902372551442490) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 13153894420) (lf 3211615) (lf 3211615))) (node (node (lf 1008894837821472912) (lf 136355146301468) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127556839309448) (lf 116561655005256) (lf 127556839309448) (lf 127556839309448)) (node (lf 2023669) (lf 1130517866820010022) (lf 2023669) (lf 2023669)) (node (lf 123156846174304) (lf 122056797306916) (lf 123156846174304) (lf 123156846174304)))))) (node (node (node (node (node (lf 286725) (lf 819754097556504628) (lf 107763280150566) (lf 286725)) (node (lf 1335331) (lf 12081004596) (lf 1335331) (lf 1335331)) (node (lf 1486237360290619402) (lf 8043744296414825070664) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2056439) (lf 1103512761730449446) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 128657491320922) (lf 936856480001867844) (lf 352267)) (node (lf 95119232770189) (lf 918839889179967540) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1053965472469090390) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 1103492972534120516) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1116976278525132824) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1130531058946473992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 8191210127429340741640) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 100059450884124) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 14630469690) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 134700509741082) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 15570108436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 954863185889493046) (lf 127554758180906) (lf 1204363)) (node (lf 12148056227) (lf 105564660023360) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 13422805064) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1130531061228175402) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 1032203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 1053968771272458330) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293453) (lf 138004682096710) (lf 3293453) (lf 3293453))) (node (node (lf 46731190509573) (lf 954875281389813784) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414164371814629418) (lf 119858981978166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 7010456379322219577356) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305635340) (lf 900825483422728220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 954875284611965122) (lf 918844288031850560) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047274569) (lf 16845635616) (lf 7047274569) (lf 7047274569)) (node (lf 3416479) (lf 114359276273686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 8456192011) (lf 127556100358206) (lf 4630683653)) (node (lf 127005875298467) (lf 14631141466) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 15436709990) (lf 6375989319) (lf 6375989319)) (node (lf 141303956300009) (lf 1103512762401538096) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695889) (lf 1116976278524887064) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 123157382692916) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 16644030584) (lf 8120885333) (lf 8120885333)) (node (lf 3293463) (lf 1130534363252768862) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 963853891597418520) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115691372703) (lf 900825483422728250) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265145767599913156766) (lf 138003608223764) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 130851279847436) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 1671196) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 954868682575216704) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735119) (lf 1130500274499485732) (lf 8523735119) (lf 8523735119)) (node (lf 100059182235659) (lf 107762474844186) (lf 100059182235659) (lf 100059182235659)))) (node (node (node (lf 1122313) (lf 136353133191288) (lf 130855843250256) (lf 1122313)) (node (lf 127555161342088) (lf 918834391621746740) (lf 127555161342088) (lf 127555161342088)) (node (lf 123709085573321) (lf 981901275455766612) (lf 123709085573321) (lf 123709085573321)) (node (lf 1810621) (lf 16846274670) (lf 1810621) (lf 1810621))) (node (node (lf 2214731785) (lf 8043591147639215128600) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 128655074738230) (lf 12148170915) (lf 12148170915)) (node (lf 8120967193) (lf 1103478674856214536) (lf 8120967193) (lf 8120967193)) (node (lf 3195173) (lf 5903651732698609958920) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 11543199772) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 123158993305658) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564942032) (lf 137998776188950) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490133) (lf 882793492458504212) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919820304) (lf 119855223881756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094345) (lf 1035933475868033088) (lf 7047094345) (lf 7047094345)) (node (lf 860241) (lf 1103478676869480486) (lf 860241) (lf 860241)) (node (lf 136348770959388) (lf 122056528871456) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 548875) (lf 963869282075574283) (lf 122056931524646) (lf 548875)) (node (lf 11208532131) (lf 12215222326) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 9150548940839411433544) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 16845717546) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 119856096591962) (lf 1044957166320730182) (lf 1400971)) (node (lf 103915460010125) (lf 105565196386356) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 136353804124246) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 1103509465208782916) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 8043645190834743672856) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 13691699254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029609626) (lf 1130488178260787212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 8560172030501967134728) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 119855223881786) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1103496268250480666) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309935) (lf 936853181466918932) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 128655075401782) (lf 11811733552) (lf 1597587)) (node (lf 810742502000967812) (lf 109962706534472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989769924) (lf 1035944476218802260) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 16845766704) (lf 8523800663) (lf 8523800663))) (node (node (lf 139271) (lf 136348771008632) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 9150539922645040398388) (lf 7449600047) (lf 7449600047)) (node (lf 6376054807) (lf 126458870415456) (lf 6376054807) (lf 6376054807)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 7896161310237346398232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559221) (lf 123157516910646) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451359) (lf 1103509461450686476) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375425) (lf 7674539165976971395084) (lf 3375425) (lf 3375425))) (node (node (lf 2214846487) (lf 1008911876090232860) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 900825487046672448) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257865) (lf 1130514567882424352) (lf 15638257865) (lf 15638257865)) (node (lf 3441023) (lf 855766397270605846) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 954868683447631936) (lf 114362363281476) (lf 13221568645)) (node (lf 15637733541) (lf 15436447846) (lf 15637733541) (lf 15637733541)) (node (lf 14966989007) (lf 126457528434790) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437736) (lf 16443277380) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302663) (lf 900814493675225112) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 15704948788) (lf 11879702701) (lf 11879702701)) (node (lf 6510272537) (lf 1103458883646619656) (lf 6510272537) (lf 6510272537)) (node (lf 3277083) (lf 5903588682303826657288) (lf 3277083) (lf 3277083))) (node (node (lf 6715326495144419672198) (lf 123155503644696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565935485086) (lf 981890277923356730) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 1130488178931875862) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 720658405899026452) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 1008922871206674460) (lf 12819095703) (lf 12819095703)) (node (lf 5436416071) (lf 119859653066816) (lf 5436416071) (lf 5436416071)) (node (lf 131407344877774) (lf 1103489671851704356) (lf 131407344877774) (lf 131407344877774)) (node (lf 105562444922908) (lf 7231979445490303877146) (lf 105562444922908) (lf 105562444922908)))) (node (node (node (lf 9740205143286557491204) (lf 981901276328181844) (lf 882809985267433534) (lf 9740205143286557491204)) (node (lf 1342097980609806346) (lf 100067638165556) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085524113) (lf 1008922873220038740) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563640382) (lf 138001460543550) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5436088337) (lf 9150395792063801491480) (lf 5436088337) (lf 5436088337)) (node (lf 819754100241744018) (lf 7822284278442500816950) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691900401952093700120) (lf 1103486371437723656) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3211559) (lf 87970057289736) (lf 3211559) (lf 3211559))) (node (node (lf 88520954929289) (lf 123156845821980) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027620231151792) (lf 136353133035578) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564843680) (lf 1130525562327777302) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342681) (lf 11140382740) (lf 3342681) (lf 3342681))) (node (node (lf 123705863954585) (lf 123153758814236) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 981896882375311432) (lf 128107132035269) (lf 128107132035269)) (node (lf 974947) (lf 1130507971215212582) (lf 974947) (lf 974947)) (node (lf 100067101990966) (lf 8191210140623480274976) (lf 100067101990966) (lf 100067101990966))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872519) (lf 855775193363628070) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 109962706092090) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 981894678385999944) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 134701583482922) (lf 1859763) (lf 1859763))) (node (node (lf 9887580933094851559428) (lf 123153758814219) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846771849111306380) (lf 918844287226544180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 8486511200076538052698) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 138002265882694) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 864774699795087384) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 116560447045686) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 1130496974353940492) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 675616911396077580) (lf 3408183) (lf 3408183))) (node (node (lf 119857371897994) (lf 100064014286876) (lf 119857371897994) (lf 119857371897994)) (node (lf 1459212463588810756) (lf 15435874362) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1108016365787996386) (lf 1103509462390210586) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3252619) (lf 87970996813846) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 13690683403) (lf 127555160834096) (lf 872488965)) (node (lf 10847144912192639614982) (lf 14228488276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 14362968150) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 134701986136112) (lf 16712130791) (lf 16712130791))) (node (node (lf 385031) (lf 864774695634042904) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145746) (lf 1035951068054077536) (lf 135254830145746) (lf 135254830145746)) (node (lf 3178773) (lf 1103503968455868496) (lf 3178773) (lf 3178773))) (node (node (lf 84023517438318590189256710) (lf 8486457120597125791768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 126456051843126) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 137999849668628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522881) (lf 7674566187574735667212) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 1116998268757737500) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 13691781184) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 1130525562998865952) (lf 129207851638955) (lf 129207851638955)) (node (lf 105562444922887) (lf 7010483408616565243930) (lf 105562444922887) (lf 105562444922887)))) (node (node (node (lf 882795696314450053) (lf 1008911876090232843) (lf 13959299142) (lf 882795696314450053)) (node (lf 11879620745) (lf 128658296897638) (lf 11879620745) (lf 11879620745)) (node (lf 16040845519) (lf 117661971955796) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 16845979722) (lf 2105595) (lf 2105595))) (node (node (lf 1695903) (lf 11543969816) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 864791188308705334) (lf 12953460881) (lf 12953460881)) (node (lf 6510256201) (lf 1130488177992351752) (lf 6510256201) (lf 6510256201)) (node (lf 3440925) (lf 9126969352) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551422750854) (lf 126454038577176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356162593) (lf 128655745876026) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 1130496975025029142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 10334978068) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 116556688949276) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 8486511185782886891584) (lf 4899528713) (lf 4899528713)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678)) (node (lf 117657073008668) (lf 91270202834976) (lf 117657073008668) (lf 117657073008668)))) (node (node (node (lf 13490004101) (lf 116556688949259) (lf 936853181466984510) (lf 13490004101)) (node (lf 129204227498147) (lf 900818886352912436) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 14228111444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 1103503967247908926) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456909) (lf 100065759117336) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 105565330604086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 137997836664840) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 9127378952) (lf 3162411) (lf 3162411))) (node (node (lf 10268885128) (lf 900818886352863260) (lf 10268885128) (lf 10268885128)) (node (lf 1153027620096835744) (lf 14227767354) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6913024035) (lf 1130493676758532122) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 855780690384781332) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454617) (lf 1032220) (lf 123708011454617) (lf 123708011454617)) (node (lf 127557309112516) (lf 7896161336625625464904) (lf 127557309112516) (lf 127557309112516)) (node (lf 811059) (lf 137999849930790) (lf 811059) (lf 811059)) (node (lf 116559776407636) (lf 107763145932836) (lf 116559776407636) (lf 116559776407636))))) (node (node (node (node (lf 1597573) (lf 864791193341919286) (lf 8560289140584953397286) (lf 1597573)) (node (lf 1351717) (lf 15704883258) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 1008916276150272072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007253) (lf 1130517867088445482) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 1916939) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 126458467762266) (lf 121510330785989) (lf 121510330785989)) (node (lf 3178765) (lf 138003608223814) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 8265042148516679974936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 8265105215404137693238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 76970511728652) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 119852807700508) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747322053) (lf 128658296324154) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996326) (lf 1130496975696117792) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3449251) (lf 96767089967126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 475147) (lf 12751257662) (lf 1409392645)) (node (lf 15503515811) (lf 14362706006) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 15034056800) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 1103503966308384816) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 981868287690506264) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145686) (lf 136354877866086) (lf 135254830145686) (lf 135254830145686)) (node (lf 3162391) (lf 1130534362313244752) (lf 3162391) (lf 3162391))) (node (node (lf 87421443301523) (lf 8265105198911463276568) (lf 87421443301523) (lf 87421443301523)) (node (lf 69823216705591) (lf 1053968768856539190) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 2056212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227973) (lf 9395814412) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 981894675969933340) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 8265096213702441074752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1126029114627145898) (lf 1130494776941264932) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 10201653272) (lf 8560009910810986151962) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 581639) (lf 13422911560) (lf 114362765934666) (lf 581639)) (node (lf 96768164659336) (lf 136350985601144) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750363153) (lf 963886876946251860) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 16846143582) (lf 2105565) (lf 2105565))) (node (node (lf 1140957193) (lf 7084360455804573614104) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 981884780365168694) (lf 3959857203) (lf 3959857203)) (node (lf 5704851481) (lf 1130493675550572552) (lf 5704851481) (lf 5704851481)) (node (lf 3211553) (lf 999873890375335944) (lf 3211553) (lf 3211553))) (node (node (lf 1677910037) (lf 9150620972045170425880) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047604256) (lf 13422362682) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 16845553686) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260753) (lf 936833390257324052) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293661) (lf 1117010363385823260) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 15705047104) (lf 44535120437257) (lf 44535120437257)) (node (lf 909361) (lf 1103512761596231716) (lf 909361) (lf 909361)) (node (lf 123154631229468) (lf 107762877497376) (lf 123154631229468) (lf 123154631229468)))) (node (node (node (lf 7379382255801213173892) (lf 1117010364661170262) (lf 8191291221909447508030) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 12080070708) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 1053962173934157910) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 1103512763341062206) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 963853888912834584) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751396) (lf 864791192469504054) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558295504352788506) (lf 1130517864806744072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326251) (lf 127552476479496) (lf 3326251) (lf 3326251))) (node (node (lf 32437673631771) (lf 12080021532) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 14362001466) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 16442933274) (lf 15772442819) (lf 15772442819)) (node (lf 3277151) (lf 573460) (lf 3277151) (lf 3277151))) (node (node (lf 1008911880453079192) (lf 15704506396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127557309112456) (lf 8486457146985404858440) (lf 127557309112456) (lf 127557309112456)) (node (lf 2056437) (lf 1103503965637296166) (lf 2056437) (lf 2056437)) (node (lf 1409035) (lf 127554355527716) (lf 1409035) (lf 1409035)))))) (node (node (node (node (node (lf 548869) (lf 864790088797028363) (lf 11140644902) (lf 548869)) (node (lf 2617548835) (lf 1116991675178090548) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 8265105225299742343240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 1130534359494672422) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 1117012563684425818) (lf 1044942872669372484) (lf 614411)) (node (lf 103915460059277) (lf 7822284277342989189172) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 9150593984532266614870) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 1130517868833275972) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 83571339903000) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 900819989488533558) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 1130534357481406472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 8560145008904202862600) (lf 3309873) (lf 3309873))) (node (node (lf 50031738707987) (lf 864791188308672540) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 1035947767908483130) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 137999044624410) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539297) (lf 15972810772) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 981884783653765174) (lf 7231979454286396899370) (lf 1335435)) (node (lf 12148121765) (lf 954873083708735560) (lf 12148121765) (lf 12148121765)) (node (lf 121510062301381) (lf 1117002667207360584) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 1103512761998884906) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891648401546) (lf 1138814) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 134155184283844) (lf 1035947769519194202) (lf 134155184283844) (lf 134155184283844)) (node (lf 3326221) (lf 1103496271471706186) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 1008918476918358040) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 8486484158687564480566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 1103496267310956556) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277119) (lf 7231817308207136849932) (lf 3277119) (lf 3277119))) (node (node (lf 1279038238836817932) (lf 954868679756480540) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032777) (lf 1130507970812559392) (lf 8121032777) (lf 8121032777)) (node (lf 3359103) (lf 122055857782806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 112163071459339) (lf 130854635290686) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 128657491591258) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1917132) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284712) (lf 1130534360165761072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302667) (lf 83571339657240) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 9150593965840568942644) (lf 4362477615) (lf 4362477615)) (node (lf 5839167513) (lf 1117021365884354662) (lf 5839167513) (lf 5839167513)) (node (lf 3326231) (lf 1130534363923857512) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 8265123213309972791320) (lf 118209782161559) (lf 118209782161559)) (node (lf 864796144030826654) (lf 112163071459386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 134705744510996) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260743) (lf 7453340366678639755276) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 126457528238108) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 117660629778496) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538181550126) (lf 16443015204) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 100064886702108) (lf 114359544709146) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 9739988966106397196292) (lf 13691347070) (lf 127558247841886) (lf 9739988966106397196292)) (node (lf 127555161325704) (lf 7822239241346715402292) (lf 127555161325704) (lf 127555161325704)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058959936684220) (lf 1103489673596534846) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3288473609) (lf 8264952076524132401176) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1116992771199549494) (lf 12148170899) (lf 12148170899)) (node (lf 8120770585) (lf 1130500272620437512) (lf 8120770585) (lf 8120770585)) (node (lf 3227941) (lf 84671522357256) (lf 3227941) (lf 3227941))) (node (node (lf 2214797333) (lf 105564659515420) (lf 2214797333) (lf 2214797333)) (node (lf 106115557105825) (lf 1671226) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714698912) (lf 1130514567211335702) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424599) (lf 87965628104724) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972919787536) (lf 15033171996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416009) (lf 128655746383936) (lf 5436416009) (lf 5436416009)) (node (lf 860209) (lf 1130500274633703462) (lf 860209) (lf 860209)) (node (lf 8455946251) (lf 127554087092256) (lf 8455946251) (lf 8455946251))))) (node (node (node (node (lf 286739) (lf 963869285632622644) (lf 127554489745446) (lf 286739)) (node (lf 11476967587) (lf 128655075672118) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 963880279876485192) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 15033171979) (lf 1071978764487606342) (lf 1663115)) (node (lf 846773498580123812) (lf 8486367063997741006900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 14362329174) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 1103512763743715396) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 128656552149046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 1130491476795719692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506485) (lf 936823494653034504) (lf 3506485) (lf 3506485))) (node (node (lf 120407194820755) (lf 12214255644) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953868501719538221060) (lf 15033172026) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 1130517866014703642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391859) (lf 1071961172301299732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 111062486171696) (lf 1597603)) (node (lf 1368103) (lf 1671340) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 1117009269511618644) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523800631) (lf 1103486374122078256) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 94568200765464) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 954862085505450036) (lf 11879702699) (lf 11879702699)) (node (lf 5839052823) (lf 15705309280) (lf 5839052823) (lf 5839052823)) (node (lf 3260687) (lf 1103509465611436106) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 8043735262827291246616) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 1130534357749841932) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 87970325725196) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 12885426204) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611965060) (lf 954875284074168384) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16712016073) (lf 1103496268653133856) (lf 16712016073) (lf 16712016073)) (node (lf 3506559) (lf 1044917583901933590) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 963875879145439243) (lf 122058944790596) (lf 11074117765)) (node (lf 11879637129) (lf 1917100) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 136353133084792) (lf 16040730831) (lf 16040730831)) (node (lf 140754200461544) (lf 2007110) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1433735) (lf 954857689203769368) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 136351522422836) (lf 12953460911) (lf 12953460911)) (node (lf 8120885321) (lf 1130480481410842632) (lf 8120885321) (lf 8120885321)) (node (lf 3293467) (lf 675614712372822024) (lf 3293467) (lf 3293467))) (node (node (lf 7895918115861830975622) (lf 8486511163792654336024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864796144030826654) (lf 1008911876090232890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 10066509844) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 14227767324) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 9150566950839874437184) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344877742) (lf 134701180829732) (lf 131407344877742) (lf 131407344877742)) (node (lf 116557561364508) (lf 7453340374375221149722) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 9740205143287027277830) (lf 1008922874092453972) (lf 7674728344649111994430) (lf 9740205143287027277830)) (node (lf 1342104577880973322) (lf 9150404814656219037748) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1008921229322191048) (lf 126458065109076) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884563509310) (lf 1103492972131467326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5436219409) (lf 810731504266543128) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 7896071254737473241142) (lf 1482805) (lf 1482805)) (node (lf 12691900407449786056728) (lf 1130507969201946632) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3227943) (lf 91268592222216) (lf 3227943) (lf 3227943))) (node (node (lf 87971199107208) (lf 1409052) (lf 87971199107208) (lf 87971199107208)) (node (lf 1153027620231151776) (lf 963886874261880890) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214430625952) (lf 1103509462121775126) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359067) (lf 855775192826560532) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454623) (lf 15435874332) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 13691846728) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 1103489671985922086) (lf 974931) (lf 974931)) (node (lf 11543863354) (lf 8781505950983259668512) (lf 11543863354) (lf 11543863354))))) (node (node (node (node (lf 1138821) (lf 98964502642699) (lf 8560145025396877279270) (lf 1138821)) (node (lf 12013887651) (lf 13691617338) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 123158724870216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 138000118366250) (lf 1728691) (lf 1728691))) (node (node (lf 1206973497100812292) (lf 123154631475296) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580074636) (lf 7822320306140008218676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1053965472737525850) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 134704133701702) (lf 3260681) (lf 3260681))) (node (node (lf 945853788618670227) (lf 918844285347495960) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 855784546461073558) (lf 9150539923744552026166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 1130500272888872972) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 747674506507747340) (lf 3424567) (lf 3424567))) (node (node (lf 119857170497674) (lf 105557411708956) (lf 119857170497674) (lf 119857170497674)) (node (lf 112713432342723) (lf 1916986) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 1130534358689366042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 8191075027137100775446) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 117653516009483) (lf 130853695766576) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1035944474071318612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 1035945575730430038) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 138000521019440) (lf 16712130775) (lf 16712130775))) (node (node (lf 385055) (lf 900803493189877784) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 122060220809366) (lf 128657893867616) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195157) (lf 1130525566220091472) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546404981246148614) (lf 9150539907251877609496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956091) (lf 15704965174) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 138000118136852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 105561572507676) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 1117004870659801152) (lf 56630687883331) (lf 56630687883331)) (node (lf 1126030764498763978) (lf 1103509462792863776) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 83572212072472) (lf 7231844337501482516506) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 73735) (lf 12885426187) (lf 14898937926) (lf 73735)) (node (lf 15637815461) (lf 126455380951142) (lf 15637815461) (lf 15637815461)) (node (lf 1712209) (lf 8486466160781729382484) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 16443375696) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 1035922482496585752) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 900819985864540214) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967253) (lf 1103469878763061256) (lf 8120967253) (lf 8120967253)) (node (lf 3490077) (lf 855758700151996424) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 15704719384) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 1116998268757737530) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510223393) (lf 1103478675795738646) (lf 6510223393) (lf 6510223393)) (node (lf 3178833) (lf 855768595756695572) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732825) (lf 1008923970718318620) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 1103503965503078436) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 119852807454731) (lf 93469226123296) (lf 119852807454731) (lf 119852807454731)))) (node (node (node (lf 10268844169) (lf 116557561708628) (lf 999903577189695550) (lf 10268844169)) (node (lf 783720904639398026) (lf 112162266103860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 9150621005030519259220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 1130525565012131902) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940557) (lf 819738703521300504) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 8486367065097252634678) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558297154224275530) (lf 1103492968507588616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 111059801817096) (lf 3195179) (lf 3195179))) (node (node (lf 87971199107208) (lf 954862082686615580) (lf 87971199107208) (lf 87971199107208)) (node (lf 1597507) (lf 1117009263874179130) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1130494776270176282) (lf 15772475619) (lf 15772475619)) (node (lf 3539291) (lf 999895880608120852) (lf 3539291) (lf 3539291))) (node (node (lf 123708011454609) (lf 128658296324124) (lf 123708011454609) (lf 123708011454609)) (node (lf 114362699776136) (lf 8043735289215570313288) (lf 114362699776136) (lf 114362699776136)) (node (lf 679987) (lf 1103492970520854566) (lf 679987) (lf 679987)) (node (lf 117659288035414) (lf 11006427172) (lf 117659288035414) (lf 117659288035414))))) (node (node (node (node (lf 1138823) (lf 900819990360948790) (lf 8781650069469870669862) (lf 1138823)) (node (lf 160531180961796) (lf 11543756858) (lf 160531180961796) (lf 160531180961796)) (node (lf 8634058124478159274122) (lf 126457259802696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007221) (lf 1103503965905731626) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 1917067) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 13691682868) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364932) (lf 15705260122) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195149) (lf 134705744511046) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 82472767504396) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 475164) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 126452293746746) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846502) (lf 1103478676466827296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539321) (lf 104463671476246) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 126452897726522) (lf 111063425695806) (lf 2483134469)) (node (lf 12282355879) (lf 1035945573582946390) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 1035951073288568928) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 1008889885857382424) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 15436071014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 1103509466953613406) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 96111964126363120197550110) (lf 1035927978309894198) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162911) (lf 138001460477972) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342661) (lf 114358605185036) (lf 3342661) (lf 3342661))) (node (node (lf 10805829787) (lf 1008916274136809500) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 116561118134336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444022773874507946) (lf 1103475378200330276) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 10200743947) (lf 91269800181786) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1122439) (lf 109960491941960) (lf 127556905664586) (lf 1122439)) (node (lf 127555161342116) (lf 819754092120686644) (lf 127555161342116) (lf 127555161342116)) (node (lf 12396644407632502259728) (lf 8265123246295321624660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105533) (lf 16443572328) (lf 2105533) (lf 2105533))) (node (node (lf 2214731789) (lf 7379508360984463310872) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 1008906378532044854) (lf 3557187603) (lf 3557187603)) (node (lf 8120868889) (lf 1103473177297993736) (lf 8120868889) (lf 8120868889)) (node (lf 3244321) (lf 5682272789415183171592) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 1035911485635477528) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 109959619084346) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 1130507970141470742) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342673) (lf 999883785980035092) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293657) (lf 1008926169741606940) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047028805) (lf 136352327729216) (lf 7047028805) (lf 7047028805)) (node (lf 7449944145) (lf 1130534359360454692) (lf 7449944145) (lf 7449944145)) (node (lf 229387) (lf 10737991712) (lf 229387) (lf 229387)))) (node (node (node (lf 1138699) (lf 117656200593419) (lf 8560226103384309628990) (lf 1138699)) (node (lf 97318390292645) (lf 1116991671687921716) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 1130534361105285182) (lf 3219847) (lf 3219847))) (node (node (lf 11879587985) (lf 981868287690752024) (lf 11879587985) (lf 11879587985)) (node (lf 134153036538020) (lf 7822320307239519846454) (lf 134153036538020) (lf 134153036538020)) (node (lf 12765570287405265141786) (lf 1103503963624030216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 7231979435594699227144) (lf 3178801) (lf 3178801))) (node (node (lf 32437539397651) (lf 1035926877187244060) (lf 32437539397651) (lf 32437539397651)) (node (lf 5570650179) (lf 128657222451258) (lf 5570650179) (lf 5570650179)) (node (lf 15772442787) (lf 16845586458) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 13556596756) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079184) (lf 136347898544156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1053958874459701320) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1130525563401519142) (lf 2007267) (lf 2007267)) (node (lf 15704883339) (lf 93469628776486) (lf 15704883339) (lf 15704883339)))))))
set_option maxRecDepth 524288 in
private def p35823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c32991491c7246962a684a91c6e468e2c5837d0781452604486530ca245228d0c37d09620f028cfc5c31951466e02d8651046244e41028e09057209f28c6c6ed0cfe1bdc136517f888e38da89fc37d1a0b13d4203419981160662004ce65057a00240d4834d06a20c4c71686550cb20dd40d486531a0a42bc89f918c9a0b06a42f18d69036644fc6c740099cca466c682916d22860af4031917f03860d341a883131c5a346c1a98653001210d421e8449233e036408081f70a923ada8cfc6510ffd45fe15e86590caa0dd41a4834d06020c4c0e881c91c5a02146ae85e122fe094c7304009810a0384004519d888e3a728cdcd0522da450c70651998ca610f42248e1d215e3882894c105021644a46bc519780ce000c099517981260b2c380c69f0f461c02896c08f08960362682d12d057a02248bc8e650cb2195468281a903a207340e481c306ea0d24180824b1aba38b48bd917ea313462405e51958f2a1b028c9c4b11ab94646360918f8f2a1ab28bfcceb00b20a840738da51afe45fc0af810b23131abc86b81329a0b0af4895912d011245e40318e650cb219541a6835101b20d4c1ba8313227e3412383c6890e0d34163298d0523124634857918f0366178c6b4518f8bc6363a8c6d18b1b2606ec6a6518b836606dc6b64d059a0a38b28c1c007077534168bd84350012039c125824d0bc23412004c2a1059644dc37f800900b219ec8c18d54a2f7020c0428d78a25b0af4044917900c6399432c86110c1e0a3c896917b069a0d441a983132256036489f81171c1a35747168d7f054e06cc04184350112183c3068059226e03bc0738e5919d6012422580a5042610a41c551899af606cc6ac51878f421af28bdcdc922f638b289ac0bd226a1a428bdce65057a02248bc8e0d0412070c0e481cd03a206a406a8659051e45ea8c2c2cb0dfe19ec8c1c6f504d94606258813aa2ff357472e8059089202f28bdc0890ca619442f18d5d1cb201648bd91491ca945f62f08e248d9b1e2c366517b854e021432986510886291c13686f70cfe1aac05e80eb1ae613d46da512d8036196415e808922f20a3c11d912d014144ae32c8655018203cc89551798ca2085413e51778b060f028bad13922e70d4c1808348a29f453c37551418ca644cc89b8ebd22624502872c2cb21ca08c28b8c7a10dd545be3d186c8a2db19643288293052e023415c9168a2d70a5c8b4c20f04f9459e329842508463a947488ebd00ba10e41bc83c522c63b1422885490a9a153c25490b2a2cb1e843a05163887201740db80bd0d521ab433d86830eae1d1422f852107714586364915f8f461aaa8aec1c305660d941a6515b8db6078a8acc10b00b24562897c6110c0a0184031831d225d456635486ab0d5a19ec33f86830db61b2436081e30316148409a5129839244a28abc04f01414556361878b0de1454e099806722a31af48a7c7a10d21453636e914b8f461ada8a1c651011a450a8a4c4230835434e04790d2a28f1a2437951458de602f434486b08333194c0cc5143857209e28a0d0af1d8944fe329913d8116065289dc08b033144e61058230833304340cc5137859602f437f91358f421aa2899c0ef05961bfc33d86a9017a10e47525131888a3a92897c0cd019e0d42896c0c101860d42895c375069944a6329909d811606621a5c62321390d261a580d306911c6632882c10bae03541a6449f8c3a0e7428e849e8d1b1a3438c5105a20a1c6a325c61d0c95449e19385f709f144960a3831ca247060c0d151218c4619ba88fc2f3223b1e64385c7a50e15446e30f911a8d171e6c345873106b1446e17182faa23307441a6911781ae152a88ac63921f9444e2fb82f28d1f1a3c396511188fa13e2887c62f0cdd44361ad830b22171cb4389c7a90e25442623f84f88e1b1c341ad868b0e61441e3d391058f521c22881c2db05e5440603d83fca1ff04c418550fd8cea43ee30d864a8f231e442fc47638f3a1d8a3b7c76f0f521b4287cc7a90edd43de3458717061543d636a90f38f3a1c32878c2b904ed43be23e8483071e005439c87a10cf111e628b8411085911be23780c508f143b6107828304ed43ae32e86650a3207f40fd81c306d943a630f832d05f1439e62485a31889193e339864e9e1f436c78983d31e1d439637590e38f421bfa870c0c1018a152286fc32f0ccd437606280d503f5436e1f283cd1e2143663a390d78f161b0a86ac1c50a91084e06580d10061084610882130c31434e228841ea1a318dc2a150cf81f207040b681f8a19b115406c50cb8a3610ba864c44d038a1512863c6750c9d431631a864ca18703e40e0816d03f51de63d087788407146c21941fd840603040fe50c18c36193a85fc55f217b113423b50bb81a607fa85cc651174142de1b390b581fe0b5a859c3b92163117c3a087a10ead12f615a85d4896f12f430484b68ac7195432b856e8abb158c2b086668ab715742ad8666a15733e427a8d008a8f023c1c190aa8a87151c06a8542a15f07142af844d0a9142b602f80fd07de01f2855c4210896105a854c2bb04f1429e10a8276a14b183c300851b0ccd428e30b860904860c72850c46508da036284fc6230b36167c2d085c1213b190c336879721371ea43d34193822a064a84cc489091600c284bc2e1066a0c9284ac215056e091a849c45b1881) (ReplayFast.packedGroup 6 0x1a44361878b0de2057c07281a901aa034c02b865122a6019c14e82a30556001401c9169046a49742c185d71c514a1e0af80e524e206a40699153053a0a8c6bd925d1af14a16152829b1c614a0e1568e28a2ef035406980cd018e194c3288e71083e39b40178377096245dc123528189622e0293fc3cb077549f606a80d30ca2164c2eb527b81a6031c3289139046246ac6ce515380ae465c3bf86f30462003c0029152a32f015c34c86c5232d49e62249130a31f463c11b52778ba636e293ac65316560cdc56e4727817a0d04357878b0e4d49ce6ce924f1b3149c60bd8194a4df110405e526d9c620c146ac526b8e362d528afc015017a457c33e52698efe1bea8b4c6511b8a38240469168a4cb49946cb524f841e493a933c745077149961918e288e5306d404187288e7b1e5439e5263841e0a4a930c2af1bc5497e395874aa4bb0224328828104f1496e328843523d2381c92cc2b50ba51ca619f81890e521dfc36751c1a38202f292bc6ab0179458619180bd22c2062292ace09064638c2929c08d245949460ce91571a35493e328808d04fe09ea926c05701ba024c034924ba3d61a82924c10b0265491e191826aa48b11fc29084f8a48702141355241866e0d6291fc2af04f948b6328922ca47b1eac38ec7a50e3948ee02b80e5035a07840999239a32a1b7a91bc75f246b1cac35352338df61dfc3525157811203d41449156a46307d42b7522f8f361cc2916c215056e09f2915c6fb002a489e3bf8686a44b35b43348d70a42f485c6a7816b19a5485e0b1816119b1483e3118642a2db1eac3b8c7a50ee11e6e3ce879a941f1ac405e47618f4a1d8233dc2dd05e50656507867b1afe0654725512b8ba639fa3a9c27d1c1d06560cc87530cb2194c32a912b22da065457c516d8c22181418d512b8c221814894c31b0e370d4c328871b244e42e2871d0e305952be63288af8968308fc18c4af98e362d523a9c6590ca2023404482930ffd1c6602d8651227208c48d58d788cf7283c3289213239e19ec8fc834c8cf7283c8948d7b0e3235dc14e805b0ea645b404491cf2426196432a865106a644bc895837503860d4406c830108a6113c6c58d8f010e03bc33d82cb1af21c0c13e8795040a1bbc1184a0f8c2218143288a0f24262be46bf8199242e07241a6831d05a2090c2e7920f14a92be63288cc2941f48943288a0f1b022be419b8cc295f348945078d8115f20b4438d82cd0c2218145a0824306312d0632885cf0cfe365a57cc651149d1c6e328871b066a0cf45f3471b8ca22d0419b8af88d1f0d64347871aa4530b445274a0f8332489430886050ca20c6c91482d114b648ac50752298c22181418d92250ca248a457c8be724570cf472552298c22181418d92250ca2392c19b83351681489630886050ca242e450e82d1059a2d549148d7f03320c6c9125229869a07246bf522786762b92912cae50676392a911c2710df21e543779221a352487e2c185cca25344a4716521d8c5a149c337521b85ba0bc290cce71088639fa90bd213242b07241a8419586e206fc0ca4199838e0662909c2c124230acc8e7520f8b863992894c1c9033218443028651058a473c160835122520c72906c2e1067a0c9a905c65105821ea622785d28f4f1ea43d391208d6f1adc3d18692a15742ac66a52098ca2481622a85d2a3f7042c8f34753858a196432a91cf05821d4c1a4835103860dd23a9d1430e320b148e782c1225e18443028301063a07341a68353033245ec90091af23f6036c05980e101de48149038453089e11546fd8d8f1d6e3aa474c913906fa13d4379877f0ea61002903c6510ba5481668a8e1d0112480e22780d8a4030a6c14e8de2a3f706648fd51ffa35e378c70b8237046216241038e2504b237028fdc2cb0e061e5437791af22f619448fd823723fb160c2e751fba35e19446bb85d3086a115489b81b71bfd460622a85488e330b148e782c10cb21954328871906ea070c1a891298486173a699c0591c42385c89481bb23011c661a482430e3134c62228df49a1b03c48df4d099a6634c4684819b1a1934c60d0819d1a6134ce6998d73033e343a8fcc0d50ba5441616e9104a3b7476c6a681ab1a9d47de13680bd22be1bda37ac7a10de947d68ef91f3806a02528f8c20b0b1608e28f7c7950ddd47b636f91eb8f2a1a528f4c4471be9479e02c80bd232204ea8f2c0ef017944161789105064d478e3d4871a9d43161c2c58ea0a3c303541a851df8ca61944047841b1a46108c74c517581d6039c66c467f8ca22f8c2e18be68cf7082c02d826d0dea1bdc33d867f0dfe1bb48ba82caa3bb447432151db835a06cc6b951d9895a31f28ebc5e31cb1447e88f8642a3ab184430281c3063a0d428e9cdf90b163a52380c701012d47463d1869ea39f39948e6c5dd1c594636042805b2319472e3d186f6a31f463c37751c980b646a28e3c08901ee02828c6c20b231a46a28e2c1ab033a470e05e809523831aa43d0869ca37f022402480a0a30719445ce514988964522375c443088e3a52344c6eb0de619ec34486910e92460a341c683237b1ab405e51bb8bc638728dcc0bd0d521ab433d86830d221d148c1d18300d546de3ca8744a36b0a1413c51b38de61dfc3a451b18bc637ea8d7c05b00ba37d28d6c2332357081413e51a9841608ca8d3c44d22fe)) (q (ReplayFast.packedGroup 6 0x385a393c4490d4a06a402b8083017a1aac3d186f7006607343934dc98b1646a26bac58b24fd2c8e1e8845e8e4f020c3628ded0ea609b2362c6510cd20c8c5d0452f8ca619442978da68d4b00cc0e081cd060649c406986530ca2039407380dd01d235cc6d38db51b42343c6d8925d22923674297cdad064613d45c44357a28a08ca019c0331ab90c0e01981cf03a2357c308860506421c6c01981cf1aa60d5c0e88d5f0552035406980570ca20c0c11985830bae35c42c58d6486af034c0638651040a082c13e8d54860700cc0e781d11abe071430886050642196432a830306e22be2181c1cf006649c46a680831aa607446af82a90de61dfc37787950df21a941818d550683082c9234303a4e2073c6a68083038a353c07280d324ba465c68540338c22181409780331bd60c0c1ab8333060a0c8489587270a5e03748ac8333025e49c40e98e5d02160c1415480d3018e015c3288d7506460d041188205040e09f48b48dc122ae34521a0c1a90ca61bcc377877f0f2a1b14392813b0682149c29486bd03de2c8a297c3052256042c04182a90352015c8ea8e5d1b92081c11886f30dde1dfc3ca86b10d8a1c9405e813b0a5e0d028eac1a9060a0aa4895808301aa034c02b8651038a49ec379877f0d6202f493b9141888e36aa393c0331bd60c0c1ab8305025e18443028333064244ac02b80e706fe1c9c8ac91411d89456618291f32255450604182a90ca24504710915386462b928a0c1a901aa034c06386530ca209f4017841f226e110c756472780ae0aa418280e706fe44ac04181a922b2450433484490e4d44ae15492710352035406980c70ca2454c38c86ef0f2a1c941a086690ba6365a6e4c0d31aea0c8c8b48e0d249e37226bac6531aea2b721abc3571c9534fe06985d28cff0aac02b80e7017a1ab43ca86ef0466160c33f437f81aa034c903435781a604bc01991d51b490c0e019812f24e2034c8fa8307060636048ea8d72860f07140e88da68607034c097803323ea49441a98deb01aa194492d912b0ea6020c0d480d501a6015c32883031ce603a421d80bd0d5a1e54377837f04650c0e936830706061d4c08580571a7e08cc379877f0e9249d4738844106ad49d606a80c70ca6194420f8e6d06ee12c422283c09a7f0354069865106ff160c2eb8e7f0b1639b21abc0830352015c3588687017a039c69f8357002a1cbc1bf83810f1f1e943c785f8a4db1d4c0d4805724da08c4379877f0d8a058c924526d81aa034c328912b855644aa92dcdeb006604bc06a80d30ca247541a4830122b20aac93b515980ae04bc0d4806522b1494673b91d51b6947d609786110c0a0ccc190871aa3e70c14154812f0352015c03281c522b3485c92486c30f161bc493d51539b2607146b94d758a3e04bc302860f15d214a425c8ada9a63194c93a833506762e3235ec65315e22f4419e8b4c806734c40198deb0caa35d418083490cb207541ba81d102be039493881a900ae35fc72e810b22a6372423886910f421af42568134a2a749c46bf808302be03940d480d500ae493c9288e0d03c2456415186e1017a1e2c21d8441088a1a8c8fa8e5488e3015c94340339a62057c07292710352015c01991f3252a454c6c08e310216492491d86bd033a1e842388d1d0d2201a48ab80391b95454e0d4803323e6057c07282a922a547ce01992711a62057c6bb810b24b648ea19fc323067d00ce69880331bd51a56085808325260622019d271060a360404180e5025e06a406080c700ae11c434a8e7323e600cc01a8039007634746e58e690146455c212926d1ce20a7421b91369a63057c072812f24e206a406080c700ae0d4c698830106924a241828d81010611c434a8e7323e600cc01a8039007634746e58e690146455c212926d1ce20a7421b913500dd47ce9388d810216075409781d302be03940d480570cae194c32a80690d221e8435e8135095215bc2a1469588e249c46c0810b03aa04bc0e9815f01ca06a402b86531a7e01a434887a10d7a04d425485430a9e1a5269fc0c1018e00cc01a803b1a3a4a6c7344695a4e2360407281a900ae01a434a87950dbe34fc0f1475381a6031c328820504161d4a238c3c307ce39cc23883e11cd111c69388d810216020c0af80e5035203540608057253204d435e87a10d3a1b6c69f81e30a9e11c421491f31a3934fe0cd8d3ea53710a40515299895e39b294bc05700dd4a4e32986cb0d921e543d186c10dba04d4947c1e3251712a42a78542a5130d4c6988301069237b419a833b24e235dc4d1925b833634d2698c15f01ca49c40d480571aea35dc04192490d7a1b0c3d0878b0d221abc69880bd24b636f4943c03900cd496e07280c1018e015c0338033006a344c8ab80a11bce0a149005197806a4a3a698cd311bfe07446f6835524b6379a6bac15f01ca49c40d49295250e35ec8cb8d75249e4a246bc519782be039493881a901aa034c02b8651040e454c8cb82ab0efe365c3799292a50f06a494a928702be039402b92490d7a1e84348928b1a2e00d4033529582be039414e9152a517015c0af81a924921b0c3c586f10d7a1e8434880e501aa034c328928b22a6019c155800500724a34949c2352523160c2eb528f833a024a946ce29249e377a945c15f03520394944c2a322a54a1e02b815f03524a1c92486bd0f42) (ReplayFast.packedGroup 6 0x34140c1852f0336350c6a58d450aaa19a45c9452f8066494c1bf8d83066649dc938917b0352035406386530ca236746da8d1f0a5e36a41c1841e9a3709240194d05a4e200cc929917b24ee06a402b837f1b0602f4357878b0efa1ab43ca86c10d561e8c3a786a90f421b6c68d81951cc238a470d837d2502367469b86951a0a388269bc03324a6066c69b4e6186fe0654938803324a645ec93b81a900ae360c05e86ab0f461bdc191826b06fe49c4019925322f649dc0d480571b0602f435487a10d2235ec0028e6107ae01aa944c3d71cc309447304d1f80ae347a943c60f0a3e181425f8653171a2e0427a92838962359a34ad2710066494c6bc81a900ae073c6aa815f24921a5419a81e093cb194c33484f513c94a060d481c1038a355471084b10cd213d429b4d83854a4a0a68dd27706fe49c4019925322f606a406a80c700ae194c328841b0842452468d8e291c260ab468fd27f0179346e93b837f24e200cc929917b0352015c15280bd1a3649fc7488d831a3e19a41918035250247140e08da8a503147c302860f097e4a046b1527f8d521e84348805724f9346e938803324a645ec93b81a900ae0a9405e86a90f421a4468d81c51d1649f601d83cb00d5346e938803324a645ec93b81a900ae0a9405e86a90f421a7468d8da91a1e00ec68480949a370a9493b92710066494c8bd80571a36073c6c98e8b24fa34aa68dc2a5066649dc938803324a645ec02b81d31a36358c6858d4d24fb00ec8e24d1ba4e200cc929917b24ee06a402b82a5017a1aa43d0869102be346c6c1803b079601a268dc3230d2a067468d527786fe111c732527582be1a5292dc41f1c3546e61838e77038636d285cd1eb0eb535ee01992710352035406980570ca242e46bd91b91c62070c0e681d1001236846ac8e3f0bae49f40af810b0b06390c71b83d7088a12c409a90d9077d46e685c80d501a619448dc917f0ba6391a4ccc19d133146e601992532172382415292711af60c8c8bd81a900ae49d28ccc2a5064645de0098270a26312c43348b80a173035406986510ba642e2871c057237142e685c803324a60024393925b22624664938803324a645ec00487270352015c05e90b921c544c6938803324a645ec0d480571b7207147629131226d438e87186a8a17300cc92980090e4e496c938917b0352035406380570ca619448bb90b91b2e36e493281c1038a35c4762810b226202f435586ad0f461e543648745031a13d4759841f1d4a0ddc1c184b107720f2c74850b980ae49c4019925b0012494c39390b922ed46668a0844924ed42e68bd81a9032a1c6c18090b91b3a46640e081c51aaa388408591e724f712c470b50b983520c8c85c866904de1bdc3d186ab017a450493bc447038a3a7293ac0bd0d561e8c37b826ea2ef494c8bd81a9060e369c6c08e0f1cee07041818d5f017a042c35587a30dee1d3c8bb84f5080e004c136517783520c0c05e86ad0f2a1d148bb83011cda49ce25891e6a4db00cc9298e0f24e245ec104826ca4b700cc06a80d30ca2174c004925b06aa392a92dc03301aa194406985d30012195432c81d506e2494c393927124da496c9328b54a4b749c4019925322f606a402b925aa4db49c4019925322f606a402b8e7f24b744dc2e2c6510b8a2f9a928c15f247547d60af92488dd71bac752843f1d6547ce73b81cf1abd475635480bca33b4524738519786aa0c8c5094727a50a0a7c707403381aa034c32885d300651a9610583568cff0c8c5c14303888a39b2019c033039a0c0c1a0c34105560ab46f643419c0e0aa473f43038d4a00cc0e081cd060649c40d480d3018e015c328867f1c0e365c6dc8e7f1d8a44c404180bd0d521e8434883411c5209f41078ddf02d611c21a0d2711b2e020c0d48057226202f435587a30dee0d0233fc6a50066073418192710cfe37fc73b8d930e4e3884191919d0e4e388410592711b26020c0d4915980ae44ae05e87538d561e8c37b82708e4f49c46c980830352035406980c700ae194c328827d005e081420f8ead08860d5c2c58e9c8cff1a9401981c1039a06a402b86590ca61954224915906e21c9c8cb8083017a1ab43ca8745225619fc6cd8ded1bf2379c33491d48cff19fc32a8659039a07041b880d3018e194c3288205040e1d4c13e91690cd2367470d91d586aa13d45e8467f889206a402b8083017a1ab43ca86ef0caa19640e681c106e20d5c118858b060239b433491d50cfe36b427a8d30a3ab19a433f835523aa34c233fc0830892194c5e8867f23ab13d471c51978caa196401981cd03820dc422492710352034c06386511aee36046b98d7b1af219a41aa827d10b2081433f47278caa196401981cd038245641b8844924e206a404287271aee36046b98d7b04160d5433f5159832a11243528033038207340d480d3019a031c02b8651010602f435486ad0d5e1e843ca878b0d221d14377877d0e4e44ac8ac8d9b1b4e36b46ce92730cd213d413e84710a6e00ac93d815709520c040a8515988921a940d48057010602f435687950e8a1c9c89586af0f161df435487a10d3a00cc0e680d323aa19a48ac84f51c3649748cb8d24a3ab020c0698e0f24ba465c68e51598352154c29a51458ca6383c70d866909ea329a895c0d501a6031c02b86530ca2107c0178377070609f47098de31aea))) (q (q (ReplayFast.packedGroup 6 0x44a470d8dc1011e037401a80d9012a0a648e04903888a13d404180330cae194c3288271011e114c20d841f005e0ddc1c18433120603cc64080d905763872138c0570ca2386c754808d245a0aec074827086ff111404180570ca20dfc22b844f225236746e080e5006a4714898c2990ba544a62278e618ca236a615d85d286ff111427a80830066195c329865106fe023c229841b083e00bc1bb8383086602444818c811b820aec13e4c8181062c8e07483d122c5240e3288299053e036413e80f51c110dfe02b86511b5a386c75480e5011a48b415d827184fa0f446fc820f055237540bfc0bd00722c8a019c1950ca619446d481c3038a05fc01982710d6639da138c17f0ca619445c4803302fe36a40e281c30382194c30286510c1e0c8c6af84b923b100ce06980d50066481c0bf8da9038a070c0e092530ca6383c6aa8e211c5219a4138927b190109c66d481c50382181430784b882ff09c46d481c5006605fc06e80e924a6385c0e18e6d0646070473086110c0a19440b1890303d644a45aa42719b5207140e181c10066494c329865106fe09c489886b3227d46e676284b11ae144fe3078605097e194c3288e771a36357a898c60f0c0a12fc3298e0f1aaa388471484b10cd23202138c37f0c1e36a40e28605038212fc0e1817f01d20374073803324a637047308e7f064644c489f84f504e238fa898d1732262467669591491d6d45ce69791491d7944fe7598ead0cd24a1a138c03324a605fc06e80e91b5207146e081c31cfe0c8c0e08e61021602c4938917b06fa13d413882491bb139fe73b8e731a3a13d48ce4e61860e342c8a48d689b83388468a8e1d09ea452470d4da982fe03946d2427180ae00e4104922b04e136663348ca89ac70c8c0c64d459d4a36ac375843d033a477a6a1d2531c19341673686c38ca61944359c32317111a5635980bc8a5f02f435587a30dee0c8c13743079ada13d46b341d38f2a1a020c3cd831a8505fe72881950ca619440c3817f1712061c0bf8da90a5e06a402b869503a6074418392751abd074e0c38da924ee0dfc938803324a645ec0d480571cca074c05e82a70d86042c6aa41d38d2a061c0e94695830e36a493b837f03021a540e886c31a09061e6d4852f0ca61814328860f03aa070c0e291b91b32357c25f84b11ce213d463e417f82fe36a4297927706fe49c4019925322f606a402b81871ac602f46e086530c0a194430784bf1a8a39926b1cda924e200cc929917b03521aac3d186c90316042c6ae418782fe36a4297927706fe49c4019925322f606a402b81871ac602f43618dc183a2350e70782a71cfd1b0e01992530352035406380570ca6194473282a71b3a355471084b109ea350c70d86c3083e1e2c1bb83830e8e0ee41e58e129ac714bc0d486530d521ab43d087950db61b040e9851f03a20c1c8f9815f251e350a0e9c6ad0f2a1b0435487a10db636a493881a900ae074c6d28d6302be07848b992489ac736a406a80c70ca619446b684f51ace107c93f83831ac536a6297927706fe49c4019925322f606a402b812f039a47cc7078e7f054e02f435587a30e9e366489f8e709b3349c4019925322f649dc0d480570a5e0dfc73f8e0f054e02f406a80c70ca619446bdc41f24fe0e0c734417f8a5e194c30286510c1e060c0bf8d7b03aa07040e181c52372357c25f8d1a9af71a540e8837f0d2a39940e6803324a6194c30286510c1e12fc6828d45854e35547108d1b896231f2682c695039a00cc93b927124a645ec0d48057017a1ab43ca86c11b4a35746a184b11cb91a56297927706fe35ec938803324a645ec0d480571c1e39fc6d382a7033a02f468e86ab22ae1e8c6e586f724d914be93b837f24e200cc929917b0352015c6c180bd0d561ab435787a30f2a1e2c36486f70e8a1df468281950a5e07040e28d511a8a36640c48d1b0d2936660e281c10066494c93880d5018e015c329865124ca0c8c9408e1d1aaa388470d83d10962107c1bb83b89aa345ec3298d51171a063408592249aa349941918d551c4219a425885369a8b49c4019925322f649dc0d4805706fe360c05e81950a5e07140e086ab0f461bdc0c1869524e200cc929917b04dd34de05e8b238d521e84348806a8d2b183c30284bf1c5235548988e208a5f1a5429792710066494c8bd92770352015c1bf8d83017a1aac3d186f70d920c8c68d81888d2b14bc68292710066494c8bd92770352015c1bf8d83017a1ab43ca86c10d521e843ab86db1c3a36741e886951c42155422f452f8a5e49c4019925322f649dc0d4805706fe360c05e86ab0f461bdc3648b231a3f0c8c0c68d1b801e09aa591cd0524e200cc929917b24ee06a402b837f1b0602f435487a10eae1a446bd8e1d1b3a0f440ce8d1522ae370401c845f03b201a2297cd050caa195c297856b039e153c019925324e245ec1bf8d8324ee06a402b80bd0d561e8c37b81831af6346c35487a10eae347c69b8b231b6134de938803324a645ec93b81a900ae0dfc6c180bd0d5a1e5436086a90f421b6c0af924903ce0c0438d452f8066494c938917b06fe360c93b81a900ae02f435587a30dee060c6bd86ad0f2a346c0c086c10ca614bc0e78543095249c4019925322f606a468f8d431a6d347e6aa8d1f1aa1350e02b815f026934de6ce8d991a3f0824135452f86fe) (ReplayFast.packedGroup 6 0x4676329803308aa1534254805722b20df48bbc3d50771456670d912904e13b0622a8e8b8ca2496241fc58b06ad171e41f8083036a0c8c2e3483f81ba03a48ce45c79d8a0a9c74e844700ae02f435487a10d3a20fc71f85e31d6e45242e3483f9d163b1474e8447054e015c05e86a90f421a4435687950e8a1bbc41f86ab0f461bdc01982b116fe3adc8ac8b230b0a09447605159854e45da41fcec5054e3a74223803300ae18343028dff0b3e082c2c58239107e0eec1df8301060a001c2548d6d00d244fe0ab81529d17194c74e83cb07a23a2c2a38eb69d7716145ce4e7f9bfe3b1430686050ca23a744fec59f0f1b162c5ce46c5855e497200fc01f1cb9171e8718d2a883b060400a401f803e00cc362841d0b8e27f475d80e501ba03a473f82bd0f1a002275dc41d003e171c4fe8e65054e49e40db808300ae02f435487a10d3a3aec0048e310bc6438c73f4ebb803e1b142e38e6500660ac45bf85db1cb139a62c28d7584a23aea2e3c41d0d8a007c2e389fd1aea039c06e80e91cfe0acc93d4d75803e1b1420e85c713fa023c329865101ae107c1c18377053249e40db808300ae02f435687950e8a484400f8e6500ae39b46f68d751cd127f6191865122b239922e3c6c5006644fc2e380e501ce03740748e7f24f61e365bf915d1b61171e00f91cf003e49e404181b7083a44fc73282a700ae02f435687950dde1aa43d087570ca21b140198b7f0f1a27f45d08083036e0a9c02b80bd0306171c6f549fd93fa39423c6d27d1d31171e35487a10db600cc2e38e6d24a245742aa8daa8b8f1ac43bf878d054e162c2e34b7f811e194c3288b7ea4fb0a9c01980571bf639cc105858b06a20c0411c52519cda0d348ae835303ca36aa89fc01f0ca21b1420e81b701060c8c89f91598cd22e8289fd13f01ba03a48b9513f9c0e082c152927922b12dfe2258103227e107a4fec3d10a4a117a20ec651003e00cc302860f083a27f49298e171c1e0af41a8834d00120c04189835322ba355425f8d9d021612c4928818316fd27f600f8e650c0a18342cf89fd24ef19442e191831993060c4fb441d8d8a023c00f9279036e020c02b86530ca2107406b8299083e0e0c66492530562385c7098e0900760f2c0738d3699931b1420e80d705323324157927701ce03a493dd1c3229238ea93bc01f0ca2194c362808f083e0e0c93c81b70106015c05e86a90f421a448b3866913fb19444fe516780ae3a9493e8e909993007c6648e28883b1b1400f9279036e020c02b865322ce10749298e171b0602f4923854724fe384a923d2531c3a49e404181b700ae360c05e86b10efe1e3471486690b8e161471282512447178c7045167811e00cc32880db01ce03740748dc104fa008406c844b1c764974694441d803e0ccc1a086510d8a49e40db808300ae02f435487a10d3a107433489fd93fa060c5d050e3806a025a4fec65113f93a1e2c590e2999319a400f86050ca218342cf8e171bc6162c664441d811e020c01986530ca238a413e802f041e10746ef91670072025c69746c589ea1b1493b84f52446386c00f8e86a447007c36284f5055e38e42ee8eb28d8b007c27a8eb32446386c1539279036e020c02b9247017a03940738dad1c7245743628e70a48f007c27a8eb32446386c15381b70066015c35687950d821bbc7438e7106a20c048f98df9248e002293aceb30c1a181493a5223803e13d47599279036e020c91180e701ba38e492e8d24a4ef484c73852758b3e474c5cf52478626457418391f51b5948ae0419246a447015c328808d245a09f46fc82050556474c1ab51f380ae44e2743c6c51d653206135806b23d61be2352c43700ae0df43524b2380ae1a961e883ba803f007c72e4683a27247f4344430380ae1944916827d1bfe083c154817f1bb1007e181845724560aec15f82b50532035c06484f5036e007c04186530ca22c8c20d91490842107c1bb8c812386015c32885cd0b061a0c3528df48d07015c22286831d0d470e07380dd1a2d3a1e02b87450dde0eec1e591a91be132060db808300ae370470b8e1301ba00d42228e8696470aec15f829901ae015c70d8df90d4b082c3289222860748ac160829901ae032427a86530ca20c0c7368e711ce6107c1bb8c80860748ac15f82b50532035c06484f5036e020c329865106062c8c20f83770706487c3524e87879634da352c1b701061a9471d8e991d0e039c22283cb21c51a960db808300ae03a421d8c810d4a37d2591c0570ca23aa46fc80e90876082c90f835686ff1944046827d00422c8a181c4f5036e020c329865106060dfc04784530046107a591c6590ca2023413c827d01b2083c8f949038952055c0a7437f89ea06dc041830323b2385c481837e86073aa421d82711d29007e72e8183030a020c02b801f1646115c9158299058239fc18180dd006a470a936c44f240d44fe01180d89647007c04186570ca6194489f808f08a6106c20f8377070610cc048922b05320b0473f8b231cd9496e2299206a27f13d472a401f89ea194c3288323227e008400f8023019e034413e925aa457194427a8e5508a6174a912c2c10ba544fe27a8323227e385c8ec8e94a3e703dc14b51d9811a194415d827d005e194c229841ea2c7160c1ab513f864613d40c18185010600cc02b844506fe240c22b8101089e)) (q (ReplayFast.packedGroup 6 0x10e49038e65216639c470d915d06a20a9c6d68301062606ac8fd8d66a167015c2ed801f0ca600cc2a684a90a92153c1e884392165460e32990af22ba39ca748c5db1d16399422380830066460c94c8057003e45dc3a287950d5a02f40c281ab1d2145de223865300661534254805722ee0ddc1be92a123a60f541df52a18ca6194494fc08f083d4a6614c82a705560d046f18dfb011a040c91fd12f01b145de2239176a30708dc2ed8e8b1cca111c329801f006615242a7808300ae0f4494f929d2306162c91f8ded054e457405e81ab1b35460e02b85db003e194c01985490a9e3a2c73283d1253a111c302860d0b3e020c94c9182a47f194c32891d30b16023c20f8de3005e48fa94ec447253a1aa294fc3d10bb63a2c73284470ca6007c01985490a9e1534254805721670df4859529d8f424a6e3ab845ea533061405e82ab1bd549de32892768bb7007c22685db1cb14a2e00492878bc638c293bd1830b862e822edc01f08aa176c7324d11a306162c2f18de696d70a841558de692cb195c048842f0ca22daa34fc03506fa0254350869f0f2a1e8c3a287590e0108de00f8653046e039407489651a2149661828ae4a3bf113474c4965803e08dc07280dd01d234a404480e71cd235d419180db00662594748917380c60ac406c4965803e11444b24d298ca634a48578d0e9d23194c30686050ca23a2c2cf852f215e36e43c68d9a8a5f14bc75e4e698ca636848578e3a9aeb194c4fe90af1b3a1b1468749fd9a521b1470e49999c521b146974965846e03a406e80e70166007c02b844d08aa360c7548e3b1a520df43628e1d064614bc6f887a30e86259473483ba92cb039c0748e3b07ae35d2297c60d0c0a19444fe8dfa846f007c0198653046e0a94191928b08a21524297899912ca4a4c9438c818ca210f492c8ea492cb023c3298651003e114420f83831d0609a404186591bea3a447458c8123be3a6404890af052636ac0ce89649903082c01d805707ba3202748c65308a218343028ea50b3e10f474c90af1a8a49dc4d149998a5e007c94582370646111c21c8999142b023c329865108a200cc2a4841b064609a432c8e8b1cb24524233829307aa28524ccc08f0ca6194400f8451083e0e0c019854908363a448b98ebd079642bc23389991b714a561ee845ea527023c3298651083e0e0c011841b05622dfc06c80f504054a3e1f3845ea517007c297926d1d2a007c11b852f24da0c8c21b8435250e3a2c37552878666196432986550ca23a6471b90af1b560dc4940c35516a949b63298033086a15242a781b500ae10fc21c86eb07aa3aa4857926d1b5a0ad40b58e3906aa01bc8f681e6a4ff194492c527b8562481a8b1c5cd00ae458a92dc057233b001c035452f846e0a9404181b500ae14ba89fc6ab0f4637c637b8323054a020c1374d83889a115475e470180ae194c1e883b92516117a11bc1b5003e020c3298651046e023c228841f005e0e0c6c18ddf23b209f41578df11d4a38dc741843d0076477c380913e9be3111c21c8e9122e6459c01d924b012d377e04786530ca2114420f83830066152420d83330cb2195470b8e13088e10e41e58e291c3a452492d90af08ce345415a8d9d06e2067470483551349360e329803308a21534254808f0ca2107c1c18377005e0ccc02b8d83245a476413e8341055e02f435486ad0f421e54348874522ce49fc02b83b907820f2c2c58df09b07194c228808f0ca2107c1bb80571c2e45dc3a287950d5a02f414c925b1b0508de00f919d0dd6377c15681b5003e020c02b80bd0d5a1e543a2823724a6386c70b841da4a60df48bb844d083a488e9118e1ca2ef00cc02b865322ed1076929844d1c3a1a942c282511c4908de6ef82ad036a007c93d841d046e007c0da8083055a015c05e927f8d521e8437f8e37227f0ab432982cb06aa178c688cdab215e3a6211bc08d055a020c0da8057017a1ab43ca86ef0e8a1aa43d08691006619446888df923a608cc11b820500260014180830504fa0f040338d67019e12a489f4d118106015c05e86ad0f2a1d14019865306fa344493e80d722ef15342549176a4fb023435487a10d22015c328827d041e36f401c83d500d534461be808d00ae02f435687950e8a00cc32986510b160f04254854d01ae09f41028356883b02340418057017a1944157924f0d8a09f4102841d0d521e8434e808321c6348a20ec08300ae02f435587a30cfa1aa43d0869d1a2200e46ea8df91a260df420e4dd580ae20fa688c6ab0f4619f435487a10d3a020c02b8dd51a220df401a841d883a024a93dc2ad010606d402b80bd0d5a1e543a28e1b1bc6385c01980570ca60df42c583c10d4a12a470e91b5889a15326efc01f233a3acc3758e29011a48b41998341036a020c02b80bd0d521ab43d087950d221d14752837d07aa023401980570ca619441dc806b095200d401c854d1a5e377c06b91b4a4bb1ab43ca86ef0d521e843488e29011a48b47038333068200cc02b8651251a0abc103847104fa08c40ab802100560c04182814d1ae146763288455233a496615f85d2a33b3b048d6919d24a3484474a8e17086e44a474c5211887e10e470d91291d5146b614f82a91bcd467622a81b50106015c32880bd0d5a1e543a286ef233a385c8d682bb252146b602b86511bea385c04682bb2359) (q (ReplayFast.packedGroup 6 0x2e34444888d01b20c8c9304701836a020c02b82391d160d0438080bc93cb06744f24701803e194c30686050ca2167c20f8d29233108e638083410f7606d40418057017a1abc3c5877d003e1834302859f047237fc7038537895614da11cc1b50106015c05e86ad0f2a1bbc06b80cb003e194c32892090b162e1c6538323067a19a471091ab047148260da808300ae02f48ccc01f0ca61944359925c8e03035c0da80230106015c229844f1d5237ec74c837d055202f435687950e8a03441ea83ba81a319448fe40238e0203446f68023003e46647458e651cda4736329860d0c0a194469a5199803e020c22a84511cda3994738858b06fa176c3524e878f461d3a068c0d10e0310d421c843d1d163a92068c02301a23a2c1a087008eaf023415780d88e03194c0198083036a015c05e86a90f421d5c2a4854f251d1016047841a8607015c1e8896881a306d4011808300ae11542288341017a1aa435687a10f2a1d5c3a280d11bea37e41be870081a3020c0da8057017a1aac3d1874f08a2007c06883d1080a3a52068c083036a015c05e86ab0f461d3c35487a10d22181422a860d0b3e1144068801f06063a5492d84008607020c0da8057017a1ab43ca87450d561e8c36486a90f421a4400f80330ca60c0c191818d170e041400880030216162c1dc8069120635c2181c083036a015c05e8e8724b9008e01183031cd942ce21d8e9c86070c0c011801f1d16107a6a8c057017a1aa43d0869100d600141ab4c9581fe07ea181c0231cda008c00f805706061eea29bc6690a6d1eee00f841f8ca6194474e8d991d490c0e0da84350106114c74a8df5055202f435486ab0f421e8c34e86f70e9e100400391991c2e1b1404b8d228047007c329860d0c0a19441818e8b0b3e008c1dbcded1a523992011c3031d160d041e88439003e020c0bd803300ae194c30886050ca206d405e86ab0d5a1abc3d187950f161b243a2877d12d212a464a80ff076e023c20f8023005a036415787bb1aa10ede35687950e8a1aac3d1874f0c0a18342cf8439003e020c1db8b23216647328fdcde30d8a344a8e6c4ab1d890ede329837d076e3ab47598669194d325602b843907a23a2c35687950e8a25a435587a30e9e1b2435487a10d2206d4302860d0b3e007c32986510cfe3254047841f06ee467c5914c9588ae195432b856b07a210e400f8083192a2c8c859c40723a519fe22b86550cae15ac00f86531d8a36e492e85550cfd325600f808300ae194c003801106fa0edc034818b1b5a076464a496987720efc1bb837d2542474c7594303803e194c30686050ca20c0c6f689691bab399469ac59f1a53162c652496981ae10e400f80830ca2114c738837d0bb61ede8fe86a48bb71d0c3d1874f0801158e68e86c51c1d0c0e1e88439010600cc02b81b50ac60d0405e86a90d5a1e843ca86910e8a176c25483030f6e055c0348007006e2c8c6a5858b1a691eee18c81548607020c0da8057017a1abc3c5877d0d561e8c36480d70196007c0bd86511aa246e4181827d096208146ea8d528bb71ab43ca87450d561e8c36486a90f421d5c34881b5018a0f4421c801f010600cc02b83b9077e001c0088069031a062c0ab832308be49742a781d90b1607ec6cd4563836a10e404180570bb6158c05e82a9095637fa3dbc0d10e971844302831902a5176e22981b507a210e404180570bb602f415282a922b2378c1be86c50772344c3a5923521c5176e02b86ab0d5a1e8c3ca86c90e8a08dc1dc456388a6035c21c86510d561ab43d187950d921d1411b91fd164508de0da801f010600441be818d0646456200fc033003e08dc2b180db01ca039c06e80e916d639a469482b322ba02246d8844d247d158e00f89690ac647ec15e92090011158e4b490b30ca6007c01985db0a9208dc03282b1230647ec1a883130ac6040c90b817722e61eec0c187b692d34a2c8e691fb216625a4329801f0066176c2a682370c2218148c192890566040c1a8912f063a03640a380891b56348c0b5819d0f6d4a2e2ed8e651d2247ea859c457003e00cc2ed90b323f6473c944c6530a92195c32a915d0add47ee4b482371cd9464605e9191026942ce11b85db12d239b4748c6512449344605e86a90d5a1e843ca86910e8a01a400383b892d33a444b491ce96d7194c688496987aa176c7488b6b226242cc21f801f0ca600cc2a482370cb2194490380c905820aec7398e71229242bc20d8d1d0526369c233819d12d144c63289130a1670f545b5801f0ca600cc2ed854d0952020c02b90b3233b02f435486ad0f421e543488745233a0ee2859c237003e194c0d592070582344673990af1b4d2dae74885db046e2dac93f928b1cc92dae1e884391d22194c00f80330bb615242a7854d095208dc04180570e9239945b58d11030a4a7405e4d118c0a18342cf8d108e930f4421c8057240e0a6416082bb1c1e37b4105874907720ddc1be92a11ce11d2632887490efe1bcc90f82329d23194c00f80330bb615242a682370106015c302860f1d224a4c15890b3230649ec73286eb25320a9c8ed80bd251247ec73851db82f606ac8ed8da725470c4c1a8528986fa12a402b86ad0f2a1d1494483b8a533494c329854d0c0a183c70791fb86a20c4c25d50b39d220ac40198653003e176c2a4929324a6153425482370106) (ReplayFast.packedGroup 6 0x3542011c01f0066194c328802300c60ac40be8435030e481c93c8e65088637443298eb71d524a4c2a44187886a194c21c8437216615249498e9482fb008c158803302fa061c0da91db22ba460c6ea418782fa008c158925300c6007c041803300ae194c32881870e0245741a6835106a60c041898535240e399465482a7017a1ab43ca86c11ba22c8a654c0331c3a36746aa810302be042c06c923b0112067468a45358106015c70b8535054e02f435687950d8232a2591c0571b6247d46b44701830e05f401182b124a6018c00f80330cfe352c73981030e02036241dc6531c52383c70e86690206223406c467fa3be385c29a8e6d0cfe1a7e32983230cd22e3229acea5083b113c74c418780460ac400f80830066194c0c3833306a20c04189841d1d16399434f810b0a6a39742a6929909520a9c8f3441d830e008c01982b106a20c4c0be9253003e020c02b841d1cca1a7c29a8e5d089a114470e8ea9054e171a29ac6050c1e147c25f85348d3f061c011803305620d44189817d24a6007c04180571ad235545bf82a71ace171e05e91991d0e1aaa29ac6530ca2346a20ec6530c0a19443078455089e25a425f8d1b1ad1061e0be80230562494c00f80830066015c29a9207030e02f435587a30e9e2c8c2e383d50839171e04180570046494c158817d0a6a481c0c380bd00c6007c01986530d3e0c8c5c6883b0cd203640818ebc8a6b05f401192530106015c29a8969030e02f42e38e73089a39da2e3c6ab0f461d3c0be89690046494c00f80830b8e113422891991d5125a622a844f1d6d14d60be80230562494c00f80830066015c29a8187017a1aac3d1874f12d22c8e7398b7f235525a60418057017a007c32986510d661a7e00f86530ca2366492e45358ca619442278e730d6638720bec0230562018c00f80830066194c4b48535036a476c8ae80ff1baa0364044808f107639b468e8e7102fa1a7a29ac535004600cc158835106260c048ae896924a619445918d448a6b008c29a8e6d1a97494c6a5467f8ca619443598e208a6b25a40119253003e020c01980570ca60f4429a9193030e02f435587a30e9e107473b91990a924a4c738441d8d5a1e543a286ab0f461d3c364802324a6007c041803300ae194c2e3854d0a9212a494983b9083a00446b145c7803e020c71085c723323ab229ac9690046494c00f808300ae194c32891cd030e02f435587a30e9e14d48cc8e71011e35ea29ac96900460ac49298063003e05ec01986530a6a03fc06c883b111a19a493245358d5e1e2c3be851f0046494c00f86530cfe19a45c68535064615546ce51cd92d2464e93d802292d325a47284ca99aca47d46d54b238106015c70682a7017a1ab43ca86c11aba49240af8da492d325a4011803305620d441898301069a0d4c199915d23b6007c04180570ca60f446548e65232639742288b23054e02f435486ab0d5a1e843d187950db61d3c3a286c1027612a42a1854f233236b46b3815f03cd04ee1dc801106fa04ec6b35193803e1814307851f097e464c329865118f932a622a8e5d0c1e25a4011803305620d44189860508aa12fc22b915d0caa195c2b5801f0ca619446548c970a4e31f2897c653171a2e0c2938b7a9d0719443db496992d239b4011925312d2352e00f86530ca23a0a4b4c969036a392a4b4c02324a625a40c3801f0106015c05e8d4b0d561e8c3a7912f1cee11448d5ce7123330df4200512f8046494c4b481870106015c05e86ab0f461b2435487a10d22352c1e8801f225e0c8c8c7c18d000601aa897d2531c42114420ec6ad0f2a1d14929925d083a386a6a5c9691c96020c02b80bd0d561e8c364801f0ca644bc1918b8d031a19a40848d4aa25f115c923802292d3008c929801f0ca6194422a8dd512d239b4741c6b31c2d37560da81b71ced25a6041805712d202f459182a51c952c8e6a1802292d3114c01182b10ca21a968fe80d18d5a1e543a286ab0f461b243528b23046e39c2011c0330046034421a89691d160acc73284471d322dfc3754969886a115c21c928921650346011801f01a225a41598033225e194c3288e591ba3040c44280d892d30344011803308ae4a244b44d458ba63992068c0d11ca125a669a845722ba195c32a856b12d2397269ad15d1b4925a600f86530ca2155464b40d18046457406881ab1b4903460688e651bd600cc01182b306a20c0404180570556162c2ed40d1889e034472c45dba31e02f2068c0d11ca108e6151913881a3008c22982b301a239541be86a5003e020c2ed40238472007c0118e8b083f107c73647018ca61944442441f9cca47346f64023804608e47398ded003e194c30686050ca2113c6ea8e6c8473008c00f8239086a107c74587011113194c21a80330a92007c32886eb1d32023c20d8547215e119c7418d4507c226f2380c653086a00cc2a4801f02f6194422386eb1d7a023c20d8b7f08ce0abc1ea926516b5107e38092791d8a111c20f4701886a3a2a11cc23900461c040da808300ae00cc7458341017a1ab43ca8745111245dc35487a10db61a4432985490a9e3a648578dab02d6078c238819d1ba2455c69148898ca600cc2a684a900ae3a941ea89688e03007c329860d0c0a194422684551b06477c69a8dfa8473008c00f80330ca608e474587011bfe37ec70386690206))))) (q (q (q (ReplayFast.packedGroup 6 0x107630886050631106e0fc85688803100411b806f086a002400f80330ca6194421f8445083a39dc738854916d6023c8a4841b08ce34741ea819d137910760378445087e0024011801f0646107450a926c883b09a432c86531d5a45241498a18880308dc0048e731d3201bc004843f088a3aa450a8eb6876f34c435e423780de002411b92791cca111c4448e9c86ff0d5435e4303888e2222138d17f1c8d08de03781871c1e385c22292111bbe38820c3c4351cc104ee71d8e0905760dfa037c023239e194403782c1001200cc1a8813b030e0a6c11b87a90602020c6fd831324fe35a420e8969021606cc93942378276061c14d803300de0b041a883010012020c02b865122721bcc3bf86b1017a06dc4b485d2830f04ec004806f0582482c019835106020d341a980570ca23874046922d04fa37ec102829d21c901be00f82371a0a00240c3808300ae04ec011806f24a61c9c05e86ab0f461d3c35487a10d3a007c1388e73233239c48a490e31a3909c606882379a8601ba068c01f0d8501be0688e6d01a237d40688009030e020c02b806f068204ec00f86530ca208dc8cf8ea4846f02f435487a10dfe176c1808d310595034600481870106015c0378341017a1ab43ca86ef01a208dc1918ded1b92399211bc01f0ca619445c440d18c0a01bc306859f003e194c32883b7003e002403781870106015c1a080bd0d5e1e2c3be86ad0f2a1d140688e071bc608dc8bb85371bfd08de06b927c81a30024037818706821814306859f003e194c3288d29003e0024068808300ae02f435587a30e9e1aa43d086910ca6459c2a391991d650346302860d0b3e194c3288dfb1a523af2037c009030e008c041865101a2107411b928504e201bc6f642718106015c05e86ab0f461bdc364801f1a3d08de004818701a210747308e16830f06d40d58b6b1ba903460c380d100464a1400f808300ae02f435587a30d921bdc11b8d1f1bd908de35687950dde113c02b8651244103460119285027600246fd8e73041606d40684187803e020c02b8653030e113c89491311c1e06d405e82710d560f2c3d18e130d921d3c2a38237080245620c3c13b001219446fd8e1d1ce60aa404682bb04fa06d410280d08277008c8e7813b0012008c9058e3a8277008c71b80231c6206d40418057030e391c15680bd0d5a1e543a28009003e0c0c929813a8607391c71d85d7089a45da0c3c009004638ec227801f0ca619447308186827738241ea813a8013002421a8439087a3a946408e9106051166191830515b90c0e21c843d1d4a194421a85d30576385c2e6801f0ca618343028e6d0b360c8c22c85ad16b503460418057017a1ab43ca86ef003e44dc11883011a6102de6cc8e3e80130024728406f8416458a004c023003e194c30686050ca2034403780091cca167c2f18d291bcd01be068806f24a6007c011853480df008c06880b7003e020c02b834100de02f40da92871cc901be1a083d10066194c35486ad0f421e5434887450dde0c0c254854d0bae178c8dc8061095200cc02b8e07237201ac037800502ae08c418081528baf1814306859f0ca638c46f38e471c7e171e334858b194d034605b8651244a02dc93f80330ca603440da8dd50a9a12a43a440d1816e0f4401180830066015c32880d1250a02f435486ab0d5a1e843d187950d221b243a286ef0b8e0c8c6f68d51227201ac03785830602001c0ab85d70772033c254813102a6357a09dc08300ae008c94280bd0d5a1e543a286ab0f461b2435487a10d2209a400f80330ca6495441c818d020a0044001810b077201a44818d5881a3008c09d80d1235a0a746f640d1816e0f4404180570ca202f413891d905764a440684271810619446f1921f1aa104ee0118e311c12476413840b7803e008c05b92530276002429ac5350bc639922e3c01f0106015c8c745358ca619440c3d255171104ee05b80d70066115409d8dd52546462a09dc45308aa02dc92980d707a2008c00f803300ae194c30286510c1e061c1a88301062612fc29a813b05361a0c63e413b87a2020c02b80bd0d5a1e543a286c1027639742e392828d0738fc2588d588a6b388470d8d5506fa34cc25886c724be0ee20c3c45301ae008c04180570ca21a9422980b724a6035c011808300ae19447078e09053e14d205bc023016e473a0bfce310d3e391a0bed2231c5102de06b83d1004600cc02b865108aa05f405b81b71baa37fc71f834d06a20d4c180817f0d0638820bfc0d70196194413e820521c905f622a8023010605fc0be8dff1c7e0a740c3417d804605f4134870124020a8c6f3470182fa00cc06b817f06a20c04229808300ae02f435687950dde171c8f98df88b8f020c02b80bd0d5a1e543a28e8282fb035c0bf845301960f44011808300ae19440be827d041e061c2e3829d1bf236f401c806b0d221e843a087b68b8f035c01180571c7245a41be803900d61a443d0874109560ee20c3c0d700660d341a98057017a1ab43ca86ef226e00cc06b83510602032c8cd8de682fb19447048de3053a05f20bfc45301ae032c1e880230106015c3288701030e09f410782711bda38c46e5829d02fd09c622b8023003e020c02b91ad0b8e09c2380c45301ae008c04180570ca21a9694285358d4a02f20c3c0d70046020c3288e091c1e378c14f817da3fa) (ReplayFast.packedGroup 6 0x2c9a360c60f0c0a12fc32986c1164e2c6c75091b91d491b0632884f51d8a3a8459e441f8dd646bc20f86bd060d171e302801f0c1a167c37591af00de194404682af04fa00ac01086c5249e195c30885c70d7a10bc20f80fb01b20c640a6815502da14f46848e650d8237ec6cd855713851b067288da51cb2162c2ab89e88d7b040c352c44d01b1171e0378651011a0abc22c827c860f1814306859f0012194c6708d0719ea42ac2e38d00803f01bc328808d055e09f436286570c2218143078023085e0c1c22a801f1b26361c6c08d7708b20c846a684bf060a12c4584401f80de0c1c22a86570d8a008c2178651011a0abc13e86530c0a183c00f8e711cee39b422c84f51abe12fc2588c32860f194415785d2803f020c00f80230ca201bc04682af04fa1b141348ec124a211641838df91ace3a547548d251d5a0aa4182810b0962038c8f343079d8218143088321235e020c36280230ca20234157827d040a09e4927830702161a9427a86b385a20eda352ceb71d3a3764695868386fa00fc0718097002a074e0e986a0860f195c2178653060e2d8c61d833d1615116601580210c2218143078319096a055220fc00919c233f466e8ccf055200fc071818da382025a037c60d0c0a1944037801f032a06d46f68e650b3e39b420f858b030a2e7200fc18d1b023b0400f418d9d82375209dc4f5060e0c146ff406f9c9604ec03781950c2218140c6832108b119fe4c2833b132d116619184590c0a18342cf8deb0bb719441828d650f1a35c222cc65115c91076004865119c249646694237883a116209dc06f0c2218140c683211c1e378c6aa8305016f183430286511c2e167c09d8b3c80df06540c682370c22181419080b722f6392c30786051d8212fc7458023064601bc33f83070bb637e474a8ead060a12c456d467f8ca60edc56e8b7b0d0607d447f81311ab9176e3078605097e0c1c27a8dff1d3a0c142578ada80df183c30284bf086a46bc32b86550ad61a0c183867f021637e474a8ead0bb601ba341c65315ba44bc6ff83051ad919fe21a84f5060e37fc6da896902160c140768adf017a1aac35687a30f2a1b24360818903b204ca22cc6110c0a0c84004865319c2334c67790ab08b108de30886050642383c70d8de31aaa0c146aa86530c0a183c7608e17097e388425884f516350636706818d046e065222ecec50cae195422e45d7859e036211bc6050c1a167c11b86510bae0c8c302860d0b3e194412d867f173a3a846fa85851c0519fe302860d0b3e19447038ea51d8e16245ce441d8646194420e8ba10cd239fa20ec6050c1a167c7528ec509ea096c20e445d8ad6117475e45d79bda39b4732858b083e33245ce452f8a5e3a6222ec65306461a7c5c185551b71107632983230d3e2e1c70385891d8d08de004860d0c0a19446708cef1a0e0c8c2cf878d19e9063674582b5001218343028651031a335412d85d6831b115411b80090c0a183c20e818d08ba340220ec0090c0a183c22e8cf8831b46bc22a8435046e383405b917b0c0a183c0c687a30d561d0c05e841d08bb12d422e45d78b36173a22ec16d00c21d2a20ec4f5235e115421a80230012195c329865519de33f467a832306fa2e3420e856517051076293845c831b13d421a874f031a4664736418d88aa1bdc3648323031908de01180b7083a363c6b980ed046e3a2a20ece8b0046383405b8455046e10742ed85d71b6a03b44b445db9d5203b46d645d78646195432b856b0c0a183c27a84b5225d117622e83b8883b39cc0768da6880338a430686051c2e167c09d9144816f02dc15282a31bd902de05b8e0e846f46bc22a8435004645ec05e8237080210746bf8435235e02f435687950dde115400485d719de37b4736825b2352162473d45d786020edc72a853589ea397220ec435235e02f435687950dde032c15a841d0e3235da20ec435235e02f435687950dde11543088605063244e46f68df91bfe13d41db418d84d6003c105818d1bf213d46ff44018caa19641b742378d5e1e2c3be84351c3635e470b8e1d1c42367427a8555095614ca0ccc45524fd05fe1aa81e0801300240ca413b9c52162c6f140d18cd20c1459f40b78552378a037c30524e500ce8b286908047113c745401f837206f46b681991b250026019800901b6039c074801f0046470c71d8089239e0b04227923e8047007c00480e51a69007e00480e901ce039400f802300de02dc734817f1c7d02de00f80230ca61834302865101a202dc7328e6d04a239ec2ca85851949034600f8023083e02de068806f803e002407380e900460394329865100de39a471880b71c8d01be019801f0012039c06e80e9004601bc072860d0c0a26646ba85630276018c92982b11c422dfc41d867f04a238942ca8585228904ee00480dd23f603940748d750046266400f80230c1a18142cf87bb0b16194c3288ca480df194c3288e3b1ce61acc4fe40238012039c00f86590caa008c2278e8b1c6214d40198023089e3a2c00480e901ce04ec7188323003e194c06d91c3011220e406c82bf0839008e00480e91cb1002601191cf001201bc21a8e908013007c3298651046e1acc004430386aa2d32004c06f080249e40048e65060639da200c06f08020afc32884350ba510062008e6d003e008c29bc6590caa107429ac36d076d)) (q (ReplayFast.packedGroup 6 0xc0c0ce8d2f088602f43568d230f2a0df42c5874507810c0e32889b284d7007c09d830304d61a0a181c4011b6909ae13586550cb20dc420083550c1a1814328859f1d3a09c62c58be284d710047624237833a26ca102c655235a06d404186570ca6379c6d082711c8e100471f823704d615242b782051c6e162c8d382c3a36608ca102c08d0ca20814103827b050a3712119c05b046509ae02d8da1011a194406b844d04fa38ec71b820501da20fa11bc05b036a020c3298d1701be02f435687950e8a061c06b91a4830f023432c865122d609e2049c6550cb2007c1b8813b235a06d404182c3030e024c0e9805f046e022407880d9089a46bc13583230a5e44fc2b1426ba37638a211bc6550cb2007c1b8841c83a700243288ce30b8e3362049c01f0276195432c837103a6024c1818682812746b418380931bfd061e8d686511bce382492a8e4710822e845aa833b1be21e8c37691f11c6d04ee0c3813b1ca9061e328826b057647e209dc659003e1944135808d057609e413e820f052e04ec079802101b2115429a8536827709ac00f91ad036a020c09d8df91c7236b402d835501d6061c89b413b803e194413582bb23f21964328808d057609e413e820f052e081401091ad036a020c00481870276115406c80f10d62339a09dc6550cb20dc48d681b50106195c32986ab0d6203c406c844f0ad646bc11b8dfb1b3604ec6ff4237810606d48d682370d5a1e54377865123fa08ca358c00919c233648ba805b06aa44da355c0090cae194c32a8ce71b4238fc07884f501b2113c2b58e3b0aaa2f2c5c18337193509ae328826b0d3f035469f4683880237fa0e9c6550cb2007c1b88de30606074a135c26b1ca9117670d83231c72196432a865106e24a046d6426b803e09ac22e85370ca642bc29a45db8cb219541b6445d803e196432a865106e211746f18de71b36171e191928088bb195432c801f06e209ac02d830308ba0c8c2e38da50ca24a022e3c01f1c591176329844f0a92153c32a865906e246b43288e091b3a0d54075853716aa06d4041818303ca1b843c586af24a202f220ec6590ca20a4c22e86511c1234546ce819d06aa26ca1bfc6af01790c0e02d86550cb2007c1b88651060610741bf832308b214dc27a92811b6911662008e3e86ff024432a865906e2115c8d681b5010638246ce8e211b8203ac1bf8441017a0c0435687950dde47fa20ec6590526107419184590b8e13d48cb8db48b8f194c50c44598ca6368468b8e3f033a13d44ce441d8ca6382468a8d9d1c4206741aa84f513550c0e004865319c6339c66c90ab06460c0a135cdeb003e46b40da808300b6107422c8323041638b413586fb0efe1ac472c8563886e479222cc4550ca6153425491ad036a020c7048e1d01de116222ec3231439116621b80bd0d5a385c3ca837d079a499a20ec05b235a06d420e83230416117475b843708b1117632b86050caa183c27a84b50aca44ba22cc0831c7e03bc895441d9c42100627a8536868313d450c430780b606d404181d30646082c3a98237846e38ec6d88eb701d649ba11bc437017a03bc0768da083a7195432b856b0ca638246ce8e211c3a04ee1aa84f50aaa2f2a00fc01f032903468738ec6816f002468390ab1a02336434f8ce30d8a2794667409389ea1a7c22e406f8caa195c2b580090ca642ac6808cfd19b215545c1401f9c96181400f80d51d1618342cf86110ca201bc6fc8eb323a6107406a8e8b1d66474c302860d0b3e194c0e78ead0cd249d4653818313f101be00f80d51d160d04302860d0b3e1bac8d780830352034c06386110ca21164190806f038a08dc05b8269249e1b1413e820501a204ec6fa8d531b3647ec6de837d0216067401f80df002a074c049413b860a35946a78d0b0b16037c1ab40d1801204ec0688df519c2161412d8e0281a304ec068825b1d4104ee329813a81a3002467a8ccf19b2162c0ce8990816f1814306859f0ca2034405b825b080237d46f18e0306463aea11bc6050c1a167c00486531a0e381c6b88ea504b60c14763858902772b8c5938183132101be308860508b20c8400f80d51d16034c0638651046e0c1c037825b027609e222cc605003e196430886550382073c18c836f083f14d41db441d86421a0c6b34401860a176c1918d54816f19448a980b681a300246718323083901be2008e20803f35fc037826901a2158c9278dcb007e37b402d801f2432399473880830682194404682af04fa0814736837d0b16107c6af810b0366005433e87a30d561d0c05e91a101c6037c5b58e76883f37b400f8e651cda162c302860d0b3e0024677806f0ca20234157827d0056008436286570c22116418c86bd029a10bc0b68d09138d03460da8083003e01bc328808d055e09f401086110c1a18142cf85c70642034435e841f1bf2359c75991d30d070c1459e441f8cae1b14217808d055e194413e86050c1a167c8d7820504d2107c3418deb0cae10bc1828d0b1aca25942c5833d18991a0e3288b0e883f020c6b88ebd13324a34752810b0d0503463088605010606d42e38321003e18342cf841f1bf2359c75991d301a23ab220fc06f0ca20234157827d0042493c3628279003e020c0da841f0c0a096c2e38611064204ee360813b0d651b06302860d0b3e194c3608e071bea37fc70184f50b0a) (q (ReplayFast.packedGroup 6 0x1cde04a923304d91c5e04282090e2d1cd609684c302691cae22284ab07711c9e01f833f84120cfc13647258d8a0d6a1c3c387070a1862391c7130e111c46070803f0e210c7e18f814e8e371a4c8e88094863f18fc18c4317862e182c18f4719a3660eea38bc29b23091c460409178840b0204102418d810206321abc05b06ad1c0606f91c489031204877468980ba1a2237fc0e925291bee04391988def020492646f38b423c3a068c1ad01a11bbe04090e28dd70a8c8c646e987ce436a035c05700d5019e02b806680db015c036406980ae01a20c4c083031108c602d8230812f020404b426d810a09b20c5c08303150ef602e83bc877701741dd4403810e100a1dcc05d07710f0602e83c0877f01741df423580b608d209ac059026904de02c81368273016409c413380b204ca04ac081012902660408098880f021c20343418c360d02373c79d0f211b963ce87888dc31e743b346d98f3a1c5a369c7a50da5192e3ca864a8d731e5435c46d78f424752323c7a10c8d1b263d0874c8d8b1cdc39a46c38e6e1c8a360c7370e211ace39b86d88d631e143c146af8f0a1dd2356c7850ec91aae3c286d68d531cac3c046878e561db2342c72b0ebd1a0e395873e8d031dfc374467d8f161daa33cc78b0dc119263d186488caf1e8c39d464f8f461b922fcc7930bf1005634380148c9b1a1400a464b8d020052324c67d0029191e33c80148473016c11c43b783560eda2fec6370c95176e04690f08b8f186c32745c58c3643122dfc08d21d916f630d90c68b77040485f4417811e105a054c0890151029604480a485fb187c17e4419811e10622dcc6510b71091e031824684fb023413e4277811a09da13cc08d04f116de04690a684f7023413d44a18c3a1282285c6530a15158e32885bc8a1b194c286450f8ca6143a284c6530a110536030814c82a701840a9415580c2055203ec05f00f9028e04480a28143022405040a78112029a0a8c06102a1053e030814e894f187425344a38c3a128a252c61d094914de32885ba8a6b19442df452f8ca216da17dc61f05f50bfe30f82fe85f3187c17c45118c36192222ec61b0c99064e04581928323022c0c841978116065a22cc6530a21107e0319094883b0b04901440182d6078a1dbc0830212066c0c443738afa00c21b5c42908e50d0631b8646867f061c37c4303853e03ac18143078abe4322137c08504dd0c0e1aa82ca859315242a5848d0a1d09c60808472846f0aa402d81b5067e08dc89c426b8cba19941b642378dde1e5439241d386e6197c1b541998e561d520c3c7950dce087a0bec015244e1bca068c10702b204ca05ec02d075902de04581cb0d79008e016801907de0eaa00fd2711afe392c01181d5003e494c32c80b7017a0024129824b051e3954068819902fa194c85791d71cc905f67218e470bbe39a2068c3230ca60d0472e40bd9a86007a05bc01f049e0022037c1c101b100260048cea8047392c32a865900460dc400f92530ca201bc71c8dad0b8e386a037c01f0046195432c837100de02dc068817d01fa494c0c3824b0179065609f8116830f0c8c929860d0c0a094c2ca92770cb20a4c72391971b7105f69298e091c52094c8be40d1803e008c32a865906e201bc929824b051e343432c801f24a6008c32a837100de17f430282530c9202dc0be832301a2090c11b40d18cae10bc93b80d0816f007c15f80230caa19641b8865124fe11542e78243083d01be929800903a6339a011c01f001201bc011801f049e0024683800924a6338c19186590caa49dc121836f046d008e00f82b10ca2481400f8009004601be1278cee8047007c0048023049e33e2011c01f0046093c05b4023803e494c011824f0012338c191806e803f007c0ca413b811a42a2049c04d2159007e725813b003e194c0498187215e39948eb8e2c846f1944191926a830f395411b8093027609ac0c38e5c84d7002430886051a0e3b1427a83b7219e0c8211bc01f0bb508160709136830f194c32884f51b3102f614791be812704ec00f91ad0cb21844302865506e2024c05e8df91c7236b402d835501d6061c75681cf0a5d02f604986550cb2007c1b886110c0a02f40e783210e362be205ec01f04d61162049c6550cb2007c1b8813b235a06d404180090cae194c0498cf91bf238e47598dad00b60d54075845d011a061c7568205046e15242b784010dc21e2c35785c5017908de21a841c840b36b432882371a49061e6d68eb3036a020c32992790cd202f45e88b590d52060c3d086db0aa60792049c6550cb2007c1b8813b235a194c049820504d6061c1818d9b1b7209c429a854d09520b241834535889a178c6d8452f86422be2138cdb91b36183430286510b3e09c46d5430780b645040da8083060d0c0e04691ad036a020c00486570ca619541aa80eb0606381c67091e90a5e15242b784010dc21e2c35791af017914be703844d23610c0e0758355036a020c1818443083b016c89b430380b603ac1aa808d036a020c00486570ca6195468383030a9215bc20086e10f161abc05e843f1d4910062a780f10092017c0f381570146119c03e430380b644cc6c14187a35a06d40418653030e035c2a684a90606366c6dc91411a1e016c0708307817a1ab43ca8745234636aa181c35501d60c1c689819d06050c1e0da808300b6) (ReplayFast.packedGroup 6 0x5541878d9b10020cbc044808d0f9d2076417833d115920463fd84e10fe11c7e38f8831066e2072187c08d10860c3c06580c9011e20fc29b882d067a22aa402c88d067a209a3eec0350f6b10fc5aa430f861e1ed43ee8665011202343e787c08fbb031c06483510f991f3e16882928f9b02240458d7a8f6b0c3c42187b5103a1994044808d0fda0a4c14a82c5043a0d64397870b2436089c40247b5861e1994421812f0112023417086290f6a1f3418586d90e620d6416282930f811ed606380c9068e210c0128155017e023c04487cf0f6a2be40ff808b0fb335d441047cf8c520b840978dc08f8f022c3e3881d1052060c0ee8fb4861f031c01281551b5a210c064830f0fb21ed41a880c7004a05546d6882719a605346d380890f9e35d40fa886c8f9f02240458f571e4a21b40d081f51f691ed642187d9104e18a4170812f0192031c044834710a60cd46ce830b1b020c9c38e8714861f031c012815519a6210c064808b0fba0d1c18787c7103a060c41883371f850c3e01280c7029a055c187871f866a36e2187c12f0f9e060c31482e1011e022403f808d01162c3c1938f571f823c9438f8721007a068436c86af1b3a3ed4187884d0f6a433c151847d09b63ba427c885b01ba01a4220852d22691f3e31482e1011e02343e787cd08fa0cd418587150f1e15c44c847dd818e00940aa8cd31086053409780c90fba19dc0fa856f0ad2147c1a88811103e18a417087e9067a4484412d0f70f59207e044808b0306207c43b833d1043360c7da481f830611f426d84f90eee1b0c906885f08ce219a408c82509b6208440f47dd818e00940aa8cd31086368401280c702aa334c3ee886f10220cb417f82270ff521be31482e1030604bc6de8025018e0554669833d09ae21da3eec7dd09ae1f3a408c08b0fba21bc4088183024e3d526e0c1831b7b0c9c87b871e999f187c6674db9867a216a6dac477085d36c629284f89b5b023c0458dab891a143a6d3c33d1119369601a806924961bba391c62905c20bcc391830a90db21b426b88809b43209426b88289043119c4104d9d8c520b8419a910c9b3718dc87d4d998342066c796484381960324047808d107e14dc4214d0f865e343a6c9c66506e9363e31b90fc9b073d5c0d08f249b03066c0ce8f1a9af73f0c79d819f1ef135d679d819d1fb535ce0a38d71890a12ea10bc217043218626b6c54b018211d26b4c10308e9359e0858d2a9acb021c22086d6814b03d414080a49ac718ac3364d5f81fe35760e180d89ab303fc6aac1c501b109fe157827f1aa7083c13b4d51809601f23d3c7a70f2d353e03084b696372c6c1dc4d4da2da13e26a5cfaf1f62161c7cd4d4588720f4435283be9a87025491992429a7f19cc3334767808a1d9a69ac08d05720362699c49909d11ade1f0849900d21adc0964d318c921a4a697c1c3069d34ae02c91909a53014c0184d25818a030c2e94d23853608241364d1f888e16141dd4d1d838e04340aa4d1b8c7243ea68bc0f50149345687987309a270acc1a84d0f85a20dd2685c6750ccd342628c84a49a0f12342854d05890e127a680c4550ba90ebe07b8474874b0e9400e83ae99fb01442128383074d33e633990fa99eb145424384a089ff14a427f4cef890e1292675c3370651339e31f84be99c718fc18d4ce1890a128a66ec6770ac9336603d817899ab0b6c19d830a99a712142504ccf865a199a664c2e305f932a619682fa994f1c7c879867a994b18fc0a3831a9937145c2088508990318fc0a384b898fb149427d4c3b8cae1d62619d22f06b52e8609381a6973b478c368432b85ba0caa5c6c2d106d92e26041808103ba06925c3c47d09f92e0e15c921496ff021c22186d696f7022407980d896d7145c2874b6380a2028a3a5c1010e952d6e8e8874296ab0df41eb8b4d87761a96019806a8d3b071408086a481a300f402c80df167a03448c3869c967b068404a4b278aee14ba591c03b07960eec58dc03300d12c3e7e78f8b033e3d1a585c049014515b60e3810d0321140e28181928acf15b432e8566961316f42e381fe95f3123428985390a112b960bc814c822b064489e81150a112b7606b8472943b00e403543738afe0dca2c0c5810c31286606981f8942b0acc16b49fd810a0a948b049f98a3610b24f2c305020e08e48aa813286d30da41b386668f2b453c11842358f2a08d24dec2e305f126ce03081cd01b126ae0e7814c933b0ad416b4999a2160d624c8c5630fc525a61688d0c80df0184037471b81ba00d438d496581ba00d403349038566074435e488983a21e72420c1e30cf2193241fc5d50ba620ee2bb85629073121424f47bb8aae117a3dbc379077110760e6806108391e960f1809523a21b723d1c38707551e8622a874c8f3b0b048664795a3660efa3c9c6b90d411e462bb859a8f1b42e422f478ba3da078a39ad1eb0d72465439a80688e6f03ac0d0803d0e6d1c6e38d80668f130b741924187812a061c35047858a3a12823c1c19f01291e062ab81e28eff04d486b864c8efb030c060834c8eeb00bc1d4476da47204d23b5c6d722b51d9e24c812c8ecb158c2bf822c8ebf0844116475580d61d4e8a782388e9f47ac035474d858217523a5c55f03fd1d26160834c8e8b013c079828d01411d06015810f05f608b239fd1eb00cd1cee07b84290149)))) (q (q (ReplayFast.packedGroup 6 0x21c6c58d87010a35e49298d7723b2365c30686051a213a863398d9a8a07072c28145b7856e16da74ec4050832121c1c184a49d333a5441e40138b16004a74ac083010a0caa748c45505760362688c58b0b3e2262431c86319ea218258dc5af0b7900066888001001a2c6a745c6150b353a0e30b831c877b0de41de4e7f82f2054a73dc0f7014d1a2622982bb0b661742009c0130d112e562d18b949977168c65d4e77917222dc26d88c49c3b146425045a58b4a169c65e4ddf87a23872379cddf0de51ba66ef86e91e2539ce54d8bfb024e27026efc3d51bbd39c661185a3183d1e7602f80f10f3904e68aa81389cdb081c1548230961703c45854e698a263996243850a9cc315ec0184e5d81fa0fcc03e4e5588a214142a44e518afa103c2974e4b839a0d3a2e7c20d048d17362e680d70b9d163e2e1866d0f5a1b6437283090bea163a723cf731daa09547b54e43850238fe02880a098770f6402080e308720de461d88ab0e8646dc32b875b071e136422f4c3b87b2010407184c7099a0e3c61d845e9c77131c26684d318d538e602683f100f938de0fd886503f1225e2c588969c6314742524e2d89e21512714c505213938960d680eb1a551a06340821e9c4306ec2588134874f10842a38cf5074d387670e83dd07c6422a70ed08507d2421a3c5c1ad01ca1e2a39fc73f0dbd385e0d08e169c37021410586489c2f037c04a43218c7e0c82709c03d033e04b2707c6b90d951e4e01e80df0f251e2e0af878b00cd1aa629986a90d8d383610382308b1b170c2c64e098b860cec6b14e079daa0f547be4e039c063bd41f090489c070f541e38ef286af082c1ab4dff87ce41526fdc2a3239135ce31f8d728f4f1e9c9074df999e60f1c6784df582c206b40f34df18c5237b68ee91029bcf3f8c1e88fde9bc71c2c8814ddf87ce0fac8454dd999ea1532005c747236e435c8de800b02693756309860709751c0604187008b3b170c33545998b3a181c2cc4dd18a3a334a3c9c1a10f25372e6e58fb9033e3cca6e5c1a103363ca26e4c6230cd53716208852e9b830cdc8904d678366359a6dccdb91da63b240ce8ed09b7336e4766819f1dc936e60d0819b1d951e4e04a879302592d366dc8ef48027004c0028b4c9b7b195c3494db987a20f748244b5b96b602523ffc6390ffd36d61e8905696470de45914dad8cae0e3a6d3c5af08b9368624684ba9b070584771415b82b6057c0b28f4e82b73d8c0ad8f949b03360480e901b0b0a407a6c0cd81211a161c8474d818b12162c8484d7ba0ae162c8344d758676443c6a1c35916ab1b143d840078d2e1d1c1e883b9000e01a22dac5b30b6a1652587c29d06ad1a263448232932306cc0da910c915b184c30b821a91570de41e383b8912f0aac1194893877602ec119488d88be1d3c3ad4887809203c403e46cf8e7a1d42366c5c90aee1652351c2bd254506261c1841680070c8c35181890006003c44346a38d9e1b3493486a32456001404a48878536350a442c0f3014122062b28d4f214121de08085688edf1dbc390486d90da21bc4608121139d21be08e8127126521b6474897d023e2aa23b7c6af09f106963b781a490cf121431f861890cb19dc86f485f838634d242dc4110861214e31f84b4909b0b9c17c48318a4a13da05ec019017920be19d835a900b023c046883a900318d43ffc6750a211fde0988089011a0b44113829088b3089c17f41318fde116433b813121f61ffc3f6c08f011a181c2b147e98c1243ea098c13110011166098880108b2363c3fb445989521fb406580c9018e022c22c854506a220bc7e49043067a20140c187e8905f20bc4408527111920be2908529112d20461be915e88b312a433a845921f5200e06580bf011e02246da44598196031c047808b0c12152c22c47fb83ea05ca3fcc1f506e91fd6233856e8fe301ec0bb47eb811e02240148017105d1f960ea81728f83170433647b980f6127e2d683fa82631f9409887f50f82022404584d70ff619dc3f9849f065a1fac426812703ea1db67b18f55033a3c6224fc7fb0a3620c2241c5630ffd04c63f6830f09061f1c3fc808b0f721f040c18f9302621fdc24284e7093e1fc2241c7c10f8e1fe40c1885310061ddc24187fb1022132c3fb8485093f127c3f9448382ae1f1c3fc83530112022c2a7867703ea05dc2b4807b0a3e1fc427c84cf09063c8c7d98f9301be06b43b681e690071f1c3fc81830d86483440148538a3a1fca426c7b909be1fd2418c08f011200a400b86670fe61874417c431085e119c1d5482d865e1f32414c2db023a0bca413c63b0975208628c8cd2903f1e64385921a8fcb0324063808f06a2007a3e3c08f011614543e347e39e963c540ce8f4c8c6718cc87f47cd8112023414947c7890e143a38fc089011a0a52187c7c70192031c187871f06a2009406381551b1e1f343f247c78e3e0c3c4218025018e055406483470f8e1f8c3f282e1011e022c40f86c3064e060c443848d16d6219240fc08b0f62207c44381831f85207e047808b091a1164456851f221d1f8e06580c9018e02fc047808d1b3619743398dad0a9207fc41f8537103e1f8c0c18884903f022c7e88fb50aa6224a40ec1dd1fdd1f1e01280c702aa02fc4178d9b0cba19cc6d681ff0f8e209a38fc8430e3e0c3c421881f0cea207240fc0c7004a) (ReplayFast.packedGroup 6 0x45847f6520b863a044430c52098c7e1bca903c2e505ce00c28f8c2e923e1033603180cf01991cee028873a945728ac52584d5147148060e78176a3e30bac018518fa31e24642728bf8a31f137c26b891ca2cf0afc1234f2996ae0cf457d4c7f8a4e31fa636d1671e52463c6354c27984e47c463651ff828e0c5a8fec8530c7e390e30b831886530cdc721832895b70cdc19d8ada96632cc458b4c27984e31e426a8cb8a3e3136c26b8c1ca333406c8f8866ca2f30cdc1924907866a241a4a3d199128e14a449e4eb79d6e45e28fdc94b23f314844a2400180ba00028facb49067a2bb28f9c33b23e30cdc57351e98296339a8f3cbcf0a4a2f5a8f2c2eb0631477e0e2854aa3b7070c1a6481f903e483a8ecc3371ac5033603080cd069a0c5a3cdc79b1b91314662891d909ba130c4a24c5198ba24e42688c029277314426284df1275476660784c71245475e0a387f098a324bc2698c50980330048eb84dd098e3032513ca2709b6137c4664a27944e139c4674a3189b6139c49648d19462131426f88d0946328c426988ce9803316c49b84d11801475e49084c31285290651c8a41098e23624d5c4bb135612d28eacfe7206a0d5482251d38ce6346a8e7c2651aa2097a667c677199d47368d582f8a3930cec1ac51c596aa19b26a6c62d0a5211fc6a6866aa38703142a651bf88d6118c06c430d825e0c328ddc94d09a6320a8dcc4cb09ca24fa8d8c4cb18a91ca608487289cc318ec30c85798af2398211ec57b047946be1cd84a4950b2a1441c8a82a35b132c26b8a30a35708941158030a35318f412191a78af2166a8d2c63f2249468e03d83faa34343e4888519f89be131449e517da2fa1c228cdc62d08fe14a46a6866e868316a41a051998a4a149c49d51979a2a0bca234c46108d1464e2d78340a2f345e45fa84cd123145ee8bd8c07098e24728c8c0c50a95463e2718c00a31b35a408180d705ad462e0888150a30b035423a5183891e18628bfd14b0e8545f687c84f8a2f7130c26e893ca2f31324271892ca2ef149c2ce517589aa1304607441988a210628b6d09b1b9108f611e859aa2d718f42cd4321828e0c826d8c47d1b61459e8b38f28a2d3135c26d84df1239459e26c84dd183531b663684e1180538a663684e51271163e317858e96632cc426a8b04958f0b6c3148308953b38a454e8ac709aa2ab2714d1671c52138454b51679532136c5534b139626136c5804f2992a2248426a89369d7711442a54abba2ce3aec7948abaa2cf45ac8b49166a2d7314c63584cf17f145a626284db180d459e60d84c3190d2aee62d84c918012ac65588ac30a422aea558c5270a4a2ac28b1c33303a5458627284cb09c2246a7f6cfed09a6139c6034fed923a133c49e4feb9fd641f42ab8fec9fd7154c2a88feaa2bf04b48a681e2a2b70e0c20c5113a22613e26a1cd430cd945662948dc8a2a7406c19d8d42a15711fc85548018b5620028a7c5ab0b8933be28a8cee9e8f12147a351498b4e3082847c525211d45161278598a28318f42bd8618a10b14a42928c8687bf0f941ef83d3210944fe2948c82a277133c64151398c46189462651338c761862345c68b0c8544c602983aaa25f0774315512b823e23ba894c5fb0bfe165288ec63d0639443631e90e4916f048445b510b83ea15a287fc2db05e143de26284d7190543c626b8cb2a1df114c06c50ed809e028a872c2430b3518ae19d862aa1c7099c5858296a1bf444c24d50db8c761652866c3f5009a0ff2864c7250f61431e31a859ea18b19ec17982db15c142fe0ee81d712993c3e1978f0ea167060c4e050ad8bba0d62855c52909ed3b1e76389aea153429c60b84e71299429e27084e5123d425606a834ea12317bc337508f8a4e31ea846c32f1a1541a60e4834c88d311a406c501f83aa0d6a69fc61b1a7d40760a384b6a03718bc19d866c9fdf1abc3d7866a9fa318ec25a4fcf824e3f0633d911d241d3ee622982bb04fa00bc94f4fb58b463ec62ce879b8f361eb27d7c49100613e6e309860709693e568818f8ba20e19b27abc1c722753d3608084768e1b179c1ac462b8e1a440a2cec62b0b393d1e31b84b49e6718d42ca4f2d824e04844634eb789b23ada794c4cb09c22fd2379c4910c311ba637986e89e3714943d34f159cfe05da010c021019e09f2685c61b1a153c4e19b8b989e1f0b4414b4ee988ce1592772c4d50982302a769c5d90cd919a67bc8f870cd23e0a3cdc79b241d358e2e18d629d9b43cc8814ecb8242049c45f4ec989aa135c6114ec783b2243a762c1dd03453b062d685989d7b31542648bfa98b3132462c42b7842a0adc13e4ebb89aa135c2608c0c9d6f1354260891a9d67132c4964ead837e07fa754c229052d3a9616982969cab0cf49068e43a47a19b26d9c5510aae36ca714c4d509ae2a7270dc4d709b223b2446c0e91119000e14f800295cb073c57249fd836a27f22c6c62b0b19001e0748006880303942004d6d889a35b26a2c0e91a8927960dc89e48e6f0a6c39b4ddf88ae377a3cec0890f39384e0848e12812f00fc04b4e1780b6386a42dc51710b5219e30e88669b2f038c04a4d5f8566357a27fc47f09fd362e0e58e549b0f072c71440f581ea390a6bcc03d1c2d1fae28d87ea8d4707343514d778676443a688c0f701451d2e0e2874a8ddf0374377460d8106)) (q (ReplayFast.packedGroup 6 0x144c84e439186f6100c36783908e33121464046fb9dbe1bec38c4f17811a0aec9264edf83421c62648c1a103363c8263bcc9112ba131c63b4e438c12390a5a9cbe516a60cf457b4013888e004a76ec4af24b93b6e06e806a8d2b06bc07686949db30aec13e468fa12e0cd43474ecf8a3a129a734cb55105d21de43b85648f231e440cf819b1e611e4679381a11f6d1d3e3a78f1c8e7f1cfc78b45d38ba61e442ea47e39eb206747b2474f9ece06747ad473f9ea606747b047199e5e066c7914705878e0de410584470e311bee0cf8fb2842f19e438241e9821604d20f2c21704ed07860f0816701be4b3c3f181e1092e153c1a9914d03ca07540bc867703d21b7c35c8e130a3215a497792f71dbd07962a7835301be078401e87e302ca1cfc0f441e183aa19dc28c81e10add0626228818883c30754967817910421f8c33b86fb1cd200d40f081e5035606c47a892191ebd079633b80df259e1f8c0ea81790df639a401a83530a9e07943a786de83c30d4c76781d50cee4bdc9778f4b02d606ac0f04ecf835a057c0f04e699042075473492f71d9e3b62734c5190ad11bee0ea867725de1bea3c5c0350f151bee06f92cf0fc60d4c2a792ed0356079436e91d10df63b4476c46fb86a6037c3f1854f259e20840ea817925da06ac0f286dd1d0e4bd437d92f71d9d1bee7348edd0a8e111437d8edaa5eb0d4c06f87e30a9e4b3c97a92ec9d9f3b3c0b084af11754bde4108519039e1284245814ea5eb06ac0f286dd23a23b4601a80948fc7075433b819d03421f8c76892ef07aa3d6a7a8c1b1035a3d42768c1d5259e06740d0867725de3b42979c4f121394bc610b85daa5df14642b4850309414bb67ad83d51da14bae1be843f07754ba601a80688fc71f8c70e4df58182035423947e383aa037c9678179104206840ce80910cee0d4c28c854f091615a42818ed1006a05ac03486970cf237d40f387e30352053a973c11102a9456e225915aa5bf006496f52e585c20c9a971c1cb03214b860e78152a29b041c8a652df805a0ea28a6c1ad02b2068401e914d03cd4b3e28c8cd3259d4b762148b0aa59f146433b81d5259e19dc28c856f0ad211340b98cf5039e153296dcf3725b335e47b652d7889a11ca96ac42108e54b4e1be843f08054b46803830520794b3e049856ea59b1a0c35352cb8c72369a964c5af110d4b1e4f488c303be26c2100c0f903820802962c6730add1e060768780a433043490c52c381f20802960ccad18de135c65e49a98a4e242e48581df03ba22ea485c90b03b226a295fd2bf17b224540ec89b6a57f4afc4f681d712a54afe0ef81dd118d1eee1e687baa57b10445b552bb839a054a95cc14702ed4ade15f85cea56b014c11652b38c6e1172958c5e71ae94abe90382faa55b185c30584b8946728cc46984d7119d292e51c8a4b09b22362519c4e509be28ca955c8d114814aa6299818b22de1dea953c6511a154a9623b840b08614a8e1a281d2937b0cb44de52a185720d4294ec49109754a660299214875f108c1d752958ce61442949c58b0b0e4162412c62f104a443a948c69d09694a3e0fd81f90a360da2326c37b008e193269bc0571a6d4a362e38476a51700dc084819b01ca062c8c18068a51306ec2569210a50f11144555285887212bc4555283887e0df41dc4279821206ac0c5421984f209dc10c852ea503154c0d884009b0f04346c346b7806e1ada93fc379078e12641c74da98b6636a293ec0f70896108c051801d082d49b6936872e9ccb1454732527b81ce01aa6f1cde30f5549e63558ec4a4ef441c33d527596aa3892939c33524d149be1ff852ea4db1c74934524583064912935c127220549a616e832683c303940f091ed00d1499e030805f02e9499603084baa4c31854303831c9a6334c40354e6d8662446a0bec20702fa39b2774c51b1dd1001e21c8006a4bb056492e51a98b5a46a27dcc5b31f711e760e8879c812f038404b4d838a26360a39ac15d0e69462602c9188932306ac4c8400b80b2002a38cc58b0e32225a92ec1ad2421496e1ee803b00d1359e0418d66a4b314642b75255824e19ea929c3310ccd49460aa924f85ce0bea926c1012405492689190f5a1ea19ea619cc330c85356615a8d58a32f465c712524780f6051c0ba52438a4a443a91fc5b90b6e167a91dc089011e10c291cc1491ba948d60a484ba8df713d437d5209a3e24822919c13f0639000e0708002a45b1854303831aa45708ec10d5183a2de1a4a842c51f0ad123c619b88f0966307441a64aff95fe2cc263fd08518fe32625a1cb4317d13e2e31f91829ddb0cdc7c5921a985313946144d838a72341a0adc15b1b063bb28a6d14d0259489e29c85688be317c433746f38c761bca90ac08f2429282619d83371411489619b8326a44711342a552218c12166a164c2c90a190abe15782b50b71487e1578276a433071c0a74d978082365a90bc1c7021a053290ac383006148460838134a3e70ae413e51c3a542007a1c4c389082d2c4e18e8319039a053a57fcb1309c22bfa3c7c0c1238513ce38e878f09e60c9a394c2a50e513aee75d850e8e530c8c3944cd58c5e33525a1cba3066a2d0a712c33706b50c7e18f83169bcf379c7764b058216389257fcaff1602135c58251618c7a47c430c4f29a3e63ca256bc33715ad2b96572816e9fdb) (q (ReplayFast.packedGroup 6 0x1403d817502f21f440fa81f11016203c43e82c30466001a161c6630cb616b4128824d083e0db414782bd13660b0c123487d9016203c000800500f605d47b086630cb60c4c1b682511cbd202e000800500f605e40fa8175061e491c43e880a901f0014000807b02f207d47b085ff0bf6198c32d861f0c022dfc167836d06660ae416085b9000e12d428f8d45249a135c40789e69a8b186c30e8c730c3a1e9c63a4b7f80022dfc331865b06da001403d800102ea05e40fa81c1000e491c1a840078c3a202c00384d718a92dfe000800500f605e40f881f50bf6180c30e82d106ca0c645bf92911a892dfe0ba81790fa2070406c82c30786055c30e83f716fe0e7c1cb82130282351640591ad000d2dfe3e881c101b210d42fd861d0c0202f40aa84b51ab21504228909d19d200dc0368b7f0d210b0e0e086610bf61874300801b005600bc0508155096a4a44228915f07ed08ce03d817903e205d40e086630cb6491c93f830f22e6036415e836c800b00047b085fb0c3618743008e5f1c9e16c42c18233000a05e467481f51a8a2aec72b85bb096908ce331865b0466096c1ba42338bf6186c30e860103ea05b425d8aba80030b0c00080731b5e18741d5838306ee186c6d985b104b2094c12d85831b8e37a47158e4f1ca6081c14e843f046646cc1e04db39ec2397a6d7cdaf1c9a0f1c7274daf9c9a000430e849917f536361038d89853a08ca6c2d1d11af133ee5fc8127137d0b0e6748001000a055c7b082c30c36187472f8e4d0b620e942c18e4f07aa35140368e570d22108474242c399d2000430e849907c22fea002cf610c3618740028037007a01140218d0319e2333466d85b1074a33f412682570b0610a46798cf719be339467d843f053a0f3416183be800301ec00081789afb00cc036486b9b6621ac6d74d61a2ca1ce2693c43921624a0a435c5530aae3ad23eac42507591e0e1fd83fd1eb605162148b62800301ec1e181570bf6180400087d5028a21ac25d87831c9e33a401b806d0d221a4c8b2914b2506394c6938d191c26361c6be478380f61f540a280010f0600dc01e8ccd1a4f03cc0ff478380f61e0c6744b5b81c62d6c941478390d601ec3c1874b07ed2dfe8b28b7f25060ee47538eb11cde362400680e9055a06d469b4b7f80ae3a5c7498ea31cd6361407482ad036a2dfa3c1ce4f1ec201ec00087d50932055c1e1806d0d2245946b083ed0b5a1a6c342869323a218042fd84bb248e21ac0a286610c3a07fc06180db01e603fc7d8914d075a10bc6c391fb1a4e1e0c6c651fb8872117c26b924ca29b4a0c1bb8383077210e47534fb18036014c744c24704b93a168b292831ca535861e18e8d24fe0ff474f810108ea4a0c2108eae93bb06e4908486b8faa17ec30084b48fab187462a80010c36320c26b8c8c89df03a492d40078c36187c4ee400189de19f403d80010abe055c7278e57000e33a2277c07b0002157c1fe85ad0a3e153c0ea83c302ae3d842fd860109de13a48a69247097604bc30f87d514fa29b46ce8a8c8fab049c4fa8fb113dd00063ea82991ea601ec1e181571ec2198432d856508ce21ac1f68b631a063a7c6968ebf088a037400081b7037636542b68d6e90d7198432d856508ce1f5406b807b0786055c300886b093233c474480371d0201b4222869122ca461c94183b925123a141bb8d61082e15b4285486b8bf6187430084b518a91f560f6886b0faa01ec2af83f690d71f440f68f530bfe18743ea91fb16f62d8c212853d08aa14bc62a89d90c3e203e0938acc8fab1f4433085fb0cb6187430f86010aca12d4850880f0faa049c43551fb9ea607b43e886610bfe157c8fd80d908a2115421792098a5e311a3e8d2090fa147ee01491faa5f307b429f8568968317ec3018b409573198432d81ed03a215a24eecab90c36187462d812713b930ce3148c32a52348242fd8601252128ae30d861d14553b266398ec919614a9e26d92a6a4cb305c7648bfa9ec33d8493252a789c2319a932d2a724c9493630d861f24994a9e97c85a7254d4be630e861f09b639ca97bc4df123d4a9e30e8bfa9ec33d842d0861b0c3e4a9c97b92fd25f24c0630d861d18e54bfe29e8880a5fb4bb426f85a312a94be697c8acea5f7274c0908980a5f3186c0908958a5ef48242ff85fb0c3a18042ca859b097612d412182bf039e11540a6830f003200b406c807907fa0fec23483aca54f16842ff85fb254e4bdc120859aa5ef4bdc97c861b19794be630f92ed1596049c4f752f78b46499297ac5b925df0a3c52752a7a54e3d82960c5a325814bb630e92cf8b4631ba0a2c5fb0c02051425c81c502e14a9e2d0807b241217ec30084bb096a0ff40a3830f0d3a05e293fc5fb0c0212d422683fca4cb186c30e861f18e64936567812713e548262fd860124c947ee330861d002e023c8afc42f07593d867b0914d8c3e2ad47dbc12713b13d8630e8c549ebf137c49f4f5b81ee03c41fe4f538cc2196c7a8c46d03e615ba496c8e31176049c496487d8c36187443e84d710d521a6022927e9017187430f89d71566049c62947d18c3a187c43487d1024e202a4a3c94723f6254a7a5c51d254d1dd600d87749e6316b41314f27a41200c26acc4551ab10e2624683888e230d5414f87109e4718fc790c14709753c762928dc89dbf041c0d6915e8d9f) (ReplayFast.packedGroup 6 0x1fd628d87f498230ba48a04c05980a30542938c108d531aa490848f791ee09920f4c1b303d14d860f581d2a6bf01640dc8a0ea6bb01441c1842507514b5622592d4a1a7072469a4f0b8a0a434a68fc3c91a3d3a0e3048e82969b2d341ea83cd078e3c2a5a6cb4d20a94b3628c86730ac93ef633a92cc96132c2478a4eeb9f7a05ac775535b8b5a44029acc52726ad369e31b8da6a6af077473453558742128a9a9c5af0b8d2d56316833724822d543375351a3a605529a7c51923a64b9e97384a0a69b075c712534b84860c5a9a4c63521f54d1e2f4835ca68b1464885534383060cdc8ad45c58b5217129a0c12703454cfe655818313fd331e2e18cc6a2f7113c23b4eb78dda31768e8809698a72f1409389b6928b317426f894497eb158c2978a318576175248dc91b099e28c248dc91b09a6137c5fa491b9232131448d4bf99d6e45ec5fc893109a2314a8fbc08523ed4cf616e82f486473ffc1919002a677097499cc2bd048d4b3619682f90f83182c87d404180820e3c96680948bdb15c42f687c10b714cde971861325794cd66ae8596a43b0cdc90e52f7a5ee2fea999c2d506e94cc60d681e2a65f059c3c0532d82ce1d9a945c16525154a3e07f928ea2b74484893c7ab15571c743b89126943306440cb81cb0a11110e221915a91d7030c50c48c391862aac08f812711d52aae49a811d15554cae07980a689d311142a984ab077200cc27440b38e861a4c1dc80b300d14ca619a833d175936f66de8392a64f112c20b53258882154c29946b782121ada991c3cb26431a949414811810e204298fc0bf018e07fa98ec23b23493ca67948316a147428c25d515f8a32128430b84890916457a8e1c61f240e470c30c51258c76090c89281471ce3185c25d4aef95b62bba2d2c5a51ce14c6e03d85ad04cd4c662fd860510c909ee017827704f60aec72853178ca2199a883d0ff220e406a98ac3a31c614c4e19682fea62319742194ec184863b0297cc65f0cca4be2987c04b02e94c36822902506463f2a985c623194538ee0f9856692f7047c090897a92f325e44e5811d154925e608f812112f1316e71d8c5b09be139462950ef811e018c15f90ee9aab023c2288d5498b738ec62d8c868407119c1014c5b9c76136462d519f8b6e3b8e2dc8a4e925724ac4a889370982250a759ceb31e9e05a47714eb382c6057476a492b9256467c498492b89ae3aca492c925124e135c49553098c12185c18d4591876a1642983c5770b610d5e1518356a60b040c85e52538c3e494a909d21306994c0e1ce8ecea5fb07442a552e38822158a6aec6150c0e0c62483c2c11ab923c6478890706760cf447c471183421c420bec107060a05f28a8c32d223511c62e685d508a6158a099c13322a211c293fc44b24fd4a4601c806b0d221bd4691527f87da4b5292dc4730a3611da901c10324053b662d98ed884630c14118524d9d0e101a3ddc4390f75492e21b845ea4070ad490151fb81ca05ac034514584b645128eec2a704d9002e00583b88f6f0f143db4d7d8b0a0f5c6be83bea31f03a469b5169839a05528adc37b08053ca612781d29e2706bc14f86d69a530e1c6944c6d839e053a1abc08506ad2e7e07782ab07a2004a5a9c42122b52d0e6539268967f31b48c7916909ce138449848bf917222fc26b88c495e7137c2728c668edb1bec3b64ae39e262f7a512cbbf066e2dd250fcb53173e0cd459f4a1396762f8419a8b9a9423282c57a833d16a1282e19d833715c128265a9833b066e2b8a48ac9151416284c19e8a24922b28245088335143d241e4788907122923de2e7826691e323c447b4a4b9e522d0a519caf3067a2d3a501cbc3136a049c54849639466292a467cf2d1271232646488cf12d604844b148cf823a047c50148c9919e22bc09388c8a38b1bec7b151b386aa1bec7b94d1f86f2347a8c4c1072311439604290e4a35b014c1d64da581ba36923eac0510c3a1f528cbce8708051f561c187d4a2570e0c1d549d19a56002c4bfc011077123ce0f685689187230c4e8812112fd23c647888f29e5b3cb4895898295bf0cdc19d8ade8593152416480d8979312641e3891895af0cec56b4b8196322de419a8bc496432e0459083351791457e8d582fc9e1b0f441e28f0ca29b006c01783aaa26707748914f5b890a44ca44fc24304c9226e44f8f5b0b46226a734ce691aed0b2632980cb018e023c04582c8a1cb0a948c4489f900a227a2cac60b0c2a1652858c83f0a6d427616e91969f6318e422e4811887e20426e5c0c9017e0b5a3a7cdcb0e9d3d6e7ad88a29d17182c7454f618a26143a7adcf5b0fda227a7adc5a108b93ae6047808d0ac53ac62d08ea68f9f02240468131065e1f3a5c6c32f17193a9e121859b0c2a0c62176c02f005a0bb2426c14102e90a56196884c80430a5414b80210ead26c6016849316d64b8c284453b936e358c4d84409881214ec2844e97866e471471242df85be04641794e85866e49b47124e6f8bfe17ec30d85b104a2167a3e8cd030fa23ae26d9c2811a1936be16085b89a8b114c3a646efa4961bba5bfc0f91aa121f6869842c901f167c2d8480b8bfe17ec87247d187a23a7a3b4c1c319c50b0e8b98596826f041c09b42338c52477487f4033a2ca1da2003c03325050006000861d0c3e21b2002c6610cb64bfc06c40018002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ea2b8c183222510167cd8bf48643197c332856508ca15042028f9b0cbe19942b2846517ea311a152c65f1d422f3c26d8ba91dd22ec2031c54106620cbc32f851f00c60a944868bbb09be13745e7919317510a9632f82a516922a1c4d38909030604747508bc309ce310c5d381d50fea2eba152c65f054a22d426e8c2f23262692152c65f054a0c8447c84df09ba2d5c1a0d19316890c8623e818309f21dcc35790f30f5e0c844e484df24aa2372190d25511ba137454183410b3a2a3a152c47d1e5a2d6454981830e4d018e197865f00c6366c1528bc517d2136c5d6846717710a96197865f1b36018c2a082a5179e2eec26d8ba908ce2ec2152c2a5028e18fc190847b09750c8619083310cbe366c28f832f136e2f0c54389a70c460b740c184f90ee61ddc35786e70d861ebc2b8832b1b9209a42e085b9178126de32f8d9b136e018a544c9b509b626924dbc32f136e2a2426d8bde95130cbc5d549b7865e119c5da43218cbe366c197806316ae2d2426d8b4508ce2d1a152c5410a3e0cc419783211d420a923b7c18308fa1c9e8be867a85eb060c23e876e854b0cc419782f5135e1c9c57882a515d91c9e19e8727178644e45dd47278c5e0cf41528a890cde049c6f142f586620cbc4cb8ad51692444c384909b2052443a152c47d030613e43b9877721e61acc3618c29065649a416e812717420a9439382f486432bf44db8b5915262f445e28c5308fa060c27c8ecd0ee5018e28f854106620cbc332865f0ade0754866865f065e018c1a486650ade07542a0833106423a8457d476f8ede4b9257dcb57136a2a445e78bc315f6060c9a08b9d24190c8628f8331065e0c8490787a70f3219fc8fa870b22260cf47e78a60a2272b549358a7286430cbc19885410a3e0c844cb8a731692049c2f28f808643456c1909112a2b71d2c2f29040864347d419e832114c1444e8898a892273060c8ad5113a2421eac38e92690642060c5dd50cd936e2d645498bd118a62de60c18c429093027c1cf82028643049c33d8fc10e12426c2ec8dc880c7197c197853f00c619942b781f30a7a0c845bd80d91aaa10bc4244321828e033e31f8b7880c7051c31f8063019e12ec1a6861706412de625d9309057a3a0a52fc12716ed261652f8985024e2b62540ca811346049c5bc4b1994e226540938b18a10b20845c0467f8e9619fa814c32f14213bae0a38348930f088c1148030842f03ac165821703cd1d2e3a589b7067a261a497c979125e049c4724da19b4244bc46d4da1823a047c53c48419082106a6b8c4370319339e1e1806a9887068c36a86d121e643e48894c318c7e35c220dc877083521060e084b6864b0754842418581d60c9c192818504122102617c9a7136a137c45a4937926e4bec08f811d155924de49b88c5024e23b2614ca73241a29825b6d0f313912d966e0923d26c52d86199831a8be317c491249c9940619ec548498fa02e1bac8144925866a4b923a5c337066a2652315c9a509aa26b22dac1dd1c4915063158b6d2596339c29c851f0c5633d42468331065e263c2a089c90b6a24940a3882722721d2c5b08baf09ae2eca5b0c5a10c861e5c84d8dc118611d2e5b084d716c916d626f8c288a83263c5b683c319ce150429c862b0c7e33d424684f1065e19946238c2f0e9611d46b480f701fa310c2b681471b5624a41fd8415075a014c14885b521ce3bac7c28fe71eb63bf2621c63f097530be67a8b6d131e311c3328c2f0ada36ac86683f5082a0eb2617c62b0c7e36824c7cce70a7218ac31f8cf5091a4d944c792bc96db18ac31f848d1e42339c29c8cf50cbe366c59f4aa183ba3a5a4e4c9c9185e2a840938b6c9863310c26b8c309a0f289463a4ce78c5612343328d070ada339a913c4490d5143d687a934097472de426b8ba2a25f44bc4cd8121116544be093811d11f543c628f812f1049329e0ee93470ab118ae67a8331065e199432f862a931f15b425d462ba1e2263c58689c5176a2a7c6158127225e18ac61e81d5244d263e653898f08222b3459b8b9713e231c4093909d225e07549138cae931f1234284850f15f2147c0bd927314da2c544c78ae124f22cb2939cd770f561c2c38e920d14fa267e5ba926b133d329e2468bbf135e2f745a88af5151a049c95e817b194e4832878cc4b17c2123463a89f517362b4459d8cc3024e4af4862817b0e12478c9394c4f972e2f749208cc298833de47ed81591f3d2ede3328cd296db2a844e48b6d176e31048788c4ea6df0aa41528ffea6db182c25d5277a4ee37029b5c77d03fd4da60cd8e24a6cf26bc0938bbea1e3077484e4a13a1e231d2508ca1114254d966578cc109ae31c293cd363024e49e43905363866e49a29a2cb75171e135c5cc5155a5ca0c940f491551bf53e5619e8f949433286428741138226065a945c33d221d3d6e0d5928a84630aa41184f0d879e3c324d8c61d1eb5202e2d6880a881b10344d8531983ea05e2910c6132441000e0da8002a603040c8bd52ed8cee4d1271dc46d1c754ba628d93188f6f10e43db51af8a3a46ba204c51308114a269769300a50f03749744edb806a3b6a100c16d0401469e31d91a6875f112c1d74da988a636a2905c15d25114506255928684f3066c13c414581ee051260ac519094d1cd6083873498030bac905474180321d0248dc91b1801) (ReplayFast.packedGroup 6 0x147c38e85690e5e407a0edc3350a9e17dc38e92e503b625f2146c453082d076e17086291322060c0cd89791d2e39a49138d9c824b208419a865f0cca0d24254893725f244f40ed8ad31582260440a8aad0c5e04940c182f50932483428f852d0a563f34361871d0aca15a40a287b10e5e0754792919906ba0384150818c83b7076c63c812713fd076e49b8157066a0b8431781db1c4a3a14734872f0e5a0a3438e909b13c6425c27982690bda27ea0edc33505c2153c0ea85690a3e35dc6ba88250f5603ac0d6925d0e3a465497286df051a078a066c11b00c6061419a82e10cbe19940018ea10a8212a419881db019a0bcc384870b21361c4c8f1872f212e4b9474a933f0c5e42748cc8d7719aa490422482a702c22c12066cad3158226040c1920d0e421b0c35587b1019a0c946bb41db8236018c0c285410cbe199475084a906620e0427c857109ee07540ed8d9d0a3e04bc25b44f78c520cd417084a90ad2147c6e081db104a05842d184f68bef199432f872f0f560d6c1928dc08ae30cd44c18ac303064b9438e872f0e1913e631483351866190c0ea87990f2e15a438e909b0a3e4b946e0898303062b0a27bc2e10f561eb438e86d90612455418543818c520cd4170872305e6447c384870b0e26478c3978ac706b605842d19154830b0cbc0018a1103090c9e3d385d9064d06161978003069206147bc4327a5621e6a0c2c0631d42046c198882115020cec3178327030a19b41a587b10d8a179c8e441858676061428f8d750bc21e9a193ca7f14be26820c2c6650cbe15a40ea81298bb230ca08dc0630662000c19785411d42046c573865f0cca2ba431181290ad207540c283271da60a1a193c54100060cbc19880631d42046c5058ae8830b1ec450587248253018c1988003065e1504750811b15ce2ba428f90290f4e44843d886c50e19046e32f866509f20cdc193851f0252046c93b89931652060c2b8936282370cdc094854f1042046a094ca6912e244e4537411b8236049c3698b1703362d9208dc2dd066e262c3e287c3132626243118dc109be11f408d81290f561eb43d886e70e161c743b886c505e213dc712924107020612193c3370cbe19942b481d5064e20842fb86d313260a1c31185d91d2d1b4e0938b110ce3060c74245f79042197c5378a6709b6298c7748a64864f0cdc84e8a6912e229bc0c191230c461b4484d90f923c619b41938ceb0b8217dc1348acd09fa0ffc29b44f996562654538867103060b7433d87090e1e43e48f186ab064e068c0ea85690a3e13e423e90848ce3208458c45f185c21c2c38e82f325ca060c41082828ae31c8436186af0f62424427c44658a7e47a2067c63f09764c24067834c88370224148428d8306318c0938ac0850f0d6c917920e850731940938ac280070cbc00192f908ca000c0a3863f1ce1076e19b909d06b61cbc39686d321364484066cac122462602001c00300c61504198832f0cca197c0c0882103b60a0c066851f050e231c4ea84df13fd0a1e143894b12721dbc477428783ae0a1c26f8cab080a2b4a143caaf16f23192141c33104df3cb446789d5023a2aba0edc33100c6000c0c0882103b624dc137851f066e44843d886c52482179c3d3426f865e199432f80cc83b7000c0318331065e15040c088210cca197c0ed851f019b15a420d814b0199076e19b828703b60a0c26f826f12ed076e560898111da075c0ed4287866e19ec384870b21361cbc33885dd24810a0e458913911c909be19b81d703b62b0493a912083b70cdc0c191230da2426c8f185f08303197c6cd40038cbe366c4218002822f18543098149022d000e332865f000614fc0a58569019b4ab43b440039042197c332832f0ae2106c2a0913d00c60cc4331865910ee36847aa808300063b5402b80cd0ade3e0471b80e90efa03cc07f8f791e323dcc0da829f006a35c47bf818105063dc413791cb24ae10e47be41819ee60a447dc85e31f0d033602b8083066221dc6d0855f1ec6076c0eb819d11f6241447f8f1909b6060493e8287051a05147bf8f711ed63dec1bd8209008e34c2001c3310a8244f46d08f55065e197c332841b019a14f4393856f01fa036400180491e3206747b140038cca197c2b780fd0126019419880631cba01f4233823f059a3444067825f043a0a0c0018841083a1bec39f874f1ef63dc43828f8690ef22cc4cd84df1341000e43b8fb31fae3f648e280031e5d21de1aa91b31c8e44bc4b948419fb63de43ec912f02ce22c2393c6650cc6196407c8e368ae318fc19792f9028e39c4232cca5234a0af41a64321865e26ba031c82100c50a96985911e80c73a8419782a5169215045dd89a703060cc454380630cca197c2b28bc306422e9c273890925f244f425b81471dd63f0c7aa91f518a50c862338bae854b018c332865f0ad20cbc4208ea1065e0cc42a08063054a199432f856903aa0c84544846516ae2a4450191230daa43cc92a446589b62d1454184058306049c87a4321865e0cc42a080630cca197c2b481d51a9e21dc2b28ee908ca12dc0a38141061e05b4037857106423f4424784048a77172c5934405859a261c98d43218cbe19942b2832f08ca0cc42a082a5064210141ff854707120fec25a85a10c4214ec321457195f62fa229dc47d0f321e5c3858771213613f42b889970e96)) (q (ReplayFast.packedGroup 6 0x420a399d267262632a430b84a30942147417387330c3a4a6429686150c16184430b87698e96311a3b1c24d101d1d2e29785630576079239fcddf1e1a3c42399c2e519511cb6396819f033a3da2396cf1903363cd2393c9df13ae14a44f6472593f22c2a216cab1085a2af2391c7231e7e03bc79c472381c2038c81847158cbe15a2006c003052d002e4e8800d00151c3604080871e55125629784948e0b060c8cd460f8c7e12ec6ea860f0c2e1b9a37dd09909491b9e7c58f268dab316c49546d3893213a21c9c499008a0e4a356cf9f06aa3e72346c4ab1f45125615b829289271254249467f904e123c7d74493892600c2315c1c303fd17de0dc90e48be315bc0e285648bdf14ec5fa457188562d8a2acc3b50e9d0d0613c91830681150620f85b88a5b0cc422c413983720c1409c82308a57023474845238072223227cc4ad03d113de06e801289e72c0459783b5163912e606080d508ed126e33f874b134510b6564852915650eb689f8cb2872314942908c0e870301341d6435f86264ce21aec48d09710d6e15c8dae868300dc072816500cd0c960818476864312a47f68c1b099a2482185ccc719950b868648d6285073fb44a18c0d09c6321a10fc4ab095a3eb20cac42f1c7e10b20c0c2750afe48aa08dc411164d0336175819480c709d42bf821a8007060403189f30006018c2a0818105c20c2c08d8b910cca033464c8183024e4954384870f23c61aac10f411b8a8206040318ca10302018c08d81831731046e185811b024e125c17081dd00c615040c093410daa1b44879876321f20c846d88ba305064cf2190d2551715046e17081dd00c615040c08bb718c62ddc0c1806303020b845bb811b06150b8618580630006150419786650cbe0b845a78bcb135a2f5c0c185fd177a4954093847d0e121c3c87c86ab0d5a2e1c5d0849b07fe02441c6843117650b862a0832f179a0cbc0318bdf05c2197c2fe832f177d0b86001832f0616197c26a82e10c6e14441a083210b5e18aa190c183080a49542a991a10e110b8624b806300061504198832f16ae26d40c182e122222db43b9430b83020cc40318ace8613072c89e42e1a3ce2fa2141c47d22222e1c24d84d50a46011c1c8421fa6c63b1465c411b9d0a31e2066ccd318d5018e10f806302360b7406680030a8219ec38490f923c60a0c27082e11f82447c2f786252616060c19584fd04d20ffc65b883b19690b862d3821e8507000c4f384e1043f19946698063019a046c141867b0e1e1aac10f8541061244cc1704309843e135c4e742e189ae19ec385872f139616d46324283843e0cbc26b8bab177e20e41978bb4843f018c08d80cd000615041978bd313ce324c0c1867b0e12478c9b18cb2830b20e4623412f95ae2d7a031c0030662018c53d84d714f2138453a883914ed018e0018331158a15041988abf030a04bc001854106620cbc066806303ba087c26b8a86843f0cbc19880cd000604bc0c2854100c6087c0ee82831ae6298419e8a9285070cbc198812f22722a4a10fc1dd0505018e89186b30d561e1c39984d700c6087c54342838a4a2a4a10fc4e11509018e2da835b06be0cd4031851f043d018e031871914e1087e2f48558830b04bc001854106620cbc066818511b6239447388dd03063b1435587330b6a23ba0c2c331000606142728a7a830b04bc001854106620cbc06684e515162af40eb91230d561ccc7128ac8825f0cc44be40cd819a000c3208331176e04bc54e40cd843e0cc4001812f176e03340c284e511c1087e1988003025e2edc06681850c82386a0c2caa712f6239a066d2470199018e557833700c644e2066c12f019a0cc45db8a670006135c535412f825e0cbc0c2849726cd06165db832f177e04be0c280cd0cca334c0938b15030a04bc3328cd3248e21ba0edc337050d06163328cd3025e03340c284d709ca262492388b8830b000c3328cd3025e03344c689cd248e3b2a097c665025e334c08d80cd0c82000c2a08aff028e076c67d84db18be27340c1821f0fca061210fc66519a6000c08d8641066e309a0edc6410006199466985410236135c27089bb17ee07740c18e85184d0616936835a825f1904001866519a62cfa08dc66519a604ba066c11b019a125c097c0030c824d1208dc665019a046c669899a823719941978331019a046c31480030a82334c5b98b7103ba04bc32180cd066206142928a80830b19941978331019a046c2f285590f0e1b142f3835e825f0334001832f0662199408d8b7303ba1e7c362882f1501046e4cb8a73024e334c5a440cd86620cbc066811b0642049c546411b819a19941978cd3177d033619a82e10c52000c25483310cca334c092871d212e4b9406682e10c520cd4092871d25ca425c3208167033622fc097830b0d1a1b643cf8731023504be0ea870b025e49740b886bf0c9e01ec54e90ff0253010c104821e824b0cd4314872f0f32046e1ac85e70c8503361ad8d9d0e6205740f486d90d7e0c248e582a3041609b2031caa70a4a2a92001c54106620cbc03180031d42046c0c280cd024a076c19a86650cbe04a40ea85690a3e0c9a094c629066a04a474b41db824a27d4254882103b618a419a85f105061c54397879903062b1c1ac8643220a08bc16285a1043a097a0edc3350cca197c0ed898315862abc0c182f525ca) (q (ReplayFast.packedGroup 6 0x19dc0fa87f4951702f41fe863b15160e02557d1491526311c41c8aa7954e32ba556c32f05a21fe2553c4cb19152a9631d889b0b42468c11e8397073e00c40a0867e95472a8c8a49303188d2a8e8a48a9308ce311a549c64126c92a46018839900bd2a3e84783ac95170e144d54a89970a14845be4a1f883e0a3a1a0c4f5068128265048a1e93a343dc4e849f995e627e2543c3a10732237a25fc1d1097d2a1630b82e713552a0e03d817902ea07040ff42f985ca0be24ffc9ff051d2a06079829294ff19040924a7b99461484647469f8c4619b2249c69f06a1063e249818f16d529e626784db18a929de0618241239d29d627384db126529ce09f89e3049605d2538c0c505ad29be04e842e94d7044418d4a0b8922282a534c4930a11299e06180d708e92996692917a94c70da42b54a6183da05ba52fc34502860c5a505c63f2469280e96381d703ba253a4ffd0ed0525264606280d503fd25064c88f5f18a924d64a08c5709a624d24a0c4df098a25024fdc9d5032927e64a684d7126527b6289866693af28d426b8a48875b0eb46494219843214da4eac0c123211c9e08e872693a346c4633495b8a3a12844aac51d110a0e8c25349458a96072c28748e3981213145fd48e191c623842698aa291c7131426f88e28e932514307c4c509a624e20f0c1d101b10246048864103c2169430789d10b46255426f8c6e8c1f07840488641248e16920f0c09103c21d2489288210b4e4bda130c1490c1d0786048863f1136168412191a9221a3b0411e857724723e6c018920500ea0ad41fd805304c102462d18091197e168c0488c8913de19042d2874903c2256c269895492b7226c2d081f500f605dc0a1895b116244024adc343059e14e20f0c5a317b6078464e852926862e523c7c3a10813221470e41e18c8216942d184c518de341487341a783ee0b540e940918b4e1d243c7840913b230244ea8b7d22a224fc55a811d09be19ec62a870f19ea1aac63d818303c2069c61a80910405102620489fb13da256c26989491202060c4eb495b89a6256a4f6c4d31181264626984c51265174e63a84df12b510263c785a70e9227546128b5d0812304c4c889d688131d244ea863d048616849108bef0b323a9c20482c10ba527560fa8cd88f1f169c3c789d918122f1c64789f9127e075c4ea8ab5023a42745be478f8b4e1e3c61289c1175627b4609852926862d724f6c5a7098a33d45fd49d78bb235323c7c74913fe1e3c4eb84d3121d275e4ff87490f1e134c4ad894913ae24023c7d1a9048618f444d85a100f6278c44f826312ee27b416b878f1c7527b631e89ec93ff27e44fdc4c519ea134c49949d5848618f4171831d13aa07341a682c11d8127e68d482430c7a226c2d0807b113e098c4f1897702f242d44f6c2b3056a4cd24f1c2eb2465277e90d8d152481275e29485e716a9275631e8eb093a320e487349c98bc20d623a4c749139232ea3a4c9c90b4e30844e889c9048616848868ec11aba1a7c3a449d19392169c61089c90b4232bc4e884e512ad274603d9229113d27366008b12939708ac66449c98c8227244e885a49393272c4e6864113a227224e5c5a1139a168c4e584d718dd27462d089ca939b16842d18cad1397090c2bb916a9393439c41c85a309963222495c48f125526de0fb9332935b219460b49a78bce17648a9415982b23b7a345c34b0bba1a2a4d2c33d248614940c1912683c3068c0f081a68a7307d40e9435d8a720d724d1c51b0add268660285250a52301a092c1251845265619e909b23c6443c28f92e502f63992092cb5d160630944ca89c1024a263419e861d2272149460b8a291842266e28c865110c904965818c2516ba26545d58cf51322483438e8124932b308c5ae899513351fe633b87f8933730943118b03153639cc7ca85d91f81265e33b8539221526562968a289327146c9294991a166304a2e4c5c90b96036227ec5a5208904be0978aeb025e4ca45a2412f825e0cd456b8b06834b069427e498d99ea304a4c5c8850941261e61190a7182d260e0618adc85a70b3416980d89303030c85d497b81d21ed24bcc1c102a522de06280d503f114d61b985348df7143445b45d785aa175a02fc05f0df514ae02f852a8c1f017c307449380be124a373c05f0dcd19fe02f867e92ef017c4c3497380be434a4b8c05f22bd252e02f8d548af3017c2bc492b80be3982490c05f2385243602f912c920f017c694490580be4a62481c05f240523fe02f8906800b017c00248f980be4582164c05f0591175e02f85d691df017c78b48ed80be4aba473c05f1ab1239602f921491bf017c90348dd80be46fa46dc05f23e111a602f8468919f017c8d5485f80be217a3abc05f0ead231e02f8d34917f017c6af48b580be2dea34ec05f0d39222602f88889167017c48140b780be02da35ec05f0d79036602f80d89163017c850403180be00c2442c05f21311436093811f11bd045608a850c90ef15dc91f486f83ae1012421c0511109210620892e30a6e15dc3d0483b8c320dce02f83728643017c8e6428386420a0a099c0e7026513de15584f6905f0cb43dec67703ea0dba030c51b199d017e933806100be3acc3de48158c2e4db23f2c43907711f16278818a8f87185c2524787a10640642c4907a815f02bc03447739b8a184c64d476f8616) (ReplayFast.packedGroup 6 0xbea030c0a9044e0cb417d93130a920d9412b867707c6018427b43e39d42049441083e3074a146c2b5853f1a25152630586170cee0cb4417836f03de0f7425d44f79bea344a113c0090152363c1134493900a16f2113d1510fee124c39980a9065a2af4476840d0b62089c47b80d301ae1522113cabd065a4c4c11382d50ed213dc52747698b622e422a4c5490ed1124e4668733065a04949898227044a08ac17d861505ce237c13d89271d161654124824109262994560894289270f8c8958bad0925249e054822704f618ec12b8763124e158c5328493892609ac6928194924f103c52748cd8e661fdc5b24733a2a21cca39fcfa520820c1480547338e66363c05447338e6611bc2d886e917391cce39f832d01522d5c4d8863b0e662a1239fc46f074a1cfa3b4c2fb0c2e182c25a45798c7615e42cf43dda49e053214ac769052a0f2c1ee90748ed341bc77f83d120d91bce73b84dd09ce274a2dec6510aee1bca0cec74f1b720f2c3c88f190b7a06747ac46f38de624ac01845bd9eca0f2c7b345358ca215dc4d84321944e28e426e88d885f300b41d5421b843614ac2cf42959e020f1478141fb910a128a054c2f90e660cb40548b6b017e0b5407c832106ea054632e84a081532abc17c832d015207ec2de815115ba1da414a89bd21d2099c3fb82e511be049490f82cf05aa0e6c29a47698ed245443fb476981520cb417c8151044a249c4668add0b7a2abc39988ed0afa45443b48a771287354c2b1492795ba023c1c188ec919b07ec17c8aaf0152054416782d522a21fdc1968add11da0e6c016812504fe14d63748df50a690546196815105fd1da61328b7111ee4ce433b89428b7b089c56a41fb8b7a02a6557865105f20cb430f80a915ba2ca498381fb052a26f487487f70c2e182c1728b6511ca16c43b482d1164e0c962c9825c83f70be455780a916524c1c1968add0ca2187c11391510fee23b4190838305f6182c3a5416388b6249a054c2f9015205444de90e90fee185c0928b651a1211bc5a6415185f2089c8a887f706422d94684846f174d02a67de82f9065a2abc7a588010cea1ccc113822b044a093412b9151026202a44428b8b02a233bc68490fb03f6437486885d5064a0e4446681631df52e8e5d18eee8e7f2d3409242838e7e0a0a4a1c1fb03a51cfe7f6894285f30cb417f82f904b21cfc2de891a96df31fc662473f8e7e0be2560c08f081e23b239fc32d04aa1fe439f8aba89ef11dc065844f1ca223b217ccbaf065a2b0427b89bd05f2099c5b785b089ef2abc1158225044e2ecc7018a2882c72edc0b18fa31e3e13dc7d54bb782c63e625d9c3a507560e0c728857d172a158a560cac11002246a5d7c32d05fe2b045d7891a97632ec42c3858920b52ec6803858520212ebe12b85bc96df19d44008b6e975b23942b14ac1865a2b040bc453588e6113c48680cb0a692ea60749296958307ac5604ba7969a28a25d1d00707a2402a5ceca7f17e511c623885b8972b0aec13b4b918dd2049229bc5b90a6e023c1b94b8b865a19d41ba4b7b884e0e92560d11b15812de606e80e51e5d2dde8218fa7060a403239fc73f0b792b06928817493432b041b741fb8186034c0fd44938582124a1c8c9a1180a0e4460e4b73806e00d478c4325864a2d325b8c26526720db25b7d33b06d91cfe12c8fbc87d311342b443e387c61cfc1f483db1de52db66468ca10a5233125b5cd5105fd26de33b89b692872dac27184c912852dae4a884d1190d2d9628e832109412d7e5af8ef9079a3bd25afc3d51bfd2d661038eb71b112d5e30a82fa85eb27cc5cc8b3905ea3282192c3251e9a0dd25aac0d723c12d3e6da906096932abc5664b47820211d25a2d05b202216248354b2b9656302c5ff84c118312cae5958ee509863212595cc5918d12ca619690fd0c160bea1f1d0631df20f8c826435d8c7e051c1ae4b1996322efa58ec4e7099e24fa58cc4c5178d2c5e9b193690cf52b9e5738b3696230cf46b14ae78c5212445734a7998ea131464748e394f2238a583c335124a066c6194a219172131445d497583b2288237dc41f04b9143628686fb12e90ac6158824690532764414893e95d32ba485f8ec717a52c162d6910c9603037476847bb81da1eea206c51708191c36041870c891312248d74aff80ba46720bec05b02f9204602e881095fb111c6be4afb836e4aa239ac0370e692bce01d932295e306c499246b782d21ada576c0eb1e2524d649a8c7695d7450c97840138556004a326c0870c992ba64d788c103be279a47ec11d12ad05460a882e7195123ee47d84c509be23f247dc8fb09a62dba04ec09d1d492b9e32187970f3e426c3628c4f0bba28443368cc2935718ec24289aa9273185c2458489119e0bf2490c4db09ce24e21cbc397073e248256ec22b05fd2b5e30b91af262a237a190c32d0c2e122c2448320950733642d68a830202440256ac2d104cd2b4e8dc91ba959301ec5604ac38512345a560cf15039a05da248caaf09212af61159312955f14b45274491959a2abc8a4849115471464253839d188d12462488cba951719dc918449181222af44368aaf1546452444d85a112820fd41fe863b15160e5c0268079047a00c42488fd10a3e14f429f80d9048216642e090c50ba645b43844abd8b4245245519100956731c42628c8a9563)))) (q (q (ReplayFast.packedGroup 6 0xcb422c8cd902ea4c7c4c0814106e602a222cc2ff0662199409e8962833b0bfc198832d033904f609e84a5044a08ac5b544338afe1da2157c2ff0662293c03882ff0662199430f84a7055e089411582f709260f3c03d86d4879f127c03842af900a16b417e83fb00ea237c577859484ef0abc16b407185fe01c41988a28833b0bf430a82e512c101c617f8331149e067417f84fd05ee08ac038832d06920cc432c865f0c3e10cc1e789152182096413b8558879f0d2448a85b10b4a0f3a219c7a308660e920cec2ff00e2067432f832d0de611643c5c7e91c3911662e68ae706921162379c2ff09fa1994112822b16d612822c9c8e5219513f617f84fd05fa197c3e04559a0da0f5477f4541a4023c5227ec071065a0d2454280710b6201c41edc2fd05fe0cc4196861505ca02a406182af137a150412f43cfa0e20f1c83c4071865a01c4573819d16e20bfc1988a5887932b9c4544295a5ae15a209ec7c305f901c60ce8b71065a0bfc1a483310c3e20142bb8125079e01c4112822b05ee0f742de8915145e09ec20588cf07560f6c235891b027a0a5419682ff0662245427e413d8482092c06c813d14c10a5619682ff069206745b8812500e2089419883dd122a160c14a82590b323b644c783c920790a5619682ff069206745b881250662245413bc3e1078e3c02038c3cf065a0bfc0ce8b71024a15dc40283490662199432c865f0c3e0bf430b860b05ca0b9c3a58b8111be1044089807100e6245414a854704ee07b40f985c910ed09de572856a80e310440928577069228440388277048216dc2dc859309fa151c026832515b2289c85a8ad5029a056a27ec349207509de50885770a9e0d2413b935d009a097451382af216a05343ec878a84ef0494508858306920a548098d0d04ee13f2038c12514220d241c682951a1a01c450883490aee201413b85b90ab2246a13bc12504ee23ac3ec86f28ab3172429f8fd089fb1bac81343cf900a25c40cec2ff0662293c5c082ff0ab20bdc11583310cb20cb430f83cf09fa06743d184338756181c13d419d945224541a483db0972471c219885b1696040407e913d033a411c4f785c313e913f617f83310ab208945c083cf0cca200c115832d0cbe12245b588cf122a13f42fe89fb0a860d24547904293f7104464d818f0edf488c4fd43cf85ee08ac11283310cbe187c9a484930aee2e542088abb0a860cb40928665100608ac11283490662017c2108915151e1dbc83e907704b20f3c8404a8f951e294a1edcb2107b515662ac8aae936326447a6455985fa0b9430a82ff0cca2e044018331065a237c59f855912c3258405485b9055e26c22acc2ff06622e04332880305fa237c59f8ad70c2a0b94196865f2692156259fcd0d009a01c42194559967e05e44c08277216e0c942dc42958822015493e829488b3292c22c44338cca4a94219412f893604bc56d855914111da63b4837289fb0d242d884fc97030bfc1988a2e82c33f9c0b08fa8937b26748b3825e92c32d2c4de495d92ba170c4b049bd933a26f415f825c8f173bc47ed8f9f0f163cea5b8c67326912ca606b90948b0f161c2c2901495bb3dd47c68ed71ede3e245cf8f8e87b72ca456e906d07b641d2594d079165241fa599c5ab1e6509ee13d854892f700e44bd433597262f6419a8b3296af2fd406b80a88f531ea41fc4b4b818603142ea4aef87ea113c5774b2184b20a5256dcadb16412bbe23a8a6700f2127c2ea4adb95de0cf456d8b4a961349949538ec887bf0f7c5849089079a421a584c3d9078e422a4e7cb7518ce273c63a8c61134a2c5256ccf0720fe0f4483c421f843e410a3b7cf0520ee0f4483e4325864a099a22cc5b10b4a1dba17fc45905fd2b065c091f5066e0cec56c42ff85fe293a2e2c07b0b5e17149598b711e2a2c2408083fc8563099c158826285ff28bc56082fe8ed302340648768958308ac1128ac116ae2e562b18b950a5d28668498bf2882b197487d44138912145420a8a1908263a7225fc4bf19892e761018a2e972323ac85a825d04ce16b41234b8b83b2075c5eb4b7181a6289c47b4ae991e20d240fe8ae896d7184c75c888495d32ba47ed4b6595ce29624a8c95103ba244a594c3c520e12b761e783c920dd2b562d38958957b146c69f49ed8ca627b2542c5cd14f72b9c525830b208d29c606b8a7091db03ec14b48df91be09ec4764a7792b2429c4a64a658afa02a220ac02d0a2a105450c4a2781a6030416b4911940624424dec2d71d1126c62db825c9287235451a84d9149123b630a854911bd1fde5568a2e865b14b41968a4e8b2b16b42ca44bf8b4632fa196c32d22361fdc19682ff0a5a2af447684bf158228ba495c1bb1f91249e45883fc919b158c527482f87ea09641fb47ff9d721b9a3b4c57d0a6e084c2ea47338c0e0182308c5af0ffd1526207856289ef137c4a944bf8afa14bc2b182bb12850f8e75d850a87bb15dc29d894282bf3bf47f3815f1f510eb61d6908f14f504c61cc83fa815309dc238406188e2293a025c04b00c20cb44db8b6b0ff2095417f404ba2a214b4030931304960954025813101520cb412c822505f6185c305861511be469c1ee85db16aa1d3477143dd83a6430c25d4227857a1a8c25f835080c30cb4030861105f501868a882270cee02a419680610ff20dd40f783dd102a) (ReplayFast.packedGroup 6 0x83c3b24335866a14ba3b9cefd0b2a3d0a27bc4f71c5106de107825c836706cc4958f92836706cc0db8fa68e2b23fc42f85b88a7741e42c5901685cf0b9c6e286c30b82233a157d01b055e35da234c51f0ee510362bb85170e2a1044206853b164e4b8c13a8031031e17242348a6e8f2305ec95e46fb80f60b44197828f26361bea38ac09f073e216a108cf1d0e2a20c2098c61d090a04c4426863b04224d5401841db989623e40488791176a271446f8c3d03ba076c5b348f98f222ed44e288df187a2c3462584d718564d5c2928cf51871237e0378a9f18961e445da89c511be2c34048920f11a22d9a46fc8f90676049c46f8c2b186a33d461c85292336066c73448f9934e37c246fc127104230aa468c7990f3e1c2c38e86c5162d233e3d8901a8fef15dc47c47c184d245e23c8c7910b42233a17bc09105ed1e4662587910fee1f02467ca2f065e0b4487148cd848623323c8c7f70f21233603d8f30918b2c2c5b183f6917b01ec45e47f78fee231451747f78fee1f8e3f18928918b1da462348bd81fa11ca0c7c019031d15262be8548908719dc531474b8ca21d2a3afc06f0ebd05f6021817c831f031c0c7483b86a6280a3ffc71d0f111f8e26f8c2a8f87255c26f8c708f83483c3cc8771187a1f0427289288f8330f44e28b6719ea30e44d29245161a35cc61a4791987a135c615478f9202137c5ba47698c3a266a3a2c8e514d10fa61f4856e8e2b170493746f3925e22f2377c2b704b91b360a38dd48d5307d432cc14702e5189e0e9816d062d173e0e78e648b8b0fb42b245998cee15a40e981d10a9904562088dc50a2e2fd422a80d5022916563778964842f0a7c1aa82168b03199414b455982f205d4296c1c102a913f6227819489ef135c27b44939242300c26f892288cb19dc4f644598a26142a1fec1bb0d510f3e328883a873b03048c24387870e0e721e4c9d714a10e761088580872f013c561432d916215ba08bccb113e607745ef406f80de045c196911a822f01bc736811714a10d6e05f807c865b197c68d42ff95c63312054c23b047e02a217ecc8d18e6130465842e388b6270a13dc7910fc63c62115c6650e29045e296811682c7058c48b401fa426007a112c37304f600c20efd0691662142a08bc06f022e0b8c4e5911b05fa199411284a70942184c245893911ca0234466411780de0b8c19681170c7a090c88e8aaf063207342bb859f0b960d3208bca4f05fe187c037835b11a20b8c32881df044a08ac3ff86131286119489e811708650bfe03782ff145d0d6e0ef822500de272c1ad84331d72233c13d8a2e86b704fc53981750c0e092c054835b062d077e664806e83af077c0eb42ff85c6187c20882fd044a2e543098607257a326c2b682ff24590e063138c8e866b11545fa42ff95d6210217bc5a316690b9e49282e7212d075e0eb896c85eb0cd456f8a3285cf09a40bd933685cb2e2c17281df13d506760ce898685cb244c5c589b4855f147c2e08772848315dc2dc85b70b2d06762738a76825725444624071809a01f2037c32d05fe0d2419882ef00e20f0c03782af02ae01ec12082e726a605e40ba856d033a2b9c2e6830b14963c247c78fd3006e04240368693229604ac0cf88431e91067617f8071055e0b9c03d81750ada05e40f6866505ca090403783310cbe0674112822b0e8a0e5c05e81410222119c86592bd0aca102c2a642e785fe199403882af00f60b94120832d00de0cc42e28b6505ce08941158915072e05e40ba856d0382050408883e313a22dbc17a89ce85cf0cb417f8331048201c415785c5033a2d92172ccd302f205d40e092e6848301c4157807b065a0bfc19885ad05ca0b9c0bc817503da0c3c493824104ca26742cc42e78cca197c7a842e580e20abc1968a82855f01c41968349055e4d4c1728a8507020b9419682ff0cbe1994038806f055e0b9c198861f05ee08941158397017a197c3328467079e2d2c2f88915069219643fa88eb251e173c56e88d502d23bc21cbc90508662d5a1c0c2e5065a01c4157935306922a14037807107420abc17b822516d6387217bc19d05cb0cb417f865f0cca01c403782af05ce4d4c19886590c3e16b41ce82e507920e0411282f7255618ec1fe890708ce02f21c0d353079216b413182670482289c49342e5855e0e7417f807126a60cc430f880505ca089411582f70b7a4aaa173c07901260f3a172c57705fe2014157839d00e216b4037832d06920cc432c861f05fa185c30582e505ce1b343a5839707060e041338b91144e05341edc15b12510e76038935300de0cb41ed83c907390f6e402839d950e1e3c11282fc855f01c417f865f055e0e7417f833112c50676037807107b60fc40ce439d80de01c417f8331073a28ba037c06f00e20bfc32f82af8b5e4302037c2af00de1734196834914f501be17f833100e201bc22c8a2f0cbe080c3a287f488b30abc037807105fe199432f832d07b606741f9807b00f20f3e2f881f90add0abe17f833100e201bc1e78d0d173904f69708153038215a2037c32d06920abc542807105fe0cb41988665027a01bc686807b122a07f41a484590ada3104574445983fa1f644fc8f79207612644e9406f85fe1994157813d065a01c40ce84590daa33640ba931f132226040378101105d1166157819d0456089403882ff0662)) (q (ReplayFast.packedGroup 6 0x1f042f643618bc23f621abc4370dfd0be601b87b48597461c8b284b1088a25fc71042c5921624f2141c673132508de00c82f8845716c42d280b71dfa41ac7c28fe702ca25720f2c29d046d058e14b8a2e80ab01541418639119a43ec32e84a117f104ce12d8259052d017e28e8a2e80ab017c1418fb100aa0194126825104a62fe40fe81e50b9e04cc0b141e583fa11bc2a181e504560e4477d8f8302ca3f9202ac2831f622fe4126825304761474162891300a90b1611d83a3110a1e12115c54303fa379c70392bf045610b44a389a90e4d08ae5a78efa82c7056c48f405f80be2fe2099c46f1c0e0c046f3815b02c63be48188ff91f4a041c0d6813280bf08ac02f42358baa16e2115ca2f04762552101c3a31d9d07962a1846f02c6251c83041118cbe43ea05bc44f0ba9017e3c28a2e80ab015402f4065840602dc088848b0d4608ac1a1834511620b2c1b282d10c2225a44a0825b058a01e406c8435116201941e18301126e34ec7b68e471f023e1478c8239040e038c1b085830c7a07948a28f7d1ee2222411a835714ba14c47c143618ace24d44448bb0859718443a48353060224dc7b68f731f020a7407782cb0e0647bc70685eb1ed609647c243159ee63db46868f190e520a8e14e830104b23dac11bceb71c19080e11586a30916044433b80b70c220d4c5c6820304b6232418b92191c8634ec7c28237243e00ac608814f18da12fc06a84bd0cd1080e03a8677171a01e405083170c2223fc0a7802b045a097c72e83f10406076c46c89371f023df47bd8c3b1e3108ae05b811109161a8c1158345113e175c21a836106ca0b441a188b10a9e18441e182a30122232476a8f811f0a095c2918f6a854710d41e189371a763db476a8f811ec608e4151815b12b10a8e69d9219062a053c3a08f5503ca3dac04181ab1ee200e4151918e913f122c05b81110d4608ac4368343068a22c47c085e91ee508ae33b8353062e2e3490c889f0456232411bc3011eda3de47aa82371ee108ae33b8b8d062e487c01582e9130e31b41b3822a913f19dc5c6831711fe274a351c48b022202dc11f86a3049e094c47f88b110da1ca67b98f810bd63e12351c6110e521a8c75989590e93024443688fb0e923f044704729928219dc5c686111481122e088848b016d17de81a8ffd0e2e4092245c5191c3a3054304848b074223e45484263a1d6042a088c0b70c22044211cc609113d04465698950821719746c940d1860241148128f850e523f2a05bc0b7136a0344121911502163a0c4f5410b868a053c08889ea81a302dc1a289b5222a0c040858239110e098c16a825b0b4a01f47f38f430032053c7c280d11f51098e11c85f70b6216948e79035169603f483585e320c508e62fb83450602246c2eb85b10b4a10d480782631dfa3f9c02d827f01ca40940428239054647bc8de81ad03563ea490c8fca923716c413245f78cee343c1a183530d4616dc2fb8887049e094c2d28f431fce40944df90351f520a6c02c81ad040917de33b8d0f0d4616c42d2815f11a9042e05b89b5222a07dc1b2810b0b62473a085c9b503ee4454085807d009a305448d410b847602dc4da8365222a16c448d82670a32272c114898a816f26d433b911506022e344e681d306de0b3c332856f0ad21af405b81cf26960c5c794815b0b6216942db8fe71dfa3f2c4df90451f524094072810b0bed27364da81ef139a18f4121934b23ca053a4e6c9b503de069c88a89cd00fa00640a7930913d7387448d49cd936a07bc88a89cd0b62169448d8e5f0a320da24e6c677171a09ac4e6831713a709740a789cf8056006411649cd8476272e2d8891b04ce4ad425349c3a00e111480649bf886a175482c844720d526f62d885a5208a40d48e7906720c63bf414f80e70b6e06f421d8057204a021489b49b5a22a0a0a1a5c0910695266e13785c31185082e02d820a931f331417f87051731261e33b836f03de0c7a105c20b054647da396c72d1f761cb46cc8f5c92e309ec1e3874e92db0cbc1b2896c85c70b8c4df496d950227fa4b2c6750bf9258e329851721190a464bb82908c3329ac30c496188a215aa4a8ccb1191a13344ac45cb8b9621da4a1d2ff01b124e631c9294925f135475e492193ea2b440938c7492032394217411b8b82046a2cfc5770b3d13f6062840b09fa08622e4c5d50432105c0178a6483030ba40c0459f8b92167a0cac0c50816118c0ca438b8aee0e2a466c6390c36227e30986171399173e90c85cf12411ea63c283a90945165e03d806f0c7a090c480889f119a16b452f82d5059e165c11e8ec1256a1ea2495d1f323fd24965a5899c9243145449045978aee165a0c0c2230301248e64d8dc525c64af44ea81cb0a55227e2d6889e9243121c1f149179936104419a45978c7a090c2d685c90b2d2456174931c88f3104423c846117ea184c95e8c9b0396488a3fbc6510fed244e04f805e920318f412189e3235225dc466439b80e60e6a47fc1ef25451b9e1cf83f6881f005c01483ab24750e6e04f83a300a90e2e1cd840f07150dd6168832f136e19dc28d8467171a0dd42b285f1068614f44a588b52195001606c80050a7a214c7cd86170dcd106e046841a91f300ac174823b16251bbe377828e91bf01341d5485b8aee216a467c5770b5a216e2e490da909b4aec8224831845a) (q (ReplayFast.packedGroup 6 0x40040bf9002874f0e0c02683ef074d16fe7b681ab265e402c07286b7200a151c80384f107aa3d6a2b5c1ab1eda04247cc856b1dde039439a86b70d9640140c5859f89e2151a2b5c1d502e63e647b6810906da024c80287670d6a461c2adcedd200d05fe075817e8a7b45048bf8766842f0db410b450d9eda0db40e781c503963e647ea8fbf03364cc21abc4ef21720d5a27ec60b19f1129e01d91fa87eb10941fa4135835a4cc425781350db5122e14c80d88773051479b4135a2ca461c1dc801102690fd6925900882cb09540b24033806613b21eec3d50713001c943436d86da0e221c2c06f00ca054a1b6c36d2016055c04983851faa0f742b084a706da402c1c28fd507ba157c8068157012640141fa83c3200e0de48a087430cae102e1c98f6c87eb0f741c28fd502ae036c03e8f6d003201bc0ae82431f32139c0e0814f1d4224da1eecf6d070a3f540ae90c31f310dd671b8d0c86db0db40ab83891eda01bc4438b0b260621b21b6c36d1f3205747b6436d86da055c1c28fd50382053c0128deb02a6036c037806503f10db679b83851faa07040ab83f51eda00f490b8fbf033e0dd40a6802507ba006425480e308ae036c803805d06da40245ad83c300fa2e8a1b6c3851faa07040ab8f6d007a485c7df819f029a0414015840b200606d44fe836d1ffd102e0e0814d004a0d9459488be87eb0dd47b683851faa07040ab80db1bd237ac64a81f91d4220848a889370122403c12b928f03b50dd680083f5200a055c06d83891c720dd21e2c3c5200d0fd61fa8f3687bb10f421d901111ce40321c2c1671ed90db60408ed92022025415691c082cb17ac80040db82ca402c06d8439200d036e1ee8f37070a3bbc0798fd502ca402c2ab836d01b6102c3c691fa88170e1477780371ed90fd661d900687bb0e14777836d1b4a0e141c4ceef02d23db21c2d00702ca402c07c8fd501e23cdc3dd875923a24b621bac5eb201d0db60b28367a0160d161e69006868740042f1901082cb03f47778165064b0f54803416582ca03f477780f71b4a3cda0b2c0fd1dde04047ea81651ed90c7e49881dd11710c566a48d470ccd0a8e0378aa884ff02443d342438a1a24644dd811d152d08fe245891084570f9c44642258a4a060c55542198842151c67a83a483ef03943b541ef8b9a0afc20f847083c30cdc53e41a78092156c14591c6831311340f040d180de2b4203ac4f10a85005e08484f515f500160378651002e0d0c1a2807501a20194750800505aa45742eb853d03de208443681891162159a002c06f00ea1944068806510423a8400b8345068619dc0d38181065e343c4db81ef10da34ec0c4855d06ea00144628ea883df18fc0f741a780de194403a80d100ca18fc00b8345034e07bc33b801706860d1403a80d100de19440328821034e07dc06c8ea110da062445882190b6e0c5412e42198a7a3e6c23841f781b214f4037863f1d4207bc436818911622204417851b10a60e148d641ef8486167a0d3c06f00ea19440688065002e0d141a18677136e07dc332856f018a18fc750806f11ba22c407e81a703b60974121822a834f198c32885bf034e1d941c4875e834f006400e81911b06172499383dc81a3005c0d3882d002e0d0c06841a78112022c8ae876d0fc101d600b8343155a01d4068c0cb011e023441f821880eb07d45568017068a0d0c33b807501a2042c10c81a70ad611544448077107e17546a98324834f086422780d900ee2d2c1ee832481a301d45568017068a0d0c06889030431034600b83450bae01d40fa8aad0686086422a856680eb07d433b8075021615bc00b8345155a0d0c46e8a2e80eb07d400b834506860b542eb890d08a2159a00bc677034e2e3400b80750f7a07d429c8665059e03442fb81430bae07bc10c890d12c107be48184550ad50346045808d011e226c2b18d5d04a24c343f7407580de1944032808d004a023c063814f245a158a00bc63f002e4c2425d40178d4607bc33b8b8d09fa005c068806f104218fc75081a700ea0db416785d71296102c2298877044a076c49b866914b90896124827f1aba11c20c4c5b10d5101d62b68d830d4607bc33b801701a2069c33286c1047e390c03a90af10a501d60a484fd0d4607bc33b81a7171a208400b80d10cca0d9c360823f063e0ba42b68d831d4215942e5807503120a8c1fa4075844a01d437342a380de0624053882f07ee076c49b8f191eda0a8c7b945cb8cee2e3431f85cb047e13f40d391cf1d4216c2360c94b121a1592354c5a51f091a8e33b8b8d002e03440d3865106de074c3318665059e17dc0a5890d01b2114442145f7862e48b49a580a889fb051c0fa8f2902ed005e03780270cee2e3400b822d1d4220843f581db11450346354863f0cee2e3406886170c0618543a540d1904219dc5c68af90c7e3a840d3835319c60c647ab814b048608fc2db80d90a7a03440e9826b043213f44a180b7265626f42d885a50e4635442fb40d1847e090c750806f04a2093c49385a51f0a4c346d080d08c2307d40858a8a8beb146c2b445eda4ea48722e7c11d03b249221adc01706b514c636286c10d862c5a291c58b088e2c3a25fc05d010e10fc8de44bd853a3832258c4bb096e1234870448b82ae4b1c41d81d917a910d677b842d9df613d4773420f841e01bc11643a38bea) (ReplayFast.packedGroup 6 0x3b42ab86950d0a0fd45b140a5814a02e602e9006814b0294056c3c7200d02ae6c29256814b00f48048087012a400c0d782ad01463bbc05280eb2002096c80780a70e72459468f9006814f00f4804837b0815029601e9009010e06bc156837b1eda126402291bd0e7a0e3a051c05707c2039489a84a6812b00f48048f6d01464014022849906f6025477783e11b7a129a04acf6d0146401424c900d06da036c04a90110f3a222479b808b0f2604247df40959eda028c8028045201a074406d8095089a231c7ff81d5054e0294459808b01123efc3b68f370f661c02052c03d20123ffc8029001014a09647f98d230dfa066422140a5a002178480740a3a01a036c04a80a31dde0294807889b111222cc80885e1200102961f781d101b611344638fff04b2096c7f9900104123db406d873706d63cda051c32501ca3db401b809523f61a4c8e88145167a3cda04ad00d007a40247b6836d01b6402c00580ed0aae3cdc044888920220254777803706ae0f9c8fd90050d221a6c2f180510dea1a1480083f5014a0e5c7ff8ff30412477204ad00d2016002c79b80db01122224808809504b6177c807409580163cdc806900b01b60224444834280173db40d0800a809f25142a140498b6604ea020c4f1253d00f601e8f3700820124027900d1eda036c80384ab0146108c212900b200a1edc6b088688083013c806803d1e6e0ffc77780410172039c805900108460e5c80383d5006712ac7b6836d028a076c802849900664502027cf6d007a3cdc1b6804f084610948059005012a3bbc27786930cae21a48034095809e00f479b8425200a108c805808f1eda37ac80388690e721cf48b2875b250a1edc3dd8f9909523f540e7816d070a433a027c03d1e6e036c0538f6d015640140228451012a3efc0848083007a3cdc06d80ad003a0124027841708323bbc7f984f100ae0f847ad8fd512960a641398fff041209b437c864b06f2401a056c03d1e6e036c05140ab807a16fc79b4095861202ac01e8f3707fe025480580b91eda0db45858425200a3b3c24c83d9137601ec45c40ab807a3cdc1ff8095201602e42a8843b1eda2c2c2129005008a12641ec80ab08be1d6c39e839481570254805803d1e6e0ffc05c8b0b084a40141ec8f6d008a34342a8843b02f60db405680ab01da03bc7ea9001030e0a048ab8f991ffe3fcc256820907fa12040d240b99dde03a40204095807a3cdc1ff80db1bd237ac2118095201a02e42808b0b1cf63bbc02080e701ca40047ea83690516157475640b9807a49f479b40958a0a49f201ecf6d007a02547ea80df034204b4005900d01723efc2828547200a12646c38f9902b2153c6c540b9812a3f54096900d1eda06840058109035615ac0e780b90d724cb419190050dba151c8b787c481731b7c0c5409586da02e4777900707aa4a1c04a85451f7d025605c8eef06da401c1ea92870d26195c1ff8095201a3db428280dd0a8e40141bc839281bb0ffc05c8095201a1414777900707aa114406e900b1b0e43541df8f988173401c05c9005074e402c1e6819e8173401c05c814f1f323db41e381bf033e16ec806414f9eda0db406d81c102da01f400c804d029e40146708bc88173401c7b6836d0786067c1d383f3200a403c24c80b91f3205b41f8900d095645043a18747229619f470984ed1f7e024490b43f18abe430a05cd00706f23db41b684af07e222ac05c92110d7e195c1c943f1893200f46d68742837f482c86c9140833f401c7b6836d2016002c071819f1f7e061c7cc83bf07e240342a881be87e3141422890d4877f0db42a781bf061340342828308837f10e4165929a830f06fc6c390cf218604343678cdc82cb1264499412d9eda00f41b680df036206842a987a4812b3bbc06e8041a0123db4777803706da010480583e70aa210ec033c78d00d1010677780db0896010423a836d0846108479b900507c23692020cf6d1dde00dc1b680670d2245948c3877924163e6402090052282401a020c54f1dde151c278851f011e3db401b836d01b649fc8079007138612ac57e8533202206f420e900280233db401b836d0896402480383d50956001e0038068801f14641d2400b8082002c80582590021002e7f98f6d0016003c80580e3007a061a020ceef06da1c6a005d00b1eda00f41b6834500161bdc777401182ca403a005d00b200e10e40088041068a038c7b6803d06da036c04a86a10d4e46dc35c8685025a117c3dd84970aa213047ea900d077e252c00583f1201e17ac5d882b52001002e0058c088083402c0718f6d007a0db404a86a10d7204b41a28f6d007a402c80480e3012a1a9c342843708be13045ad90068023402c80283c5201640141b68f6d1b2e1a8435c80e309321d9c00880408b7f036c5b1400b99fa3cdc07183450706401c21c8f6d01b6013403e800b02da3f546bc92370f75002e2549007011e0db406d8f99096e37540b9845112960a640058d6703723efc80187151e15151634991d11eda067c58043b79eda49746c286be86473db40cd810906da16fc3b38eef074e40120c5c0db121a112c7b686cb076e062c800875705660c8a0c5cf6d021206ac365818b09e2036c48685c920220db407581e30a9e151c8028f6d0212112c1b687670aa61ad480691650a8a12a48038447115517261b682b50582))))) (q (q (q (ReplayFast.packedGroup 6 0x44803800b1faa00f48048f6d06da01a42a7855f0ac2403400b803302da3bbc1ee83d51e6e4a0c0a28747200a19f4699403380163f540e0803d20123db41b680db03f2054c0a6921719a62be40878fbf195213d4379401780d200446f48deb0066005c0058fd500d2157c06d8011038200cc0fc915123a615847b68f9b19a647f431f826f126e0ccc1a5909f133500ce0058fd500d2157c80680670022401c01e900906da036c0b681471dde0f741ea8f371812119c876803280d3019c0058fd5002200f4804900706fa3db41b690c31dde00dc1ee83d51e6e02cc0a2865710d24012033c00b1faa00440e09007095212ac806806700d2488c8054069a00e00440058fd500ce430c77783d5007a40241b68f6d006e03a403486910d924b4a033d00709564034254800b1faa00440e0803d201210fc6f48deb0a9e157c80583cd008a3bbc0b68153002f08e400b40459eda0db401b80e900cd005e70e800b1faa070401e8f6d06da036c0fc8153243244548a88fbf1ec224dc510893b030623ea008d0071f3212bc803803d20120df421f8011232e1afa008c03d2012401c7cc801706fa10fc1e080111eda041c02e808706da036c09b8e2103d22774180900d1f7e400c04588891762403c12c8ff30086100c3a8864b04122e0c7ff4017807a40241be843f232e1d0a008cf99200e00f48048f6d06da3bbc01b8017008a00449414045864a3bba00bcf99095e401a008c74724be435c34d80af2421002e05c80950022402c076803d201211040d880870016005c8de400b808a3e6400580178022402c80383cd007a40241be91b70022402c05387e4801700440058f37002e40140288089012a402c2aa80ed0362147c01e8f6d06da036c36f81e303ce066c16380a10ae23efc8008281051204347ab8745115a1422022c01100163cdc00b90051eda011480080a30d7e193c07a91571ffe04a47f940a38ab63db2022cf6d020e0254008900b0aaa03b40d8836d058e079c36f9007232a388200bc0170022002c79b80952016155401e9009088206c47b6836d06f60d5c77783c500de01141c680ed08be1d6c3ae873d0cf20e3c0f181270e4a2a6200bd007078600f4804837d012a0044805855501da110422f875b014e46dc3f24011802e00f48048011200a025422081b1010e3db40518eef01563efc05684f101623d5c05240b1807a40240089005012a3db424c837b06da0f0c2749006815b00f4804809500224014220837b01ba2bc4926877a815704240cd84f5265a383c13c40a78956025200bc01701ba025200bc0b10022005c77780a71dde401404a81d51eda0db40bc855309320f8448e8c151231029e7b68011200a011404a836d078601a434b867d0aa634ca00bc03d20120044802837b012a3db41b6801707861b4c8034017802e3e647b680a7021215b47df40a7802e3e64053900104aa3fcc05a80b10022401404a81b1007a40247b6836d01b602ac7ff936f054e082480190110c9a10749808679011602242a78c9103c502ae00b8f99014e40040089005012a3db41b690070a7a3db40d08db31e6d029e06d829f05360a848018fff2022023420e4017807a4024008900506f63db404a844124ba1afc743803d08064022008c0111f323db404a84ad24ba465436f80a706da005c05893310a9e02ac1e183b71e6e10a42374017812a00447cc84ad1eda041c01e9009088206c4043836d015a34aa008c0a7002e3bbc06f8fbf0116071c0728057007a402404a84410362021c1b680db0aa6004424581f681bf3bbc7b6803d20120d0404a4017814e00f4804809508823db42a980dd01be005c7df40df8116401c04a85530156029c01e9009088206c4043836d01b601741e9900f04b6400407582170ed6400c150841d2021037625590068157029c04a81b106da154c05581e3015b037c1dc40ab8dba474496d8f6d012a06c4053855301564b7477740ab806e47ec8f68400814f3db40d083b8812b00f48048095087e401a052cf6d093207541b68f9902e6041c44387931e6d02560538367014a404405383251dde04b404a9003035e40340ea803d2012021c06d80ab200a024c0b981cf0a56401c9b7805d07a6283c807870704b60372055c0ad014f02948088095200606bc806803d2012021c7b680db014e3bbc01b80e523f602ac3498697053e4dbc8e88679200214ac96c850d03963cdc2ab8fbf0502402c0cd86b70e764012053c0a520220254801900d03aa00f48048f6d01b604b405c80a726de14ac0e581cf1f7e05cc084819b026a024c802837b265a0e4c34186ba826b3db480680a52022036c04a9003025a02e4053936f0a56072c7df819b039e3e641b6900b0aae04d4803412da01a11540ea8f6d06da37a46f580ed01be03ac8058f372002022448181cf02e605140d38887200a35a49818164814f4034052901108aa025480181af007a40240438f6d01b6495c50791d10e0e4b6479b8089014e066c7df81cb01b20ad406ec3032001029e0d7803d2012021c36b86db237a1cf41b6876b02fe1e042a7900120164c041f780a7200902ae02b813a814b029479b8f6d01be025480182ad035e00f48048087200e017405540a5814a401406e8345025904ee89a91fa81bb0294802809520060ab4803805d01ba04b60a2900a81bb00f4804808701b6) (ReplayFast.packedGroup 6 0x71e82b84ad1f4506fe0df8cf500ce0ed42a1905709a2251a0dfcc6709922faa0d5c67521f6182c65486091c3a06fc0d5886c837f19d487d86091c3a047c3058ca925d2232433a90fb25d2182470e8d9b222a07d43fd93191a3a34343b6896a835719d486085af03ea4c6403b825b02160a54308411f824206ac33a90fb0c1632a46cd911512fa047c47481f526321fec5568d1d037d04860d581270242230433a90c10b5e366c88a81f526321fec556807704b6074c308810b22d20fa42b4802b0bb616642398841149d06ae33a90fb0c1632a40d581c70cea366c55a41c7835619d46cd8fb6837f34343b641ab8cea43ec3058ca90356130456241ab824e13044f341a78cea445404a836e834332344c78ca0833f322c2678aa715662a8c610419d80ce138489d8066833719ec5c7419580de2b120c9d2cf18e5063e0c788af11960774469418f83ae25d44b3413b863e2422089c0530ebd043690d8b8e8173043405c84cb1981043608680b9193e060c4d2919b166e0cdc88a8bdc821b02e408684c118e104360c58d05033102e60c7818b0a4e044c0cc80b9021a04ec0c987ab2516065209dc4a90a9e145c2088479022a0e7c3098129193604ec3b7896317b5043605c8199031e062c90e84c10f56064c6828c6e8173043408981990b5218d40c588050aee02e420692e30b6e166a05cc113033216a431a85770a4e12a42a785430336060c6a685c10b72431c12084cd0a2217742ec86752072243c140824f0171066e2d486350a2219d45e641998992019a0cbc5c1166506565ed91151669064e0c78771248a3272089c18b0ca2063c26584a90a9e32f42bb81930226248c2438aba8227132c293862d0952153c08941938316063c2658cbd0aee1944293862d0952153c0c981138a8606543d5866f25160ccc6508b39030618f47e48e5b032e044c30c419589961dc49228ca0832720142068a50831f062c26584a90b06170c8bb84c90f56019c3b892450982063c0c98c7319ea32820c9c193260631820c9c54f0a2e104468281150c26181c64d92bd009e43f44ea8ead08aa4464512881d177d063e26491770f5613043b8924500ce062c6388d05193d062e0c9818b031e06544008c448317062c0cac10d1769062e0c588010327132c624418f899631248bb87af0d621ec4362852716362ed419b8ca68317149c3168195031e13245f885c322ee3ed455087ab17e62e94385804b152a49540c58bea831f06540c9818e832b13244dc4193830635342e184c917e1063e2648bec83171454329908d145d061e015802512b608da02ac6392596015432a90fa82ff0244321416599a619742fe4019835e05fa00bc019002d056628d8194805b121c016414f87c2129a09dc02b031d04d62bd821a825b123c25d41298aee10ca016c02d082504961e18320821b07742f640f58122483a033c067175603a4581810d16ba03d461280e9160602440338bab00962a6c7398fc081eb33d40748b0300ce2eac60980f5024a043688a8c2281eb043428f806717562594611848501d22c0c612885d1f6a307c6108bef262a03d2086c0e91606043461181250e3220840ce4125984a188c0748b030122190c3cb909b0f321dc430e8067175630248ac847f0b82170c6108c1f0ca215dc31e8bef0a3a08444d68876821b03a45818067222a2eaa074c0e9060229fc6118067175628a45f7832f1e963082074c30114fe308c0338bab00962a6c0748b5d138239cc5a18a2917de060c4b18c1281d3309419e8b5c80cf30945ae833701d204340338c22821b03a48e9810c81d32d745818125184a28a45f78c210ca227040948c1f0aee0b9c6098183134a03a460b8c0900062af2086c06f021904a661291d90f6201bc2988a9a821b2a6c6128c1716ba0cdc4e085b503ba1cbc84e8225131a39ca084cb2f196a0cec5ea40f58c3a12141c587f681d30cf48cd40e3824e319a06fc5a70465037646c8a07024228e206dc24311860ed449640338602418c77e8f43204a001c1f380328173055c3b940b58c764a744d540b3809a03e403e40b187de23da056c5070325029e05280ab014e02b458a84c5163d02b605680af977e31d45128066815b02440378b1914f213149078ab513b223445be40a7814e2c6405681d514f20cec4d38286815b238c4e88467014e2c642b3851f14f20cec19340ab91c62ac44e840a7814e029455689d0814f25bc0378a05146a029409384d7098a292426d8a3d1452294c233862326b629342d18ded248e2832052c06f014623a426f8aa881471e3c3e18651014a1f8c32085d314ea27e44a0851b0952029c051886500023f0404885e5024a119c6a040a78ba61e3c1778353066e019c43683491ef1029646a84df1469019e048806681472efc26f890e803b00bc00e822c8143039c9484095a2d205ca045c183241901a619b834a80cf0d2c907879f0d8a42b2022c51b03b500f662a893f006f136464140338ea63b6a00bc02500560982008c00725262d12005c0c3056a0b0a003c0670022401c0058fd5007a40247b6836d002e402c01990c31dde2e8c01b80e9000d00ce00b900b00ce002c7ea80110382401c01e900901b637a46f5854f006605b40228f3701c6349c1e1814e808b2c2c1ba842b0e4900ce00b900b007a4024803843f1dde2e8c022401780ce)) (q (ReplayFast.packedGroup 6 0x1c843558ba10315065674a811b031701bc40b411b8256215c041808502361f7c5c486d123c633ac41e411b9142050409580830102046c3e588550ce6144c9298833100e3a5439086ab174233d4425411b907a22740418081010a33ac39086ab0236062c3ed8ba119ea319a0c5c083010a33ac36187b123b222642bb88a11d42062c3e9862d032e0ca20c5c083010a33ac36187b10e421aac27888a101022e844318cf5055e474c411411b8106021467586c30f62476444c889d114205040ca86730a263a84929880d0c5a0ca408d8808830b04ac04180850f9233ac3e54159914205040958833108e215474a8283100d051628c9259182a38740a285470ad2140c386414ba07e3f841aa902e8293206c19b8818828349c4306412b812a2282087c19b158902d6046808f0192032c858409b80ce0f347ef407d96be019a012c02d0c3a20e40288ce1074201f44d580b50056009408785bd188d0226931829680fb01f4028806f107200b46248a9f21ce2c344948df1023a271203ed1930cba334a028cce1090a4d5441c802d0732061403e8cd30a3214540288089096e1fc44c890d481130504187803080a315fc028407d99a601f40c28839005a197468781c312da09cc1a8407d99a619745c6405184ea01f2016c02d1ba2311a016c02d0452014203ec5b9051a158a028c02d090a4c540ed8165189100ce44388ed00f900b601986151d7200cc17481fb00660ba417580311042185401680510c7e1214472852f0976052c8c04051890a214a019c09b00a2208432888670afa15fc29a863f0006121430e8ce10f0a334c32e8c31029200cc38f81db00620e840fe846f1a3604ac98385a502b100ce3288053120e084c046808911361f341248d6904aa095c019409b8ca21b3443340518c7e1214790865110ce15f400180511416026a028ca0b00a1026e16887cd12ed014631f8003090a187438f83cf05a23c3c04d805104c612920acca191fe104ae172812a826b40b481e83551fbd048631d801b026a34942bc411f90da03a669d8d3d0ccd038e1d58051052d02560378095222a29b458d86751b36038c04a8ab481c703a404a80e311d21324562811f02b22b32071cb1b012a19d46cd8ab509a2019a04ac1cb0356038c33a90c11b36062c28f85af01d2075c04a8121075a31ec2b489d903aa49245be41218cea43042d790fb0c12142410c838316be013467a83aa812b19d46cd81ab012a062c86085af03ae072c074851f024243ec30485270a5213444a6894919ba086428441d783ae0eb428d800e83af33d428b83a48317075c0c581210b3a1eac38581cb012a19d46cd882883af062c090859d0f5a1b9437081cb0b8619d486085a121f6188440085af01d216441da822f0b1a17cc25992d120b61e8482b41cb963619d46cd8095222a019c47a84d1163d02560e581ab0cea43046cd91150b5e061c0eb811f03ea096c04a81d283af019c58f84c91659072e0c581ab01c619d486090fb0c0a18246cd85af03ae096c03381cb0ff2078c1d28d0b084e145c2a183ad1eee17a47c841e38f0a3df41da8c34839719d487d8d9b0c1206ac86085af030e075c12d8253039644548b4836302e5072e29c81d326c209ac0c8816d07c6150c0e541d78cea366c88a81ab218216bc0eb41cb875a2dda090cb1b00ce04840e58cb283af15640c3c18725bd047e33a8d9b222a047c0fa8540824306ac33a90c11b3644540eb811f03ea04842a0823704b6025429c41d78cea43ec3048d9b1c3a31420d5d1150cea366c87d81ab1636019c58f84c9165a2c349748a0c8357062c0eb85c30cea2c6c87d86090356038c31086071002366c03384c922061c2461a909b1916245c3358b111511075e58d80670356072e26486751b36323a0d5cb1b0356071e7018066835719d487d86092182062c071825b0946071c7c385c30356330a0e3c0e3100219d46cd9115038e3dec7be83c7181212bc7a7816d12f1071e0e98b550e9906ae0c586750b86366c6288cb302b319d4860825b02b2184408f844d1179062e33a8d9b100243040c585af034f32b40cc8c88831719d487d86091c3a200433a90fb03163114400867521f6366c9748a55147e056426388d6831730b49748a3682b3047c33a8d9b222a07d42a090fb0c0e200486092e90a3604540ac825b0b31048633a878a823f07d433a90c11b3644542b486650216096c4d040e3823e19d487d860b1952200456580e30316047c40081211859038e0d5818b023e19d486090fb0c1220046cd9115034e038c558851b03ea1fec98c92e915160fa468e825b1a1a16647b08411074e27dc093897117f9038e07189e8834f069c2608801023e062c63741ab8316047c33a90fb0c1632a440088c2831719d487d86090f0a047c40089c70cea43ec304811f10021e14626867521f618243c28e1d034e047c4008c3f03162da20d3c11f0cea43ec30488011b36069c62b8785186d069e33a90fb0c1632a46cd8801023e2adc09389da823f19d46cd81a71636302408f90fb2182182462a8e1d0f0a11bc5af825916163c3c51741a78cea43042d7811f21f618240d581a70f0a06fa0d3c1ab0cea43042d7811f034e06fe0cc8c66834f445433a8d9b21f6182408f90c10b5e06ac0df84a119ea128c332854325be069c2ac90c3038e0ed41c884af1f4d) (q (ReplayFast.packedGroup 6 0x385c18281051ab6073c1378154828733a41e5803b001638ac07386610c02394c21f8af3035612a40d484af1ab639fc68e850f060d047e12680bb801638ac2f38e5e801702ec0bb85a1001617fc2fd861b028502ee05d811e82ef02ec0bb411f849e33a205dce4f0016019c1e88e570016019c1e5822b017639bc4818df5023e1654118ce4d0852346208fc157023d08ae005806704560f5474f422b80160fac03341df807600e46e6417783be397a0a1c59b0b4902ee005861d0cc2103c3f980cb00161874330840f113602fc03386630e3e11cc12b82550fa1002e331800b113602ec140871e8177002c04685ff011e120a005c00b04a2050c118826304de198c32d822b1342098c118822b0016095c0bb81430786297c05d422b80f6098a0bbc5ad001505be4e882fc8287002c12b82510b5a098c03d8231078605dc05d81cd028605ba05dc26f1e2a09e41808da3000e33a46e380e504da00e405d82ab1cc6240c3d08e5710d608aa13cc5fb0c060c6478a42318462002c2fd86030c36187412882791c920c6408d8ac1098a292a13cc2b323b508c613181f503d617ec1b2815700160f0c13786610c061804724827719d2094412b8319000e371c103803900da1a448b882311ab634741f18543051509de0b68d5b1c9e12bc08d42638016186c30e825b19d2098c052895884c71984331865b02d203a20efc25b19d1002e005811e8153186c660400b84de002c06a80c501ae17fc30d910112062434297819f1981002e05485ff0bf6180c0ef8f53001609e45138a1504ee45cc131427983be01ec330865b05a607b490088f28017077c7a980a90cb6186c00582d303da08963fa8c48801717fc2fd86030c36289c16b8a15133a09dc8b9800b04f1077e30d81df05a62944137861d0449077e054826f0cc217ec301861b0c02034c14181431cbe0c6c04881d103be2dbc72d428381520a0c0e1816e850702a41378ac902df284472440a980f605bc167866101aa02a44588a8a8153397c168807b02ae17fc30d82830b2e024465e8e4f0b0a1624731800701521732141c0d505aa0b44167826f0cc218041418289121a1af4284828b875a396a144cce90786395c5d4869101aa397c72783f9051200ac0aa8d5b0bbe0b2c73184551cb50a2630f92b505610a0e06a826f0cc217fc2fd86010b06166c8948249120611548778509075a33fc75f8e9b1bae3ad44bd8eaa82df0b5416786630cb6175c0f5836f136605ba08fc6610cc6196c30e861f023d0a0612b8e5e84f30c64525830b1cf909d630e89f884df12a408d426d840e1e5450e426386322b9a130d1d90a621ec2122c2331619090e5628c67165a279c65681270b4637c2120c99f130908e632092c0846b2b143c48b8e844b029c5174063843a018a00ac5750ae61a0400a421b83b608743858a9f24362d9a10bc21d0df5038e89880e2842729d485488211639084624881db043a08cc59b406380c62802090c21f191204843c3419585b62092086c10d158905fe26b8ac48243161c29d4019835e0a7c00c86790329018e90d8a16802f02449078017070205fa00bc017005a02449078a52802f05fc3128091241e32fc048920f002e44942494017a352024490782130422005c2e980030e3e05fc3108147203a205494e853f042e00c412280630241085e42481da802f024490782111016005c453897684270244907912509ed08460bf86250122483c52b82110122483c2bb8a3b09b62c1451642118122483c52d41fb8bfe203a03fc07f0efd07de03f918883d301fc29141e380fe4d7a0ebc07f15d905f603f817c839701fc57f41ab80fe34da0d2c07f1a55066e03f8648832f01fc323419580fe0dfa0c5c07f2379005603f8014830b01fc325415988aa4bf20a4cb4b0b9a02dc22792d50bdd0516289899682832ca497e4131998a27cc65889a5173104ae63089e1024e0a9208dc0011a7503d60e088ee810f18bc72a408598e6020e26e8066810344f406980d5046901fe04080870f3203d445280870f32020408d920f0106021403f80810c460ca4043872f0bc2490208dc0870f32020403f8819241e1eac80d872f0bc2472203fc08110ae046c095817f00fe190c2d084910b46169c328889914fe050403d87fd155a223c26584d710f221c409886fa828302043df84e509a6137c4478879104221c2095c0810c46229207ac0f51149046e3cc80878e3a01bc74c881281031ff408d88a10106021c04081850256222c3f38895028221d45c387770d662e8440b833109fa0bea0a0c8a1030a04ac44a86730fce046c4458083010e02042fe887f08fe06940ea814482570614447811b110622740c288a1028204ac04180870292211c55e800302b2213c39086af09fd0526450812b010602140ca87770d5e1b0c3d78ceb032e062c294919b23a635dc0a441979142050455e8834832b020c0438b8709fe06540018878832b2284339861b02824c5c55e851910c1062e0018836830b046c041808703161f9c3eb8c7d0eee1b0c0c2418b8256046c4508083010e02040c5888b10b22e240ee86d1034a43e423e847f09f621d443f851f1e8d062e0378083010e062c5c486d121f231f408d88828317046c0958083010e201c4288c7d0eee1b0c74a88328237062c08d88448317046c3f38cf50236020c0408875032a) (ReplayFast.packedGroup 6 0xd6437587310db22b1a005c1a113e5000600580010076004a005c0671c9e0f4c72f800b000217ec30d825303f5002e00580390c36187401f826f0da900fe03d80008073019c01c8e57079a393a005c0390016170400086610cc6196c30d861d0c3e00fc72f856f0be2159407c82770a56147c023825901d20a3c06e40478c3a1e6c307811a807f002c71580390bd6395a01cc001007200ee1f980ba8073113c00080fd001638ac30d806708e600e412c85b11b8e393c1298583000e2d641e382308073019c72f83d31c9d00d61ec806680030004009ce57001617a47154001806a00042d080a8800300042ff844b00c2113c2978461188d000667480610786000401a809700720fb402380570026031c036800b22ca45c401d803f1b1a02846f0403b9b7637ec6df40138786002c064869122ca45c401d8dc31b9e36ec03580e700260b046ee403b8786002c01d803f9c6a37947198379017d00ee1e18d8d007e37bc1bc92eb077a45041dd8df7095237f4223808f0076381202bc03500c20004674809700720fb402383c300ae023406380c90d2245946d180e502d6393c7268b23077a450422384a91cb600ec73140c9801647ec93d8d9e818f040442f405780ae01b634883c324f601b202bc2bd07da0f0c8b2806b00ae384470a83bd22820de497584a91c3e0eec70c81d1088e023c45881591c4d01ae1e18dcf1b9a0de497583bd22820eec6e984a91bae111c047869d0076377202bd16500ae0f0c005820900d638d47198379077a065c25484af020a355c189916880d70f0c05040398786002c7208ddb01ce00e40358691230e45c46c68e01023e0af40058663042a031c07b82970bb5031e04681891366217c4b98ebf1ade057c27c8d94812f025c01a80a98016099a04bc61b0c3a031c0b780c7006a00042c180970bfe17ec30084bb019203641af80a9042a16e206cc00b04b9032600080350c0209d4791800b0bf61804113825c818f00d400080610b06025c23680c703a2231c2ff85b90016198c97740c780c211b46748001001619842ff85fb0cb6186c30084b50ad2217c2dc80c9033e039c1858e44812f160c3a64061800200d430d8067018e16c42c180f51bf2336c0058ce500ce1984331861b0c3a0e94214840f052e3334030809708c611ac09286a1157247bc06c8d8d057a337a07ac0350285031e0a18d02807f002c71a8d8d1be500060008035007e031c2d68dda818f00fc00080c70b5a340a063c03f0002031c2d68e9e818f00e4000803f0786160c00585ff0bf6053c1f68e411cf2166c89480e7053e03d415f806b018e04043488ebf22ca252c9758eae829f000424f803e818f06f4063406d8786002c03681691a7102fe1038892807f00d403380bf00ce00d4005861d028633946768cf3053e01741e38cf1074a10842148cf7199a10fc01f80e1031a06bc0de8cd70b7633fa0a1c0670016198c30d861d07c20f5474083a508520a5c690859502ae049205fccdb07aa373a030c0670c3a4a9c5154001817e00d4030814300023afc73c81bd1a06376c01c800b1c820a7c07380c71d3d047e0508e22818f0f5408f40018cb617ec01a800b0cc2186c30085b10786171425a8047029e031c0008dd71c7a3a6c14f8177035206e40da88b11ad636445a08d1c82ef002c71e80e700d647ac0d584bf088e3aac76186890142387a000c00b037a00047198e8101ce0a7c22284ab0395031e0058e2f018e039c352411f888a06aa000c1bd00ae002c000806b0d2245948a08e351b9e0a7c08f8d651d463a4c34480a11c29000600580e71c6a12ac0008d38829f33cc67f84ab000233420a1c5fb017e186c30e8601096a05ba08fc1bd089206aa064c3c30b9a00d42fd861b0c020fb402384b500d61a448b2811f1d463a3c76183790e55031e7338e6b228239d2030c00b0bfe0234064841b00c102fe01a86610bfe186c30e844d0286023404780bf018e03242b182c90fd6076c454414382ee077c68181431d1a36dc0a786990e0e002c72083031cf1077e0a18177006a011c0ef8ce90016198c32d83711b46186c2d883c301ce01ac34b86791c9205ac073861b0c3a06bc1aa81e7177e153c26b811683bf002c715404783be33c40238cda82ef196c0bb855f0d3a2e344c041778abe187430d83c88287186c0a183ed0b61050e01a800b1a0639046ed8e791d3e039c01c80f50b761a742af83c314ce01ac214869318ba34b207acd030072002c720829f0cc2198c32d8db7035e03d421f8eaf0faa34b4388831481eb340c0058e4101ce0f540d5403b8cc2196c16081d1065a056201ac03b0016198c30f8ce91c9a050c126820d1cbe4ad472783d702ee160c2c292891cc6113c15f92b70ba2024401a87d50d120a4a01acce9001638ac07385ff0c36394c2b182851a3200d499084af098e356c4ac80f502f105de7268e4f001638ac07386610cc6196c30e8177235a0e0c72982f901d105de0058e2b01ce393421082310fba394a0a1c03b1c9a33a4005826507da019c1ea8e4e807700ec0058e2b1cc6050c2f08e5e828733a401d824d000e002c71580e71cc617fc2fd861b0ec6393c1e18012823f067c185403b8016047c13285fb0c0638ac67480071c9e039c01d829d07960de4033927b0b5a1a4434991652282396c3d083191c92050c3448e0b0eaa)))) (q (q (ReplayFast.packedGroup 6 0x1a204fd303007502764f88c4718e22d2428d87610e1649ac26d84c5024e137c59b80671916437c4ab84670c7e000c0a3838d06ba159c096887c8123124454f8c4b103e2e5a047c2b7122a24aa040c08f1d721f1c3098080811f122401888db110a04fc0668081011e05ec0488b6124d10206244851d262a3874401808f006204fc066817b227a0cac0e48269245a0202048c6070229021e1668273051e15244bb4051802e1e5c84d80910696448478d85c1010d0116284803e8053475c001c045000607d40f68147019d000e02281470c7e428c01489810c8201140378051002e1e6438581470c7e476c18d82d90006087417892471539000e01480451302476c0a393090172000c0ed809d03fe07146404029808a245405c802904520b440ed809f001900a60228a0b008a00a4018848f1e4500a605c8003008a0144320802901964c7c16892470b623d3407183df00cd02e64eb80519ae6011601d804503da07cc0fa8ae7002620ac0ea8b3b119e2bd417b8a11050d0116022803b00a24c0c5174045817201140f881eb00de02fc06484d71551032605c804503e207ac03780bf0192135c58a40c9817201140f881eb00de02fc06484d710e5032601d807b017201140f881eb00de02fc1e184a902ae135c063935b0b5a1ee442d878309222d4c82c8f4320be0e2477e40c78c8200ec0c98233042e28d205fcb2d158a319c4f38891024e37c42d0849110b608e205cc35300262c5426b8b2c810f11a401f40858986019a005c08700162f7c05f8085155a2942043c0bf01b2021c6468cb11732331405c89f2810f021c0638d731611031e9238087967204c401f848d018e32f45cc8cc51892170c6608791010d031e5cc8cc516720cf405f82dd091a3f448788826801702fc5cc800b007e0d4c66280c713e6045c33840c79732002c1a980c91989022e4cc863280170d4c6628b9905fe002c646808b1962045c2f6408b8c5a27cc0378acf0a621ec4337851f018e11640bd808a818f27cc56785310f620b7423d84870bf231cc92a870923c60e8c660408b818e3874639400b998a0d4c5cc82ff017e0d4c0058b43213a05ec6c1811680170d4c4f9812718e6022c658882119ea002a045c9f30116049c67a8c72811727cc0ee803f1732060c7428cc4810b25644f9808501162e6401f811d0cf6060c38490f9104232345b69108811733d4042c95913e604740428653198a144c5cc867b0e161cbc9a68bdf01162942042c959007e2e6463989f3080a21bc0ea8bdf010a19dc11240d997320b744ac8cb1198231244f985cf03b2047401f82f30a2e104438786ab0346138c0bd80671b564c0c17e40c9807e27cc0d08bdf066e20846398183017e031e0938b42817f01bc56740bba09e412c27a8fc481532d341fb806681430e9402982370b25003e33989a3001e4b12000c0010225025e0008386811f00043fb408d80021e8a045c00110c901ae1a4812115b60bd450485211b010186374806680af145c01f404580262bd201dc03b008a019c00984e1165a133c4108b1e808b00ec033801309b62c5201dc03b0426019a01dc03b19ea00ec03392a7028a238a01dc0450076019c26d8a34808b015c33b81f524b24bb402291b525da073c3fd40459ba2011202bc03b0097019c2708a48808b28bc01dc05700ce00ec02281db043a138406f8b2c808b00ec02292a700cd011601d80670a3a012c5968cb30b4e483c3cb909b19a62e3c94580450759012e2708066808b26545c7403b8cee0cbc02b804b008a12440308b3b05b618a4119911f043a248401d81da80c3000402284910cee0cbc02b804b13e208448528465007e01849078df10f321c2c38e808b1c3a0902030c00100ae01144f8832f0422119401f851b10ca49c457081831afd011602b80670002169c33b832f262e011410e851b0489015e025806709ce13844748ac5155a2812023c4e300cd00fe01f8bcd00ae32840238b8500c22dc464e406193c201bc55f82611945015e02b806b00c2005c65189e111a22e12036c7970f3e426c36290ad0d3d01ae01f80131649018601f8bcc808f00fc5e680571926278465181dd170a17b484e8127187231ec6e88c60807f011c0308a43007e0014523806180da01ac28f803f012a3284651809100de2afc5c289e100c23f043b492ed11f901b60238c9280d700040358651008e324c432851b187101ae01f80951942328c13f8333008e325c33b8b8c80c30254650803f012201845c24047812a32840238057012a328401f8091170a2914016806185ba04aa02bc06f157d00fe04a8ca1164a00fc5224047899631ea01fc03f0922169c033804718c2137c26b8949155a324a023c0250ed231ec2658c92807f0cbc0378abf05b604ac119821d03b614746698c7b0996324c33b803ba14a3872009c03b00262ed201dc301002626bc01d8bc7098a2efc5f08b51142233d43828bcc8077004c4d786291ba22efc0378a8d05b6137c26b8127121e2f4c88f84db0b46019c5ed846726b5004e180803b007e01bc009403f807e37c431486430f321c7401d89f5160e2e6a01fc0d1007718a419d89a70d1500e6311833705ba00e417987090e16426c39789c90cd900e631180390086176434f8d430f560b1c19f87fe8073277c2f08eec802728445688be116762e6c2d185e70d1e) (ReplayFast.packedGroup 6 0x3425e86f123de435c059904101b63f8c07584bf03520d32071c075014e023206dc0d702da3e947c084af026d02ce1be829d016603ac7f1816d1f4a05f47c040b3a28e47bc21f84bf03c606bc7d2816d1fc5029603680911df2418c12d87231e7e40c402e800d04b23fe41298007053a081c5ac8eb71c1a225c052906501660aec16090232082082c19c8716816702541808007053a17546808b2920c2410439f81bd02da08141aa8fe28107453c001400d8006453c82a809501063f8c059823f01ae024403680591df2418c162888704b60964006818e8167000c04180d700de3a84962851920aa036c7c04083a0aa02440328ef90166413201cc0d700be00e2023c083008e319a06bc0d71df205a47c040d781ae3f8c0b38f8081af000c04a80d702ae038c961820103860c5c1298fb081c7000c06b830102ae4d4c49c8b7f110e094c12d8ff91e7e001c0f2903081af000c0ab80e31d4225e406b8fa481c702540ab81fc81af05747c0402581aa031406b844d0049037e67c800281bb4d4c001401581ba037c00a8c7518ce02545df93591629005663a80df162a025400180dd00de4d4c8a785c70b422aa45df8c6f0676016470485c30b1e1eac3d6910700b61c2c372910305be1634091801481bf000c8e9800318ce0374965819881bb31540018095177e31d47508c6703ba453c6378d0705c1027e13d874f013e36e206cc5af0005034601589cf056100964868024819f02545e98261171d025604a8002819b001c6bd84ad0d19032e4a7895f0a4e322202fc05f23f2254a02fc52900bd0206065806501023c02065ceff012241b2064cef1012240f2063cadb010a2b0205fc003012a063a055c0332316128204ec4cd098e319a019c0030cba00cc860405f8a4a24f2019c0030b5e00cc001805f0cba43ec304809d1a36147405a866525be15645858132812f019409a407d8b56000a019c05f0066000c32e87e9013900ce28c851d0066096403e40338a3a127404b85190cca00cc03ec46f00f9027668484a51c620274001865d218202a4585825904b6160204ec0030cba43042d7846e812f4d5425184a10a321e14237804d00f9023e0ad895680af000c33992c51bea02ba01cc07520c10096012803880a7034c88b402980762fd2004c6310b862fd41ff803b215614a47f740019f6216ac7d8824d0052014c00486390002184c30a8129012d00067d8824d0052002402b808f00a601bc31c820f000220c429b8d451c85023e02b8eb91f6209340148639044625dc4828e51082a05242174057a22a02fc7d8824d00520ba448286390012185c000805702220a4a02bd1d3011e09f48f980c301a6035c23b854b00ae4bcc0ff876d015626bc09a814b013a10b205fcfb1049a474c31c8319063a02540e6936b02f102e67f383611fd1015e02b842e816b059400140af8ad20fa402540aba0ba418427a8fc6807300e402240a7804a00e425040678762019a052c3b300cd028e1e68066813f0f2c033409d87a2019a048c3d500cd02061f0806680ff0f94033406d87a6019a034c45b00cd01961e3806680c70f9c0334059876a019a028c4d500cd012e278854c807f142c01f403b882200fa01cc515007d00b6289803e805318e44f1401780b201fa009c92f00cd002e25584ad1a95000e001800a800b13ac001c013000600a400280170f3e1b140098a53144601a450d401380de00b4009801704361e62009c005005a004c586402d8072000c04f9303005a019c267819f033a21ec0c084088073080c0014025890e00fa002c025000a00e400b87990e16000c01d9303009500ee037806303b500160128039000a293a01cc025000600a604f8a2e804b00a4001809f00de076c10e8091000600a401c803b004a1da456940398052000c3e7809f05a2076c11182291316042c13581eb254225b2014c32f05a201bc00b87990e3a00a45568051043a0194036828f0dde09a415b862706661e2401c823480db06040328051043a00a455680170f321c7400181db26060e6c0408039171d01960148aad000600b40378ab509962b12028c029155a005c3cc870b000600b4037810d0072486c2658ab48073000c01684cb16f900a6001802d00de00a432880b500c900a6001802d033d000e05f80a3015e027401480030076029437d821d00de2ab405f84d7165a090c61e80ab154a08ca001c06f014a2ab405f80170f321c2c001812709ae043a001c0170f3201bc0528aad14260b444f3821b014e01440019162805302bc05c8013017e00a457a806d00722b82036d20f142201b2014c0af014e00a426d8066814f13140538c348173004c59d84c509b6323c0148066813b02e457380170f32027454940b9814a2ab454940af818e00ec05780c7007631d405282d1155a319c05c800303a60ccc63880511855031e06380290171031e06480a5155a0b4463a862310e601ec05f8641162a0b6c06385ad2636099410e8223045208bc87f870902de1c4c186867e819302bc0098b148173029c61540a5946a28bc26d8067014a02e403d864102de000c0bc40b989b6019c0528ab10026283403d80b9014d02fe05f806f140902fe15180d1017e0b4419780c900de1fe426f88e8819301bc0bf40bf80de004c5468a6d002e0784036401981d6006205cc147000605c2034d2410bba)) (q (ReplayFast.packedGroup 6 0x1c12d802702da03e40ab809500820aa40208fa320b63df48168305037210f403e405d803a03640418131027e197c7a6800d013e03e4861825b04b2094c18b926110be1d3497a4027804e04cc02e402780ba01dc030801d01b204fc03d8125038617c428d83a5004d01ee041801d01b201dc030813f005e0594123810b116a03fc07c825d014202a203bc06100660174092816b0be23762030c01d01b204047a6925b024a03a430484a1003a03647a6813f0222040492d8125027a020c0b285d500c23acc038c1590191018606c808300e2057c030907b00ca41ca030c06f13363de200ec12b003a0172010c24b049e287a00ec0eb0c12049c32e818f025601dc03080190202008400e806b08c2477c022842107f501ae533839d1ada24340224021a60605dc5a3401d831e04ac0a5807700c20fec00e80bd0ab10076095801d00ee018400c83fb0b3e04042308429004207040ba40218106049c075860717ea173432f802100d6092424a406b831e04ac03a814b01060994035830f05a501860c9806080ef03ac09581270c12197403d84a1005601da044c4b9244611dc225804480ef063c0a5817b0256044403b819300190076052808901d6181c30481270cba052c095808300de06340f78b4b0b9a097c13287ed003a273c03d8073006220c4250802f08a611da052c14b031e04ac04180a702fa029407f818322e6477c005806f218603440aa40a78296063c03780a7139e14b4037808901d61824093865d0296063c0958083261e08b4106826500f603e4250800b217a00ba053c0eb0c0e467c12f40898256017203ec0ef03ed01de03f80a320f1015e53381970161012682285df208d0106051903c80170444005402fa29a0444013401b81464122000c01b023e0004074402b810a06fa00dc0c10186043400d805701fa00bc46f802782be009c83a806520dd009e01a80a320d9000602b80fd001a049400d80f100020304017802b11be4c440c880270081006e00d80a6801704840ae817b00163602020c06905c5009e3a780a30e59006e00d802700560314017805701fa00cc08d877501e210bc02083730002051406080b51c5a03ec06187a90c1203a432f8089009201f4238404982760304056805701e200040158215009204dc7218155025e01dc10f8c410fb222ea08dc05701fa00cc07880fb094a1824074865f2622022451740f7825a055204fc06301463bd202bc057003600bc01388db023e08ec09d831880af00bc000801b013e02d401980f70752029c054805708dd03de0608001013e02d478a802b02aa00cc061810d018a03dc053815b1c5a056410f893e81ef11ac0a2409fa29a02a407b80c10186043404080010056064404f816e81e714842948cb28003040407c802f023602d4054801b00fa01841d4803301fe03cc5a5819d024610bc0cd823b11f2000412e419b81f203fc062819b005e00ac00d85370082029a0cec02f00fa03fc079802b004e04c40ce829101861ccc074419d80fa03e407f819b883e06da08dc10101f24534054407d823601f411e40c7812e40ea04ac0950c55000e04a80c6800300040014197812a4632097c095025d003e007800280d702540354141812a050202ac0550005064e04a89b082130254084418fa566000a0c6c095124906266d38002830702546e5401f812a007a0bfc095176905f604a8a2682f7025456d4177812a26420b8c095116d05be04a849a82d74b340014169a69e000a0b3d3510005059604a88ea82bf0254508415d812a28220acc09511e1053e04a8ac082973ec40014147a592000a0a2d2c50005050e9468002827f474c001413b812a1df209bd0c7000504ce75080028263346c001412d9b36000a095c5c7000504a604a90ce824f430400141258ce6000a091c6450005047e31c8002823b18dc001411b8c6a000a08cc09517b9045e04a8be2822b02545e34113812a2efa088c0950691043e04a8bd2821b02541a3410b812a07e2082c095121d03d604a8af681d7117400140e9a1f6000a073c09517c1039604a8be681b702545f240d7991e149464140a5812a29c200ac0151311017604a81fc803300640014039812a06645e9400d8006035c830800d26a6369c02e8039014e029206bc003012a036c00693531b4e017406b92fd208223c400192cb0019036e001800d2596025402e80d7165223c482040b3a596000a052c003012a01bc06b805d11d200349a98da703fa3f8c7c082c502764afc2938eca80bb000c00680198b5e4402006c003229e003482a809100da019477c9063209a096c81880a504a609649ae80071ff2417400c805d097a02cc82082c105724194811858b0dd50176001905501223be4006806d20c6094c12c8ff900ca41349ae905d0032034c1be8007040e061c12d9031009a3964037830100ba3f8c06d8155016a18dc04682ed0755036e07580071f4a1cfc0d682c103d2419202ec007040e01740b68fa50e7e3e0408382c10086066c83286ed112d006604a80911df2003406d8301003205b4697873e8033025406d8301087e01b483180911df2096c8188007053a035c7f180eb00323e9439f84af1ace0d3c0e48fc680330254075843f040e0a7402e80d71c963e04820804303ae06bc00c88110dc6046411040db812a01b483180911df2096c8188007053a) (q (ReplayFast.packedGroup 6 0x49c32e80dd01660624001808301a603541ce80b7084210a4027852f00163474047400b800203640758609024e19740228003086a1db45b98b7919ce1a4c34b91d10cf2026479792811e810026000800319b1001e00080d901d61824093865d0312001c2508c54800f000406c80b301ba06240038c670012002c8338141029e4112005cc7502264ac458a40098a4e31d2003c00101b203ac3048151024d0006004813f001e020c0008497000e00ac64440078002003c004813f000e45d465940078002002409f806f00a2002a000c009027e04c432e8005001a11bc401800f0972488c00a801312b6000411d8477000e113c0128d7b01e6035a009c00f001204fc0098c66802b002409f800f0106069a007c00f001204fc0418cad001e02d4041805118dd003e004813f001e32cc05a805118e9003e0418005001204fc05a81310cba01bc001800d08de002c0288a0b1006197c51a8c710302021c05b80471ca224cc01880732571002e56280cf13cd00260058009026602d40898051021d0026004800b002d00260058115000a00340018083024a03a43048607001e030406a925b002a006400480e68033002c002800d0106045c19a8219094a0062007c00b022a003c0b48019810a044a007c01f0256003c1298005001a03f409280e90c0e002c08a80030106036c07a8019022e006c5aa844d16ed007e095800f04a6001400680fd024a03a4303800b022a020c001800901ca006c227844d0199006e092925b08e602bc014400982fe046423180088033147c294802d0029003e00580031e2a056c082400b822200140068003001602d408e81330972006411b800f029a006c25a90bd01fa05e200dc0b50006123c46f81788033002c0c7800302be020412d80c6801f047425890bd096d002e002800d0006002c04b800f0032024c00f4019800a003400780fd00e6006c00c90bd0006002c04b801f030e05cc0e78166803f40ec81583551fb9006e002800d0006002c04b803316f6057c81d4019800a003400780fd0106000c005813500da025c0378015097211dc225801f0032008c00d825323a9006e644800d0896113c00d800700220094022858b0246185c0469050804712bc0cc84ab00b232cc56284f30212065200cc005001a003c07e8003002a11dc2278083001604d404b80e9024e182412980890032006c25784ab0d5a3e5a00dcc89000e035c6bd4019800a003407e8003002a03a4304808908ee112c25c92e701ee347401180ba802b04942b4400f800a0034001800f0a823c5406080d50972496c09288f2801f000c005800f002a02ac9708bf9024a17d200ac003026a02440ad893f095e1ab4770400f800a00340018df51cfe0f6a005c005001a020c081800b08de260c6fa8125016e243407486072411002e002800d0206003c12d824f024e03ac09581430cba18243039301260a112c297800b08521294595400b824e19740958005001a050c22584b9010610c40c381550015003e00a8003000a003425c8f151cfe003a00ac003024a146c2b48541027a003e0ad8070800b00140078133002a00646598adf021d0066007818900d1005600a80050221005600781890081003e00780dd002a043c0018005001e036422b8019003601bc06e8015129a009c5628b2d19060b6c2f5808a804f21340b04015800a115c00d8015000604447f54015800a003c04180dd002a050400d80d90091007620f8da90021006e002815e802b014c680400f800a115c0018083002a003c03f80a300c6416477a825b205a005c09a85e316aa1d3482d401780720452002c0b3000a005601a801a800b052c0598005013e094c003801500e6096412d81310caa000c04d80a301da016c09f811f060240b47fb829d097a47bc75b8f3d26ba414c21b818b035e06c40d6903d20ae3e8c18880e2802b001409f80b300de01541ad809e800b02cc22b814b0262197450580030cb2001405a914d074a027c0268147120100160018659016604c432f814b08ae001412d8259028e4c440b14003802e009c0014005806a018c7794003802e05dc00b8171002a000c00e80d900ca00d4002800c802b007406c804a8007055c00b8b55005e007406c817504b2094c00380031f423fd481d8305040e04e40428014800704cc00b8b55005e007406c83a508c600340018040805f005c01984a10c12037c0bb4027827e05da00bc027003a036401781011e9a09c492d804b02ea001400e80d90096037c303860903da04cc2dd81570106096412d82531c3a001c00b8187043210a42078149008a237497982990366010c7a090331af62d647fd404389561114644858b1f0e40dc7d58f45020e03840d2401780ca3dec7fa8fa1209e041c1038043095a06ec00b80671911001600e80d90096037c304854f0b76055c7d19057095a06ec0ba825900e6094c7fb8e1d1efa001c1038043020e482c00b86c706ee1a1c1d5800509324122025c1ed026604a40b38187038d00be00e80d9001a027c129800700b60964013816d00e6017401a80a300c2049409981ed01be18248248fa31efa3fdc70e8187020e010c103802f11be0e9447283770a36414c0c28565086e1d44025840680c3007406c80a30106027c1298007004e05b40ab80610e9a28c402090211f4627947be4061803a0364051809f04a6) (ReplayFast.packedGroup 3 0x24003800101b203ac30380dd0312001400680830022000c2268d6d00ea00a44ab40038002062406e80b301b2049c32e865f01d618240048083000e0044009800b092e001400183fb00f2003a009cd1d257600fc0ac805f2085004624b809d006d003e00680130196017c022806b00761734008824f004202fc05c400b8012001c24b800101b203ac30481270cbe197405980dd03120014006800301060fbc005922302a6056c00980dd0312017c00783af0089004e7d39057095e00f2007c0d901ba0624065805f008a112c210801d1ad20a4c02b400b8002001400683ef0012036407586070c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35823 : (runProg 6 (evenMask 217) (s35823,get4 s35823 0) p35823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s35823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4248 u22 22),(R (R Z7578 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z809,(R (R Z5197 u22 22) u38 38),Z809,Z809⟩,⟨(R Z1893 u38 38),Z5670,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),Z6442,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4624,Z7794,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5339 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z5795 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R Z6602 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4820 u50 50) u93 93) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨Z3546,(R Z6849 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z606,(R Z4950 u78 78),Z606,Z606⟩,⟨(R u1 Z1678 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u114 114),Z6260,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3757,(R (R (R Z7132 u28 28) u74 74) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4328 u38 38),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u65 Z26 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5240 u22 22),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1951,(R (R (R Z5694 u50 50) u53 53) u114 114),Z1951,Z1951⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4687 u50 50) u114 114),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5371 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5826 u50 50) u114 114),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3375,(R Z6648 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z456,Z4847,Z456,Z456⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨Z2402,(R Z6074 u99 99),Z2402,Z2402⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩,⟨⟨Z663,(R (R Z4977 u78 78) u93 93),Z663,Z663⟩,⟨Z1753,(R (R (R Z5583 u53 53) u93 93) u127 127),Z1753,Z1753⟩,⟨Z2666,Z6308,Z2666,Z2666⟩,⟨Z3866,(R (R Z7249 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4405 u53 53) u93 93),(R (R Z7736 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),(R Z5283 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z5736 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6526,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5395,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2243 44),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3425,Z6704,Z3425,Z3425⟩⟩,⟨⟨Z523,Z4871,Z523,Z523⟩,⟨Z1578,(R (R Z5505 u53 53) u127 127),Z1578,Z1578⟩,⟨Z2438,(R Z6150 u74 74),Z2438,Z2438⟩,⟨Z3642,(R (R Z6998 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R Z5613 u53 53),Z1791,Z1791⟩,⟨Z2825,Z6356,Z2825,Z2825⟩,⟨(R (R Z4056 u22 22) u78 78),Z7334,(R (R Z4056 u22 22) u78 78),(R (R Z4056 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4515 u38 38),(R (R Z7760 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),Z5314,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2057,(R (R Z5762 u50 50) u114 114),Z2057,Z2057⟩,⟨(R u126 Z3205 126),(R (R Z6564 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4789,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5425 u50 50) u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2259 44),Z5980,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3472,Z6749,Z3472,Z3472⟩⟩,⟨⟨(R u44 Z553 44),(R Z4903 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1634,(R (R Z5532 u38 38) u93 93),Z1634,Z1634⟩,⟨Z2495,Z6202,Z2495,Z2495⟩,⟨Z3708,(R Z7069 u74 74),Z3708,Z3708⟩⟩,⟨⟨Z779,(R (R (R Z5030 u50 50) u78 78) u114 114),Z779,Z779⟩,⟨(R u44 Z1833 44),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2885 56),Z6402,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R (R Z4100 u50 50) u78 78) u114 114),(R (R Z7447 u28 28) u92 92),(R (R (R Z4100 u50 50) u78 78) u114 114),(R (R (R Z4100 u50 50) u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4271 u38 38),(R (R Z7591 u28 28) u92 92),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R Z5208 u22 22) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R (R Z5674 u50 50) u114 114),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6452,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4646 u127 127),Z7810,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5344,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5802 u50 50) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6618,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z4828,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5455 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,(R Z6032 u74 74),Z2342,Z2342⟩,⟨Z3563,Z6855,Z3563,Z3563⟩⟩,⟨⟨Z620,(R Z4956 u78 78),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R Z5562 u53 53) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3787,(R (R Z7138 u74 74) u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4344,Z7658,(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1963,(R Z5710 u38 38),Z1963,Z1963⟩,⟨(R u57 Z3022 57),Z6492,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4716 u53 53),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1146 7),(R (R Z5376 u50 50) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R (R Z5834 u53 53) u127 127),Z2189,Z2189⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩,⟨⟨Z460,(R (R (R Z4853 u38 38) u50 50) u114 114),Z460,Z460⟩,⟨(R (R Z1471 u30 30) u61 61),Z5486,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2413,Z6084,Z2413,Z2413⟩,⟨Z3611,(R Z6925 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z705,(R Z4982 u78 78),Z705,Z705⟩,⟨(R Z1761 u114 114),Z5590,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2700,Z6320,Z2700,Z2700⟩,⟨Z3881,(R (R Z7255 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4428 u38 38),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u92 92),(R (R Z6534 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4768 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),(R Z5402 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u44 Z2247 44),(R (R Z5865 u53 53) u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3443,(R Z6713 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z535,(R (R Z4877 u50 50) u114 114),Z535,Z535⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5511 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6164 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3649,Z7008,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5010 u38 38) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z5624 u127 127),Z1821,Z1821⟩,⟨Z2863,(R (R Z6364 u28 28) u92 92),Z2863,Z2863⟩,⟨(R (R Z4067 u78 78) u93 93),(R (R Z7359 u28 28) u92 92),(R (R Z4067 u78 78) u93 93),(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨Z163,Z4554,(R (R Z7767 u28 28) u92 92),Z163⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨Z2069,(R Z5770 u53 53),Z2069,Z2069⟩,⟨Z3231,Z6572,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4793 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2264 44),(R (R Z5990 u28 28) u92 92),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3495,Z6770,Z3495,Z3495⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4925 u22 22) u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1652,(R (R Z5537 u38 38) u93 93),Z1652,Z1652⟩,⟨(R Z2503 u108 108),Z6216,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3725,(R Z7077 u74 74),Z3725,Z3725⟩⟩,⟨⟨Z784,(R Z5037 u78 78),Z784,Z784⟩,⟨Z1837,(R Z5652 u127 127),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z6410 u28 28) u92 92),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R (R Z4120 u78 78) u127 127),(R (R Z7452 u28 28) u92 92),(R (R Z4120 u78 78) u127 127),(R (R Z4120 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4288,(R (R Z7596 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5221 u22 22) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5680,Z1905,Z1905⟩,⟨(R u121 Z2960 121),Z6462,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R (R Z4652 u50 50) u114 114),Z7852,Z247⟩,⟨(R Z1125 u118 118),Z5350,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z5809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),Z4833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨Z2347,Z6048,Z2347,Z2347⟩,⟨Z3570,(R Z6867 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4961 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5570 u93 93),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2638,Z6282,Z2638,Z2638⟩,⟨Z3837,(R Z7164 u74 74),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4368 u127 127),(R (R Z7692 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z5268 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z5716 u38 38) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3032 57),Z6500,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4735 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R (R Z5841 u50 50) u114 114),Z2207,Z2207⟩,⟨Z3388,Z6670,Z3388,Z3388⟩⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨(R u126 Z1544 126),Z5492,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2420,(R Z6108 u74 74),Z2420,Z2420⟩,⟨Z3616,Z6938,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z4986 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,(R Z5600 u38 38),Z1768,Z1768⟩,⟨(R (R Z2713 u114 114) u120 120),Z6332,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3886,(R Z7277 u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R (R Z7747 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2018 71),Z5753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4775 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2251 44),(R Z5958 u74 74),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3451,(R Z6732 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z543,Z4887,Z543,Z543⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5515 u50 50) u93 93) u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u44 Z2459 44),Z6180,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3665,(R Z7050 u74 74),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z5016 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R Z5631 u127 127),Z1825,Z1825⟩,⟨(R Z2874 u120 120),(R Z6376 u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4086 u78 78),Z7367,(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4567 u50 50) u114 114),Z7774,(R u84 Z179 84)⟩,⟨(R Z1049 u53 53),(R Z5326 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2078,(R (R (R Z5775 u50 50) u53 53) u114 114),Z2078,Z2078⟩,⟨(R (R Z3235 u61 61) u64 64),Z6580,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4799 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨Z3503,(R (R Z6839 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4937 u78 78),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1656,(R Z5543 u93 93),Z1656,Z1656⟩,⟨Z2507,Z6232,Z2507,Z2507⟩,⟨Z3735,(R (R (R Z7108 u28 28) u74 74) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z801,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),Z801,Z801⟩,⟨Z1860,(R Z5658 u38 38),Z1860,Z1860⟩,⟨(R u57 Z2941 57),Z6420,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4208 u22 22),Z7481,(R Z4208 u22 22),(R Z4208 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4315 u93 93),Z7604,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5227 u22 22) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R Z5689 u53 53),Z1920,Z1920⟩,⟨(R u121 Z2964 121),Z6470,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4675 u50 50) u114 114),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1129,Z5356,Z1129,Z1129⟩,⟨(R u44 Z2151 44),Z5821,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3357,(R Z6636 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z446,Z4839,Z446,Z446⟩,⟨(R Z1389 u92 92),(R Z5472 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2386 126),(R (R Z6062 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,(R (R (R Z6891 u28 28) u74 74) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4967 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,(R (R (R Z5575 u50 50) u93 93) u114 114),Z1740,Z1740⟩,⟨(R Z2662 u99 99),Z6296,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3859,(R (R Z7217 u28 28) u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4390 u93 93),Z7730,(R u1 Z38 1)⟩,⟨Z943,(R Z5275 u22 22),Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z6512,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4741 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5388,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),(R Z5852 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3415,Z6682,Z3415,Z3415⟩⟩,⟨⟨Z518,(R Z4867 u127 127),Z518,Z518⟩,⟨Z1559,(R (R Z5497 u50 50) u114 114),Z1559,Z1559⟩,⟨Z2428,(R Z6126 u74 74),Z2428,Z2428⟩,⟨Z3632,(R (R Z6982 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4991 u38 38) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R (R Z5607 u38 38) u127 127),Z1787,Z1787⟩,⟨(R Z2767 u118 118),Z6348,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R Z3984 u22 22),(R Z7300 u99 99),(R Z3984 u22 22),(R Z3984 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4467 u127 127),(R (R (R Z7752 u28 28) u92 92) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z5308 u22 22) u53 53),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u56 Z2036 56),(R Z5757 u53 53),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),(R (R Z6552 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4782 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5421 u93 93),Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z5972,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3458,(R (R Z6741 u74 74) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z547,(R (R Z4892 u50 50) u114 114),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5520 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6192,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3690,(R Z7060 u74 74),Z3690,Z3690⟩⟩,⟨⟨Z771,(R (R (R Z5023 u50 50) u78 78) u114 114),Z771,Z771⟩,⟨(R u44 Z1829 44),(R Z5637 u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6392,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z4092 u78 78),(R (R Z7434 u28 28) u92 92),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4599 u50 50) u114 114),(R Z7780 u99 99),(R u84 Z186 84)⟩,⟨(R Z1073 u93 93),(R Z5330 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2082 u120 120),(R Z5788 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z365 71),(R Z4813 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1336 u92 92),(R Z5439 u53 53),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6008,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R (R Z6843 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R Z4944 u78 78),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨(R u1 Z1663 1),(R (R Z5550 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,(R (R (R Z7128 u28 28) u74 74) u92 92),Z3750,Z3750⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5050 u78 78) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1867 u99 99),Z5665,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6428,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4224 u22 22),(R (R Z7526 u28 28) u92 92),(R Z4224 u22 22),(R Z4224 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4252 u22 22) u127 127),(R (R Z7588 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R Z810 u78 78),(R Z5198 u22 22),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5671 u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),Z6444,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4627 u50 50) u114 114),Z7796,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5340,Z1107,Z1107⟩,⟨(R u57 Z2102 57),(R (R Z5796 u50 50) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,(R Z6604 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4822 u53 53) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5448 u50 50) u114 114),Z1355,Z1355⟩,⟨Z2334,Z6022,Z2334,Z2334⟩,⟨Z3547,Z6851,Z3547,Z3547⟩⟩,⟨⟨Z609,(R (R Z4951 u78 78) u127 127),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5559 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3762,(R (R (R Z7134 u28 28) u74 74) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4331,(R (R Z7647 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,(R (R Z5696 u50 50) u114 114),Z1954,Z1954⟩,⟨(R u57 Z3019 57),Z6486,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4688 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R (R Z5827 u50 50) u114 114) u127 127),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3376,(R Z6650 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z457,(R Z4848 u127 127),Z457,Z457⟩,⟨Z1461,Z5481,Z1461,Z1461⟩,⟨Z2403,(R Z6076 u99 99),Z2403,Z2403⟩,⟨Z3596,(R (R Z6922 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4978 u78 78) u93 93) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5586 u93 93) u127 127),Z1756,Z1756⟩,⟨(R u56 Z2671 56),(R (R Z6310 u28 28) u92 92),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3868,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4408 u53 53) u93 93),(R (R Z7738 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z5285 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R (R Z5737 u38 38) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6528,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4746 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5396 u127 127),Z1177,Z1177⟩,⟨(R u44 Z2244 44),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3427,Z6706,Z3427,Z3427⟩⟩,⟨⟨Z525,Z4874,Z525,Z525⟩,⟨Z1584,(R Z5508 u127 127),Z1584,Z1584⟩,⟨(R Z2448 u127 127),(R Z6152 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3644,(R (R Z6999 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5005 u38 38) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u56 Z2830 56),Z6358,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4061 u78 78),(R (R Z7353 u28 28) u92 92),(R Z4061 u78 78),(R Z4061 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4523 u38 38),(R (R Z7761 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5315,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R (R Z6566 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4790,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R Z5426 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2260 44),Z5984,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3488,(R (R Z6754 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4921 u22 22) u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1635,(R (R Z5534 u38 38) u93 93),Z1635,Z1635⟩,⟨Z2500,Z6204,Z2500,Z2500⟩,⟨Z3710,(R (R (R Z7072 u28 28) u74 74) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z780,(R Z5034 u78 78),Z780,Z780⟩,⟨Z1834,(R Z5643 u53 53),Z1834,Z1834⟩,⟨(R u56 Z2888 56),Z6404,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4108 u53 53) u78 78),(R (R Z7448 u28 28) u92 92),(R (R Z4108 u53 53) u78 78),(R (R Z4108 u53 53) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4278,(R (R Z7592 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5209 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R Z5676 u53 53),Z1900,Z1900⟩,⟨(R u121 Z2957 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4647 u127 127),(R Z7825 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z5345,Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R (R (R Z5803 u50 50) u53 53) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6620,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),Z4829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5456 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,Z6036,Z2344,Z2344⟩,⟨Z3564,Z6858,Z3564,Z3564⟩⟩,⟨⟨Z621,(R Z4958 u78 78),Z621,Z621⟩,⟨(R Z1706 u99 99),(R Z5564 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,Z6272,Z2632,Z2632⟩,⟨Z3823,(R Z7139 u74 74),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4348 u50 50) u114 114),(R (R Z7689 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5256 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1968,(R (R (R Z5711 u38 38) u50 50) u114 114),Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R (R Z6494 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4720 u53 53) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2194 44),(R Z5837 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3384,Z6662,Z3384,Z3384⟩⟩,⟨⟨Z461,(R Z4857 u38 38),Z461,Z461⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5487 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,Z6092,Z2415,Z2415⟩,⟨Z3613,Z6926,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z4983 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u114 114),(R (R Z5592 u50 50) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u84 Z2701 84),(R Z6324 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3882,(R (R Z7256 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4431,(R (R Z7742 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5296 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6536 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4771 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5403 u50 50) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2248 44),(R (R Z5871 u53 53) u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3445,Z6715,Z3445,Z3445⟩⟩,⟨⟨Z538,(R Z4882 u127 127),Z538,Z538⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5512 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R Z6168 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3651,(R Z7037 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z5013 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5625,Z1822,Z1822⟩,⟨Z2864,Z6368,Z2864,Z2864⟩,⟨(R Z4071 u78 78),(R (R Z7360 u28 28) u92 92),(R Z4071 u78 78),(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4556,(R (R Z7768 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),Z5320,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2071,Z5772,Z2071,Z2071⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6574 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4794,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5431,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2265 44),(R (R Z5992 u28 28) u92 92),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3498,Z6777,Z3498,Z3498⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4927 u22 22) u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1653 u92 92),(R (R (R Z5538 u38 38) u53 53) u93 93),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2504,Z6222,Z2504,Z2504⟩,⟨Z3729,(R (R (R Z7085 u28 28) u74 74) u92 92),Z3729,Z3729⟩⟩,⟨⟨Z790,(R Z5040 u78 78),Z790,Z790⟩,⟨(R u44 Z1838 44),(R Z5653 u38 38),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2897 56),(R (R Z6412 u28 28) u92 92),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4192 u22 22),Z7456,(R Z4192 u22 22),(R Z4192 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4291 u50 50) u114 114),Z7597,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z5222 u22 22) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,(R (R Z5681 u50 50) u114 114),Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z6464,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4660 u53 53),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1126 u118 118),(R Z5351 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z5817 u50 50) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6630 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),Z4836,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z6052,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z6876,Z3572,Z3572⟩⟩,⟨⟨(R Z647 u78 78),(R Z4964 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1736 u50 50),(R (R Z5571 u93 93) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2646,Z6284,Z2646,Z2646⟩,⟨Z3841,(R (R Z7178 u28 28) u92 92),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z35,(R Z4371 u93 93),(R (R Z7694 u28 28) u92 92),Z35⟩,⟨(R Z940 u20 20),(R Z5270 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u118 118),(R Z5717 u38 38),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3034 57),Z6502,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4737 u78 78) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2215,(R (R (R Z5842 u50 50) u114 114) u127 127),Z2215,Z2215⟩,⟨Z3390,Z6672,Z3390,Z3390⟩⟩,⟨⟨Z514,(R (R Z4862 u50 50) u114 114),Z514,Z514⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨Z2423,(R Z6112 u74 74),Z2423,Z2423⟩,⟨Z3618,(R Z6939 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4987 u53 53) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,(R Z5601 u38 38),Z1771,Z1771⟩,⟨Z2761,Z6338,Z2761,Z2761⟩,⟨(R Z3898 u78 78),(R (R Z7297 u28 28) u92 92),(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4440,(R (R (R Z7748 u28 28) u92 92) u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6546 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4777 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),(R Z5417 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2252 44),Z5964,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3452,(R Z6733 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z544,(R Z4888 u127 127),Z544,Z544⟩,⟨Z1606,(R Z5516 u93 93),Z1606,Z1606⟩,⟨(R u44 Z2461 44),Z6184,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3668,(R Z7055 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z754,(R Z5019 u78 78),Z754,Z754⟩,⟨(R u44 Z1826 44),(R (R Z5632 u50 50) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6378,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R Z4087 u78 78),Z7369,(R Z4087 u78 78),(R Z4087 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4568 u50 50) u114 114),Z7775,(R u84 Z181 84)⟩,⟨Z1053,(R Z5327 u93 93),Z1053,Z1053⟩,⟨(R Z2079 u120 120),(R (R Z5777 u50 50) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),Z6584,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4800,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5436,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2308,(R Z6002 u99 99),Z2308,Z2308⟩,⟨Z3505,(R (R Z6840 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R (R Z4938 u78 78) u93 93),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨(R Z1657 u92 92),(R Z5544 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u57 Z2521 57),Z6236,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3737,Z3737⟩⟩,⟨⟨Z802,(R (R (R Z5045 u50 50) u78 78) u114 114),Z802,Z802⟩,⟨Z1863,(R Z5661 u38 38),Z1863,Z1863⟩,⟨(R u57 Z2945 57),(R Z6422 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4212 u22 22) u38 38),(R (R Z7491 u28 28) u92 92),(R (R Z4212 u22 22) u38 38),(R (R Z4212 u22 22) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R Z7615 u99 99),(R u65 Z22 65)⟩,⟨Z859,(R (R (R (R Z5229 u22 22) u50 50) u93 93) u114 114),Z859,Z859⟩,⟨Z1921,Z5691,Z1921,Z1921⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6472,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z285,(R (R Z4676 u50 50) u114 114),Z285,Z285⟩,⟨(R u7 Z1132 7),(R (R Z5357 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5822 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,(R Z6642 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z450,Z4840,Z450,Z450⟩,⟨(R Z1390 u92 92),Z5473,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2388 126),(R (R Z6064 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,(R Z6892 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z653,(R (R Z4969 u78 78) u93 93),Z653,Z653⟩,⟨Z1743,(R (R (R (R Z5576 u50 50) u93 93) u114 114) u127 127),Z1743,Z1743⟩,⟨(R Z2663 u99 99),Z6300,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3860,(R Z7220 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u93 93),(R (R Z7733 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z5276 u22 22) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R (R Z5731 u38 38) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z6516,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4742 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5389 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R (R Z5853 u50 50) u53 53) u114 114),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3420,Z6684,Z3420,Z3420⟩⟩,⟨⟨Z519,Z4868,Z519,Z519⟩,⟨Z1560,(R (R (R Z5498 u50 50) u114 114) u127 127),Z1560,Z1560⟩,⟨Z2429,(R (R (R Z6130 u28 28) u74 74) u92 92),Z2429,Z2429⟩,⟨Z3633,(R (R Z6992 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z4992 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨(R Z2769 u118 118),Z6350,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R Z3996 u93 93),Z7302,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4468 u127 127),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z5309 u22 22) u53 53) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u56 Z2047 56),Z5759,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),(R (R Z6558 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z334,(R Z4785 u93 93),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5422 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2256 44),Z5974,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3469,(R Z6742 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z548,(R (R (R Z4893 u50 50) u114 114) u127 127),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5524 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R (R Z6194 u28 28) u92 92),Z2482,Z2482⟩,⟨Z3691,(R (R Z7061 u74 74) u99 99),Z3691,Z3691⟩⟩,⟨⟨Z772,(R Z5024 u78 78),Z772,Z772⟩,⟨Z1830,(R (R Z5638 u50 50) u114 114),Z1830,Z1830⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6394,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R Z4095 u78 78),(R (R Z7444 u28 28) u92 92),(R Z4095 u78 78),(R Z4095 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4600 u50 50) u114 114),(R Z7781 u99 99),(R u84 Z187 84)⟩,⟨(R Z1074 u93 93),(R Z5333 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R (R Z5790 u50 50) u114 114),Z2083,Z2083⟩,⟨Z3318,Z6596,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z4816 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u74 74) u92 92),Z5441,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6010,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R (R Z6845 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z599,(R Z4945 u78 78),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5551 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,(R (R (R Z7129 u28 28) u74 74) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5052 u53 53) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5666 u50 50) u114 114),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2949 121),Z6432,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4228 u22 22),(R (R Z7528 u28 28) u92 92),(R Z4228 u22 22),(R Z4228 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4256,(R (R Z7589 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z5202 u22 22) u50 50) u114 114),Z811,Z811⟩,⟨(R (R Z1895 u38 38) u53 53),Z5672,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2954 121),Z6446,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4636 u53 53),(R Z7798 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5341 u38 38),Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z5798 u53 53),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,Z6606,Z3323,Z3323⟩⟩,⟨⟨Z387,(R Z4824 u93 93),Z387,Z387⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2336,Z6024,Z2336,Z2336⟩,⟨Z3548,Z6853,Z3548,Z3548⟩⟩,⟨⟨Z615,(R (R Z4952 u78 78) u93 93),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R (R Z5560 u50 50) u93 93) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6266 u99 99),Z2619,Z2619⟩,⟨Z3763,(R (R (R Z7135 u28 28) u74 74) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4332,(R (R Z7650 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R Z5246 u22 22) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R (R (R Z5697 u50 50) u114 114) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6488,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R (R Z4691 u50 50) u114 114) u127 127),Z296,Z296⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u74 74),(R Z5828 u53 53),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3378,(R Z6652 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z458,(R Z4849 u38 38),Z458,Z458⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5482 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3609,Z6923,Z3609,Z3609⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4979 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1759 u114 114),(R Z5587 u38 38),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2672 56),(R (R Z6312 u28 28) u92 92),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3875,(R (R Z7252 u28 28) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4419 u93 93) u127 127),(R (R Z7739 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z958,(R (R (R Z5286 u22 22) u50 50) u114 114),Z958,Z958⟩,⟨(R u7 Z1995 7),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3102,Z6530,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z322 71),(R Z4749 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5397 u50 50) u114 114),Z1182,Z1182⟩,⟨(R u44 Z2245 44),(R (R (R Z5862 u50 50) u114 114) u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3428,Z6708,Z3428,Z3428⟩⟩,⟨⟨Z526,(R Z4875 u127 127),Z526,Z526⟩,⟨Z1585,(R Z5509 u93 93),Z1585,Z1585⟩,⟨Z2449,(R Z6160 u74 74),Z2449,Z2449⟩,⟨Z3645,(R (R Z7000 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R Z5616 u127 127),Z1819,Z1819⟩,⟨(R u56 Z2833 56),Z6360,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4063 u78 78),(R (R Z7354 u28 28) u92 92),(R Z4063 u78 78),(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4548 u38 38),(R (R Z7762 u28 28) u92 92),Z141⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5316 u38 38),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2061,(R Z5767 u127 127),Z2061,Z2061⟩,⟨(R u126 Z3209 126),(R (R Z6568 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4791,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R (R Z5427 u53 53) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2261 44),Z5986,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3489,Z6764,Z3489,Z3489⟩⟩,⟨⟨Z557,(R (R (R Z4923 u22 22) u78 78) u93 93),Z557,Z557⟩,⟨Z1640,(R (R Z5535 u38 38) u93 93),Z1640,Z1640⟩,⟨(R Z2501 u108 108),(R Z6208 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3713,(R Z7074 u74 74),Z3713,Z3713⟩⟩,⟨⟨Z782,(R (R Z5035 u78 78) u127 127),Z782,Z782⟩,⟨(R u44 Z1835 44),(R Z5646 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6406,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R Z4116 u78 78),(R (R Z7450 u28 28) u92 92),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4279,(R (R Z7594 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5678,Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4648 u127 127),(R Z7830 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5346 u50 50) u114 114),Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R (R Z5805 u50 50) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,Z6622,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4830,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5458 u38 38) u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨Z3566,Z6861,Z3566,Z3566⟩⟩,⟨⟨Z625,(R Z4959 u78 78),Z625,Z625⟩,⟨Z1712,(R (R Z5565 u93 93) u127 127),Z1712,Z1712⟩,⟨Z2634,Z6274,Z2634,Z2634⟩,⟨Z3824,(R Z7140 u74 74),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u53 53),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u65 Z32 65)⟩,⟨(R Z915 u114 114),(R (R Z5257 u22 22) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1971 u118 118),(R Z5712 u38 38),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4732 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z5380,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2196 44),(R (R Z5838 u50 50) u114 114),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨Z462,Z4859,Z462,Z462⟩,⟨(R u126 Z1539 126),(R (R Z5488 u50 50) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2417,Z6094,Z2417,Z2417⟩,⟨Z3614,Z6927,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z710 7),(R Z4984 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u114 114),(R Z5597 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u84 Z2702 84),Z6328,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3883,(R Z7258 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R (R Z7743 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2012 71),(R (R Z5746 u38 38) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6538 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4772 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5404 u50 50) u53 53) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2249 44),Z5954,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3446,Z6716,Z3446,Z3446⟩⟩,⟨⟨Z540,(R (R Z4883 u50 50) u114 114),Z540,Z540⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5513 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6172,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3661,(R Z7038 u74 74),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R Z5014 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1823 44),(R (R Z5626 u50 50) u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6370,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨(R Z4072 u78 78),Z7362,(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4560,(R Z7769 u99 99),(R Z165 u20 20)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5321 u50 50) u114 114),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2074,(R Z5773 u127 127),Z2074,Z2074⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6576 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4797,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),Z5433,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2266 44),Z5994,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3500,(R (R Z6783 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z577,(R (R Z4930 u22 22) u78 78),Z577,Z577⟩,⟨(R Z1654 u92 92),(R (R Z5540 u38 38) u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2505 u108 108),Z6224,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3732,(R (R (R Z7097 u28 28) u74 74) u92 92),Z3732,Z3732⟩⟩,⟨⟨Z791,(R (R Z5041 u78 78) u127 127),Z791,Z791⟩,⟨Z1856,(R Z5655 u38 38),Z1856,Z1856⟩,⟨(R u57 Z2939 57),Z6416,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4196 u22 22),Z7458,(R Z4196 u22 22),(R Z4196 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4305,(R Z7598 u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5223 u22 22) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z5686 u127 127),Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R Z6466 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4671 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u118 118),(R Z5352 u38 38),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z5818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z6632 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z4837 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5467 u50 50) u114 114),Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z6056,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,(R Z6884 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4965 u78 78) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R (R Z5572 u50 50) u93 93) u114 114),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2660 u99 99),Z6286,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3854,(R (R Z7192 u28 28) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4379 u38 38) u93 93),(R (R Z7695 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5271 u22 22) u50 50) u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R (R (R Z5719 u38 38) u50 50) u114 114),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z6506 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4738 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R (R Z5384 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5846 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3412,Z6678,Z3412,Z3412⟩⟩,⟨⟨Z515,Z4863,Z515,Z515⟩,⟨Z1554,(R (R Z5494 u50 50) u114 114),Z1554,Z1554⟩,⟨Z2425,(R Z6120 u74 74),Z2425,Z2425⟩,⟨Z3619,Z6941,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R Z4989 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R (R (R Z5602 u38 38) u50 50) u114 114),Z1773,Z1773⟩,⟨Z2764,Z6340,Z2764,Z2764⟩,⟨Z3922,Z7298,Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4443,(R (R (R Z7749 u28 28) u92 92) u99 99),(R Z87 u74 74)⟩,⟨(R u84 Z1008 84),(R (R Z5303 u22 22) u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2023 71),(R (R Z5755 u50 50) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),(R (R Z6548 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4778 u22 22) u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),(R Z5418 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2253 44),Z5968,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3454,(R (R (R Z6738 u28 28) u74 74) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z545,(R (R Z4889 u50 50) u114 114),Z545,Z545⟩,⟨Z1614,(R (R Z5517 u53 53) u93 93),Z1614,Z1614⟩,⟨Z2463,Z6188,Z2463,Z2463⟩,⟨Z3670,(R (R (R Z7058 u28 28) u74 74) u92 92),Z3670,Z3670⟩⟩,⟨⟨Z758,(R (R Z5020 u78 78) u127 127),Z758,Z758⟩,⟨(R u44 Z1827 44),Z5633,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6380,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4088 u78 78),(R (R Z7413 u28 28) u92 92),(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4587 u127 127),(R Z7777 u99 99),(R u84 Z183 84)⟩,⟨Z1056,(R Z5328 u93 93),Z1056,Z1056⟩,⟨(R Z2080 u120 120),(R (R (R Z5778 u50 50) u114 114) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z6590,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4807 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5437 u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,(R Z6004 u99 99),Z2310,Z2310⟩,⟨Z3517,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R Z4940 u78 78),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨(R Z1658 u92 92),(R (R (R Z5545 u50 50) u93 93) u114 114),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u57 Z2522 57),Z6240,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,(R Z7119 u74 74),Z3739,Z3739⟩⟩,⟨⟨Z803,(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),Z803,Z803⟩,⟨(R (R Z1865 u99 99) u108 108),Z5663,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z2946 57),(R Z6424 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4216 u22 22),(R (R Z7523 u28 28) u92 92),(R Z4216 u22 22),(R Z4216 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,Z7630,(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5231 u22 22) u53 53) u93 93),Z864,Z864⟩,⟨Z1922,(R Z5692 u127 127),Z1922,Z1922⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6476,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,(R (R (R Z4679 u50 50) u53 53) u114 114),Z289,Z289⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,(R (R Z5823 u50 50) u114 114),Z2167,Z2167⟩,⟨Z3372,(R Z6644 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z452,Z4842,Z452,Z452⟩,⟨(R Z1391 u92 92),Z5474,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2391 126),Z6068,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,(R (R Z6894 u74 74) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z654,(R (R Z4971 u78 78) u93 93),Z654,Z654⟩,⟨Z1749,(R (R Z5577 u53 53) u93 93),Z1749,Z1749⟩,⟨(R Z2664 u99 99),Z6304,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3861,(R (R Z7238 u28 28) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4399 u50 50) u93 93) u114 114),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z6522,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4743 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5855 u50 50) u114 114),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3422,Z6688,Z3422,Z3422⟩⟩,⟨⟨Z520,Z4869,Z520,Z520⟩,⟨Z1566,(R Z5499 u53 53),Z1566,Z1566⟩,⟨Z2432,(R (R (R Z6132 u28 28) u74 74) u92 92),Z2432,Z2432⟩,⟨Z3635,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R Z4994 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,Z5610,Z1789,Z1789⟩,⟨(R Z2770 u118 118),Z6352,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R (R Z4026 u50 50) u114 114),Z7305,(R (R Z4026 u50 50) u114 114),(R (R Z4026 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4492 u50 50) u114 114),(R (R Z7754 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5312 u22 22) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2048,(R Z5760 u127 127),Z2048,Z2048⟩,⟨(R u126 Z3202 126),(R (R Z6560 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4786,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5423 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2257 44),Z5976,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3470,(R Z6745 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u44 Z550 44),Z4896,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5526 u50 50) u93 93) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2488,(R (R Z6196 u28 28) u92 92),Z2488,Z2488⟩,⟨Z3692,(R Z7063 u74 74),Z3692,Z3692⟩⟩,⟨⟨Z774,(R Z5027 u78 78),Z774,Z774⟩,⟨Z1831,(R (R (R Z5639 u50 50) u53 53) u114 114),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6398,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R Z4096 u78 78),(R (R Z7445 u28 28) u92 92),(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨Z189,Z4616,Z7788,Z189⟩,⟨(R Z1075 u93 93),(R (R (R Z5334 u50 50) u93 93) u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2089 57),(R Z5792 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6598,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),(R Z4817 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5442 u127 127),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6012,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3525,(R (R Z6846 u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨Z602,(R (R (R Z4946 u50 50) u78 78) u114 114),Z602,Z602⟩,⟨(R u1 Z1672 1),(R (R (R Z5553 u50 50) u93 93) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R (R Z6254 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3754,(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99),Z3754,Z3754⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z5053 u53 53) u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5667,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2950 121),Z6438,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4231 u22 22) u50 50) u114 114),(R (R Z7529 u28 28) u92 92),(R (R (R Z4231 u22 22) u50 50) u114 114),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4263,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5206 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u53 53),Z5673,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2955 121),Z6448,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R Z7801 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z5342,Z1110,Z1110⟩,⟨(R u121 Z2115 121),Z5800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z6612,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4825 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5453 u127 127),Z1361,Z1361⟩,⟨Z2339,Z6028,Z2339,Z2339⟩,⟨Z3550,Z6854,Z3550,Z3550⟩⟩,⟨⟨Z618,(R Z4953 u78 78),Z618,Z618⟩,⟨(R u65 Z1695 65),(R Z5561 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z6268 u99 99),Z2620,Z2620⟩,⟨Z3764,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,Z7652,(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z5248 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1961,(R Z5707 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3021 57),Z6490,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4692 u50 50) u114 114) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5831 u127 127),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3380,Z6654,Z3380,Z3380⟩⟩,⟨⟨Z459,(R Z4852 u38 38),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z5483,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z6082,Z2407,Z2407⟩,⟨Z3610,Z6924,Z3610,Z3610⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4981 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1760,Z5588,Z1760,Z1760⟩,⟨(R u56 Z2683 56),Z6316,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3880,(R (R Z7254 u28 28) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4427 u38 38),(R (R Z7740 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5288 u22 22) u53 53),Z969,Z969⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u108 108),Z6532,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4750 u78 78) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1191 56),Z5401,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2246 44),(R Z5864 u53 53),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3430,Z6712,Z3430,Z3430⟩⟩,⟨⟨Z529,Z4876,Z529,Z529⟩,⟨(R Z1600 u93 93),(R (R Z5510 u38 38) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2450 u127 127),(R Z6162 u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5007 u38 38) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),(R (R Z5619 u50 50) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2851 u53 53),(R (R Z6362 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R Z4064 u78 78),(R (R Z7357 u28 28) u92 92),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4552 u38 38) u127 127),(R (R Z7766 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5317,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2067,(R (R Z5768 u50 50) u114 114),Z2067,Z2067⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6570,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4792,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5429 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2262 44),Z5988,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3491,(R (R Z6769 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4924 u22 22) u78 78),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1646,(R (R (R (R Z5536 u38 38) u50 50) u93 93) u114 114),Z1646,Z1646⟩,⟨(R Z2502 u108 108),Z6212,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3719,(R (R Z7075 u74 74) u99 99),Z3719,Z3719⟩⟩,⟨⟨Z783,(R (R (R Z5036 u50 50) u78 78) u114 114),Z783,Z783⟩,⟨(R u44 Z1836 44),(R (R Z5649 u53 53) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6408,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R (R Z4119 u78 78) u127 127),(R (R Z7451 u28 28) u92 92),(R (R Z4119 u78 78) u127 127),(R (R Z4119 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4280,(R (R Z7595 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5218 u22 22) u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R Z5679 u127 127),Z1903,Z1903⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4651 u50 50) u114 114),(R Z7831 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),Z5347,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),(R (R (R Z5806 u50 50) u114 114) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z6626,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4832 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R (R Z5460 u38 38) u53 53),Z1367,Z1367⟩,⟨Z2346,Z6044,Z2346,Z2346⟩,⟨Z3569,(R Z6864 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z638,(R (R (R Z4960 u50 50) u78 78) u114 114),Z638,Z638⟩,⟨(R Z1734 u38 38),(R (R (R Z5566 u50 50) u93 93) u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6276,Z2635,Z2635⟩,⟨Z3835,(R Z7144 u74 74),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R (R Z7691 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z917,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z917,Z917⟩,⟨(R Z1974 u118 118),(R Z5715 u38 38),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3031 57),Z6498,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4734 u22 22) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5381 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2198 44),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3386,Z6666,Z3386,Z3386⟩⟩,⟨⟨Z493,Z4860,Z493,Z493⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,Z6100,Z2418,Z2418⟩,⟨Z3615,(R (R Z6936 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u114 114),(R Z5598 u38 38),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u84 Z2712 84),Z6330,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3885,(R Z7276 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4435,(R (R Z7745 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),(R (R Z5752 u38 38) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R (R Z6542 u28 28) u92 92) u99 99),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4774 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R (R Z5406 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2250 44),Z5956,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3447,(R Z6731 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z541,Z4884,Z541,Z541⟩,⟨(R Z1604 u127 127),(R Z5514 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3663,(R (R (R Z7043 u28 28) u74 74) u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z5630,Z1824,Z1824⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6374 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R Z4084 u78 78),Z7364,(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4564,Z7771,(R Z166 u20 20)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5325,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2077 u120 120),(R (R Z5774 u50 50) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6578,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4798 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5434,Z1288,Z1288⟩,⟨(R u44 Z2267 44),Z5996,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3501,(R (R Z6808 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1655 u92 92),(R Z5542 u93 93),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2506 u108 108),Z6226,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3733,(R Z7098 u74 74),Z3733,Z3733⟩⟩,⟨⟨Z794,(R (R (R Z5042 u50 50) u78 78) u114 114),Z794,Z794⟩,⟨Z1857,(R (R (R Z5657 u38 38) u50 50) u114 114),Z1857,Z1857⟩,⟨(R u57 Z2940 57),Z6418,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4200 u22 22) u93 93),Z7460,(R (R Z4200 u22 22) u93 93),(R (R Z4200 u22 22) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4311 u127 127),Z7603,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z5687 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z6468 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4672 u127 127),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1128 u118 118),Z5353,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R Z5819 u53 53),Z2136,Z2136⟩,⟨Z3355,(R Z6634 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z436 u74 74),(R Z4838 u38 38),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1388 u92 92),Z5471,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2382 126),Z6060,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3575,(R Z6888 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4966 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1739,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u114 114),Z1739,Z1739⟩,⟨Z2661,Z6292,Z2661,Z2661⟩,⟨Z3858,Z7199,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4387 u93 93),(R (R Z7696 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5272 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5720 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z6508 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4739 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5849 u53 53) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3413,Z6680,Z3413,Z3413⟩⟩,⟨⟨Z517,Z4866,Z517,Z517⟩,⟨Z1557,(R (R (R Z5495 u50 50) u53 53) u114 114),Z1557,Z1557⟩,⟨Z2427,(R Z6124 u74 74),Z2427,Z2427⟩,⟨Z3620,(R (R Z6961 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4990 u78 78) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,(R Z5606 u38 38),Z1779,Z1779⟩,⟨(R Z2766 u118 118),Z6342,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R Z3976 u78 78),Z7299,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4447 u50 50) u114 114),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5306 u22 22) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2030,Z5756,Z2030,Z2030⟩,⟨(R u126 Z3198 126),(R (R Z6550 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4779 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z5419 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2254 44),Z5970,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3456,(R Z6739 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z546,(R (R (R Z4890 u50 50) u53 53) u114 114),Z546,Z546⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5519 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u44 Z2472 44),Z6190,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3689,(R Z7059 u74 74),Z3689,Z3689⟩⟩,⟨⟨Z770,(R Z5022 u78 78),Z770,Z770⟩,⟨Z1828,Z5636,Z1828,Z1828⟩,⟨(R Z2877 u127 127),Z6390,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4091 u78 78),(R (R Z7424 u28 28) u92 92),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4588 u127 127),(R Z7779 u99 99),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),(R (R Z5329 u38 38) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2081 u120 120),Z5781,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),Z6592,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4812 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1319,Z5438,Z1319,Z1319⟩,⟨(R (R Z2316 u46 46) u61 61),Z6006,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,(R (R Z6842 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4942 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1659,(R Z5549 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6244,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3741,(R Z7125 u74 74),Z3741,Z3741⟩⟩,⟨⟨Z804,(R (R Z5047 u53 53) u78 78),Z804,Z804⟩,⟨(R (R Z1866 u99 99) u108 108),Z5664,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),Z6426,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4220 u22 22),(R (R (R Z7524 u28 28) u92 92) u99 99),(R Z4220 u22 22),(R Z4220 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4324,Z7631,(R u65 Z24 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5234 u22 22) u93 93) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1923,(R (R Z5693 u50 50) u114 114),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6482,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R (R (R Z4680 u50 50) u53 53) u114 114),Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u108 108),(R (R (R Z5824 u50 50) u53 53) u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3373,(R Z6646 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z453,(R (R Z4843 u50 50) u114 114),Z453,Z453⟩,⟨(R Z1392 u92 92),(R (R Z5475 u50 50) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3593,(R (R Z6907 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨Z657,(R (R (R (R Z4973 u50 50) u78 78) u93 93) u114 114),Z657,Z657⟩,⟨Z1751,(R (R Z5580 u93 93) u127 127),Z1751,Z1751⟩,⟨(R Z2665 u99 99),Z6306,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3864,(R (R Z7248 u28 28) u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4402 u93 93),(R (R Z7735 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R Z5280 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z5733 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4744 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5391 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),(R (R (R Z5856 u50 50) u114 114) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z6702,Z3424,Z3424⟩⟩,⟨⟨Z522,(R (R Z4870 u50 50) u114 114),Z522,Z522⟩,⟨Z1574,(R Z5502 u127 127),Z1574,Z1574⟩,⟨Z2434,(R Z6136 u74 74),Z2434,Z2434⟩,⟨Z3641,(R (R Z6996 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z733 71),(R Z4995 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,(R (R Z5611 u50 50) u114 114),Z1790,Z1790⟩,⟨Z2771,Z6354,Z2771,Z2771⟩,⟨(R (R Z4027 u50 50) u114 114),(R (R Z7322 u28 28) u92 92),(R (R Z4027 u50 50) u114 114),(R (R Z4027 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4512 u127 127),(R (R Z7757 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5313 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2052 u38 38),Z5761,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3203 126),(R (R Z6562 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4787,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5424 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2258 44),Z5978,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3471,Z6748,Z3471,Z3471⟩⟩,⟨⟨Z551,(R Z4897 u127 127),Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5531 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6200,Z2489,Z2489⟩,⟨Z3696,(R Z7065 u74 74),Z3696,Z3696⟩⟩,⟨⟨Z777,(R Z5029 u78 78),Z777,Z777⟩,⟨(R u44 Z1832 44),(R (R Z5641 u50 50) u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2884 56),Z6400,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R (R Z4099 u50 50) u78 78) u114 114),(R (R (R Z7446 u28 28) u92 92) u99 99),(R (R (R Z4099 u50 50) u78 78) u114 114),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨Z194,(R Z4619 u127 127),Z7789,Z194⟩,⟨Z1103,(R Z5338 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z6600,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z368 71),(R Z4818 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1340 u74 74) u92 92),Z5444,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R Z2321 u61 61),Z6018,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,Z6848,Z3545,Z3545⟩⟩,⟨⟨Z605,(R Z4947 u78 78),Z605,Z605⟩,⟨(R u1 Z1677 1),(R (R Z5555 u53 53) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2551 121),(R (R Z6256 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,(R (R (R Z7131 u28 28) u74 74) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5056 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1871,(R Z5668 u53 53),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6440,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4240 u22 22) u53 53),(R (R Z7568 u28 28) u92 92),(R (R Z4240 u22 22) u53 53),(R (R Z4240 u22 22) u53 53)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35823 ok35823)
