import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 8781532959386884407304) (lf 90117)) (node (lf 10773348923200854310916) (lf 12080463924) (lf 909828291207708714) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 1130511267736879112) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 981870489734168604) (lf 101164465848332) (lf 79174032212100)) (node (lf 3288703013) (lf 14362165334) (lf 3288703013) (lf 3288703013)) (node (lf 1679505) (lf 963870384271835190) (lf 1679505) (lf 1679505)) (node (lf 17249018041) (lf 1103490770692259866) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 119856096297018) (lf 7010456384819777716246) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1026906483658915868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909905995) (lf 8412634137495366893632) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 16845832296) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1026943867054456843) (lf 6272640670563140157472) (lf 88521223397517)) (node (lf 1581121) (lf 1026915279751938092) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 981896876067078220) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7453160220494521352200) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 12214919222) (lf 828743704692031500) (lf 1138823)) (node (lf 1368103) (lf 589882) (lf 909831583300042800) (lf 1368103)) (node (lf 1477220814650114056) (lf 9150566944242804670516) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974899) (lf 1130496974353940492) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 94567328596012) (lf 7010438369321756573716) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 15301853284) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 963875879145439290) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 1130534359092019232) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 1026926274868150283) (lf 909809593067372566) (lf 46732801187861)) (node (lf 105015642742935) (lf 981870487788011548) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 981890280339488832) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 138001863475268) (lf 3227941) (lf 3227941))) (node (node (lf 8117414155484147122316) (lf 126453166194790) (lf 7453340377673756033056) (lf 8117414155484147122316)) (node (lf 1153027620096901280) (lf 954857686116761644) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 125909316706469) (lf 8265123246295321624660) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 7231844327605877866504) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 7010456379322219577356) (lf 1409392645)) (node (lf 11208532105) (lf 125357211287616) (lf 999907981276201030) (lf 11208532105)) (node (lf 981896882577490058) (lf 1008906378532044854) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 1130496974890811412) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 98959939239947) (lf 720657311219318804) (lf 385041)) (node (lf 1369121227842879504) (lf 7527082315773431414812) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002017000365523092) (lf 112157300195386) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1130514568285077542) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248516) (lf 112159515033676) (lf 999881587628425238) (lf 954862087519248516)) (node (lf 16711688377) (lf 7896017206044386557996) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 112157300195400) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260721) (lf 5682227753418909384712) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777233) (lf 116558702215196) (lf 7453340379872779288612) (lf 53328528777233)) (node (lf 1613893) (lf 1116987273641803820) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1035945570495938646) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 7453232278088559411208) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 1138794) (lf 7305658327697637818380) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 126457528238156) (lf 8191246189211708604484) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 963870381587365942) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 138001058545686) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 864791193341919286) (lf 855785094202769428) (lf 1695879)) (node (lf 12282388627) (lf 1026906483658801180) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 125352782102586) (lf 16577650839) (lf 16577650839)) (node (lf 3162383) (lf 134703328297008) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 1035945568885194763) (lf 7010528444612839030810) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 819749698637578284) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 123153758814280) (lf 23623114846) (lf 23623114846)) (node (lf 3522875) (lf 828743704423596040) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 119858310889516) (lf 7305793449980110340134) (lf 2885984291)) (node (lf 1026937276964839618) (lf 864790089333997620) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1621361843598295112) (lf 1117019159881777254) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3424627) (lf 855785093397463048) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 1105931) (lf 8781541966586139164680) (lf 155659)) (node (lf 125905692565667) (lf 105565330604086) (lf 7305793452179133595690) (lf 125905692565667)) (node (lf 127008023044291) (lf 918833288486420532) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 1130525561388253192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 352267) (lf 1026906486276390940) (lf 7453367388276404027404) (lf 352267)) (node (lf 95119232770189) (lf 126458467762266) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1008906380545622070) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 1130525562596212762) (lf 2056413) (lf 2056413))) (node (node (lf 5570224147) (lf 9060565050) (lf 720658406972850198) (lf 5570224147)) (node (lf 65425170161687) (lf 9150503880653881835548) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558297154224275482) (lf 7896161332227578953792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 1103492972131467326) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186381) (lf 1117015860944044043) (lf 7453232291282698944544) (lf 103914386186381)) (node (lf 106115691421881) (lf 94566456295468) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 9150593979034708475980) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 6125012661583527231496) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 1138746) (lf 7453151215494289850380) (lf 1204363)) (node (lf 10847144912192639614982) (lf 14630469690) (lf 909835981346619440) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 8486529193584326639668) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 1103490769752735756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 954857688062918700) (lf 6272586620770541846548) (lf 112711552868493)) (node (lf 4228243495) (lf 16643981418) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1035933474257109050) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 134701180649508) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981059645553156114) (lf 1116998268757737483) (lf 7305766419586253045782) (lf 10182981059645553156114)) (node (lf 9076626847213796245654) (lf 8486529180390187106332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 9150593972437638709312) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 1130525565549002822) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 136348770959466) (lf 882793494874718240) (lf 4228128799)) (node (lf 5033746499) (lf 963864885371519020) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 8486529211176512684116) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359067) (lf 720650714149552136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 8781343810401557757964) (lf 4630683653)) (node (lf 12349391012) (lf 12885934144) (lf 7305793463174249873470) (lf 12349391012)) (node (lf 5167996941) (lf 1116992771199549494) (lf 5167996941) (lf 5167996941)) (node (lf 9224480056518695862450) (lf 1103489670777962516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647179) (lf 963869285364187188) (lf 7305658332095684329492) (lf 647179)) (node (lf 3691421747) (lf 810733703289798684) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 116556688949306) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 138000118186026) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 1026937269984591883) (lf 7010483408616565243930) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 8486313016404165951532) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 1035944469373550664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 630578717843881992) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164884652048) (lf 125354795368476) (lf 765703199339659302) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 8043600170231632674868) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 1026940568922259546) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309929) (lf 828755799051681800) (lf 3309929) (lf 3309929)))) (node (node (node (lf 581639) (lf 1106046) (lf 7010528436916257636364) (lf 581639)) (node (lf 783720904639398026) (lf 117661971955796) (lf 999906876395864132) (lf 783720904639398026)) (node (lf 1695943) (lf 8486421108292781178934) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 1130512368188047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 100064618692662) (lf 7453340371076686266388) (lf 1140957193)) (node (lf 169328347856916) (lf 864776895194464284) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 136347495776314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 138002265882672) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680266) (lf 117657073336406) (lf 909811792090628122) (lf 119857237680266)) (node (lf 34638576148527) (lf 963864884029112364) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321437) (lf 126452293746760) (lf 15101321437) (lf 15101321437)) (node (lf 3309887) (lf 7453151213295266594824) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 136350985551916) (lf 891803992664358950) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459499) (lf 1130484879457419272) (lf 7181459499) (lf 7181459499)) (node (lf 3375481) (lf 999900281473581064) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 1071931485487693832) (lf 548883)) (node (lf 15369347237) (lf 119858981978166) (lf 891806191687614506) (lf 15369347237)) (node (lf 1035945575395639430) (lf 8412670159695316156468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503584176538181550126) (lf 1103463281961631756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1400971) (lf 85771235967004) (lf 8191264172823892541452) (lf 1400971)) (node (lf 95119165653132) (lf 125359358771296) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151171) (lf 1035927976967716918) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 1130494776672829472) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 136348770959418) (lf 720658410730946582) (lf 14161191059)) (node (lf 101717107957911) (lf 9150539909450900865052) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 954868682575216704) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473693) (lf 1130534361105285182) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682645) (lf 1035953267681312868) (lf 909815090625511456) (lf 121506840682645)) (node (lf 141300197744801) (lf 8265060173910305767468) (lf 141300197744801) (lf 141300197744801)) (node (lf 1035953273856082082) (lf 1026932873683042380) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 7231817306008113594376) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 5903633720499123699724) (lf 1597587)) (node (lf 15503515811) (lf 868410) (lf 882809992917844030) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1035926878798266420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 1130525561656688652) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 1026915282100977708) (lf 7305604288900155785236) (lf 112711552966797)) (node (lf 12819226795) (lf 6715389547731715719196) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 117653516124218) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 1130514568150859812) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 116553870278663) (lf 7305793441184017317910) (lf 99516339626117)) (node (lf 12416639157) (lf 1116978477548781596) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 9150611986836148224064) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 1130525565817438282) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 136348771008632) (lf 909815092638990368) (lf 6375596059)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 8412697199984778100822) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 7305649318299359805448) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 15033524320) (lf 7305631306099873546252) (lf 11074084997)) (node (lf 12349374600) (lf 15301640264) (lf 7453376422963449479230) (lf 12349374600)) (node (lf 14832738501) (lf 8043645207327418089526) (lf 14832738501) (lf 14832738501)) (node (lf 2007221) (lf 137998642249748) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285323) (lf 7010528441314304147476) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8264961085922410414108) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 1026940568519524410) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 1130512369530224682) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 1117009263874179083) (lf 6272631660065350516762) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 7084369473998944649260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 1026938369496236104) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408183) (lf 7453115184498247565320) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454621) (lf 10470015004) (lf 8781415882289246978086) (lf 123708011454621)) (node (lf 97926681115943859833552900) (lf 98960878813236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720617126) (lf 119855224012890) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342701) (lf 7453250292487068925960) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1630343) (lf 810733698323546123) (lf 8781415867995595816972) (lf 1630343)) (node (lf 95668988559498) (lf 126458065109076) (lf 1071965570348154950) (lf 95668988559498)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 1130491477735243802) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 100064887291958) (lf 7453376399873705295892) (lf 3288473609)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 954868679756546112) (lf 16711950549) (lf 16711950549)) (node (lf 3227925) (lf 16845176880) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 7453340374375221149722) (lf 18143888236565)) (node (lf 96114251527134608856825886) (lf 94566456180780) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321377) (lf 954875278302806092) (lf 15101321377) (lf 15101321377)) (node (lf 3440961) (lf 5682272789415183171592) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 12080185396) (lf 101166478655530) (lf 11476983971)) (node (lf 56629748359235) (lf 864790092957876276) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355938164155175485482) (lf 1130491476527284232) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 7453340364479616499720) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 6051198665889813790732) (lf 1138821)) (node (lf 125906229502117) (lf 12214681654) (lf 8781559999676346351658) (lf 125906229502117)) (node (lf 40136939708425) (lf 8412679166894570913844) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105583) (lf 1103472078054785036) (lf 2105583) (lf 2105583))) (node (node (lf 42333143932933) (lf 810742500255236140) (lf 5682272796012252938260) (lf 42333143932933)) (node (lf 1433647) (lf 15033417824) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1116992771602710582) (lf 14698586323) (lf 14698586323)) (node (lf 1153058959936684220) (lf 1103489671583268896) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 7453232285785140805654) (lf 12013756563)) (node (lf 101717107859607) (lf 963856089278496796) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 963875881829974080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211553) (lf 1130514570298343492) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 1117018059967332363) (lf 891813892027105312) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 9150503889449974857772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 112158642618444) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 693629116385280008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 13691347020) (lf 675616916899020812) (lf 872488965)) (node (lf 127005875298467) (lf 112163071557696) (lf 104465953521726) (lf 127005875298467)) (node (lf 120410416439491) (lf 100060390441014) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 1130488178797658132) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 828750302298767380) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 774704904928591900) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 981896874993221690) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 1130507971215212582) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 136348502523976) (lf 8191246163922941165590) (lf 810733704834072708)) (node (lf 16711622839) (lf 7084360466799689891884) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 105561572851776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 138003608305758) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 10469457948) (lf 7453250307880231714852) (lf 1318945)) (node (lf 15235342531) (lf 1026915280154820652) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 1008923972731666518) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 828753600028393480) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 15301959780) (lf 828752500785184780) (lf 13221601413)) (node (lf 58827831877675) (lf 1032264) (lf 909831585313407038) (lf 58827831877675)) (node (lf 1695823) (lf 864791191127326774) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130493676490096662) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 98964502642699) (lf 855765297221992468) (lf 1695889)) (node (lf 12282405043) (lf 819740902544556060) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 123152416636986) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 138000118644778) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 981902375839809622) (lf 7010510430214329516058) (lf 50031738740763)) (node (lf 12685058221) (lf 8043600165833586163756) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373646) (lf 117656200593480) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 5682263782215928414216) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453062800) (lf 11543314476) (lf 891813892429758502) (lf 1008911880453062800)) (node (lf 125908377247941) (lf 1026919677798334516) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 123153758896224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342703) (lf 882780298319101960) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 864776899690758172) (lf 909804095509233676) (lf 9740205138888510980100)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (node (lf 16040845519) (lf 954863185017077814) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 137999044444186) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187981) (lf 116553870163979) (lf 999880488116797460) (lf 1187981)) (node (lf 9002857885867424759972) (lf 9150449837458353291292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644751572) (lf 105560230395968) (lf 16644751572) (lf 16644751572)) (node (lf 3227927) (lf 138001998348358) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635348) (lf 1117012563684425818) (lf 8191264180520473935898) (lf 1279039888305635348)) (node (lf 12886466742) (lf 864785693569187884) (lf 12886466742) (lf 12886466742)) (node (lf 1843361) (lf 963882477557563468) (lf 1843361) (lf 1843361)) (node (lf 3195205) (lf 675614714117668872) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275619) (lf 119858847760436) (lf 93465468076074) (lf 55528894275619)) (node (lf 56630151012419) (lf 1035926877187407924) (lf 56630151012419) (lf 56630151012419)) (node (lf 827469) (lf 137997836484616) (lf 827469) (lf 827469)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 7453376393276635529224) (lf 155653)) (node (lf 11611185315) (lf 136351522422836) (lf 101166479114282) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 8412634130898297126964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324327) (lf 1103490769484300296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1138699) (lf 981870486713761803) (lf 7305766414088694906892) (lf 1138699)) (node (lf 3288702989) (lf 14362329174) (lf 3288702989) (lf 3288702989)) (node (lf 1843345) (lf 981884781439172662) (lf 1843345) (lf 1843345)) (node (lf 1153058410315284664) (lf 1130512368456482842) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 125351036928011) (lf 7305604289999667413014) (lf 1543675923)) (node (lf 1499191) (lf 1035913683047874588) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 8486421113790339317824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 1103489673596534846) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638235) (lf 1035951068658057312) (lf 747685502295261216) (lf 103914654638235)) (node (lf 35738356162593) (lf 1035922479140896812) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 9150566957436944203852) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8191029983444245594120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 12214951990) (lf 7010429357724455305228) (lf 1204359)) (node (lf 56628540203047) (lf 13690830906) (lf 891820483057057840) (lf 56628540203047)) (node (lf 12101532526851584983048) (lf 981883683269722164) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 811091) (lf 134699570036748) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 864785695783780396) (lf 7305586274501646270484) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 15435907174) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 981890277923356730) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 1130494776941264932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801122309) (lf 1035933476740448320) (lf 855785094336987158) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 9150566931048665137180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 8412724209487914467392) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 1103512763743715396) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 1117019160485757030) (lf 855771897110446112) (lf 8117414157133615890572)) (node (lf 1597507) (lf 8043744281021662281772) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 8412697198885266473044) (lf 134155788370116) (lf 134155788370116)) (node (lf 3359063) (lf 7305631303900850290696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 14362001419) (lf 7305604284502109274124) (lf 2483134469)) (node (lf 12416508041) (lf 126456722931776) (lf 108864000032838) (lf 12416508041)) (node (lf 981897982089117834) (lf 1026920777309962294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 134700106907668) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 864790088797028363) (lf 6272631656766815633428) (lf 647185)) (node (lf 11215908654132681342992) (lf 7822230220953321111580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 1117004865827602490) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 1130525563401519142) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1117004865827602443) (lf 1071939182069088278) (lf 1237015)) (node (lf 1116998273120780468) (lf 8043591158634331406380) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825364451415) (lf 1117004865827602504) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 5903588682303826657288) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 117658213859356) (lf 8191246171619522560036) (lf 53330676293661)) (node (lf 42336097181763) (lf 94566456573996) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941351) (lf 8412724223781565628506) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 8191102041038283653128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 16644104312) (lf 7453232280287582666764) (lf 73735)) (node (lf 90068884478223274941366282) (lf 13691076684) (lf 891820485338775620) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 100062672257078) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 1130507970141470742) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 100064618414134) (lf 882806691967041556) (lf 1695919)) (node (lf 819754100241744018) (lf 85769020981276) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976631495) (lf 126450951569466) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 138001863180336) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 117654858416139) (lf 7305676349792728727578) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 864785690750566444) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818464) (lf 125351439925320) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211583) (lf 7010429355525432049672) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 125355869110316) (lf 7453367402570055188518) (lf 2886000675)) (node (lf 954875284410613892) (lf 7527136372163099492404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960523) (lf 136347898544234) (lf 7449960523) (lf 7449960523)) (node (lf 3506547) (lf 882806691161735176) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 123154362793995) (lf 8191264170624869285896) (lf 286731)) (node (lf 125906229436579) (lf 112162400469046) (lf 7453367404769078444074) (lf 125906229436579)) (node (lf 127008023109831) (lf 7896161325630509187124) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438291535) (lf 134699302060040) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 1035913685262712860) (lf 7453376395475658784780) (lf 614411)) (node (lf 103915460059277) (lf 14630600794) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 8486529194683838267446) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 137999044902938) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 7114014731) (lf 7305631311597431685142) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8265096193911231774748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 8043735284817523802176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 1130514569895690302) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 1117015862219309152) (lf 747685506053357600) (lf 121506572230797)) (node (lf 106115691421857) (lf 7822338316140471222316) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 8486529206778466173004) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 6272586614173472079880) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 12885426183) (lf 8191020978444014092300) (lf 1335435)) (node (lf 10847144912193109417990) (lf 15033172026) (lf 108858631045168) (lf 10847144912193109417990)) (node (lf 58829174300739) (lf 1026919678201331764) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023669) (lf 1130512367516958732) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 963864887317676076) (lf 693635709696950292) (lf 95118293049477)) (node (lf 7449468967) (lf 1032298) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 105560230330426) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105569) (lf 137999715532836) (lf 2105569) (lf 2105569))) (node (node (lf 99516339626131) (lf 1116998270033264704) (lf 7453340372176197894166) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 1026906484061798428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1008911878103760960) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 134703462809670) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 9060728938) (lf 7453376406470775062560) (lf 6375612447)) (node (lf 6644392003) (lf 8265123224305089069100) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 9150611997831264501844) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 8781370829800298774536) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 6272613637970259607564) (lf 4630814725)) (node (lf 11141415048) (lf 13690830920) (lf 7453367415764194721854) (lf 11141415048)) (node (lf 13758980293) (lf 864791188845625398) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 1103492969312894996) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 981883680853491723) (lf 7453232284685629177876) (lf 385055)) (node (lf 3959857203) (lf 819740897981153308) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 117654858416186) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 138001058709546) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 7305631313796454940698) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 810742498040643628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 116555346772040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506485) (lf 7010393326728413020168) (lf 3506485) (lf 3506485))) (node (node (lf 87046201075363972919820304) (lf 126454307012636) (lf 828755801064947750) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 8264961099116549947444) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 9150612001129799385178) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 7010528434717234380808) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 1032203) (lf 7305676342096147333132) (lf 1122439)) (node (lf 783720904639398026) (lf 119860995244116) (lf 1071964470836527172) (lf 783720904639398026)) (node (lf 1827023) (lf 918834386655871030) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 1130514567211335702) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 100064887128118) (lf 855765300040679444) (lf 2214731789)) (node (lf 1387137825643986964) (lf 7527136358968959959068) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 8456585274) (lf 15101255893) (lf 15101255893)) (node (lf 3326223) (lf 134705073340464) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1008926169741606923) (lf 891813891624452122) (lf 981870491076804746)) (node (lf 69823216705591) (lf 981879282807029804) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 136347495776328) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 8191020976244990836744) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 100067638165556) (lf 8191264187117543702566) (lf 11476967587)) (node (lf 1026937276964839556) (lf 8412580087702768582708) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181262891) (lf 1103464381204840456) (lf 7181262891) (lf 7181262891)) (node (lf 3408249) (lf 101164197412872) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 10469212171) (lf 5534689831825006821388) (lf 548899)) (node (lf 12148056197) (lf 123157516910646) (lf 8781541985277836836906) (lf 12148056197)) (node (lf 1035945575865442438) (lf 954862084163272756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911055) (lf 1130484879725854732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 1116978477548142603) (lf 909804097522712588) (lf 1663115)) (node (lf 103365704237196) (lf 126458870415456) (lf 103365704237196) (lf 103365704237196)) (node (lf 6107586627) (lf 1035927978309894198) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 1130496975696117792) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 8456192011) (lf 7453223278585886048278) (lf 10403111059)) (node (lf 105015777091751) (lf 954848891365916700) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 8043744292016778559552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 1103490773510832196) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 1035953267949748324) (lf 87967909937184) (lf 103914654638221)) (node (lf 106115557171361) (lf 8412634126500250615852) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 1035940071595622476) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 7305604282303086018568) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 1105992) (lf 6272568601973985820684) (lf 1597603)) (node (lf 12282355879) (lf 16643981370) (lf 891817192172601406) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 98964503085108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 137998105378828) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 1026915282369413164) (lf 7453178241490100633620) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 774704902646890524) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 123151745351738) (lf 186922681532436) (lf 186922681532436)) (node (lf 3187075) (lf 1103503965503078436) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 116553870278667) (lf 7453367393773962166294) (lf 117108525670533)) (node (lf 136901614297269) (lf 85770363551772) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 1026926276613275712) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 138002266128458) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 94568469331996) (lf 999887085186564128) (lf 4228112407)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8486484176279750525014) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 8191093033839028895752) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221568645) (lf 15301640199) (lf 7453205258689818394636) (lf 13221568645)) (node (lf 1400875) (lf 15435874376) (lf 8191246185913173721150) (lf 1400875)) (node (lf 13758931085) (lf 8265006136212335362102) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 1130534358286712852) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1026919680415924276) (lf 7305676346494193844244) (lf 1187979)) (node (lf 3691405347) (lf 8412535038512355262492) (lf 3691405347) (lf 3691405347)) (node (lf 14430134471) (lf 119853881704506) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 1103492970789290026) (lf 3293449) (lf 3293449))) (node (node (lf 117659959222406) (lf 1117009265149542484) (lf 7305649328194964455450) (lf 117659959222406)) (node (lf 12953559221) (lf 819749695013699628) (lf 12953559221) (lf 12953559221)) (node (lf 122610245099727) (lf 1035945568885194824) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 8190984947447971807240) (lf 3424567) (lf 3424567))) (node (node (lf 105563922071696) (lf 98967589650476) (lf 909818389160394790) (lf 105563922071696)) (node (lf 117111747289283) (lf 918833285130829876) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1026943867457142880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 8191120055436793167880) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 810733704162213916) (lf 101164465389580) (lf 1122313)) (node (lf 1417261) (lf 14227947604) (lf 999910174930747466) (lf 1417261)) (node (lf 16040714443) (lf 8412670160794827784246) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 1130493676758532122) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 105557411708939) (lf 8191246162823429537812) (lf 3288604689)) (node (lf 103916265447573) (lf 8412580074508629049372) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983060) (lf 963875879145504832) (lf 136354475983060) (lf 136354475983060)) (node (lf 3277077) (lf 138004682096688) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 119853881704459) (lf 8191210137324945391642) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 7527136367765052981292) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 9150539935839179931724) (lf 1843421) (lf 1843421)) (node (lf 3506497) (lf 5903633718300100444168) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 112162266251316) (lf 855777391849898026) (lf 12013887651)) (node (lf 47834058006599) (lf 963869282075738164) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 1130493675550572552) (lf 876645) (lf 876645)) (node (lf 3506553) (lf 8191210127429340741640) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 12080021511) (lf 6124985642184786214924) (lf 1204357)) (node (lf 125905692565637) (lf 136351656640566) (lf 104465953177648) (lf 125905692565637)) (node (lf 57729259986953) (lf 8486466143189543338036) (lf 57729259986953) (lf 57729259986953)) (node (lf 2097390) (lf 1130493675819008012) (lf 2097390) (lf 2097390))) (node (node (lf 42334217805837) (lf 819749699509993516) (lf 5903633724897170210836) (lf 42334217805837)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 105557948629050) (lf 14295916739) (lf 14295916739)) (node (lf 69826975096895) (lf 1130514567882424352) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161240211) (lf 963875879145439243) (lf 747680008495218710) (lf 14161240211)) (node (lf 135802102669479) (lf 8265123215508996046876) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 8412697187890150195264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244321) (lf 1103503967650562116) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 1117018061242564708) (lf 909828290536620064) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 918828890439909420) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139018789) (lf 1117004866230616140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 6125039683181291503624) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 6272586616372495335436) (lf 1409359877)) (node (lf 127005875364007) (lf 116561118134336) (lf 1071961177267748926) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 954863182198292534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 1130491477332590612) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 1116987273641295883) (lf 7010483405318030360596) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 6715425576528734748700) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804037) (lf 1008918473160097850) (lf 14832804037) (lf 14832804037)) (node (lf 3252619) (lf 1103490771497566246) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 136348770959432) (lf 891795196571336726) (lf 954848892909928580)) (node (lf 12953526453) (lf 810742495758942252) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1116998269160849472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 1130534363252768862) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 105563585773596) (lf 101166076002340) (lf 35736342749213)) (node (lf 14161633475) (lf 9150611975841031946284) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8486529212276024311894) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7010510420318724866056) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 7305649320498383061004) (lf 11074183301)) (node (lf 32438747488291) (lf 116561923440716) (lf 999903577860980798) (lf 32438747488291)) (node (lf 5302214727) (lf 9150449851752004452406) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1130494776001740822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 100059450884107) (lf 891794094777827348) (lf 1433739)) (node (lf 12148170915) (lf 864776894657544220) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 123153758814266) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 1130534359763107882) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1008923973604081750) (lf 7305658335394219212826) (lf 50031738707987)) (node (lf 12685058205) (lf 8412535047308448284716) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340878) (lf 1008926169741606984) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440955) (lf 5903624711100845686792) (lf 3440955) (lf 3440955))) (node (node (lf 123158188531856) (lf 112161729380396) (lf 909828290939273254) (lf 123158188531856)) (node (lf 117111747289221) (lf 98963160514612) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 1035953265735155812) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 891787497708060680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989884648439812) (lf 918820095219302428) (lf 855785093665898508) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 123159664394326) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695949) (lf 8043744286519220420662) (lf 1695949) (lf 1695949)) (node (lf 25233924214) (lf 138001058578458) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715081) (lf 117653516009483) (lf 1071938082557460500) (lf 10805715081)) (node (lf 9002857885867424759956) (lf 864776898818342940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833494) (lf 105561572573248) (lf 16644833494) (lf 16644833494)) (node (lf 3277079) (lf 138002266783818) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635340) (lf 119855223881739) (lf 7305649331493499338784) (lf 1279039888305635340)) (node (lf 12886466734) (lf 864785694911365164) (lf 12886466734) (lf 12886466734)) (node (lf 17248821409) (lf 963882478899740748) (lf 17248821409) (lf 17248821409)) (node (lf 3162439) (lf 7010438362724686807048) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 123157382692916) (lf 1071950177184907306) (lf 55528894341157)) (node (lf 56630687883331) (lf 98963160629300) (lf 56630687883331) (lf 56630687883331)) (node (lf 827437) (lf 138001058430984) (lf 827437) (lf 827437)) (node (lf 3416479) (lf 7453367386077380771848) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 8191246156226359771144) (lf 286725)) (node (lf 12148056227) (lf 12080627764) (lf 7305766430581369323562) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 918833287144243252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 1130512367248523272) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 1026906486007955484) (lf 7453340366678639755276) (lf 106507)) (node (lf 3020201997) (lf 123159932829786) (lf 3020201997) (lf 3020201997)) (node (lf 123159128408208) (lf 981884782781349942) (lf 123159128408208) (lf 123159128408208)) (node (lf 2056411) (lf 1103492969715548186) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 125353654517818) (lf 7453178242589612261398) (lf 1812111379)) (node (lf 30239992635415) (lf 85769021095964) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 918839884214009920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 1130511271360757822) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 123152416636939) (lf 7231871362397781671968) (lf 86322065875085)) (node (lf 175926223028272) (lf 94565114118188) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 8412724216084984234060) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 675614717875765256) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 1105978) (lf 7231790286609372577804) (lf 1335431)) (node (lf 10846928735012479320070) (lf 14227767354) (lf 909834881834975280) (lf 10846928735012479320070)) (node (lf 1477237857281671176) (lf 9150593965840568942644) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 811059) (lf 137998104920076) (lf 811059) (lf 811059))) (node (node (lf 95117487743109) (lf 94567060275244) (lf 7453160227091591118868) (lf 95117487743109)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1008911876090232890) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 1103475378200330276) (lf 2105593) (lf 2105593))) (node (node (lf 10182836931262867980292) (lf 105560230330379) (lf 891813891356016662) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 1008892085552283676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 8486511185782886891584) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 1117019160754192486) (lf 7305793446681575456800) (lf 2214846491)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 981901274113589332) (lf 134155788370084) (lf 134155788370084)) (node (lf 3424599) (lf 7453205256490795139080) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 14362435670) (lf 7453178237092054122508) (lf 4630618117)) (node (lf 12416491657) (lf 12885770304) (lf 111063023288394) (lf 12416491657)) (node (lf 1679437) (lf 1035927976698921014) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 137998641790996) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 98965106786356) (lf 7305649324896429572116) (lf 253963)) (node (lf 1369129474381430800) (lf 8043591149838238384156) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232641470535) (lf 981901273039798330) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 1130534359494672422) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 1117004867103031372) (lf 6272613645666841002010) (lf 10256632915856606773254)) (node (lf 34638576115755) (lf 8264952087519248678956) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 112158642372680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 6051162634893771505672) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293649) (lf 119857237147676) (lf 891802893152731172) (lf 53330676293649)) (node (lf 46734143692867) (lf 819754092120686644) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 1008926170412744794) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 747672311913824264) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 16643981323) (lf 765688905688498188) (lf 188423)) (node (lf 90068884532267570048622602) (lf 136353133035596) (lf 8781541999571487998020) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 100064014434358) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1103489670912180246) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837190414745734) (lf 1026920777309929483) (lf 891813891221798932) (lf 927837190414745734)) (node (lf 1482805) (lf 1116978477548388380) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1117019159478976570) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 138001997414448) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 1117010364661170262) (lf 7453250302382673575962) (lf 120407060603027)) (node (lf 69823350956091) (lf 94562832302124) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818464) (lf 1117018059967332424) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 7231790284410349322248) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 126455380754476) (lf 882796793409601574) (lf 3422871587)) (node (lf 1026932878448541828) (lf 7822284277342989189172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960491) (lf 1130480481410842632) (lf 7449960491) (lf 7449960491)) (node (lf 3539315) (lf 891813890416492552) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 136348770959367) (lf 909801898499457032) (lf 548875)) (node (lf 12148121765) (lf 116560447045686) (lf 882798992432857130) (lf 12148121765)) (node (lf 963883583311200390) (lf 8043735278220454035508) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503516619794991923246) (lf 137997836943368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 85769020735495) (lf 891789699013197836) (lf 1155211)) (node (lf 103915460010125) (lf 136354072559706) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 1026920777712959542) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 1130534358689366042) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 9329000506) (lf 7453205264187376533526) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8412670146501176623132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 954868681233039424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 1130525565012131902) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 123153758814219) (lf 7453250305681208459296) (lf 88521223348365)) (node (lf 106115691389089) (lf 7896125292435443646508) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1026932872340865100) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 693629112627183624) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 12886007872) (lf 666609717644263436) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 15301640250) (lf 111057654333488) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 9150611980239078457396) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 1130514566540247052) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 981879282806915079) (lf 828747003763834900) (lf 112710479093893)) (node (lf 7449600047) (lf 16644030584) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647172) (lf 1116998268757737530) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105537) (lf 138001058660388) (lf 2105537) (lf 2105537))) (node (node (lf 117108525670547) (lf 105561572507659) (lf 8191210135125922136086) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 9150611967044938924060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 8486529200181396406336) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 138001997692998) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 8456585227) (lf 8191246169420499304480) (lf 2080595991)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1026937271729553492) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 6272631650169745866760) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 828750301761896460) (lf 9463472261)) (node (lf 101166211170440) (lf 14227767368) (lf 8191237178713918963774) (lf 101166211170440)) (node (lf 13758980237) (lf 7822284278442500816950) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 1130514567077117972) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 981883684142137396) (lf 747678908983590932) (lf 647199)) (node (lf 3557187619) (lf 7084369465202851627036) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 117656200593466) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 1130507971483648042) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 116555346771979) (lf 7453205266386399789082) (lf 100065692762246)) (node (lf 1414164371814629402) (lf 810742499382820908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 1117009263874179144) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 7231754255613330292744) (lf 3522869) (lf 3522869))) (node (node (lf 10625756967207516225552) (lf 10469851164) (lf 7305676356389798494246) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 8412535051706494795828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 1035947769519194202) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7231889363602151653384) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 1138814) (lf 7453250294686092181516) (lf 1237127)) (node (lf 95669055742090) (lf 123159530176596) (lf 909835983359918150) (lf 95669055742090)) (node (lf 1958095) (lf 9150503894947532996662) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 1130525562327777302) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 7305793440084505690132) (lf 3288473613)) (node (lf 169328347742228) (lf 7822284264148849655836) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711868629) (lf 136347898544186) (lf 16711868629) (lf 16711868629)) (node (lf 3178773) (lf 138003608223792) (lf 3178773) (lf 3178773))) (node (node (lf 119857170497674) (lf 1008926172627337306) (lf 909828290133966874) (lf 119857170497674)) (node (lf 69823216705583) (lf 1026915279751823404) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321377) (lf 8412670172889455689804) (lf 15101321377) (lf 15101321377)) (node (lf 3375425) (lf 666607518621007880) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 12080070708) (lf 909818391173873702) (lf 12013838499)) (node (lf 1630279) (lf 864790091615698996) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 1130485978969063432) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424633) (lf 7231979435594699227144) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 5682263784414951669772) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 125356540198966) (lf 8191264189316566958122) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 9150539922645040398388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 1130488178260787212) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 8781559983183671934988) (lf 1155085)) (node (lf 846771849111306380) (lf 15033253984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586579) (lf 1116992771199942710) (lf 6107586579) (lf 6107586579)) (node (lf 2007229) (lf 137999447097376) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 9329164346) (lf 738672809240461334) (lf 12013723795)) (node (lf 105015777091735) (lf 8043744272225569259548) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8412679173491640680512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 1130512371275055172) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 125351439925259) (lf 1071944679626768416) (lf 121506840682637)) (node (lf 141300197695649) (lf 8486421102795223040044) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806309) (lf 1035940072937799756) (lf 6778806309) (lf 6778806309)) (node (lf 3293515) (lf 7453178234893030866952) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 1138760) (lf 7305586270103599759372) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1032250) (lf 909831590682116158) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 1116991672091082804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 1130534357749841932) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1035922481355735084) (lf 693635713455046676) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 7114129466) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 1130496976098770982) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 126452897726536) (lf 882787997316579350) (lf 117110136348821)) (node (lf 12953526455) (lf 6715425585324827770924) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1035933475868033088) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1130534361910591562) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 98966515908636) (lf 7453232293481722200100) (lf 6375596055)) (node (lf 13624729795) (lf 1008900881645305900) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 981902373625217110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 738665112659066888) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 15301927012) (lf 8191075021639542636556) (lf 10000375941)) (node (lf 32438747504683) (lf 868424) (lf 891817186803892286) (lf 32438747504683)) (node (lf 14832738445) (lf 8412580088802280210486) (lf 14832738445) (lf 14832738445)) (node (lf 8523817079) (lf 1130488178931875862) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 98965375500340) (lf 7453250299084138692628) (lf 1187975)) (node (lf 3959840803) (lf 8486322014807327686684) (lf 3959840803) (lf 3959840803)) (node (lf 14430134423) (lf 119855223881786) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 1130514568553513002) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 116556688949259) (lf 7453223280784909303834) (lf 1269787)) (node (lf 12953559213) (lf 7527091331768779194412) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708973774) (lf 117654858416200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522871) (lf 630578721601978376) (lf 3522871) (lf 3522871))) (node (node (lf 123156108116112) (lf 100067101294636) (lf 1071947978161651750) (lf 123156108116112)) (node (lf 125907840311491) (lf 954862082686664756) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 9150612004428334268512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 765686710423339016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 85765799510027) (lf 855760899175481356) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 136353669906516) (lf 1071967769371410506) (lf 26941055131685)) (node (lf 14966972615) (lf 8486457137089800208438) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 1130494776270176282) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 105562444922938) (lf 891794097059708948) (lf 9731940489)) (node (lf 101716973625493) (lf 8486367050803601473564) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034138836) (lf 981890277923422272) (lf 15034138836) (lf 15034138836)) (node (lf 3162391) (lf 138001461477438) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 119856096428122) (lf 7305793443383040573466) (lf 15944730714125)) (node (lf 106115691372719) (lf 8043645201829859950636) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304993) (lf 8412679180088710447180) (lf 15101304993) (lf 15101304993)) (node (lf 3522881) (lf 6124994647185017716744) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 116560312827956) (lf 891806189405732906) (lf 15235113123)) (node (lf 56630151028807) (lf 981883680853655604) (lf 56630151028807) (lf 56630151028807)) (node (lf 876621) (lf 1130494775062216712) (lf 876621) (lf 876621)) (node (lf 3539321) (lf 855758702970912776) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 6272559594774731063308) (lf 1335429)) (node (lf 125906229436549) (lf 12214845494) (lf 111063023042608) (lf 125906229436549)) (node (lf 57729259970569) (lf 963869284760207412) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 1130494775330652172) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 94561892663303) (lf 6272568606372032331796) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 15301689444) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 918839882200645690) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 1130525562998865952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 765694403246637078) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8412697168098940895260) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224362949183415074970) (lf 981890278997311552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 1130525565414785092) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 125352782102539) (lf 101165808025632) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 8043735273822407524396) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 8043744303011894837332) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 6272613635771236352008) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 693631311650439180) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 117660629778496) (lf 891820490707484740) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 963870381587251254) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 1103472078591655956) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 1116987274916986924) (lf 7305631310497920057364) (lf 139275)) (node (lf 35737416605713) (lf 7084360458003596869660) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832803989) (lf 1026932871938015290) (lf 14832803989) (lf 14832803989)) (node (lf 3260675) (lf 1130512369261789222) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248530) (lf 981896874993221643) (lf 8191264178321450680342) (lf 954862087519248530)) (node (lf 136902151184565) (lf 7527082324569524437036) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1026932871938015304) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 5460866824533992112136) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293663) (lf 10469572636) (lf 909817289648767012) (lf 53330676293663)) (node (lf 15235375299) (lf 1026915281496997932) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1026938371241181270) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 7231871349203642138632) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 7453223273088327909388) (lf 13221666949)) (node (lf 58827831894059) (lf 117661435084876) (lf 8781650082664010203198) (lf 58827831894059)) (node (lf 6375989323) (lf 918834384642572342) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 1130496975025029142) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 100064886734902) (lf 909808493555744788) (lf 1695883)) (node (lf 12148170899) (lf 918820090991296540) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 125351439925306) (lf 16577650887) (lf 16577650887)) (node (lf 3260685) (lf 16845832240) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 1026938371845161046) (lf 7453232287984164061210) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 8486322023603420708908) (lf 12684992669) (lf 12684992669)) (node (lf 122610177982670) (lf 119855223881800) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473723) (lf 6124985639985762959368) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 116559775957036) (lf 7453340380972290916390) (lf 1335331)) (node (lf 125907840311429) (lf 1116991671687921716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361843598311524) (lf 1117018059967381604) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359091) (lf 909801896485978120) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989885118226438) (lf 954848892238331932) (lf 891813890684928012) (lf 1188989885118226438)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (node (lf 1843407) (lf 8412679167994082541622) (lf 1843407) (lf 1843407)) (node (lf 25233924200) (lf 1130507970409906202) (lf 25233924200) (lf 25233924200))) (node (node (lf 1187977) (lf 119855827861562) (lf 5903651740395191353366) (lf 1187977)) (node (lf 9002839869819446395028) (lf 963856087936204828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644833492) (lf 7896125303430559924288) (lf 16644833492) (lf 16644833492)) (node (lf 3293463) (lf 138003608961118) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 119856096591962) (lf 7453223284083444187168) (lf 1279038238836817932)) (node (lf 105565935550638) (lf 954857684640268332) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821409) (lf 8265123241897275113548) (lf 17248821409) (lf 17248821409)) (node (lf 3211591) (lf 7231799291609604079624) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275589) (lf 125356405981236) (lf 855785095679164458) (lf 55528894275589)) (node (lf 56630687948871) (lf 98964502806580) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 1130507969201946632) (lf 630829) (lf 630829)) (node (lf 3359103) (lf 8191237149027105013768) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 891787499989942280) (lf 548869)) (node (lf 15369281699) (lf 12214288438) (lf 7453340383171314171946) (lf 15369281699)) (node (lf 118211393151171) (lf 9150503893848021368884) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826438324303) (lf 1130514566271811592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221195) (lf 1026906483658555403) (lf 7305793435686459179020) (lf 221195)) (node (lf 103915460059301) (lf 125358956118106) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1130514567479771162) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 126453166161978) (lf 8191048005539336503318) (lf 1812127763)) (node (lf 34638307581975) (lf 918820093004709916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 9150503900445091135552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 1130512370872401982) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 1117015861950873696) (lf 7305658338692754096160) (lf 103914386186389)) (node (lf 175926223028256) (lf 1116987273641525292) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 1008918473831350348) (lf 15504023779) (lf 15504023779)) (node (lf 3375433) (lf 5903651732698609958920) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597575) (lf 475147) (lf 7305577262904345001996) (lf 1597575)) (node (lf 10847144907794593103878) (lf 14362001466) (lf 107759119401008) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1008905281033994292) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1130507969470382092) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 918828891312324652) (lf 675621314945531924) (lf 95118293082253)) (node (lf 7449468971) (lf 15436071014) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1026926274868150330) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1130496975964553252) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046450943836164) (lf 105562445267008) (lf 909828289865531414) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1008892086894460956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1008911876761583680) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 1103503967784779846) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 136347495776267) (lf 8191237162221244547104) (lf 2214846487)) (node (lf 5033730115) (lf 8486466138791496826924) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 1008922873220038740) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 8191075019440519381000) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 14630838362) (lf 8191048000041778364428) (lf 2483200005)) (node (lf 101166211170440) (lf 136352327729216) (lf 122058139566174) (lf 101166211170440)) (node (lf 42336231399437) (lf 100062672142390) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1130507970007253012) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 918833289358835764) (lf 6272640663966070390804) (lf 385035)) (node (lf 1466419) (lf 9150395794262824747036) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 116555346772026) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 134701583302698) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 112158642372619) (lf 828750302701420570) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 8412526040109193527340) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1026937269984591944) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391797) (lf 6272523563778688778248) (lf 3391797) (lf 3391797))) (node (node (lf 10625612834976808796176) (lf 123155772080156) (lf 999889284209819684) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 9150593986731289870426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 765686706665242632) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 16644137080) (lf 828755799320117260) (lf 319495)) (node (lf 90068884532267569981440010) (lf 13691240524) (lf 909834883848290372) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 8412634131997808754742) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 1103490770423824406) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 101165002719252) (lf 1187857)) (node (lf 169328347856932) (lf 85770363158556) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 126452293746746) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 134703730999344) (lf 3260687) (lf 3260687))) (node (node (lf 85772310036618) (lf 117656200593419) (lf 765696606027989018) (lf 85772310036618)) (node (lf 69823350956087) (lf 918828887084318764) (lf 69823350956087) (lf 69823350956087)) (node (lf 23623114784) (lf 126450951569480) (lf 23623114784) (lf 23623114784)) (node (lf 3277119) (lf 7305577260705321746440) (lf 3277119) (lf 3277119))) (node (node (lf 6644097059) (lf 11543593004) (lf 7453376409769309945894) (lf 6644097059)) (node (lf 1026937276495052932) (lf 8043645206227906461748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181459531) (lf 1103463281693196296) (lf 7181459531) (lf 7181459531)) (node (lf 3252619) (lf 909828288926007304) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 10469212167) (lf 999873891047030792) (lf 286739)) (node (lf 11611185285) (lf 117659958689846) (lf 7453376411968333201450) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8265096207105371308084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538449985582) (lf 1130534357481406472) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269899) (lf 85769020735499) (lf 8781541968785162420236) (lf 1269899)) (node (lf 103365704237220) (lf 14630764634) (lf 103365704237220) (lf 103365704237220)) (node (lf 6107619411) (lf 1026920779055136822) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 1130493677161185312) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 136347495383051) (lf 8191075027137100775446) (lf 12013707411)) (node (lf 101717107957927) (lf 954848890023739420) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 9150539929242110165056) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 138001460822078) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 123154631475296) (lf 891800691847594016) (lf 103914654638229)) (node (lf 141300197744825) (lf 8043699245025388494892) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 9150611993433217990732) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7010456377123196321800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 12885426187) (lf 8781316788803793485836) (lf 1335443)) (node (lf 12282290339) (lf 15435874362) (lf 1071967769371164720) (lf 12282290339)) (node (lf 58829979607107) (lf 1026919679543509044) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 1103503963892465676) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 981879286095626284) (lf 7010456383720266088468) (lf 112711552835717)) (node (lf 11745452199) (lf 6641602571436743295004) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647124) (lf 112155286896698) (lf 186922681647124) (lf 186922681647124)) (node (lf 17248821441) (lf 1130507971080994852) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136283283) (lf 105562445430848) (lf 855766399552307222) (lf 117110136283283)) (node (lf 106115288719541) (lf 1026906485403975708) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1026926275271098432) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 1130534361642156102) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 9329164394) (lf 891800694129475616) (lf 4228112411)) (node (lf 13624713411) (lf 981879283881033772) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 116556689129556) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 738665108900970504) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 7010483400919983849484) (lf 10000343173)) (node (lf 12349390984) (lf 14630469704) (lf 882809987549134910) (lf 12349390984)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 134700107366420) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 1026919677798285319) (lf 765693303735009300) (lf 647215)) (node (lf 3557187603) (lf 819740898920677404) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672326) (lf 1008926169741606970) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 1130511270018580522) (lf 3227913) (lf 3227913))) (node (node (lf 117657878806662) (lf 116557561544788) (lf 8191075029336124031002) (lf 117657878806662)) (node (lf 1414164371814563866) (lf 819749694074175532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658223678075989245982) (lf 116556688949320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 7305541231908302716936) (lf 3359031) (lf 3359031))) (node (node (lf 106113677893777) (lf 136349911810076) (lf 7453250308979743342630) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 819754095341912116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 1117012562409242714) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7305676339897124077576) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 774704907143184412) (lf 765688909446594572) (lf 1368199)) (node (lf 94569476931722) (lf 125358553464916) (lf 8781560015069509140550) (lf 94569476931722)) (node (lf 13893198023) (lf 918834387998048310) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 1130534358420930582) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 100064014286859) (lf 882786897804951572) (lf 2214731785)) (node (lf 99517816152213) (lf 8043645193033766928412) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950551) (lf 918839882200711232) (lf 16711950551) (lf 16711950551)) (node (lf 3195157) (lf 16442523696) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1026940570868416602) (lf 7305766421785276301338) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 94565114003500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821471) (lf 8486457149184428113996) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 8781316786604770230280) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 105565196386356) (lf 8781559997477323096102) (lf 15235063971)) (node (lf 47833655337027) (lf 9150449850652492824628) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7305766411889671651336) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 11543085067) (lf 5903624713299868942348) (lf 1106053)) (node (lf 15369281669) (lf 126456051843126) (lf 909820590197129258) (lf 15369281669)) (node (lf 57729259987013) (lf 954862085505450036) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 1130491476795719692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 24740957921293) (lf 85770362912779) (lf 999876090070286348) (lf 24740957921293)) (node (lf 103365704188044) (lf 136354475212896) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 100064014712886) (lf 14430150867) (lf 14430150867)) (node (lf 1810621) (lf 1130507970812559392) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 105562176553024) (lf 7305658333195195957270) (lf 14161207443)) (node (lf 135802505339063) (lf 8486466129995403804700) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 8486466149786613104704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 1103492972534120516) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 1117018060974129252) (lf 855785095008075808) (lf 103914386137229)) (node (lf 869299194305118368) (lf 918828889097732140) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258181) (lf 1117004865827848268) (lf 7047258181) (lf 7047258181)) (node (lf 3342667) (lf 8191047997842755108872) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 13691314252) (lf 7453160222693544607756) (lf 1089541)) (node (lf 15503646887) (lf 12885491776) (lf 999903583229689918) (lf 15503646887)) (node (lf 120410282221763) (lf 864791188308705334) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 1130485979774369812) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 6272613642368306118676) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8043555121041219354652) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 8456306746) (lf 14295916693) (lf 14295916693)) (node (lf 3219847) (lf 137999849750566) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 9060565064) (lf 7453376400973216923670) (lf 117110136283269)) (node (lf 136902151184567) (lf 810742494819418156) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1116998268758081600) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 134705073422430) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 100066027552796) (lf 828755800930730020) (lf 6375858207)) (node (lf 14161600707) (lf 8486529189186280128556) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8412724221582542372950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 720652913172807692) (lf 11074117765)) (node (lf 32438613270563) (lf 16643981384) (lf 8191264200311683235902) (lf 32438613270563)) (node (lf 990904631520952460) (lf 8486367065097252634678) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 1130491477466808342) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 1116991671687872523) (lf 765693307493105684) (lf 1433745)) (node (lf 3959840787) (lf 819740901202378780) (lf 3959840787) (lf 3959840787)) (node (lf 14967038151) (lf 1035951066443415610) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 981902375571374166) (lf 6272640667264605274138) (lf 50031738724379)) (node (lf 12953559197) (lf 7822239236948668891180) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373654) (lf 1117010363385823304) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359035) (lf 5534689829625983565832) (lf 3359035) (lf 3359035))) (node (node (lf 123158188531868) (lf 11543199788) (lf 855785095410728998) (lf 123158188531868)) (node (lf 125908377182403) (lf 981883680853540916) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 1117015860944126048) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309935) (lf 855758700152225800) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205138888510980100) (lf 864776894657298443) (lf 891789696731316236) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 14228111444) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 954863183674900534) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 1130496975293464602) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 112155286781963) (lf 909808495569223700) (lf 10805715085)) (node (lf 103915996881045) (lf 864776897476165660) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354475983060) (lf 1008911876090298432) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211543) (lf 134703463465030) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1117012563415990362) (lf 7453376403172240179226) (lf 18143888187405)) (node (lf 105565935550638) (lf 8412580083304722071596) (lf 105565935550638) (lf 105565935550638)) (node (lf 2105569) (lf 8486466156383682871372) (lf 2105569) (lf 2105569)) (node (lf 3547567) (lf 6272568599774962565128) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 117659824472116) (lf 909820588183650346) (lf 1351717)) (node (lf 56630687899719) (lf 1026919677798449204) (lf 56630687899719) (lf 56630687899719)) (node (lf 876589) (lf 1130496974085505032) (lf 876589) (lf 876589)) (node (lf 3187075) (lf 8781505937789120135176) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 12080734260) (lf 666609713886167052) (lf 1597573)) (node (lf 8412526040113556504708) (lf 12885426234) (lf 12348882992) (lf 8412526040113556504708)) (node (lf 1477237857281687620) (lf 8412697181293080428596) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 974931) (lf 1103475376589717516) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 94561892663307) (lf 828744804740546580) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 954868679756480570) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 134700912672800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 7453250300183650320406) (lf 1220629)) (node (lf 100617327796375) (lf 8486484144393913319452) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 9150566950839874437184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 134703328591940) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 125353654730852) (lf 1071957877122252832) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 8412670155297269645356) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13134550210374361710628) (lf 8486466160781729382484) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490133) (lf 828750301493461000) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 828747003226963980) (lf 4630585349)) (node (lf 12416508069) (lf 119859653066816) (lf 107764488405060) (lf 12416508069)) (node (lf 981897982156300426) (lf 981884780365168694) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 94566456066059) (lf 7453205263087864905748) (lf 253969)) (node (lf 11215908654132681342992) (lf 810733699665920028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 1035940071326974010) (lf 14295802005) (lf 14295802005)) (node (lf 3293443) (lf 1103492970520854566) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 1026932871938015243) (lf 909809595080851478) (lf 954862087049461892)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 1035940071326974024) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 5534653800828964536328) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732817) (lf 112160655638556) (lf 855785095276511268) (lf 35736342732817)) (node (lf 8338874188302428700867) (lf 1035922479409578028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 1035945569153761366) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 7305658325498614562824) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 868363) (lf 6272640659568023879692) (lf 13221798021)) (node (lf 58827831861283) (lf 125358016593996) (lf 7453376426261984362564) (lf 58827831861283)) (node (lf 7449731147) (lf 954863182198407222) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 137998776008726) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 864791188308672523) (lf 81370840170516) (lf 1433735)) (node (lf 12282388643) (lf 981870486714007580) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 1117018059967332410) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 138001460478000) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1035945571099918422) (lf 765696602269892634) (lf 85232590831888008332066826)) (node (lf 864795044384964764) (lf 819749697295401004) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 123152416637000) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 6272559592575707807752) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 117659287601196) (lf 8191210143922015158310) (lf 2617548835)) (node (lf 125908377182341) (lf 98964502691892) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621353597059760200) (lf 125352782151780) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391859) (lf 74773770403848) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9731907717) (lf 981870486713761799) (lf 909828289194442764) (lf 9731907717)) (node (lf 26941055082509) (lf 126458199326806) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843405) (lf 8486466144289054965814) (lf 1843405) (lf 1843405)) (node (lf 16712130745) (lf 1130511268944838682) (lf 16712130745) (lf 16712130745))) (node (node (lf 1319057) (lf 119852807700491) (lf 6272586621870053474326) (lf 1319057)) (node (lf 9002857884217955877012) (lf 1008892084880998428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 8043699256020504772672) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 16443179112) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 1026943869403299936) (lf 738678306798600224) (lf 88521223397525)) (node (lf 12819284142) (lf 963864884029227052) (lf 12819284142) (lf 12819284142)) (node (lf 1859683) (lf 8412697194487219961932) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7305586267904576503816) (lf 3227975) (lf 3227975))) (node (node (lf 10773132750418740527108) (lf 126455917625396) (lf 891813892698193962) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639368545190641708) (lf 1103489669972656136) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 3383707) (lf 882780300735184904) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b84359c6b30e760b12a18c2e726020d32a17c7ff0ead1f4e1bd833506fd1aee39386bb0fa61832a16c0f301e237c2a15c27904c550a61739427a65219e2a10d4210db1509613194238e6250869e282c09c3709d470d541f809e4adaa0ec03b00e9506e07993d0a833190431a937d06520dfaa0bcec10b663c92a0ac7f90db1504e1819356a8231a1473a8e870b664b64741540f8dc21cbc068815904cd503607c940b80ae02ca35bc08b2816019c9ef8ed703621adc06893530dca0e0435d83790e4e0c0c115540b80da039c07880ed1bee4da471046b7a7be3b5c28281b10116019c9aa82730d6e034407380f101da37dc71093f727f11ade139808b00ce1b8c37286b70d761c0c3c787270456089c181800f00264d241bf815f0862036c0b78445013602e471054098112019c0f193e7280f098ca02c72528071fe439853bda77a1c9aa00c1d107414ffe03393e6a7bf11d49ef53fd834a05cc068809f27f71b843fb86d6a7f3023402680b2a7ef01b404093f58d161a24026804f03414d9e2339366a767117c2318f248d831c8c39586b30d821b2c3c193b2a7e71b9406853f181a21b8437286b30d761b2c3bf93b3a76601e29f7c7e70efd4fb639193e6a7d74ee416053e983ba09c29f3c1e3044d4d9e046868526cd4f961d484c908094f7e34293dea7c700bc13853e1a73e3a529efc4e70ab94f762d78ef0a7b71a1422f846327b33ba496c8ee4a7af03fc9eac57903b54d560479354a7a715b42ac53d181a21b84359873b05814f3e96c8f28a79b0404083933d1ced4f2e74192d91d0d4f2603a800302894f1e04e82bf0db24f163fc873ca787024c23380e4a7774eec06853c18fce1be29dfc6f9277b1f9c37253bb8dce4b240a253b98d821d0a9dbd3b51d1206d472a53b5835a06c473653b3800e10029d8c087011239da9a7c08d031a4d3a9d7c7f70de94eb6032803d01de4eae03a80d126a34d4436553a9899205229d3c7d50e0d4e960f88270a73b0c0c1c0939ca5a74b4c15f53a3853a019c06893530dca0e0435d83790e4e0c0c11253a1835a05129cfc18127094e7615f92d304494e6e3fb8722a7331fe4381539785260a5c04882b127254e5614b939383d609c23bdc7f70ef54e46068938f8e064e363fc86e2a7171c1c3ea8792a7131c5c0e453478d161a1c9a35387838e03449a88716a70b1a149c1c08f02d14e06345868707420de29a5c6410c6a01b4037832926954dfe35986cb00e94df61c6837aa6f7042c0a6537980ce05149bbc22526eb1bec3ea8728a6e7051403a93718dea1fdc365536f8ff21bba9b6c04d256d4d7e048935ea6d711ac0725369809a02029b3c44d087d4d9637e81e3044a4d8e360872aa6c31cac06886c10dd14d563429354a6bf0ac4136535d862a4d6e1c68378a6b3023c9aa535783c608929aac11302d94d4e15f80d10e764d463fb86e0a69f0154059534d8d0a118422e8f2f25b23cd29a5c0df06fd4d2606b837ea68f035c1d0837aa68b4a2433b53438d0e186a9a0c63d0c6a08dc2e5533f842a4b5a99ec6852677023c0b6528d8caa4a3299cc2b906f51d5634383750c3611b430b46c78d8e1d5299bc2e926034c043ab53358f3e19ec362c6c50fe54c963d4930ca613195499587a9a64a1ff2364d3090d921d5c3d49333869a189c28453318cae176433b532f82ae05e2996c79f05961b143a582e8a657195435152f5a5ea1d5a994c7eb0e8f1fec3a353278fd619ea990c65126411b0e3f686c30ee20e12992c6c90fd219ea991c66307ee133a990c2d905f54c7e08f82e8a63b192c3528682a637189c17453198caa19ea98bc1ed00694c560e185628edb1b243b653138ac612243df93118f3a12ba987c48b0a114c3633086a2a6171b24984c76d070d1d3e3ff874ea60f1584982c79b0ff61ef23a4c749070e1b0c3b853038ffa4c063ff8744a5ff0b2417452fd8a4a1a623f0c7e10c511e763f7879ca5f71ebc3e1875ea5f31e6497bc7ff0f514bd63ff87e8a5e71b0c3a9830c8f471ffc3d152f18e1e4bbe3f78748a5db00bc0188590a53718f4317929aa5d70d5c34c4269856209a2974c2af04d54b9e2b092e58fda1fbc3df52e38c9a168a970c66106ce0c2a96fc48909594b7600d803107c54b6e0f5828704d1138e27384e302390bbe177810f02714b66049846f076a110a96bc65106760d4c17c52d585824b4e39192d18fee1cea967c3550d314b3606c81d4a5971e04964c7d50df54b1e06e80e1006907b60f681ef0c914b16038846f08194b0e17a8138a58303fc04052bf81f6074a95ec47901c94aee2358554a57303ec0ea52b781f61ece03580808afb13fc95792b48aeb1fdc3d9456f8afa15d434c45698ade15a434c52b59c0e141470452b38ca208542d452a581260ebc95252b188d201c41d6840ea55f15c4956c46b0ab14aae0358469081d4aa603592a781fa0202952c44b08ce10ea951c46908194a8610e820b00694a7e299835d0d314a7631f863125370d5c94cc5330d314a5e159826ca52b07c413447c58ff61f12949c52b0d314a462a2850f08be1a7a947c5c524f94a3633c928b8d424a263f492878ffe1ff2942c6590cf54a0e32d867aa503126c24e8034a4ff19ec31082e6a4bb0b441b1834aa3bf497492985b323bd49f60f882af047949ee29b9279891e141a93bc3f7083d) (ReplayFast.packedGroup 6 0x2dbc5e1836516f20cd41cc49af8d1626ba64bce7d0d1623a44d7c28f047e39ea4d5cc59195523a67538b6e8c17095448493cd0d161a1c110860b07020e641ce8335068223a2484c68b0122023414988b891d339e49e68e7d053e0954342890911d2325c9f487230fee1cec15f80e701ca11b49578e8d0d3a3a22484c9091cf24f3473e829f04aa1a2c1b58307178626ac6f18e55029a00bc1388e77051e50241088e8b0baa377a484ce79279a39f414f82550d162dbc4848c4719d20c1c72a814d005e09c473b828f2812084474585d519b9182e518860b1ce24f34a398e751cf239f412a89af01ce03c40e993f71bdd26be62c8303053e51e41b289af25aa4fa603393e8a8f3019c49382bf0e7e1f9c39393e9a6ae08949f48e768c174f34a398e7500ce39e473e829f04aa1a140d4838301e632ac4928d1d1a720afc9a9836b0e7e11642a287e71d121c9c9ef822b28ca182c74654739cea39f432086351caa0cb4183947198b2311aa34c23f051d515ea37837a9d4f2f0c1b58b5e98b331641b1836b1a71316664b836518b11db63b68756979f0d9c6234755a6520b9a12ac25514611bbe13387330e621f9c3fc87270e7a0d169ab836705890956320863504aa51bc1a286ef26aa1d52377c3451cf51bb632f853d0d450d16a2b8255868a3b7c5e783451cfa4d54731827325ae3b3412a86ef0eae1ffc3a2827504ee389ca3a8e4702061bb4619c2cb05cd2f3e1a286ef0eae1ffc3a2827306060b446198bcf25ae3b347538eb91dea08fca348eae9d4f0c0c5e7827325ae3b34753946984ea3b7a96bc08f28e13a9e77a808f04e63abc17382451bfa3b7c7538e2704ee3b340f5826e9d4f03c4a3b93551cc651d47238103287a51a4a3c4c3386060d1473e8bcfa8de0dfa1a2c273068a2f3c18182d106d60d8c4d789ab1a7230cc73b826f005e07c473a8307029a3952619c9af06c209cc320947b25ae30cc753947184de4fe6017933c9d4f18b431e94851d4d2f3e1a283610dde1d5c3ff87450d16190431a8687179e51cc1b2947127f24d54a3f53f984e639dc9fc8091290151ce1a2836104e626bca3993551cee4fe4a40c1dd04dd51c6316863d28e20cd41988bed05ce07dc2d29488a8e318b431e8c5928e20b9c0fb9480979f0d141b086410c6a0b545e746ef8c8218d43778361068a0d4416a82d1179f0b2c9fc935528e60d94a418bcf047e51c41968c58979f4d54047868b0c5a1a143208635064e2f3c17d810d02d9520e3208635290651c496b8327179d520e345862d0c822fb462c833105f14fe613986851cee0244137826d003a00cc0f581f101ae038c14c82b3088639cc73a8e791d1a3a1c13f8067044a022c22f8e150e5602dc3db84450f2a10cc1d384531cfd0d1612a83452906521c1b2948b1cf64fe411f8def1cea39e403180f1291f4d5c359c6b30e45523620e803f00f1522e7398e7b0c5a18f42d2948918b232340fd9470a9130cd41988bed03f634baa43c62d0c7a325ca448e7329160cc4a43548b8d1618b4320863d05f2521aa44ce7b135e09cc19a8e791a7209dc1c18e151ce203dc02b80b708fe076aa43cc33290b07ec2d28dde868b0d14a41c36b155551ee3458687073207dc1a0833b1bc630cc1738c958e9a1ddc3fa9282868b4d541a283610c8218d4a39836528f607dca41823f065a3164a388341192a0b9c32a947ca9074d5434586410c6a1a1ca3f547ba6aa1a2c32086350d0e51eca3fc32707323162a3dc64128f60cc496b8c58a8f74d54a39862d0c7a51ec5e78c590682325432a947f290307ec2d28c8ca8ff0b9ca3ec74d0eee1fd433d547b8c5a18f419a85a50bf634baa39c62d0c8218f431a8c97064e0cb411f85a50bf6377a377c34d069e0b5c16882cb04aa1bb637786ed28da37bc73d93f9848a39e413a8e728ddb09cc73e8dfd28f6389c9aa8e6301ea4fe40c08e97034e51d47238065028a1bd437d87f70faa1bb4394947926ae011c75c82411d5d1bbea398e7d28fa3a5c9cf8e2701d21bbaa3ec0ef0ddf51dc03180750d9a1fe437794791c4e51ee13b8edea8f3023c34294751c8e04940b78168a8eb023c3429474a8ef023c34280390076389c7239475821a06140b55473a8de51b41bd8e7b28e30cd419d8bcea8df0ae49a147d38fa60e82a36d3550c8218d49a182b90fa61d561bf837b0eaa0ca2a35c2d106d60d329a7c0f7269d1ff63ff87fd265551a637787f90d99519e73b85ef1d0d4d1e07d9346a56b4ad46f753cda8ae4f349a182b926961a2c343837b0742093c12480fb00a20202a32c63d0c6a518e2e78616a8c311b4072545f85360a7475a53cda6860ae499c837f0eab08dc3aa53a980ca3b5c76893cd036a4ea2a2ec46127a150ee230845d2875516e18a837ea8b3043499e4e39a8b238e470981711c2938e60bb81731c71516671d8e7102ea385aa2ac06d28a9515e9a182b90fa5515618a814ca8630b2ca18545380ce1b9c39480d10c1608b2a28c263289f03449c68730a88b1fdc3974e1ba88a386c710544d8d0a3b5496c8ed0a7470244158826d04e209cc0ee93a2a8971f9c3935449828a3972a23c0f101da3792a22c27f04ee3a9aa21c71b28831f9c367543f8d0a381c96c8e04a87b019ca0e543b9d824b6475e543980ca03449df8148a86f1a1426184c90aba3b0aa1ac0d12867)) (q (ReplayFast.packedGroup 6 0x53ea713c3ff0d67130c0a7425b82ae056c12d8e2729c6037c15c86b31e19538e73694e31e1a0dfc1bd8303070251cc74e937d1df9538e1a386b31dae009401082709c4f055c0ac808700c6538ca75829905720acc7138ecd29a63b7c074803904ee4fec04e54eb88da1a14a758093087e110c240802701c953ae23686170b56538c282825b02b6055c0ac808729de3c2c7748f3306fe0dec0788303070251cc74d9419292a52d476a8f2505361184a7054e38a0a1a141a394eb004a008401380df01c209c4a71425b80da096c3598f0d0572516c77e46b38d160d1c76b8091056609b413881eb08da53f212dc06d00c61a1428294eb04b653b415c837f06f60c0c190838108da540c30b92d90b563b0477480f1053a1aca12dc06d29d614140ad815702b2021c031868507da1184a7f846d2a06389c78580e90072024c21f8443088a0e8c04f86db0db21f9c3fc86b90dc6005412d80d0aa0711b431e863505720dfc30b95018642173aa7fc06d0d0a11b4a798ed51d9a024c21f82b929eb120407254eb8a0a1a2c1a394f529d60244159826d04e207aca7c8f2508d253f607294fb81f20a5aa7cc091056609c4019868508e6110aa7bc5ab26c153d61a3850502ae056404380630d0a0fb423094f501fe11b4a798ed52976024c21f80e900720394222809f05324feaa7ac46107da141404380630d0a11b4a798ed51d2652ec049843f01de00e422293fd053e3b22a79c46d0c7a18d404893510566518aa78d4b51dc9537679d84c91cdd389e7868e270a0a5372a5dced71c421414a5d46eb8dd60342a77ce6d0a0a39aaa76c6851e0e3c3496c85051e1553aea2685051dad53a625f84fca9cf018c0a3546782d2519c74654e58bde10d2a58c2a52961538e2218ed4a9c3106c9f8c06327e14ece13c82649e5f4ecc797845b1e69537e37080d0a9bb4d9c78554db87060d1c5b154d9a96e0a7c76654d781a24f4437087f70e7652b476682751d5d53560f19360a7971a1422e8461279550ce06883832865534e342845d08c23c2c96c8f069e233c4415582ad1d713c4676282a91e214f3e9e78f30a9a309cc1605361a6c2089a359c6b304551f7e3fd87df0c5132163428c8506c60d9c66a54cf8d0a3144690836b1945533622983ad097e0f8a961c05b2585530e03194c2a9970d1c1b754c9a8821cfaa63c3ad08195316031807ca98700f403a54c181de52fe14e9372a97b0224042808b1c4252ee9b38ed4a973018c9d554b7854a0a6c76f537f80c64dfaa5ac5c50c2d38fe01c803b1c3a51d471f54b380c65232a1dc685287552c61568edaa95f03c4a56c38305894dce03193c90f6e1cac112800f000a4dca9e4c0630da61bf49e4534d88ca4d329ded3bd045532163428c8506ca30fa3b3c7d50ecd4dfe9bf86e0a9573b7c1838e5ea9534f04382538d802a03449c686b4a94f1ba413094a58f6e1cda9c9c0912725528e03684db029d527e0d78087293d52860f58292a8ab042ca2a47858ed61e12a4fc36f02ba52763b4949b8f6e1c229fdd3fb01a1526637180d0a71f0d1c068938f02b9525e76483471dbd52560489350a927510c0e3549182ae2a1aa45d4410db552260838144a90f0d1c1305485891e14dc284548381120982a3fc6130c7a18d4a3f5481a67a04340d1547f88d21722a3dc365070951e640087598ff61d62a39c06301de069c0e3814527821c6aa34c7d50e69501e131809d27ef1cdc3db86dea74b1fb43b8535183e20abc138530b94023a9e539812113991afe3db86be9cc703449a880769cc3006c02681a302d51b16362879e98b34b942b14bcf8caa19e24d5c8010f571fec3d54757a6161d5a3f6c7ef0fd9242637480d091d339f49aa8e628f3739849aa8e7a8c171fec3cd425585960ba20b4c255279a182c9aa88e91cc626ac74b81a700ca3b7c484868b0d121a140b68169005e008c018810d034631647668bcf1d4e3c449d2845908be110c78553a585360224a0d4ea788da03e40724bcf9dbe3b3414d808901e6242434280e308863c2c5e782b71d72078ca124bcf9dbe3b3414d808901e62f3c7884c59a6aa398c0d380f300ca1a1496b82710162038c14c82b3087e3c44785808b179f117c9e849ab921223a476f868502da05a49cf802f021a05bc7138e47010a03b4020809d0db21b5c3fc87f70e7a1cbc4d5827105320b024d5ce27010a3b7c766829b04c6078c0f08eb91d5e08fc77a48e9a6aa242434586850d0e2f3c62c88e913560e740b6939f005e0a4c1388c978566186a62cc9090d16190431a832d064e08cc9d2823f066a0a3c9f44bcf92121a2c320863507024fa45e7832d064e08cc9d294688c174f3473e8ea70c162f3e1c08c59179e33aa305c255279a39f475388e91cf20a7c345868713560e643058e772762325c1478e75048a078c6f7826301e24b4639792d1057d182e343868b279a39f475389ab073a182c1598e8d15561a14a034ea78c1639e49e68e7d053e09543208635060608cc73a8325065a019c19a8ea705663a349fb8e7103520e0c07989251a724d4c34e84631d124f7c74153f79d1a1a14a3993f7280e34e2a39ce8d0d0a33aca03c69d255e3a229fbc36515554fa65b78bc306ca2de2753c0671cee4ec46f1c1e3135f501c9ab460ba79a09544d7860b1ce926be73e89090d161a1c9d28c97135e) (q (ReplayFast.packedGroup 6 0x96c34586850c8218d43438ef11dca23f422e8eed255e4f7c1ce832d190b3214a674ef1868a116c2308ee92a0e3bb2574c34508b22ba49a68ee308c6117ca848ef09e530e0ca674ef18d0a4f3a771c6851e5a3cea76cd3db1de52ba61a286b71d9a2ba4a26845d1e723b5a574c4611e522ba476b46b788b24ed2359d3b51d910d169a1834505720dfc2368617046e0d1415c86b30d6e0a6c76c837b0702021c03187d31d8606c4a1a4ed98d661adc14d83451c670ae41bf830306f60e04715c063291d1ade1a282b906fe0c0c031846d1e2a3b8c76c86b7296a0c84a828ed108364ea235bc6b3068a0ae42368ee30c2e16ac78a8ed506fe0c0c043815500c618f431a8eb50fa6173ca2f93bd0d6e4eda1a2d3431de2021c03186b3068a5254a6c80d10dc61fe43988703056e518c715846d0c2e54342d58f0729c23c3a715c2b700de096c0438685068e24040b1800f04c209dc2368f150c2e0394a7785ab01f238cca868cb31c55518e15b949508da185ca8685ab1da2538476c4345868a4d0a751c273057d38760ee826f04e64f421a2cef1010e018c7519463296e034437087f70d960d147838eb903c653dc9588f05291a3c3a1a2c08700c6034437187f90e621c0c359825b0d0a0d1c66a890102c60584007816f04c209cc13b82751c3a018c06886e50fce1c9c37087f70e760d12a31c46d28c64ed476654639de211b4359808700c60a7c06886e10fee1cec9da82c5295a0e049eb8e929de306bc0d295192a513a8e77894b70d66096c04380630d0a034437187f90e061cc4a318eb9068e24040b18161001e05bc130827304ee09d470ece1d281a3a8aa31c6e50fce1c9c37087f70e76018c9ab93e7060616c41628c851e1d3bc61f686b308da53cca318ecd035e54c420d8ed88d671acc9a14ee38562538a359c6b3010e018c23682b929c60dfc30b8ec9060616ac77194f11d6e1f4c1518eed03624ef2771c2b908da185c1bf863d0c6a0fb42e783131db91ace9a18edf035e11b47719495056e53c476486b308363bc2771c46d1dbe06bc12d808700c61a14a2d80d10dc61fe43818ee311fa4ed476494972a453b8e76f81af04b6021c1f694f31d92525c359816302c21064080810502de3b8c722805d097e04ea9ecc347060e30fa47ec68527b11ace0438063296e034437287e70efe1b8c3fc870304a6096c342949711fa058c0808011020e0ffc3598e5eaa63021c03180d10dca1f9c39386e30ff21c0c37087f70e761b2c12d8eb51d9a01e4001800502c608941b182c4aa5f3bb42648e5ea7530fb476b8ed51cba0ea49d484c90dfe1e141ff4dd19dbe3744779552da8be0a8c75b4dd18d0a0d1c34e8cd49b8b0ea4a724db59ba2371429e8db4aa5713240a35529835e06c47865527800a01d29ded3bd01a154961519356aa4717ac66955218efa1e3e3fc878e887f024c21f551f89be053aa8ec06301a21b843fb86cb00f200149b047d3a6860ae41bd86850d161a1c95787d2aa3703449df8146aa331a14a8b546587da5192a31c63d0c6a0a64a3154d581a21b8437287f70fce1b2c3bf94d507fd545e9578e96aa2b1a14a89c09308854d2e9a580e4aa231a149578e94aa1f0adc78a550d856e52d2a85c3831955542634284591e5953de03194f6a9ab001c03c4ecfa82e5352574c0930d0a11c422183af084e0d840aa868b0d121a1ca268ecf08324d9c9578e21033e3a4c1ce81731d920e0c574550788e254163428f2caa07534413754ff89ae157212dc25b0d0a53f62358f2ca9f70c1c9b954eb9e5253cc7684f2987da116c794545b853e0aa475b53b58566538a79cc68508f23cb62b585589e5353cc76a4f21860e50e278ec267001e057278cc30306fd096e12d93428e87119c22146ef80720282374c0d10dd21edc3eb861084b7021c031868504b61d0c377809325b211cca7c84431e523b5c1d78f1d007e10649b38e3101d23c5414c82b71dda3b0c13b81e304c201e4a2087329e2b024c239868529d51bbe3a1825b010e018c7988f1505320adc15c82b31dda3b0c7868ed701e2078c0d78f191e523c8421686ef19d53c8603180d126c21b842d587f725621b2c78e948d1e713c6622d93610b623ce278ac46d0e863cc412d808700e63bb4a718f391dae3c540d793b51e1a516c1bf8321049d3c5614d80f10c2e16ac0318cb31e5252d476181e327ce4d84393842d0fce1ccc1334cb381e2116ca7047438e86038c06d85050362096c04386851e324b6421f844b08fe32cc7908f15083a3cb2790c41b08323c82a7ac0f101d2389278cc2b3056e0a640318ed51dd23b0407881e30c2a3ccca5d8f2525623c6401f841d00f21b2c3fb872f04f20982a5dc0f108c216c4a7047438a0a06c40438063297611b430b85ab29c653d47858ed51dd20dec078829b07020b1439f87430fce1edc39386e927ce03447608461296a3c92a7ac68529e932ce65b853b196552ee282825b0d0a11b430b85ab29c652eca7794f5812653ae221802729d553be23694e329de53d4072806f00e25192a7acee90d1653d2a5dc5050362021ca2694bb1d923b6423080e9053e5382a71c09104e20094a7154f5811a38b41498277114153be7748ed506c21a2c34380ff01f23a6c1ce94ed9c5a0a4ca6dc27729b553ae342809329ea10faa71c68b012209b413880e503d6) (ReplayFast.packedGroup 6 0x3c403c86cb0fee1c8c6e893e68df7096c0b486fb1c3a52549d493551de61bec70e949527521a14047816d021a4f6ca58896100c638d47928e4d1daa00ec044937f01a211649a694ff1e6138d637d8e1d292a4ea4342808f02da04349ed94b100c6022c71a80d108b23cbc22e845f29fe3cea71ac25b02d2525403186e10fee1b2c71a85ef283a390271ac6e10fee1b2c031941d1ca538764b086fb04b61a147888e1d26aa38d40d981a9068a4abc72b4e358df625847888e1d27b64d54a1a86fb1e22258470e808f26aa4f6c342816d005e040478a8e351c6e117422f8ee29c6f4b5c0458685011e05b408093db26aa018c06886e50fce1be471f808b1c6d38fe0318e5f1d423ada71ac685011e05b40809355277e3b1270ec25b1d1a4ea473c8e871d0639d4045845f1c3a06cc1a293df1ca93876078809104b6018c06886e10dca1fdc3f3873b0e4e38d472a83071c3a089271ac0f1012238ac01795029c5701c4a8f49618df6096c0b48961292a4ea49aa93db1de61a14a5894fd27521a14047816d02024d541f68f2f04b605a40318e2b0116034437287e70df238d471f85ef29ba051a71fc0632a563b5a71acee51cdd38ae0318ed51cd63cc404484c92a35258637d825b1e2238fc9aa8961068a11ac9f049618df63c4471f8685011e05b4080802f26aa4f6c78a8f2d0df63c4471f808f26aa4f6c342816d005e040478a83ed1e5e018c4b080d10dca1f9c37c93dd0df63c4471f935512c21a14047816d0202190431a832d27b60fb47978e2b1c6a4b5c71bc2731c6d258631f863507da13a431e85d301163cd47358f31282e13244b04e3780c64f4271acee92956397ca97808b287138ae71f808f26aa4f6c342816d005e040478a83ed1e5e018c71b8e2b1c6a02247674f1581c609c478a4e3f87da3cbc12d86851d1a3a1c73a93cf0b66022c12d8e7901e2538474546fb84b61a1423693650df601bc15b950d1d06023c9c2816d01ca0434a2446fb88da4ed49aa93e108da4ed40479355270a4f6c342816d00460434a2682b30202516c0318e3f0aba130c9f18eb51cb63b0404481470df61f5437393c901a14f8e236868526ca4ed4047935527b605b4011803128b64f8c2078e68a7c711b43428e3f0aba130c9da808f26aa4e149ed816d00460434a2682b30202516c03185ab286e4f9c04481e30e5653dc3db86fd279239ac1838148a793190431a832d04b605a434586850d0e10b464292af073938fe23693b5011e4e149ed868502da008c086944d0566516c03193c91d6a38fc761808928764eaa9e4c46d26ca4ed40479355270a4f6c342816d00460434a2682b30062516ca1b8e69081e4f8c0f1808900c616aca7b93e708ba1cac73687b7060e4f22a26d44901c939a6a7d8e68a8931a2c3449448a86f53ec72e53b584b63a1c12d93b51cee17ac0b4536588da1a2c344868526ca023c9c2816d00460434a1b82b701ca512607f80f9034550de236936526aa4f849ed945b28ca0acc71b94359d824f8ea7d8e6aa7c3096c34281b303520d149e98e56a7b703bc07893e129e938de1d4845b0116516c342808f02da04049aa806301a21b8437186e50fee1fe43f386cb0d6a1be439393db1c6e4f7672d9437028d38de342808f02da0434080935500c6078c00a803b1c6e0c1c9ab53db8d0a023c0b6810d1c8250f475a536588da096c3428e791d0e0a7c0459365056e185c2d58e8b19664f3e0d48345255e39c29b2c25b1cf21a14796825b1cea022c14f83451d1252ec745534ba96e53647644edb8e863c2a762c0631cde3b6c76281b3060e4d949a553bf8d0a023c0b6810126aa096c0b480630116117c2f78eb51cba0c1c0a286fb0faa1b9c06880ef01d23a4c9cf8e209c6b096c1a28685011e05b4080935500c63b6c79d934b01124d3437d87d50dce034407780e91c694ea612d9466a6fb0224a1c4ed99cba51cc7494e2b8c6a18f41f685d31dae3b647154f1588b2096c0b480631e2a022406886e50fce1be49a585ef1d823a84735534b80c639bc7508ec49e2b116407180dd00c6373475a8e5d01160c1c06893bf28913bce0d98e6f1cd63b962f78e5c9d430c1c0a24e359d424e7c71a4ed99db616cc75a4e2b9db63ad472e869d060e324a6e8c5b11d151dee3bd86ca99ab023c66a4dcd84b61a147438ed519ab4f8c0b64345836606dc73693551d11096e1a280e701de03c412d94f51d2a02349a186b3857211b49be934a84b70d1407880ef04b61acc66a95111ba23bb266ac25b068a03c435980ef0d0a53d4a888edf1de63b240468eed26a21a7475b8cd527ba373266ac34501e21acca7a808d1d924d4431e86350b951ace236834501e21a1412d86b31dbe0d1c5144ae9a7321df21a2d34315d20d1422c82b906f60dfc30b83810606335478a8237019e1f4c76c8e2b28763b0a76ccee908ba3bb266ac2b90d6e3c5476a845d0fa63b5a574c34504b61a2c342868715d23b949a68ed927520d1c6698cd50c0e3cec957839d1d424ede1c18ca2a7530d14772934d2a123c32772c34508b21a1477293a929a63c34a7f8f06a7532ba41a3825b0d0a28a2772cee515d20d1422c868508c24ea47968f0ca7530d14230845b04b60d1ca8482530d161a147989367052638c4778c27716d53b961a284591dca0adca788f1508b63ba2772cedf068a)))) (q (q (ReplayFast.packedGroup 6 0x32c6f7945b048a39cc3e980ed11391f4e0ef806726c24f442d582750fa6185a44ed36d1c291f4e1598e768c5b096c7438e7d28b639e43458687073a39c43168e7d1cea05a432086350fa6116c2168e831e524f7c19647d3811603cc0d4806728651e6e04892968c5b096c73e8e7528b639e473880f31d0e022c0d480671d124f2ca19425b84b63c2c3cd93430d0a1f4c78685051dea032c6fe80fb00d618b431e824511fa3c142d3889d1d5e3b7c34586851d9a0a3c13a8bad0b363c3a47ec05325511e6e12d8f0b26863bd475c8f391d2e06940658dfd00d6021c786845d01fa1e6c44ec091056609c400e80808f37032c6fe8edf01e6019c14e824529ad1dfe13a8b6a84b7096c9a146b780ce089a136c0910d164e5413645a38196383c6fb8df10bde0d1ca85425b8d16096c04882b304da09c401281eb052e168c07b94608b47096c3458091056609b413881eb052e009413986b728b606bc043877f0b46032c6fa8df1285a019c1c193528eff032c6fc85a381ea5182130c68b0526032c6fb8adb1bf1096ea2d81af010e096c7608ed500ce078c1a385a304c2032c703804d01964adc70342619daa3ba43458685052638b413b80ed16d609845b887310ff21b8c0688545255e3cc22d1c0cb1c0e1a2c343839d1d36110c07a804d01961ecc70344439daa3ba434594ec84b71a1447e92af1b9a385c3cd936d01fe1a14957945b010e032c6fa8443256a019c0f1877f04b61fe439287630b46504c64245a380da02341a381af010e032c316863d0702532c181814d005e006c08081630e0e1f5439a826104e609d405b8df308a60cec2d1821e8f370d1ca2d81af010e1a2c34282931c361e6c13b80ed16d622745b78505085a3b0c06881e3294d386e0658685256a3bc46f24e17868e1a1495780cb0d1637e477685050efe09141478eab16d609ec9b68e249b9b03fc34292af28b606bc0658df71d923ad476b806b00ce1174282877f26d2032c6fb80ff010e388407680d10dc21b8c3fb87f90dae1c0c6e68dd18af207526e6c0ed010e05bc0af82450006386c04e48fd9e7223f256dc0cb1be2536c6f249618dce034247ec6870d160e7447e89611597013495449618d161a24149819f12c20d1c5658adb0a0a3a74a6d8e3095b71a146518b6b070609dc70b4acb8d0a3a547128eed02e6141456f49618d0a3b247108e931dae05cc1c1850515dd23f606586851bee37e46f892b5068e4eda3e9c47927a51e6e34582930d0a3894718850516d6386c122877f8d16190431a8687064a0e64642474388d2039237dd3fb01411b96565836715b5110e3208635065a032c3428df51bda37f495a93d884b71cc40658df51bfa078c1a385eb04cd032e37d946d0df623f437d86850196024c372935502da00c422180e308e20dec1bf941907020c0c12d46e58e86032e06586e526851bce3ea86f28dcb1bec9aa82b906f60dfca0c838106061f4c12dc685011e05b4080938502de4d54372825b28e606d474e425b9cae06ac73640cb8dca02fc06586fb04b6018c73a8e790efe02449af82b104e209cc1bd837f03ba4e723bfc25b0dca02fc06586fb275238cc73b46e58dca1dfca8793428eff1b9404986850efe05b4018844308e64d0a3bfc6e50e87096c73a8e79053a25849a146e58efe1bec3a182b506fe0c4c1bd94950d161a1c372879b011e4e149a183a1039e1aca3cdc25b1cee0a6c73c46e58df61d0c15a837f06260dec03780630d161a143438dd1011e4e140b681010742073c07284590dca0344044808b1b991b9637d82b506fe0c0c03186e50fce1be40a286fb056a0dfc189825b0f35374637d874311fb0ad41bf831304b639ea3a1c7430eff4f6c078825b1cf11d0e37d86850e860a641bd837f07020c0c3bf808f26aa4e140b6941902de00bc08082712a5a3b623bfc25b1cea0a7473c4743a6861dfc22c86850e86023c0b68023270a1beca2c82b928991dfe37d874328de1a14047816d020200bc9c2816f26aa1bec031837b06fe5064138838106063b6404480d10dc21b943fb87e70e2e1be40e381451cad1d0e37d825b1cf23a1c73a874308ba1f4c744474384b63a1c04586fb00c603449d186e5275239dc3f382b90e4e504c1bf46fb84b61a1437d8e7d011e05b40188edb04b61bec4748e7d0d0a4f6ca3b808b0e863ae4a4a934b26861dfca5c81b5034e545c786477f88b2116ca868f068e87096c37d88e90e8606d40d395191e191d0e37d8edf04b623a473e8685011e05b40868e4727b650f436587f70dea1b8414e808b0202018c068814708b21174261855d1e191bee12d86850df623f403794952696543c6e8868525b2024c12d877f0e863a0a3bfc685012638743a1825b00c61a1473c8e5527623a34078846301a21b943f3877f08ce54541d183af1cfe10641ff84c3099215747444e1d84b6018c9aa8e7927623a34078846301a21b943f3877f08ce545401883a3075e39fc20c8e2691fb1a1437d825b11fa37461a284710aba136c9f048fda8b61a1437d92d9084e096c6e888fd1d063af407893551cd1374637d8685012637443a1c16d00621d0a6e8d45b12c2109c12d80631d1a39e473a941108c603c42339515075e39fc20c951d0d82002c11349618d0a4b6412d806308e653e4a8a8031075e4cf473f8e791d0639d473b803f0832) (ReplayFast.packedGroup 6 0x57c38287030fce1fe436786f90e4e1b8c03a807d29ce089c068803f07e616ac38043718d7e10ac8e991cf1f82457488c829f01120d1c03180f1035e041c383816302ba13fc1b8918907061cac8f58adb0e661cc43f387f90df21c64a7381cd0986157c2ab4adb81e2018c044829f04ce001403a87d38d9e1f9c39f94ac8e57041c044872b27650dc60b78089053e03dc3cb83710dce47aa1b8c7310ff21d8c37183708f2f0224046826704ca0784139940b23691cae39987310fce1fe437c86e30f2e051a383c0f100c60d1c044829f0e0a1c1c3f387d50d9e1cd4395477f80c601d2395d52704cd10ae35f806705521cac2158307220a44847c0911f010e06bc078834703c6099c39987310e6e1f9c3fc87b70d9e1c8439386e30e7a1c2411380d10b5611643bf84ff0fa644f49e994ad22191f4e07880d108c244dc9589133007e01e420e913e8eff021c0b181610202000c082816f214a015409c82e505ea444c13a81fe8e570aa43958f9522d2441407881b326e51cae1548067010e2b6c0d782a90fa647da373c56d03a91afe3bf86e70e561afc8e991cf1f824574831829f01120d1c07881af007209dc13287310e6e1fe43db86e30e7a1d8c36f809d02de05cc8c4837123d637341c08caa9b9b0a7c161437181e2018c14f80d10a8a0dc41c0889d8af2075a35fc3070d7e4412395c77f0e561dfc04381af113a474c8e78fc12232418c14f834700c609dc13287330fce1be4a444cab8ada075a44ec1af010e019c154889d1fba47dc8909079068e078c08380e90072099c39987310fce1fe435c86f90e4e1b8c00a8149045a0344642c3a307f2130c2d58459245230de0388414913b0aa40338087113a2b6e1a381e311d3099c39987e70e4e4d5a44ec2a9035e1f4e88f8fd101e24dca3cbc54101a11dfe8ee922122e2481c7f89085053a021c0f180f104ee5092380d24b25624942373c7010dce1cae8ae9169208a459403382a9010a09dc6f146e78e02021c0d786e7035e021c154872b23ee44841a381e3020e058c3b4c6d904cd1cae15481af28e20e0439587688d371a6c33d4769835e021c7e88f81068e532c083949d02c51cae07893730e551d962ac855b093e1472395c2a900ce021c88f9037068e4d5c13b940504c91c06380915d060e4412380c087035e1afc373d1d3239e4464831829f068e041c13b816304ca1b66a3487068d7f021c154830722423e0488f903701e20d1c0f182772846099a2d1c7b70ed10e7e1548067035e532c1cf9356885f526c395439f8e4e1f9c3b24397873e1a441cb442ba3b60c1c89343458a7a2e8a130c76b0f2d096e3fb870082db09840b68efa82ff4d5c12c92d282db05b41308ef482db096c1a2817f0d0a023c0b6801b256d0d1612d826108860d14035808f0d161a24342938502da04340d180f50101098612d9355019609847038f0b1dd239ac121824528b601947608eb1060e077c112872b0f6e1b7c215939f270a38b40b7808501da09fc021809c8857096c13080cb1c0e090c76082451d62077c785945b26aa39ac0328307044a1c8c3fb873b0c8218d41968ee902aa05a43458687073a3a6c0798383186e0afc12c827325ae3b52130c08f0d0a168c0358243048a098407d816d00360202130d35504c2168c0aa842f11d23ae474b8edf1e1e3abc0d380f3267a077c14e808b02aa05a40188101021a391c02386d926c2089c21586be8db316ac2d892ab1e0d10be343868b073a4d543208635065a022c0aa8169190a10b4217935504c2516c36c808f0d0a05b4080810d0dce3a447478e3b060e077c02382250d7f005435f872a8dcf1a14047816d021a4e140b781b328b64d5413086e701e60e0c9c346e784c23adc7228eab2956077c9bb857c8db34d5472b8e5f1cb206a4079838326a609cc13a92d71cb9168e045815502d24d5404780cb0d16190431a86871bfa37e46f6817f053e01940d9839d285a37c42d1838325ae4d44139832d26a610b4794417f81164e140bf816f273e4d5406586851bf237b4a238de51bd20a7c03281b300821b9c04e86d90ff21b8c068845d255e3822373c0cb04e609dc96b8df68b474d540658df9285a37b46f881b30706168c6f4810301964d546f6806501161a149c2816f038e1c6c38e87e70faa1be4373814701a2130c22c845d0aba38222d1c0cb1bee37e434594751bca0a4c13b85eb27d115f608181448887032c6fd4345809e023c34586890d0a3982130c06500ce396a12dc0cb04b609846f782431cf5098612d80cb068a098412d94950d161a14221857d048609041478efb255e0d1c3428edd1dfa14145b582751d5915f6221834704c2096ca4a80cb0afa168c11f8dfa8b47032c6fc868b0d0a37cc147877e8afb032c2be444384b652540658df704863b2a130c26104b6032c1a2cdfd04863bd2130c6870d160e7412d9495019609847038e9b0886013403792a684c34d0c12d86870d160e7413081af292a4d2c9d8806f068a168c1a392a70d121a14027804d27ea014c71c845715be2b8c2148adc8b473b2474994eb1da203cc034943284c3525406586851bee37e46f88261068e168c1c183451956328c7028429193a38342298c9b082e3802316d44f04cd0d1623b950c84b71a1431692af0c5a096c743808b268639f473d8e751cf211b474493cb068a)) (q (ReplayFast.packedGroup 6 0x146228dc6850a351476342851c8a2f1a1428b440f80e2103a0a9c06d02a502d604680b48167023405940b9811a02e20a8c06d02a1053e036814e8b5319342d445a78c9a169a260c64f09810bee32882fa8603194418042f98ca20be2341c64b0d05059e047816682d7023c0b5451f8d0a147a208c0710821104e0388412881b01c4206473d819650fa39bc3b525891cc602992b68e5f01bc93e472781963822381c0cb1c0d1c060658e048dc7032c70046e1819637da36cc0cb1be91b3e0658df08d7f032c6f6442b819637a21fcc0cb1bc90dc60658dee83ff032c6fe40d181963832040c18d06e101f615c946080f301f404091dd244201e48d09171240e03447f8814d1be643a20cdd2d104c5053607981e3010e0a740a640d180f24684903922101a245c407981e3010e1afa068c701246901e690381e322e2021c910829d1be643a403c908501da09dc0208175280d01e66f990e922e203447f89221240e01b40a980790362136c92b4079807603c408281e3010e0a7403384df09b6494403c9256829b10aca1e40d181ee01b49b4408180fa02040cd80d122d2474c8fb9079010e06bc154834703c6099c39b87b70e1207fa03ad49300e903460a6873c80f3118406893610dc21b8c3fb87f90d961ad403c83f1002905366f9829f01120534859915d1f2a41140f1827704c61ccc3f386cf1bf105366f9829f00da06bc1a386d9029a0a7c044834703c6099c39887f90dc61ccc3f387270d72019c0d7803102021cbc38180f101a24f9c22c85ab1c1e05d401d801507f2103c8454e0f8b5611648148039002a0fe420790f08e073da40ba8f508db3022483190cb04ee04140ba82650db205720cdc07d033645a48e991f7010e06bc1a382a903c6099c39b87b70e121c0c8c88dfb1be643726fdc087020a05c40ae470380da053400d810102161c0a0cdc08100fa066c39ed1650e7a3f426f9c10b11d11cf60d78087239e0a7c036815309be136c90792152976485a395c6cf0fce1cfc162419b810201f40cd806d0e561cf47ca914d0fa64dec85947d381e20a7c3e9943c8e7b01b46f9937b0e7937ce14f808903c60d1c13387310ff21b8c39987e70e4e1b3c35c81af00ce041439781711f4a03c401d80d127ce005403c84590b560e8c1f8840f23551cf614f808903c60d1c13387310ff21cf47b494af217d1cae14f806d1f8245748c480f1035e0d1c1c1872b26f6432a395c1710e56071a0cdc07d1be6066a6fcc0f1287937ce0f1829f00da053400d810102161c0c8b68e8506e2064c0ca80f70dbe378e2b781da86e303dc04680b303a60dc45edc355051d1c0e07b808d068e1cbc0b780b5016607540e986af0a560d5434c86510c9e392c7538bda8337020403e8fc122ba03dc036814d03361be61c093d48337040400d8347035e03c475f80f701120a7c0cd81e1236a0dc40b7815d0e061fe439e82c486e303dc04680b5016607540e9828d0d5e4a4a0cdc10100360d1c044829f011a099c397873102de1fe4059873d1d45020603e819b22d2474c8fb8087035e0d1c15481e304ce1cdc3db8709010241e40ffc8e9010e0404085815d02ea43720cdc07d053e1be40ff8371231a0e0c0408de3240106660cd86970331378e036937b20da4354020918d22ca05cc0798087278e09fc6e6c24523711b7e1ca869883ff0a7c04481e306e202040ff9045229a09dc13187310ff21cf411341ff83c60a7c0ff907f233603b413b81730dbd2b6e56d817302e240a256dd05302ea42fa0ffc1e303fe09dc13a89af848a41720ffc29f01120d1c13387310ff21cf439987e70e42089c82980ed0dbe05d40ff804f217d1b7e044834704ce1cdc3db86df0e5e000c04e4227853e089a0ffc16f20a605d485f810b02720b9417a917d008607fa474c06d0299089e07982268103013407a806d01011da613b827520b91cbe04481af068e1da40ae46f9a39e45741b89189070603cc1a3829f0df2476a395c0890e3a1c643ea87f90e6a1c0c78e46f9811209148da81e104ea4b441334415a78a1cc21b8c06d029a006c03692c080fb01f41b891dd2442481c91a9171082a4684043870101e61be2380c275048a470237cc1e30d7f0a74a124415a6da421414e808703c609dc13187310ff21cf43804371882a45a48e991f72242021c1a382a903c6099c39987e70df20dc220ac29f1596105435f911f20da0c1c3838723a3720914900470781da019c0ef827f25aa089235fc29f0112078c35f9105206e0d1c13387310ff21cf413b870181da0b0235fc30703c60224033829f0d7e411413b89ae8d7f0c1c0f1808900ce0a7c1a388e8882b0a7c8e7915d2232418c04481af068e041c076827704ca1cc439b87f90f6e1cf4384815d02de05cc8c480fb057e0e040e94371835e019c1839488858715c495d422787060b0a03ec6bf06e247749109171240e3fc4895807d044e43a402a81e3010e0a7403386f501f2105237ac08708571b2c3fb872f28551056078942501e201d401f924b011a09cc22980b6844f041c0d680f103c6021c14e8067007650f436587f70d621bd4391940f002a051c113845907460fe4261925100e2105203ec0f103c6021c14e807d02de5094046827304ea50348e0441580ce10ac20a86cb0b561fdc9f6442b80ea00fca63924a80fb041c0d6808700ce) (q (ReplayFast.packedGroup 6 0x38261c783789c0303cc14d803b0efe1b4c9dc827905810c760a6831c8fa7010c0f0832b813a4fdc131431d863a46220cdc08904ea07840cd431d81e6476c14d8245065646d20a6c079029a0c748ed476781fe075218ed063063a46d41c682451f8203fc01c80ed04ee0a6c3b381d2863b03b413b829b063905363e98079029a476a1d9c3b3076219220a6c3031d823afc18a80812232432c0a68fc101e200ec6e6c77f26e237da3e9d1db26b601e23cbc74f0e891c8e07886f985360cae13a831d83c20996a11826283271c84399414d853609148da91ed04ea078402382630e661c84100859b11fa478a03cc16d00f209940a6916923ee48840f182a5068e0c0c37c414d829a09940b6807903260cac903831d24011c1e3e08560863b41b48c6838322ca05cc38391b901da3b4c14e83030e463f4401c87d91c02382488f90d504e601b418e83110216016c17a8139027e14c425b819f03da19241ab8797043d1c8e836918d070645940b98dcd0e0f0a74076804304fe38220c9c16d00f209941959165029a41b4383920706061c8c7e8819324010dce07f8484832700e407681af010e0a7403381930e4a4d8ca0a890908b21f4c8dc8373013e111407f857909091f4e01c80ed0e4a1c7ca0a81df04fe08042fc86ee832706bc14e8303044a08ac0ef91b906e600e40768087053a019c0c987d32931064e01c80ed0326378e36687d3a82a0a0c04e47978b12249c01a4193832601da1b9c16f02ea0dcc86a47238e4603b414e804303be09fc11287252736505439d809d057e05bc1c092be8e0f481c191911f060606bc3838fd101da52fa3b3c16f0ec7508404e4707853a091438391b886e7042c961432b84ca078c14e814d02da01e4181832b208a09dc1318733289637ea195c1e3053a0cac1338263068e09dc842414d84ca05b403c83030ec62b2c132816d00f205348b292071fa2021c0d78797231a0e0c70090d506061f6488f810b00aa481c0788ed3053a0234033816d2402528c90a8373044a077c8dc87d3241e1fdc90b437387061ca49b1939b0e3a1d9c484873b06e6089c29f8273039603e40b780b28f2f480407b8579066a076a0c9c4590b560fd490784df0825020602a8080829b099414e8acb00ce05b403c83030112078c0c987971fe245c48d080f10fb206940a68dfb225643a439293632806242413182752382042c02a8f09011a05b4a51925708c2494491a87d3821601b418e831105ea04fc25b864903da0ee401a479783c6022414e8067060637ec392872926c6500c38e876704ce098c1a382751f2a45348aa80f10fa60e0c3ec81a921660dcc882890902161e5c0b781cb0a7e528c8bc47978216015c1778139029e0bd433983248327078c14e830303263fc46fd872526c6500c369826304e64d3c6fc90e883270c0c0b680f703c60a746fd87252736500c39d826704c60d1c13982751f2a455407880570166064c74280f7058a0e046f14763a44245a48fb82a5068e078c37cc26706571ccca25822486470c8c31d832a84cb45748ee91cf23a60d1c15286f920c609dc076942304c91be68ae91dd035e473c152834723a605b403c83030df246241c1836f0ec6500c133800f293e05bc07c87968df345740d783471c1a1be40c690ca8df345741a381af0df2383607b82a503a61e5c1c087350ece0dba37cd15d020a03dc152834702de1be4a4f417f80ce05fa0cdc29b0335382604293c68df7021437d4e0780ce4d826e2c067277932ce15594528fff03ac9fe47fb809e1eca3fcc08b19651fde14e94ba8d8301a436047ef834e4eb23f3c089290d1f9614f94ac8fc7022ca7247e1811637123eec45d27c915f60d3857c8fb7069ca7347d9834e5302377c0850ddd1f5e15194088f9f032c95a407b80c601ea03bc06300ed0576043815c844b019c11240a1810a0282131c08904c5057e043815e82c7021c0b1440380d2100a200c06908010276042809c8867022c21943ff80d20ffa202c0690809058604381608453019c114422d80ce08b2115c067045505260328148828f01940a3414580ca0512218c08b0861027e042809e8147021405142678112099a21ac08b0869099604482648f871fbc3f047a58fde1e923a9c7ef0ea51c363fd870c8d731f9c35c47218fce1c82378c7e70de11e363fb94de8d631fdc35847778fee1e323bac7770ee91d863bb87608e9b1ddc3a647158eee1c523e0c7c30f811ebe3e187ae8f4f1f0c3d3479f8f861e7a3c5c7c30f151c4e3e187128f8f1f6c3e747898fb61f1a3b5c7db0f111af63ff86bc8bff1dac2ff47d58ed61f623e5c76b0f951ee63b587b88f6f1edc3eb47c98f6e1f223dac7d50f691c763ea871c8d6b1fe435a47798ff21de238fc7f90e3d18a63f286288fa31f8c31446bd8fba18a22ffc7d10bfd005635e80148d731ae400a46b58d6a0052358c6b1002901d6077806300e938161a381af054a0dba700c063034a03c401d817100e937f615882709bf7019ca924df7820e01949d04df5834a37ea6f8c09125d109a6048826885df016c1774def81224b6a6f6c071254510ee049843a8177023405d40b7811a02da2d2c64d0b490bf632882fc85ff194417f4de980de4a3a21ec093087911060498440847b01bc11e4271812209c2135c09104d53796048929484df024413745198d0a) (ReplayFast.packedGroup 6 0x39a602680b49cc3044c4744e598aa6127c28b43178226059a04ec09d062e0722726c11902cd391e26a85169c8b19240f680350b12087a71fc383035201d271bc1b3060e051271ac49f0a42154428b408189ce0202718c1672706046c28b4e27a7d61bf26fac5bb0b8219226f1c5910c9137362988698990b0ee41db8648935f0224152938e913b0d6c17c462d81120a941a3862c8fdf0ecc1f147d788d2103a3e9c13f0a62067a3b4c6370d051d8e16c82f88e6b4ebc9c446bb8d764ffa399c6fd26c637ea1bed44b06f91c8e07480390efd1c8607184848e3314bc34c46f1868e06bc0ae46b186ba0a520c9c1e104c6064c100407b83921c7400a407980f201ec90e458580be0f8a246c06d00f90ff60a7803108190df61818dfa8657072404f8317a82a1c6203dc07900f64802133c29d0b5e1832132c2b92579053637886da80f701e403d916c824b510c0e4408188ea103203dc1251c621c8203cc07900f605348e9916923ee41e404382652322069407583171fba00e413390dd28aa02048904317a0f2474c1519169232205cc0758317048a46f218bc27b0fa509968fb81e322d20a8c83c8ee71dd20e341328fdd01d200e413390dd113a05bc0c78191065609cc13d91bd00b60c5c912922d0546107403b86cb273639349ff80db01be035c72c432b807203a4195426782ea041401c80e903c6021c15180670efe1b2c366939b288a1ac49b78dfb27fe098c13386650b0a09ec1a48e2684cb0e3407d93d4829b01ec03c8125029a0df4079916503c60a74822827704c90df61be8e4520da00e40b980f31bc61dfa1fdc2cb06950df6079837d20da3f440b9824507f6010c8dc43fb853a09148dc827f0ec50df60f1829d07fa0df41fd8f511f020104a2a8f6887f703cc1fd9455206e09dc0b987d3048a444a1fdc0f303720fea1fec1e3053a0ff40798f5104ee05cc39a826287fb078c07982451c6d0fee56d83fb07fa01044d743fd81e638fc81443fb84ea1f4c023902886fb078c079829d06fa3d4471a89ae86fb03cc0b9827706550536092807b029a459482281e30ed1053603c8721231a0e349eb4125a2ba05348e7407b80f22b2c381812523a645a48fb8fdd00f60df48c843cf85ce1d1c3b7838486fb03e407781a5010e0a8c0f18067011a0d841be877f0d961b3412d939b288a1e349b78dfb27fe099c22c82d10cca0f3c890830d00da51543a880e521ba1eac15c810502e2049c91786b102be12342328506879f021c040c10701010df607c82a303c6019c01b803f244a114c05b827304c61f5c39994030b565104a4c92b1298a0fd491440818546078c033877f0d964ebc9cd878d0d62051c64293fe80f747dc773808121ba00ec1c6922d01ee0a8c046837d00f61b2c9cd8e4d27fe037c72c437d81ee107420d92252452114c2bc81d988d21212092cacb0e0601e439191cf1da645947e8829d010e03c409290d528aa447c0d68107010246340ec91b9242e0bd402a9455223e03c414e806706fa1b2c36686d3275e1e343bc93b9028e0fec0ee8013000a534407c80b7043e11142298593241610741e743fb898611649cd80670d6e16ac1fe920f186e4ac41d1920b007e1ac21bec055298a52cc20d920b299a483a0ecc06703be530c01e87ef0d961b3435a8459275e4e6c1d181470d6e130c1fd85ab186e483a092c0f122ca021c14e806706c2041401d81d9231a06940b88df90d961b34368825b0f1a4dbc38e8df502be049409381c905960d2c24585390ebe1ebc28341d981f200ec8b2810501e2021c14e8067071a4d7488f81ad1b9a37e418186cb275e096c3c6814709860df490c8465242a15c41618e4703b139763658df88e6b1ccc39a93c1060637da391c0f91cba1c8c718c2791c610e3e1c786989c13135c206431785ea12fc09f802f0222043c10f85a10c921a6418b8e089c830eb41f147239cba078c14d8acb0e0601e41b087211d0a3e548a6838d03a602040b790b31c8200ec88281030e4637e436586cd288a4dbc13394310249397e14e85af25aa1ada72ec14d22b9396e26481489cb316bc2d8922f1c7648a272bc02f043d38c60798e309cab051ca54815e8e6b069439a871d038e0e041bc460f8f6e183a729c4db02a51bce09386f3002939360f1939b044a392e18183769c8f13fc7234721829a39143904e4782de057a722c0f104f238c271cc1ed043d15ee2bd86989c4f04940938c33091a1af43a24721829a3914390476984ee03b471347219c7203b47a888fd211241fc0f1829b048a1da482e826300961ccc39082010b36424a71cc1e31c7238fc7a84e459c8a2b2c7d24e4580f24db47f380f7071a4f52720c31506f138e671c824503c641fc71fc2771c4d38ee15c847701c938e60f18e378ed2389a71ac1e3053609d4132437d85720df2719c2b901c938c60f18e27853609923d3c7a70fa138969d78df6863b041c0d286db0dba4f0438e8145038e0c0c12bc38106ed05360a6918901e601e418e8fc104ae418c13b81730072387604e8e0f9c021b6a12bc25723b53806a20877e84af38048659455223201540798e0f04e6385c0b782570efe00fc8f18e1b81f2114c05b46f5875a0f9a12bc107034a0a6c365825b02ba095c37a4e1780aa385607c80b29c1f03cc14d8e0f000a0992707c29b01e61dfc706d3eb0da5))))) (q (q (q (ReplayFast.packedGroup 6 0x58a8eec1ad020e05228edc4a1239f0ef432451c9854608b28dcc1b3029139560d6810702e239528c8c5ef0d7545860c38140a2bf27f44e49157824229ba8a8c6570ced447624b86730c9143fe35792cea1b3187c31091c0a1a3127c28b8f1109d1431e1a09070a187161c9714f098b4a4b8c02f8f08a1730b7409782fea16f0d740588292a15b0d9c1c350ab80b202ea850c66920e1263e44d83689143023404882190529226e046809121511b7e901908104ee487a1b4c3690dbe22821b4c89b10320da44c791d301b602441bf91fca13322f42fb89a8a0cf17ec4cd496984fe419a4adc11f095d21be8dc886e92b325644ad853b12d141d63348682931f0dac436497d931e25b429e897c931f14dc2a1898ea0e31aa4341506581ba024c04786390ab6147a3e8c7d10f3e12b282fc7c10acd25062fe8940a07b114434c503b842a1692819d0b9215a05cc81048b98fd61d1c12a48a79172229a1b4c369125e206264ac64f1d712436a3e82e8917317d445c48eb84220a421b4c36910511ba61ab808d011e428236fc5f712190da61a0886722fa0234048808f06761b7c1ab87d3071a23ac8c8903b06760d5c3e9838d11d6036c049808d010602440158c950dd20da481e827f20660c1c82f503da23a0c1c8e44369847a090c1b446e9811a02448f9827f20d10da62d581af06d20dac81e906d206641948378f4700ca1fe4078906b0b8a1ba4838503d8b5609fc021911d1f8e47e48fb806501d239f48fa85c523f61ba622f86e8992b0cec2fb8c9491d7023412c903d068e41d4475503d84b240f4475c8eb192b235464a8c328dbf0cec8a2917d01a600a400c813923b60e341c981d52372426485b90ab107e193c29486dea16f00a400c8139011a055c1a390c3204609dc86c5099871a208c014801902720234048808f2076055c85b90c3203a09fc84c50c3a39e20fa84cd09921a2430c183823f218d40ee81d90ff22be4584183827f22ae08fc8a851db902a0cec0148019027223c48e9c25910c1473e84d884aa1570234047901504ee42aa867c36b251942de046809120ca05d4867507584f609d483a504b8fd61d1c619503d811a023c13d8275207923c604888f1209605cc0ba90b6a09723c40468091203a05c4825514581b6024c1bf816ca14314b40e8819e928317dc4a0509d891612ba84dc093011e148c8a25099a13a42641c690a0907f205440f8121107d426684c901302e6426a84ed09d068e42628e0c4af237b0ba48d0c74d0f411f4e04680290032023c3e98198a28b126428e50a986b24682497c355236923c60468091011e40ec8a281772151238649788f106ca2382497c36306d624ba73ec45b1cf946e62fb8890a36b023404882929137464444d4899913217dc46a51a1841a0a52857c08d011e413e82790aea2e3196c8d0504fa2e242ec0ba904ea2934bcc40150afa15e45228d0c30d0cf61b1c3fa4ed78ca23b5a8c8c5f711d54636049808f2313127c28e517d805223a23e1c7c3100545e61aa83a0a2e71a5c1d050afa15e05dc820517182e205cc811516da6e205120f9c1f303ea19228b4cf0b06ba02d221ac45b07521014a908434a2cb15b42ad515d88be0ea42d98404a2ab041c874513d887a544c899c5251e3944b6045845d0f1944ae25f857909e9449e23b84128ee30e1c3b787710e8e1fb493f512180a21eca3fec7fd0fd1447e7569282a2331dec1ff49ab9356142239cc7d50e71444e02d813ea21b171411e51078d4e1a620aec1ad020e0572882c09105620392880c103020e4052874c0652a3543760f0827b290543562c690cb8ce2192220ac29b057e1054a4150bf88c616b420050a589ae11d42094f1188de3c42844c2d906b60bea83fc2b106ed41e62b087bd0f7e182c3f684b3095e105c30f8676a0bb13ac1f15053a5de1dc279dc36b26493ce629980b103453cd63ce88029e63083417c4f2f8d521a62794c5290d313c96336931c9e3b127c28c4141821a059a09ec141003604f278ac3c109593c3e3258f0e9e230ed420743eb81620a5a1f0c3e1003e0faa787c6a50d313c2e07c80b69e130ebc1f14f078c6e169277ec53b0ac53bee3f593188a1f150c2874ef389123bc630584ac9ddb12642604ee986ca0d3a773c3d909813b9633984e89dc71ab430d4edf8a7a158a76ec353042a0c0276dc2c906ce0c3276cc6430b4a4b8c02f83b107c53b5e1a986989dab0b6417e4ed387b2169a768c75b25de0952767c5350a313b363558698873707441cd4ecb8b124b8a764c7bd0ac13b16972867a8a1714ec2854ec3810e022c74b848b26221eb2760c62706a13afe35683a09d7b0ac41bd4eb98d5a1a6275bc13309813ad62c5858900693ac6257811f034606e42b34eaf8c9a1a62756d3a5070d3aae09a82fe9d4704840be4ea185960d4274ec1eb04d505ee0438085038605ea74dc75b0fda19ea74bc48b0a193a56158837e9d27019c3c193ef26c63a469f9800b0d6d3a3e045845f0f193a26292851c9d0b016405a4e7f9d0a06b473f4e859d0a44040da91729d0b06cc0d781b7220d39fe0d881af225939f61d4841b1cd939ee07f936a9cf3019426487dd25960522739c03f01e2107403b436f853e0e0c48485a306dd39c629681a29cdf00fc20c8e6d88021dee3bd80769cd739ac7d280e920a539ae07780eb1ea1) (ReplayFast.packedGroup 6 0x1d3417646c58d8a12b29a5c0d503220752975c0f1053a1e3487486cb00061dfa96dc023002e0d641ae8138a5a7078c70348b991724cc2953c2a327fd1ff63fe8bce831f008c00b82f3031e04e2934c52b07c549862d9885aa387059c7c951a781aa005c97549a3a8961ada4c1c3771fdd174601380170c9e19341f3428393061744038806b004e005c141856b0aee1c9c802900f082e268c7fe50f3897e487240ec023002e194440e50ed81be01ac0118017004a0bcc7af8139097e0d741358fcc903b193c09f428393061744141841d083243b432784eb09e214a406580710ad615dc9208863103a2102876c419019601c42b585730aee3c9c879428393060a0c2e8856b21d943eea3e8254a1db032c013801721da15dc87d89a3897e268a87dc579234d43b6038806d0046005c07790ed24c2490489c84bf034e04fc09d82f502de26448e150ed883615cc2bb90ed097e49a2876c0cb21da3c6c879cf5f0d3143b606590db804e005c4d1d21d07c5264609294c2930f3fac20b8fe293070a0c426497f8fd61d1c97f480b80e242c485e81991346409a2e8c2830ba201c487980e121ea15ac41289870bb2176c4c1897f25a6156a2e8c06b08560a0c07080d500de01b44c8841908364d2c87790cd214e43e42b5880b090a1114225845308a243dc816845b0ba200e407489830b6641e686d90fa934705cc4084991934626442778824932301ac7b5856b1321268e0358f6b0ad64b6a0f2c1e703ca1af24a5c6770d7a1fa2141c06b0abe0a0c412894b1ed6264607080d5090a111403584fd09f614bc96a84970982112c7b4806b00de3d740388f671eda17442d889911345252e2af92a7104a0a0c038806f00d6252c7f284fd09f612f483c90ed26ad1cce037807100d63efc0368f7f01be008c00b802505e604e41a1835d030e0c0c1358f931f9e1ccc8ee50798abe13f425e84fb00de01c40358fbf200e43b42d790089f73008c00b86ad0d323b5c1ab813892970a0c4a5935526ba41e42d98fb8a6bb1804038806f0b5a4d5e2e6885aa6ab209403594e909fa13ec25e9001254e20948765001a022105c80050ed8c9e038406f806f00d6008c00b80250c321a64179813906ba4aac339824b043e482c30b507980de01ac7e24fb98c022094038806f0b9a43b24a5c28300d63fac035828300de3ee44128027002e105c2d88fe3097e13cc1f392d3134641e44a5522190c619ec998867d0ca6216c2ed9220a6a3161c2d249918bb2176c4c8534f80d6092a90ec023002e04fc09d865124391e2e3c587f2a64b021c3ff50df9d1e1b2a45ac2a929f50a0e1419325116a01bc03885cd0c024a9c412806d29d213f432784bd26a2106486f91e5257a489c9a791a8a6a3209427e864f00de01c42e68601254e01b48f4913b257a48ac8d7934f81e20a740d394fb10c64a3443448b580e2209420e841b29d213ec93084d9241622d2992d325104a218c2ec885aa64b209442d886325ce454295ed34d251e3ae2876d3251345437ea7491348507038406a806f0506106420d934b219a43bc242844b08a6114422290f7205a022c22d83a9007203a486f90fb055616cc95e50df80da429c03790cd254e436e30c90df0d320a7486d928f2181436e03081a72755265e3a382ec8ba30ea422d80e10b56156c2ac84c309fe4b042024283904a038406a807121e643d4242841d21da114c81390db0ba20a0c2ad92d3116b218c2ed88548ba3175c2ec899707b213f2141c06f00d6268c12585db1322084414188b48b9b174431b85cca69b03540ed534b804e005c327864d07ce39229a1d017034e404a992d2e70cf94c46988841d0832490a988d23d083648fa979c00d08094bae0cb80b2829b05dc0a6514b82ce410e821914b02ea4142821c17702e2410a974c6c525bd4b6e41284fa903b196433e86990fd61fa417987470f4620741748627099d4b5624b852f1dcd4b4e337920aa5a3195434f52cf8d5a4baa965c38d03b54b160ef91fca583548421852bf86ca4caa95ec5e323d545560d69154a577008c99d52b58312059a955c2f306ae0d0a953c0e100d61a142ac8726a5471d1c1734f87917219f27adcf431eb63cf40b98f589e874a8c7a181751f0d4a8e0bb81711e81053604f814d024d39b600980051cd90cde336833720e14a5e33590c69ec7530c36582230f190f3e16483ce9cdf0e947374f5f8046005c09d835b027d0e7e036806b1eae01bc7ae80df004600941c0835506ae0e2413581671ec63d7c7ac8307073d4a56116937502914a4e34280e101aa4bf4242528f81aa076c1ab81d4a4af19a498e5235a4fa1a8a412c0e1109a21a491a925710424a4c838866b0ab620941b0928e904b48dc1b58824a52720844268869105a0d9c947d30d24fb1c1c402525781be01bc03683230cda41c41bd523590d219fc91a5251870a492e3ba8806a46b01bc035833f218e0ce440e882d10420b241b386610d4620043a3922f05cd3ce61ae8f38a45f07dc125522da6760662914c30706ee4922912d20b07cd48869058854a43b0d6c94c5219903a30cc41252158a4e1a62907c85b10660fdc420520b80e201bc900c5870b9d1e9e33187a7264547f614e8e068d831b0435b51fb83be47e615586b6a3ef4b1c20751f588ee103a8f9c10502ea057a8f5c4330c1a1edc3ca51e38a0a)) (q (ReplayFast.packedGroup 6 0x1a6c7a78453089a3fe48018049074e1ccc1358fce8e6702240f186b48d3701042a0c0eb013d132e038806b1c061c0407080d5099615e49a6928f072a4a6424244cb81aa374225bc027002e14a493442f580d601c40368f7f034e040c0378fbf01be018425b81c90e364f042be8e3706060bd225bc07100d6008c0b78171238510860bb832a832f065c035807100da3dfc2b59005099601ac038856b200a108443184f108fe20ec038806b004e005c41b83e3078e3fe2210c07100d6401c037896f0bb20f0442d84210b9a1e1c3b5860110d24a1c3f8869b0d410df602080eb0299065e0cb818e85eb3fbc1c4837685e74b8c141c6430981065e26184fb104a14d427a811f01c20354242852f109a14dc42384990a2e112c260418f81c2037c06a807100de01b403580610046005c012828305ea12dc0c78485088a065c1be882d0e023fe47bf8fbf1ece06d44af8fa30e66130c27d84f50d0212f434c82f310424b6c09c8f4f02de061c04280eb008a027c1358f930dae3f3c083825b0546057c2a087fe8e6701ac038900700de3efc3998619201216bc455473380d601c4380921d097a1a647dc873309da2102455c07100de4d5a416c37d00de01b403584610c7e20b47b28fbd1efa3ffc4af81b509923e847ec88a98b620a740798e93080a003400991fc905b18fc230837d01c20354242844500de01ac0308023002e105c7b6895f1f523f1441686191fbe487414e84bd0d320bcc41081391eaa061c04280450ffe3e62416c07100de01ac2e6926120011e3e27e84fb0aef14bc1e1c4970981065e25b82f500e201ac1e1418f896e0bd4141807100d6065c2bb837d0ae61e3c3808fa3031e3d9a3c7c57306fa01ac31f878f1eca063c7d0478f80d6105c2bc8fa88aef065c25b806b0af23e7a0cbc4b705ea01c403581970787261c7f241978f1e12dc17a807100d60df42b981971ff23d9c038806b0e0215dc1e18f4f0d32208696d91a6878701ac038857700da3dfc38080df00c2009404280eb008a1a641798f5f25b641e4278816f030e4aac1358f9306063f3c08382a303c6089439294150d6a0f0c04f41978ae6065a40ec07100de19bc2e7419785ea12dc1be82830c7e1e3c0cb8ecc8c7f14d4070807100da01ac01380230c7e18d434286bf2a2a4cf427484c90f9e255a1bec06b0046005c328864f027e379a0cbc461035601b40358197103a3e120cbc06b0b62105c7b282f320f23d7c876819706ae13c404482a31e9a0d0c075837c903b132406f806b004a20744108f6d1eaa3d7c96d84eb1fbe09ac45582771fa92086035828d234e3db240ec4c90a6a01ac7b68fff1f6a16a41798f5f25b613ac40e88c903f6257240ec8ab0f1613ac2d388a9079622c23c7c4b705ea01c4037806b1f7e3ef420b8fc4896f208401f841d0f1e032c1418071096e157c2b985790aee207407781ab1eb2439477b8699105a41e41ac9161234e04948b5817320f941e60118017027120b6077882c9eb303bc2bb85730abe032c0388023002e3cac87a869905e604e4416c16f0249207603891ae896f208420e878f019601c425b8f2b21ea257c8d744b7904210743c782f5050601c4988807121ea038406a8485019614d40118017103a21344168681243a12dc25e84ed0d32210417985370272211c0c38518905b213440e807100da3d6427e84fb1f7212dc41684e9038619cc4088135068515ee18387d8831f063c2bd4125824a1dfa7acc023002e12f409d852d09f9208603882f50f1e48f4038926300de4784036913101be25bc431867f218e0ce4914882092df17642ed885b218621524afd34b25791e3e14182f50832106c1cf84c9036a1184404806f00c247949759226885715243dc86fe873f01b489a437d8606371217ac28301c203540368027002e4d741be82f507c612fc1cf841b214e1324242905d10810e7e0358027002e0f8c25f842b09760f942e880e101aa01bc0368f571eba3db426485b1090a4174278857712be1a649058587073e19c42d2821506850bd69ae82830a6a009c01180170f1e12fc1f3813f05ea25bc2d2497780da01ac0d581b51ee525be25f863d0f1643cc34084f88f1f11fc035837d050601b43c784c91eae106c853478f85060df43c7841b0f1e01ac215844508c21744037806d219a429c228844b08a606d487b902d011600e4074896f22ba41e24b7c0e9011601bc86680df00c200943be93ef282a4fcc37782a304e609ac86b478f80d61114230806f00da01847ab8f5d08963da41d48f6d0b621f743be878f086213fc28292bb1eb1202e12c925c8f1701c40368643083f18dc274437d80e201ac380935d0506107c2bb837d097e436a1bec57300e201ac38085d10aee1a642bc855f01aa01b40138023002e428c85e81b508fe45a41f184f11016059c03580711ece03bc03790c901be00940b7835d06ae0d6c0e4826b06861c6c1be90d2883f0a0c29a935d00e201ac38080e101aa12149af844b21e24d842e88451096a145c229936507b20f049b4896f12ee176c33e878b083d4da60388505257642c29b2c07100d61c04340869925764a3c405536180d601c438080e101aa12149af845300da11442e88027002e0f9c9b0869909fa19fc90584f5251e434495d880aa6c31a0427e535fa9d21a04879535d80de01ac12753558f42) (q (ReplayFast.packedGroup 6 0xfc630587bd0acd0eae40484b70782063c081809f004e005c43183ab07ce0f8c27c84fd0e6619ec3f887e90ed621a436d920b10b60fc41fa85d9084a00ec28081b503661ff2280c06b01a2157c26185d100de01840a386f70dfe1ee435a8305089615ac8c591b32362079428085488db7218c013801707560f9c39985d109fa19ec3f587470c6a18dc2d282f10ae50eae43184b707562134910863fa0be1fca25bc3c1031e040c08f81a7096e157c31f84fb09fa218c91084c30fe2051c3b592c90da21b6c96a88550bb6109417ac03b05e91b6e25b855f0d03038406a84848c7f12dc2af85d107824d7404f807100da009c00b867f0d02209429a863f09922104276878b09d20f9c1f1883b0b4a121c25687a10e9a40f4178c1f726ba0bc490c44b7a6ba027c0138017109a12dc33f84ef09e2489490744b7831e21340d383c10206027c013801710c60eac1f384f91076130c0a386ff0f721ccc36d867b08c212dc2a447a989163bc2399c6530cae482c42d46db831e218c1d584f9098620240d383c10206027c038806f0cf61fc43f4876b250e21a4351869f0c02118c15685cd21d2216c07785ad08490eae36d809f00e201bc27583ab07b2483c26484cd10aa17342ed86010cee1fa494386dd8d3e21a236dc09f00e201bc013801707c6417427883ab241e218c26484cd0b9a180443486c58f521a7a210c04108411a6e0b7816685170a2c1354631834e03cc874457d810e021404480df00d6008c012857d1e823d1c135835d02cd15f6043808b01aa01ac00b818922d211347ca4569860641fa279c64d21fd0e9e2e883a687e7069c07781031bf20a743659441275e4e6c3ed83f707e63a4225bc48b0d890f0e0d380ef007604921d5c4eb10810e9e07080d5002e114c24291690d5612dc34c4349899221020cbc1b50992051a0a6c1b50289027e04f819700e201ac380814d06090c7627d853107850c1607080d50af2075424285332579053603885d10609049e20e8f12813f01c40a6918f031e01c40a681970046027c0b7914b031e065c0a68071013e05bc03791871bf21b4c9dc829d01e2035400b94d10165027e038806d2216040c03791871bf21b349b7941501e200ec09384a9013e469420e91ae813f01c4013801707c61114229809f20a10bd6077877e84b7069c07781248313008c95a414d81be01c4036814d034e06a4892912903120e241bd4189829a069c0368071035644e47338197031e01ac380856900da01c4077803b01c20354242844522761074898877f08a61b3481a94150a8105360cb818f01de00ec07080d500e2008c1d38485088a062412d82f5029a0d24299852508a205ac821831d083a0eac36d854121190eae077803b1c010c7606f807100da421c89891750a82040c18e86db24924f0471b4349888a03bc01d807100d61c0403086990c320d2420e877f0d961b34a0a854120ee423c843829d08963a3c8454349807642349158541291637e20a6c11f00e201b432686930ba2399c7898e290346040c0bb814d0796221217ac0e101aa12140388453089a115417a83059e26107479542f581de00ec038806b0e02018434c86190d360aac17a841d24be437c3bf42f5855603bc038806124da48ac7478e5c84b7038406a8485032e01c40c7806f23b2096c830845323c210748f4425b80da01c4037911702063aec07080d5090a1114077803b00d61c040bb8541029a1b6c36e84a927821c743ed81c9098613cc41286810a6e1a649498533110106260c480e101aa0e9c2428445032e063c077803b00e2096c20e828d2119096e0c480e101aa0e9c2428445032e063c077803b00e201bc12d9061051b383c2a0425b8312038406a83a7090a11140cb818f01de00ec038877f0d9a50542a0828d210e112c12d428d81be01bc0358def0495096e077803b00e201b4030877f0d961b349d7939b282a150481a908b20d6040c3ed857d05461ccc9ff8305225a12441d587a68313038406a83a7090a065c0c780ef007601c406f806f00da018400b802508a6113417a877f0d961b349d7825b27364dbc318828d01660d6c0c4826b043e4b8c2bf8821226247848ba922324be482408187db053a05741a4912d27fe049c24487a6904300ec038806f00da018420e91e9227649b4908810310411a6e932841d24e118c6037934e874f065c0c780ef007618c41d345738ae63b32318ce010e350e9e2af8197031e03bc0388023039205bc8a5817102de03540118017016a14ac229844d05ea0e9c0b580d5002e02d4226852b00e201ac380869b0c621e1e2b585168d37035400b80b5099714ac76643a780e201ac3808e811d990bd606a816f002e02cc0b880ef007601c4037806d00c2008c145828d02ce45dc8a9916322ea456c88183a72986040c39986cc832f01c40358701031e035400b8e031fca132c7d181970ae60bd40758f4f1d9a11fc8b442f58ae6157c03580711c061c0417a8ecc832f01ac038806d1efe063c7f2819709963e8c0d38103028e1bf49dc86f700d601c47d180e101aa121434d8787008201247a784531ff11e1e222941500d601c42a087871e9d20861d387328f0f035400b80b304e601bc038806b1f7e3f6c14e80f3058115060bb85408d371114a0a806b00e201b47bf8fa3020601bc7df811f01be0184012816f1e72) (ReplayFast.packedGroup 6 0x36162fa85f31b093d0e7a18ddc9eeb17d42f98d8e979b17cc5e64f6d877a164275bc12121b23ada7b2c1f705cd3d7e6f7843c9eb3119c21e4c03980617d46154f55a63612c27a6c53d26253d0e2fc8d969a0317d46804f2f9e5e30ac2fc8c049e770ed4237843c9e5f17d42f98c029e2708441474dd58be6375277bc2c90ea93bc643a8ea311f13b0e0908ec29dbb070c5484ec98f66092a75dc355052d3ade4bb867a9d6304b401a4e9ba65219f2748c47b2a253a3e0e189cc9d1b14bc1ed8eb691930d544644e87821a04e2741c363223d24e600a8938922f005448b4e8186ce447a49bc015126d05a60ab81689cf300bc018827101c6544a73bc7ab1d9139d60aa8ea09cdb00c400f813e9c5302c41ae8e290cf930b62f98c2c9cd345446184e678c96441a732c66106ce1a8272ec65b0cf138de08f8155034138a629987eb0fe6182c3e08eb09c3b03fc0cf494b8b06195c4a54e0f86ca2f3c97a83fa9bf34bec74b4df184aa4ca45e74deb88e60acc6f54def877a0ebc97141f583ea07ac2d24deb84e200cca894de7a6061a826f0c67b17d71fac3a3860b0fc92c063aa867c935f1d2497f4987a3b6544a4bfc12113a125de4cb87ea92df128c0a58ee492bf04844dd495da50e18a24abc5f31a4518ae31586989193192c79748c58ace4b9433e48b19d424c0461948ab87ee16d2454c5830c0617c2450c3cb25bd222e4bf9282910b195474d48818242271a434c2110b4d218e3ac925c90b70d94a184855802a2312426c2110b51211e9c98296908308442d2483b84220a5a41bc121104120b654f85f3155120869aa84b29023070c0bc48098be635523ffc36b28d61f9ea3c86a08fcb4c6c25747e38be62faa3f0c45f23d51f763308f3a813b03ac04e47b9835e26ba316c1af0c591e2e239913c884303ac2104777836a39e2399c0fd0ff51c760d891e28dff193c88e450f891e143a377c2a50fcd1b7607987e48db7117c3f146d988b61f82359c0ff0d651b1e03487dc8d831ab48bc46b58cd64192331c2b7221918a61b3930c8ba703e48b445d186763b722bec0e90ddd12de043868501163a1c96c8e83011239dca4a8e7529f23a3431e8635096d15261ac88a08a83131c48145018b660d22263c08701123a82262c2b301c912de2d985d310b9109608f82ec87eb19a486343f3a9aa00040069118874f19142e7439f83721592113c275044d0d2673686c0860b078c8e442d386c6070c85d428d8cc6196432f8de085172fdc6a381211601027e01c809e83cf03d473441cb893214620c7c58f0069062632a93450d3d04961d68dec81c307c46f8409f81d23872030c52d06ba3b32013c1e9047900962c085d51295005e2d991f8802b01b403580150d7e027c00b80251bd60c147b940258832049420d806d00d61afc1829110802f009400b8015013e063c08f81b9004e106420d81250d02018406580e100da01ac35f807100de1a6430c90392236450c2e681770b66222a070c06d08a244d2030c419083601b403586bf074e44d2013c01701c20354242818f002a01b403580611e7e05dc0dc8025013e047c065818908a2009a0c4c06b00da01bc7ba8deb0d7e01c434c86191f0a17342d8888a819714cc0d14061802a027c035806d0d7e0e9c013c0271ef9009600a809f00da01ac0128419004f105c7c24025802e4a3c036806b002a1afc04f818f01c2037c06a806f00c200940658f751ee6009c7be8485074e11142258f3f1f02010422d83a90a821b5c3bb843109fe4aec7b887ff054609c47bb40cb88361a54036806b0d7e0c141cf911100da01ac35f83a701c203542428445083600ec077828d2071005e00a809f031e032c00b412580da174473240cb883615ac2bc806d019604940d59140824b01b488840cb883615e403691110836106403680cb226a01b403586bf074e40e2065c0ef0076157c0bb8124802f15ac2bc806d00d6005435f809f031e37ac7b98f8312ee15cc00b857d01963cfa00bc46100da01ac35f80d5002e0e9c8b481891efa11142268f71074a3e0408281710a0a10c49c5815e819701b403580150af215ac7c189771ee6157c0c780eb02ee3e14035801500da01bc7ba809f0b6211840308f7911520a748fe84c7098a25846e282d303ce18a438e86c703960e0c186402781be01b40358025011202147bb828b1e7d005600a80cb004e0c14178c57903cb193c32584fc804f063c00a809f08361064013806f00c246a48f283f3244d060629784c08093060405a4015804e027c0c7801500920bc427e882503ca14d43c542f1823e03540358023002e125c26085310a5e148c0ea881102d602d47a141e580d613b440e883b10b64b8c42a83cb0bae3ffa024c34909f50056013809f00d6005443184ef108215ac2648ffd082e403a00ac027013e063c08f807100de19d44b780151082483c27c84c9099a14a426086770c72190c3f485d3250e180436e4015804e25bc33e87f10ed61fac3a387e9031e13ac41d88090206027c037806b00c210941d2804909560f2c42a864d10d2195400a86d90ae615ac1784015a50e079400a92c9032e38dc35142f18f160bc42d343ab891612b2013c09f0756009c27884ed06930d244124027a6ba0eac33f84b70782027c038806d004e005c1f3883b2416483c277884d104a14d42748487095a)))) (q (q (ReplayFast.packedGroup 6 0x2d9c1b28c3326562d1429d8b4296cf2dbc2fa8b66a75309d41fd4d058bfa17dc68251f18fd61d1c9d451b7811e00d24b4d1f112d246da8b4c0d322d14e2e049938a9d233a446f7912d227b3b6489e93b388ce3d7a748cdef1d2211029d8c36706ca2d3a9d6c36506994ea65b18c3316711bce31c86f2a7474e3c34c53a18eca146a9cfcbe5273b4d5430d521ba6aa2f928dfd21b20f609fc8df539580be4b8a9c7d481033d4e2e1d78034a713040c0a35387aa2a05b29bfc14f06511d263a482e6a6f7190c28e53778eb21f7c281834ca6e311fc785518fa31e14729b6c2b90c2d2da629e8b689db7198476d53698992455264ccced06c632629b2c365070d4d8629384a702ca30fc9a7d12d0a3930fe293913d0a3210f40b292c68f2f2ee43cb8eda97cb4d3c30d49ab8cf61fa49439361187e2f944d5536184e62e6a9afcd6b0bea350a994c671269a1922972d2e5265130e61b28c38a6bb035c1bd53578b4a19142c4858b05fe04ac01a42dd85b60b7401a50b986b60f5c85c534d85be4d3296dc06f01be4b6a70dc0591c354d5606b80d90c2d4d3e2368484a69b0b8401a500788d612127c2cf850992401a9a5c61b268b4ce40b651f98caa47e2993c46b0ab5464615591908d8b195436252eb80ce4baa85cc135217107d60fa9326a65332b41b58c5aa64f1c84138531f82ca147285cd0b905fe0b6c01a4ce599d2180c672531b83ea09c2989c67309460b843245311891e150c9914be58d421a7c1b58be4987f1a8461f869e9d9b14b47664c3f9cca0d94620853b187d30f61b2836718794c1e1b2834aa6030d8c51a5209a4122a142a18a7aa5f72a3c973c53715050fce03483f2993f327c1b58c4ca5cb0d9c1b28c489a53347c29d8d2898a31d4c40149ab989e26ac6284e678a5a399a087c10f0222192296fc0d903b547962998456a27b149c28b4be99936328c64e91e5193d2f9689e8ca497c7412c5e7443ba3863c3c293843a97c32fa45f08be717c62f9429d91e4a5b701b41bd8322a5a3029c0cf4dc18cae370295ec0a705254ad60149268a5570eb42085299849e44841245293a2ee19da947c33b1d7d4a2e3578ed6a4f70d9c1c24d1389161224689511d879a4472934c019027e45aa932d24b0d4126ae32f8543091e26ac34f526381b2157288ec3cb1a8530062fc8c0097f72fec88e458f8cde19240c7c58d031d12562c78494a4c30f4c26052518d5a0e62914c5f31515489610282130069488e250858d21e548862fb8d2ea43b2eec2fb8ddc978317ec2f98bc0a10f196c84340cb8bf617cc5d740ad815a032a835d06b1bbd486609a82faa41f187c28443458a760d12905c62926062ee2904c53b0a7a29e289ec53b227947f61e583aaa0a7414c17451f9a51619ea8f5c11702a12fee238843e96772cec2fb8bfa826304c410e82fea3d31a0c33584f4a3cb0f1c8f1d3070755478602c81a0a3b3149c78751cf847e173a8e4c65d1aa5470e2998f0ea25b11c421e46f3893e44d224ac2310b9d124e24984950de535c66b885fd0bea2d7a6b8cc6b16ab17dc5aa4c05a5ce19ea5d0cc050bfa17d45d04c059ae217dc5c54b3d967a30125dac19d034203dc05b47a98f522ed2865c64d0b0e432a5dad12d0bea17dc5c74b9197222ed28dec2170b512ec65d88dcea34f0b2432d830aa31f11c42ad48a5926e00542fb88a49067005441951778caa196c32b8c929cd32f3c734517581a6076c3e9516b811e02340d0516983b6067a88ed2d92239458e540842914b945860ce81a101ee076a6cbc4291b2d456e7488456a2a70f646ccc3af08792f0e32a890c97372f0c2fa85f717352f0e5e185fd1b3139de11f86829b2f14dc73b927a97332e646cb51518a7a49f4968514b839e0e728a1c671046e161c2e5512d975e17f46c04627890e189c896513d8a7a344a89dc54325a12e462fb85f5172144d62e785cb08ee1032898ce6506ce4942896d31f098144a61d784409d373a6c176511d91d213a288dcc8d0bf231aa88cca9d222f17ec4f34d878c02186a5dacd870bfa2ed2886c5fb16f1441e2c592e2a2071a9430a861a840f162c10385a492ef19ec0fb8976a1e719bc3244c678bea319a876c1c32159437e291849921b7017c02d84c08d871b0c33c50d7a5ce2f3a1e7c367079d434e5d785fb1b9143362fc8d80a1930f2c25650bb80be0f9a847c6030cba1a7a843c2c90fbe4c9a5d8c5f7176141e62f985f7175941de2fa8c009aff17d46bf49af838626ba835c5f7177941968de84b2a0c31f243c1505d8a7a1a7a2dac3f70bb219ec3f887890b6930ae2f98c2aa07b0b2433286bc9157160c30188aa95672acc2fb8b04a0132ee41408384a00319c41944fff8b0e43425f6cb390bee2fb26f0c5870ce237827ecc1fb1def3bdc9414c2b8bee2dda5a5c6a518252d1e5a38b4b0bf630aa609c66d06721a0a5a3c5f30bee2d1a59fcb3f0bee304a7dcc05701752ad62fa8ab49b1b07ec5dcc2c905cd0eee1dd91ce973317d42fb8b98967b17dc2fa8b3c972f11cc0724b9397262ee42fd85f9172d2ee65dc85fd1b192c1e2fe8b069b2f2f042fe8d96972717d42f985f7172530165a585fd18093ed602b80b49ecb0b247b24f998bea3e627cfc46527a13e662f98d6c9f2b04846e94de1846e173a6e9d0d91bc126be1b389ae9b0b36146e985f91b0d) (ReplayFast.packedGroup 6 0x475e91985b123ad49d6154822aa2cf02240439166995319bc24a94070069315e69a8ca906d6315a280c4630a0149be0748076a4970acc138520f88d2104a8f7c335046e092234fc53b250e4bdc907869ea3db492c85651e7a3ce47b493685b324e9479e93791e70b5a47ba937c5b10b5e49ba858d027217a05cc858504da09a05c481f543582ea451aa19d0050a0a400aa18c335072d50b685390f9099243d26ccc44b1b3150ae27f816a857f532415f4371a70a0dc26ccc4671b31508600d9420a84b0b441a654238b42502a20ac1e104ea10520cdd01f2032066c80e542180620f92a0ec03300620b8c1d9541993f627dc29e8a04a82f044c0a75415809e04faa09c0fb03b50ed623783b5186d50462d791fb0e5a1f2c2ef400d801a004c7034f9f85363e7aa07c53d147a070c4e1540d94922a640e189d08d732b2c1234491a7821ae42489388a817017c10f4769867e0854a0582f90d221da42d2540b8c8a1692a04c66d06664c72a03c58d0812173a844c13521114ffe32b86030d3d4ff632185190a3a0ef489647c38f861a8a8ecc68523b14fae1a993eaa7f707dc9fbc6ad26a2186c2d4846d0c2e4d5415b824b27eb014c3d953ed87ea0d0419b872f04910cbe1979320a7d70cbc3b153e986aa1ab41ce52e9a5d24c623cbc6610f2d4526330914926193d0e7ba8f4281470ea422d8069011606b4375949904c2500ca0a84312906055c0514e6380c6398a1ffc0fd00d64daa1c8c45b07520ffa082c105034a057a1c5c39107161a6272dc1b51cb54f9e07e856b200d4f869f0876e8397148c0e552cb81aa4b2a942c0f100ed316662c928497870b2c5e153e58386159a9f1c36327b94f863ac93dc89ef19d427b53df82424bfa9eec2cb06994f6e0aa946aa77f316499853bb824212ca9dac2cb0d794dc62918698a6c30b441b1830aa5e3238c322832ca58f07cc13851e581624792947c353251d04c61ad8130a57714849df4f6380ce3d8a95ac06527750dbe0d4836e82ff09740bf499181de264294dc1a727111b4639486d10efe001435b5155810e45528f8c20d04a13cc61ac8f30a31b048412a516986b21a62883c05d07c5432e07f9460a0a74bc412a4ead9d5a19e281dd05326c93a462c3903a9cb314ec98642ff80b201740cc40158c9a00541ad92b3042a169431e86451d9a53a417f4653811e02348b440df86ba02c441d401583ea11fc0fa86b30a66081c32984fd07b220742d492e303ee190c3228637098204b4722803500da037c1bd832700293916046809308ad30fe04780930a392f863388237176b052c1944327864e08fc1964b798c7218ec08e49ab87b24b8a359c3dd2379194e299864d06ae1ab4771929b0d324b8c229844b07b24e3c0b692b50d6507d6326865306ba084478985a5052e18f40538ecd03e922963388237226902de07a80b6903b16241eb92e28f53149c5f046818b5216942c483e28ca7081c3d48d05114a430c1eb86530d56186c309861509064dc425a84bf0ad615e461f8199011e4aec07246538f52229486183d70b0e341410384b50ca6426c9b08c3f006a20749934653914a2de43098f5f0c2a180486187a9097e12d432685311cb24d440fb83d70b0e341410389ab0d221a2c5f286811e160dcc0698035033204640aa86529357161c298864d176a05541bd816d26760464329c6492196194c3378b9913562e6c33d93b523e12de645290c30f5212fc32685311cb2341430d86911e164f5c0d148a5914a1aac3d4864d0a622de430d860117322e6c8fc918d1271229610388a50d224e7a452c64d0f5214c45bc9175114a4e7c3438d0525023a442d492e30982191431b812d1c893a463d4864d0a622de468284bf1e164f140d14d0587be46f25bcc3570d5a3b8c72c81d108fa4db41ce49399a0a2de23d4c64d1db21ea488391bd218616a4971863d0c8a18dc2c489391d221aac30d847d0c2e4db406d80df04660cb4722814b09f146361b28b6799822d9a748c7a9237a430c785864d0b524b8c31e8e91273e1a3c34893c5222544f6194832704660dea49cc63d1d2207dc49c86ab0c364d5423e8617056e0d0c94c4e9186ae1ab4766939e8d9b4e643664939802a24e49b08c3f1d224b1c2ad4e918a4e46323d4d2dd236e4f6c27e86ab08fa186c9d1936d0c9a3a440b68ecd0a5a0f0476c913d030614743d4513d89fa386c96e913d03314f6e27e86ab1c3611f430d8e9125ba3b6432691b711fa4f641bc834302da093c12881e9056e168417186170b87170c32453d986ae0744738513da67615ac89e53d58cde13e29e9c365140d1ea65cd8b9926321fac3d48ba0a7474d442c3823711c6085c7204e5986ae1ab45f281cf01f24e8a5f0ce5901c924e65cd8b9926322f849da87eb19821d1c6198b3c91c719c42e7401590aa24e400a8ef711c542e61ef90b8a79f162c10485a4a79752542e593c98c2a09c29e3c0d703b5444e0d1819f021a444a9e2d2df06e546de02e813ea31b46349b080349933326469d4dc184e21c8606b872097d312841df409f813e3f825f0cbe126321fac3a38c33194a328c29d8be8851b0a346e0412b86b6068c0cf812b236d379e1b28de718654efe2a88f1c96f32de42fa8b72986330c42ec8bfca77b09d41c253b787ae126c2604cc18bfa17dc66053b5a6321fa494387eb0e8e)) (q (ReplayFast.packedGroup 6 0x1e041b18f8f1f963d2c7f88fd71ef6097412c825f01da116c1d481ad020e028c4b0938d08524e9c04c815e8f2b025c06e80db0f2a185c475c6a50c351e56352877c8f0302440478fcf12763e4a3bec5870cd2173c73b93508ecb023404888ea812f1ad404b46c781b60da41bb43a78c760e9a35ac01901a61eca2a7c275203d133680c859b20490c16049808f0c720c1435a43e98ab60c16290851c82bb09044b4409782ba025c1828b4b13490c160ae809707d216b41828b4b099a24bc2fd88bc899b26c448880dd01b60dec49583650c2e3fda182cb4b1335057604b83e902ba0c12218c0db01ba185a182c0db005608f4048808f1f6e3e241bf8fbb25460d1c47a88dd06ce24520aec5b1132616c42f989a0812f036c04b815d0ce20dfa0aec305086205740a1809706c20fa406d854f0c8613a41bf8b4b012626c44bc89a912ca1334264900b0852251423f92351315153e2e7809701b6153a182c09701b6024c04783050d8e147a182c0970efa0c1484d868501ba024c04787650a4a036c048837f06f60cdc497899b12a625144d48911117a0f3412c8fcc8efb036c049808f0a421474363c6390c86173c2a7c23706fd0c1684d802d00320f9a0aec5ab07d2024c046802d003205741828f3f1f0210c427f909b0a9e0f9c7be454f8752116c20b844725821002218c0dd1e590c1604b84db01ba024c014808f02a2156c2ae83210a424dec471415d812e024c048808f02ba3e2c7e88f771fa61414218415d82ba025c014830511d2024c18a8fe6860b025c21883e900520c14214854f02a219c418a931d1351153e3be843181b60dfc049808f0ce20c5419088e30c86147c98e8978860b0fa41d4845b012e16ac014854f0d8e10c43c893ef2896101420084c3082e05441818321060a3ef2363c3a908b616ac014808f0efa0544363872d0f0a100420b8f910a0a3ff23bec3a908b616ac06d808f098610143c193630d8e0dfa2a7c3e90b56153c27f80970b560fa401680290032023c1f2877d0f064d8c36388e88efb0ea422d85ab005210142618151062a11fc4be8fe88d8f0c0c19083051f1214147e1454f8752116c01484310f224fbc20281758986053a0aec3e91f06057414d8f7882c312fc1f3415d81263e041d4808f1ee21184282808d1e7e16ac041816102ba10c20b0c1b108c201a43c8879304c24fbc9d386eb080a10048f980eb0986105c7ab8f7322563df20aec0931f02023479f802d0032058204bc3e900d2024c0468083005a0064048808f10ce3d1c8be8fc91f8e39fc0ae8f711e7e3ddc7c18f810a0a11841d4809708620586222844707ca3df204bc2a50a0a0d1c3ca879304c252949d386eb0e3a058404b800f0ddd05767a3925722fa3f242d5808d00520244047854f1ea63e5c7e98347054a1b1c3be9403273243740ae8fb302de05d49618f6a8d8f024c80583a908b6023c7cb808d1ea601a4069802d0032100420b8ffd07ca0f9c22284f1097e3dac951804103b64c947d3454f836616ac049802d0032024423084c90a9e3f4415286c7080a0e947fd83e7213613c427689588d8f024c0468f5108c201a404193ef27e603b47ee454f8b56023404786c70efa4e642a78f8d1e820d1c083871c8a9f1b1c3c087b52592132423081b30122023c7c581070a0a4774574836b0a9d3e362d586c727de11840d980690106023c1528fbf27e603b47c64fc98b56024c0478ff11f1e3f1c7bd8fbf1fe53f1e2b5809301ba00b49c380d3011e1d942ac852509093efe0d6810709921b1c3c092c9028d3eb60488fc89e8f19a419c82370b9e19141924ae98122023c7c58f771fa61b1c574871c93073d1c7d6827f1f8d0fa6a19898307d226a249dc3471fdd0fa604990031336401423f894507d224ec1e48ff8930719a498e80911f9e02341fa833f0672260c11f8fdb05223ec413a8818930716ac0478f9301223f3c06d801900563efc0f192a70e4a500ca3c8fb1043e09cc4c1547981223f3c0f1808f1f2602347a780db04f6260e3778982a86751e442c85d710690fa60168019128a0fa4214909b12f140164d8899b0e020374049802d0032023c4c590050eca1564292909b128a0fa44a983cd1ff140160478f9301264014a19853d12f2259424f851ea8f3269406d802900562d2c11e88e71f7e3f941a088e91efe0c1c4c15477806600c417153c9846e092c565829705221a4430d80fd279200743d942838a5e0f641418ed2a8eb00c425281671d1151c63428cd28413162c1048ed2a8df0d64106828ea4cb0d949329364a7c30d949f093648afb522c2be546d81f64482a34c9eb141a04844db52a3925e0da22cfc7c5254618942cf54678a2a1552a13c65b284e2ee2a32c59f0c4a0b9aa31c4531d0921ee2fa887a8deb193432786f4a8bf08cc12750cb8c2a432a97dc9f7138604845345209a4124bec54c545b8ce20cb2a2ac33b24a1218e431876ea8a74974129828ea89f029c14b4dcd8c9e0d746e6544d89ae1cdaa24c1411d11511e10c9350a88b0d0c124510f835a06940d8910ea3ab0a9c151829b23a90afe15f94c2a6e3193c3429370816f1a5c149404d809a02da785c0571e1550de9c383af02d950d61b582d106954136a1b94352099510e39f82c0a87f04340888518a87b14c4260476386621d8aa1dc0910566432aa1bc1772099) (q (ReplayFast.packedGroup 6 0x530c3bf9019006e07a401f8035076640922b6ce1301f61cc42b686e728260d5c9f391c30f1d25f626d941692f316c481643ff88c20ffc815497584ea0b024b2c3192041177e2d69025099a105c85f90610bbd0ea61d486d90f224fbc85f84170836409447e8f3c8e730a9c13187390c192576189902092b3022496949539b3240921ffc45b2052024c1ff41dd853a019c70393d103ba078c1398269203911be23780710b5e441480e81e3254e397c9cd82750d96406479d844b204a39cc79e894f848a40824a2c071205a008430a8e7a928308fc810492b91d2044c0a990150362249e26d902a924716cc1d284630809245676893dc92230d7405381a2920f03f412849018bf623d62fc89da91e322242fd915e91db413481948d5917a23542fd88e091cf315c6738363192523866478d3306c6338246ac5fb119b233462a836b194d23361b3836518850dde62b836706ed231e26e84d30c9122f645e8b5116c60dac5bd48bda7622d841b18b70916f21e49808a48915f009c128487990f22872453d2e51931228e9418c8e9137314c1b58ca4838f03bc0e348999a1e2be40908bee912321bc53b488993ba26cc09089d290fb03cc37c487ba25a11040b385188deb016437a4879a7a62822439c41b11b921be4bf8a0490c30d941b38c40872715ac07f839303b521664e485f9137d20e61b38c38903f31e466483631a2120666668c8106c634623cac65f23911e06982909c8d633cd41d5437786ca31120c8c1c3265d04ae24b90f2812f04d404b40db846e093a04bc35b0a6245aa010c0db1136025c00c8191011a00ac010802d01b604ac299837a81b7064404b86b10f02226204bc6b1103e064404b825d10b220e4437886101b620a41bb833126410dde1ac91d31031036e12e80db06ee42bc3ca891504ba036c1bb88e1215d21be0c8809704ba23c44304867a5064bd492e4861913621ba41cc85910f220e4478485986a60cbc4c7483991ea226c41c8259124d20e694788a2812f025c41c808d012242a41bd4839812e1ac40c88029003204e4363c8cd10e6231c46a84290d8d20d633a84fc812f20d404b86750bb6216423f81f509f91ac61728191012e00a400c86b12136219c0b781390d8e20e40fa88590bb620d241cc84b107210a443046c7812602340478adb0d8e45340bb904490cf1ac40c8808d011e219c0fa887d033221ec448487d8d62219c0fa82e5032200a400c81390f020dea433c6b105ca0644046808f10ce06642988781097e39141bd4867911217cc44846b1812e0b940c8808d011e0064014813f033220fc358808f05ca023400c8029027e066441f88671ba6253a433c2e5003200a409f808d011e066441f86c70bd623c2363c093011a023c56d90b28d63374c43e41f58a5e0f64722419181a607d40ed81d506ae24bc0c8809300520dec2999269060a32521b4c08d01221ac20fac0d306d2074c0fa8191003200ac363821f06ba46d2363c47f011a0244148837a86d324bc1b48019032207d4015892f043e034c3d9833504a107d60fa892f06d21aac23f80dd01b600b400c861b0c2e161c86183e30b7713ac45241f581a6074c23f8191012e19d40fa437b9282229a0c8c0dd01b6034c01686510322076c0e9835b06f64e1c766419186a6263c19781910b761ad63568ed68b77024c182d3cd02d906460698029003206440ea85290275097e8f6862884bb426c010808d005a00a400c802b027604fc293812a812f025c43340a38d0a0374049808f2741025e04b802d0052006401591f707ea03740168097081a028c19c82370132137c19140a3805203740168097081a19a4325802b228a1a9434184d3067e186c2dd82e30c91025e12f809716960cc416c8f312131025e363825f01b600ac11e898f06ee025c48888f5120e0cfc48a879523ad025e12f898f0d8e025c039825d1256028c491425d8d8e097c04b8073070222dc43380a381b60ddc015823d01ba024c048808f067e0934470820d0d6a1a94341866b060a157430b91e70146477c282825d115d22de06d825f07020ddc363802b047a025c03989a511ce0cfc1b1824d117a083445b825913411b1e12f86c7067e495a45ec08d01222512363c5ab04be025c046809112222404476889b06d222f4363892b06c626a412c8945a0d200e407480930122481c73e9204927718ec32285c892030cc416c8f311d22240212fc09704be219a480d0671179237601c85e124de21163e586d4901b0d541b4479586ca0d9c46e46b5a2de16c48ac425f8d6a02340148019011e097c3ca87d303321a4408f813f1826426c276883110da20a440f884b1046211412a854312ba1d123cac6b527ad1d96165903a84bf1ad406981d304bd1ad619b92a284bf00640148139011a023c40a8107083620d204cc0db06f5025e04c8b4b012d0976480825912e9028e3ca85af0b5a473204bc0970eca097c04889a9134a22f4051891104b2097435a824502bb23f42d440a3812e1d9445e89a9122209640ae80a3047e3eb20aec08d0122090c0ae4795a42616c48e8478186ba1f4a35ad1cb0b6247fa12fc0991bc2025a12ecfcf0b623eda083d0432161026604c80970eca1b1a051c08d0122260c0518f4504ea3d22051c27704f63eba04cc093011a020c048808f25461ad43ca880d11da26a4495917d1222) (ReplayFast.packedGroup 6 0x6d40a492c90a9e16ac0099013098a384c70886d1203616f42e28119205e4054232915480cf1c14a2581e3060e0892009c4c5020200c40899015010e020405f8013205e0ae415982b7203e408c80e901b0a9e0d1c0338115022e409c2a5902b08ee40a438e845d2721045e0408013205e0adc80d8117056640740f184c512f21ada08bc081002640bc15b901b00ce044c80a82b920460acc80e8347203e153c05f80e3010e131408080310e4a512c9cc816327e504560408013205e0adc80d82b3203a078c80f854f0572408c0718113202a045c08a84c51c2638442d58df5204e18b421786b68027407c0d290270026406c04080e3006208d426f8c36834b004c80d81a51e7a018c089901501020ad481182af203a153c05f80d7010e1314080846312121ee49dc816f045a0e041c181d3202d08b62a784cc834b044c80a80810026406c15a9023055e40741a390230402405c1c1854f082a090480c40138a9e06948158465002506be2a785b3258a2692009c0bf00ce044c80a8087098a4fcc9f7890926c606bc81385b3002e37140098303080a130c0a941af8102038c26f83fc834b0694231845f204e40a42738736834b153c05f8113202a021c262808101c600c40d290270b66147a0d2c4e7081902fe04080e301ae044c80a84c5004600a405f80cd036206940d7902b202e408c1328201056a40bc79e901b0382409c2ae8500838308b48164081804600a413380e50bbe1414813843d205e00c40e08465010240aa0e0c113202a06940e080290046099c07280e70752406c262802f07d107062829027038240a42d584df076914160e09029087a40bc014802304ce039407383a92036044c80a8117098a00c42d9846301fe405c0d285c70e3d0fa64ac87828383070481183e902960dfa1f4c6ef204e10f4817845f084e00a4011826701ca039c0e090230752406c0899015022e13140188c370b5614141f4902a8ddf10f481783a9203616cc377443d8052008c13380e50382408c08b81150062384c708936d0b5637d481386ef2052120421e46ef8052008c13380e501ce070481183a92036044c80a84c508b6141481585c7034a177e07f90168b8f021c28fcdc50606394a282c08703623c646e2426784ce177c80e845901b2070481183a92036044c80a84c5005211a4246846b204e40bc81585b303622562133c3a90226045c271846b08ce147c80a8467205211ac815850508d240bc2e6901b08d2409c2d98a888383044c80a8101005e070413393a70b8e11e423987412055171e13393a70382138c08990150752406c08b8115005e384c70885c70b5637d481387830c5b06bc262810100620d1c4ac816382c6116c27f95132051171e01881c109c6044c80a8087098a06bc1d4901b00ce00a401180e50b8e2424a52802f04e240740f186ef0bee18b23a0d0290e3a0d1c3c1471faa2610f429285188b8f171c815846108ba409c81484778f1611da2e3c54b204e171c22d90288b8f1204896454b89ce11da133c1c1022640540d78087098a0ea480d806709c62584014802308b203943a080ff04ce405a271c0230052039ca3041c1822640540d78101004600a4017902f09c6039c072846908d6119c813902b20521a7428281c10f261b643c141c188d640ac23390290a0a030c9d387b502be152c0b7855f03824b3480b44e3a05e0ea480d84e30b5e40b2271c113202a06bc1d4901b098a00bc138901d12b20454089803108ca118c815902709c637b21d4c965075116fe2d6902c8753045c08a802f1c26384411e83a9204e16f62df85c70c910ea67088e13022e0454017823d0b7a40bc08990150e3e00bc233846b205240ac816850507521e0e138901c8e3f008c01480e5143a00a401180e501ce045c08a802f047a044c80a84c51c22384c2de902f08c616ac043902d083624ac9f84197832e051c81584c31315170e07e8f3d08365312262c299005e09c426245bd8b7a170a2efc02f04e115b60db892b062a408a03ac1a70202000c880869b00e9153e07980f1202e080479e44cd85420b12237c46308ca117c813902b289a40a215fcf3d20460e0c14f80ef1282406415f827304ea379480e4267a95a407a116c071004203948828299056a407480d901f03c608b435b80f10e5a1f5413385ef08de40a223bc477186d030606085ab0e5e131680e829b203d03060608e7d007a26a21d2d025074a177a100c2010803090c8104201a05a03ec80d87cb0e62100481384c5256e448480e801f006e406426681e30401100680d902d0b621cc48128417074a15b4815846108021e0c9b192a7203a2be43e54201a3ea16ac95387250e3e153c10047cb8e6240bc812902d203616bc07d946d203213345a891fb082e1cb481387cb08d215e42ee84850cea1e3a5a8d019099a5042262c47701f601ac04884c495f301aca1d422d804216c42d790271c7640ba007c1b300ca0c1c57c93f32872512c007822c95f30024005929495d340bc2318465204e135c8154adb88be4642524c1a70352404c1909022943b03f479e49b3853625d20e6c55f039926c6474901284af0a6c13a8257057d157620d902c87d30fa42ae49a9a04208fc80c49a5929e40624d0c00f0d6d266e0d4829f0f190a9604482a527e5264e14e901e931f11b44c5c56b0ab5260e0378e131c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20607e902d0042080480b806b204e020405f902f08da039415b82b30572406c80e9023254e512c39f8227134902fe813902d129e23f41d2408181fa40b4010806b0b6216b480d902f056e518203aca490606407c2a7800b12ba408c1c1808120420c6418d830f2026260c03a916c8103408c80e808f202a0d1c4144067916a406a00bc0212059004e80b8f3d203e005c80d80671e7a004c15f4067a02e3cf400b901b002625741bf401780261f642bd830306fe408a009c2b70572406c2bd9022801700c40059027002e4054009845908c2116c0d6902a8027004c80984c50202008c0148067205605940898081205e058c23c80e501fe405c318901e801b25e400640818016409c05f901b0b66019c8158113010205940099013098a008c014800d034e39ec80b411382ca02fc80d800b204e004c80984c5032e044c0d7902f0b66003c81182b1203a4a9c396878522ba248c81492a5204906be0b280bf2036004c80984c502020ae41599023203a06cc183937c832f059405f901b00ce40ac00b90150026404c26281010a2a40a40458113032e40bc15c902303663c820cbc113002e4054033902b0a2a40a427f8165017e406c00590270026404c26285b3001e10d481185ef056240720b2c1130026404c26180672056008c0148165034e405c73d80e322c905960cb80bf2036059418181af2046002c8138979017e406c009901300ca13140178959203a09a483f827307024d4c80f41658016409c05f8165203506be00590270026404c05f901b060e05960b2816312f2131405f8dc52035065e033902b002e4054018808b205211c40cb416580ce40ac00b90150062038c0b2808b035b40a40cbc5152a25059605f901b0026404c03284c527e6512c0b2902f056637ec80e41658016409c26285b3045502fe033902b017e0abc80e82b7205e0224262901f0a9e004c8098065056a408c0d986eb04c2065c3c6871701c604040b29017070643a40d984c3039a15520cbc017202a002c81384ff0a2a1b648144165817e035c033902b002e40543738165255d046e2389466817f019c8158081002e405400590270026404c03284c5004600a473d846b202e03940d380fd1e7a02fc261856b0aaa1454814808b0f1a1b2c2e1902c817f019c8158017202a002c81380132026131408090e907e6022c20c9029204a14549524081804600a4073936a80cf044c05f808106063a5480e808900cd0206040901b017e0ad40099013036a002c81384c9098a040408d94390112525480e411b8016409c271811a817f044c05f411ba05e16fc08d40bfa046002c81381010026404c05f8e5b2782020480d81b5099201942629439054a40741578162817f020480d8013202606d4005902709921314181901f2042153c121823f032e3cf480c803d00ee1b5405f8e630f0a16ac9794197848640b420d8f3c8103020480f4163805e02243c141178b660032040c54f0026404c0da800b204e1324262802f001a16cc81780670112492c80e40678026404c26281b50016409c264810121d10036749800d0809005e00990130102406c00b830720460c0c80f806706fd005e80f80670102406c00590270026404c0118029002e11641ff80e501fe3cf43ec9016802f407c2a78017205e004c80981ad010e002c81384c5020250e426184c9131e40aa033c54f002e40bc040901b0026404c0d6800b204e1314080803101c60ae41599023203a0c1c1a3806702c6045a00bc1130016409c23180812036004c80981ad010e0194262890926c6407c0d780171e7a051e00293aa8237002c813801320260404011802901ce0394235846720561ddc81440818102044e2a7901e8103055404081130026404c0d680870016409c262811b205e4084121902d1e7a16b4a70411b810e004c80981ad098a01940aa8081022625849648101005e0adc11e83030289044e00590270026008c014802f08b2118c230902f20560adc11e80e505c2047425384a324c502060aa8013001602040aa8113056a046c0099013035a002c8138101004600a4236902d01ca170c36593af032d046e005801309c60202089c1132059045e00590270026404c04381ad02021314a1c84c92056019448485a329324e6437883471c0a05bc1b783811956405a089c1550016004c011802901020adc089845901ca03fc07e9017057e407a089c0130016055404082b709c616ac0099013035a021c0059027098a408412194e11e7902065bc893b0b92190c08e400b8026404c03284c51c26384404081130b56045c005901b0b8a40bc08d9015010e06b40a3890927721edc0ee9023203e13341b3861083bb044c005901b046a3c6404041478226002c80d8235004600a407387428237046408d85bc8017004c8098031001606d481584751c11002e80f84c50a9e045c08985ab12b24074009901301020c1c811830300160e0483f400b8a9e0774162800b13461cfa08bc1171e7a02040099013028e408c18381a58802406a0a3c1171e7a11640188023005203f407282b915d237b208bc0c3019a116408985ab0026404c262810100621034261814725921b4480d85c508de40ba08ad023220a4072089c0310fad02fe262872f203a0224731408188d2006c04092a91e79020680f8031081a128c261840f0026404c08084d72056) (ReplayFast.packedGroup 6 0x5e1ad8eaa80270964a1a400d84224d42005c879116e0d9c1b58a1e800f0d5c1ce400586a60cba001c44d0171000600283030026406c0358f3d0002033c00380e7203e0a6c001901d204e40b439780c10b5640a47378952800b004c80d800d202601ac79e80050002001c073800b203e0a6c14f8003203a408c813902d03e2106ca6280170d96389480a401782ce09a499d85271221004e4c980008007000414f902305364074150902f053a406c4ae8de88003001c07f800100d6004c8149017002e409c00690131e7a019c80d80030d964ebc9cd87371e22130c2d589a10fb5004e006901300d6117c0094003a02e019c80d800d202601ac79e80070002005c81380e70efe02040019025256204942d584c30da24b243ed4067935201ac79e901f00ce001c07380d729861b4c9dc806d203a089c12b902280db1b4c9dc901f000e039c0364067800203340069013000e039c0358f3d0606019c9b9901a80cf001c0358f3d01fe405ca4a8074802f0034809800700d6118c07f8013802640ba000c0bf0001001607f80068003005c002901b0002407c0069013000e039c0358f3d00c64eac01b8003007e00f495a902520320c0c06a4001801a404c00380e701ae01ac79e800b1c263844044808b010e03140008009203a40a480a877f03e2059c365826926764ebc289814512220e2c7254005800e039c80f806707021cac00380e700d63cf43bf80bf00020012033c017001a404c003806700e2001205fc007001a404c038c1a70bbd001680f800d2026001c07380d900d63cf4031878d27e64eac97586cb2896001426194c50d6e0fdc2d58413204d019e0069013000e039c0358f3d0112031480e856926e5005e80f800701ce01ac79e800d2026408c0d98067002e00348099023036601ac79e8063000e039c038878d0d96020481280bf006e00f480c80d583d2001c06b80d501a601ac79e800b047a16ac01a938b075a40a481387f9205902fe0069013204606cc0358f3d00c6001c0738071275502060358f3d007e001c073806b0efe3cf2038c0072046177c0358f3d010e4054000800b0d3638fa00bd023203e005c043901500120c0c0069013000e01ac79e800b01fe405c1c1869b28e501b607082c0802f0c0c00690130366001c073806b1e7a018c3c693f30e2e4f0400690130366001c0358f3d001603fc80b901f1bee0e0c80a869b038d00360368017203e01c480d806d0986249c14e800708c200340d585de801b001c073800c80e3002c4b288e880db002c0a7401789be409a003c06d000e409c038901f002e406c14e806b1e7a153c0318469010240b401080e50566407404480bf27e62564a2085ab1ce64ac481240bf8102001c813807108d240b401080e50572044a040c007204e01ac79e901f0a9e04542d592b1204a00fc0408e010f210206003902708d204542d5840f0746483c0409029205e01c405f8113220a40742f7806d0016384c70886db086613fc22281d9022e40ac0d581b1202e40542b7818302d5045e2738571268504560409029205e001c813846900e202fc0899105203a17bc00b901b00da407c14e86ba817f0204814808b000e409c234806d00e2407c00b901b053a153c08b8959017e045208bd01f002e406c14e854f010240a4045806b1e7a018c0368007204e16ac9589025007e4eaa05fc06d203e005c80d829d0a9e002c05f8dc48227408c23481b3036e06a4809902b202e139c8b24081800e409c78885ab002e001c813901f205e0204811806d20360a742a787370986003c26f90128103001c813846900da01ac0e08f3c80db001c813807108de40bc036902b08ba40a49e186151e2101b6237902f00da404c003902700d6135c0098945224d01b60039027001638aa003c00b00da0334003406d802e406c4bc806b1e7a407c14e854f010240b2003c11302ea044c036811708b6118481480072055045e80f801720360a742a7800c800f11ac0358f3d2786001c20c856b02c5001e80f801720360a740358f3d0a9e1404817902d056616c480e92a70e5a4e6c3c286cb0806001c9424113a03e005c80d829d00d63cf42a790132042044c2d58117205e40b4010841b01021fe423090292056004c2b8811b028e408c9658264828f0c1c93a872927364b2436591b900064a1208dc57109860b0c08d8511072606843734117a03e005c80d9013053a153c231811709861324815856b264d044e80f801720360a740358f3d0a9e018c089902f0b66118c42e81471c0d044e809901f002e406c14e806b1e7a40b423685b1083621743fc87f7205240ac009857102264074953939b0d9639cc0b1d02508961212089c9352875005e00b82af203a0adc817901f0a9e01ac79e902d1282406437c89b30bde1cfc81494411b3239cc812401780de4f0c81480170226409a00bc06f08d2005a089c06f022640ac2358017802e0392089c06f205a407c0358f3d00420394236902f0b5a0a843fc81132041038613980e0822715b40da90128103106c1a4406ba03e253c8168113205e008403580fd010211a40729019034a40b414c854f0402405c2d781df0d6e397ca2582750e7e407436e82b12045044e816802100d603f4040846901ca153c100901700160adc15982b9203640748118383129e40640cd841502fe02fe18183071361)) (q (ReplayFast.packedGroup 6 0x1a5c1c3876f0ee61d1c3ac87c105d24f740aa92bb0a3214d42b1844f02422c9c0bf8ad0889f369c0bf8c7085a70d644f5835506b20d74011830905a6113c50242d387220d541ac835d00460c241bc84d9182e2b2461a84ef027a21bc0eb82d3184d13661ac84d909de280a26cc35913f60d641ae89b514060e440e1866106aa0d641ae802306121444932439186aa0d641c889ee889f19841b58697261219ec29a87eb1e3a1d649ed439186aa0d641ae80230612127c34b844f06aa28241aa835906ba008c18483910aaa13bc69d92e509b1155634b83911e3a05541ac835d00460d541848a470aaa344457d897f281a05e682981788aab0dac330946b0ec2201c35085118c0223aa1c8c35906ba008c1aa83090aa214d41aa84fd072214442b087bb250e140469985f31a7114464ab8d2689b30d54011835d06b2226462d82cb0d2e3c740aa93372849113e2278acd1f2a3132227c65b0cf643ec3f587e905861d64943836b28d6147c98643098d2e136c50f830913da0df651a8227140e28ac4d789b886130de4277834306122f1461d8c490647089c6e9430993da04f41648227213e438418483670a2233b2113c9b9024228920bfc36305a2089c314402389da008a037cebd292a0c8a011c69706ba05fc26d806f09b211e424f8c3f06aa1a54345837d0a2e14740b384d71c9a00bc01193130b2208dca2d935d04ca17321bec37d02fe127c225818086fb13641ac811f06fa17cc52a8a01155228c455585db1be10df64fe8a9f15422f0c516406f86b20d541a1835502fe12a420f849f06ba1a5c03794490a3a38d40c0831703ae114c1be406f86aa05fc1ae84eb03ae1a5c26d84a9083e127c0378181089e0df61bc800b21c2465c891907b02060df2037c17f0e661204348824f00de186a0bfc4ed09b2107c24f835d06b20d5434b84eb03ae05fc260811f0aaa297c2c6940d1a8a30242ed91a90b3a3a6a2c6c1d726321fac3a3858d04aa27ca2c6cbd315ba32bc64e8cbb05da070c2ed859d235105fe26c869706ba05fc20283af07ca437c02982910abb5254125417f893e05fc0b39421098115566038b091986341c6c485551b35136620f884d07b21a5c1ae84ed07ae127c34a868b0aba13642c686491c9a44b48c4458d8a6a0f642c38a6314ce299453086030d89157634b835d09b6210431b8ffe883f127c1ae8697088a15742c6881d0b5e130497184db02fe3cec896841e8b5f15742c686910d2e0d641ae84ed088a17d41aa85b509d6136c0eb85af0ce608449a8884121a2191449b85530b6e0cb411986170c3516de1ae835526ba441474282908b6b0d741aa84eb0b670ffc54a45af86f20d0c00591968b4707dc42d458d8aba2134222849f06ba1a5c96e8167075e21ea2bdc17126c915c61e0806c85d74684175456d86ca4c222b4d305277515762fa85f9153915560e1876489b7136c18b8f1c8a9f36b47ca8b2e8a972334470451f82aa3b3a28ac36527b9144e31d86330c82191c96341f38c8a18ec320864703e64f2a288c90d17bd059e0b3851c8a0b04640b544cf891e150c267450186d64c32273c5f318f9138e32d8655190113362f98db080fb03fc03e42c58cba0b12262c65f20b904ae327812a88f310dca3a447786ae452a237c09722e910be321842e82c718bc0b141838d5a060a060c66f01811186297926083df07bca114039807249ba22fc66f280d04160b88104851b19d4146445b81f2518a21ec35b26ad07ae0f58dc0886b11849b444338cb216d2012c657004910be25286f288571a2c9c7428d8caa0a321dbc3ad076e130220ac42b2711104e457824e809303dc024440980b64c5a202c059075e113c1f2440385663a720b1c6370c8a18f40b14401826604b40c743ff9d1e29121fed365274a4c621f9c53d24690fa61ec881d25c6190c2c5943d1d1a3ac21dac75306150ea63f5875928490ac61588ee2874b07ac92543a38a7648d21cfc66926a208fc900439b86ae1ab49b8439386ba3c3a1c8c2110b5200349e788eb26aa0ae4229900687170e7c9f443838b0e3b4a1b7d3a321850d2615b824e8227193c089434787b2430a197c3551e250c6e1aa925082f304840bc43078be64432162c5830c0616da161cd1102422bea15fce310a350ae69258290856311b41aa92511d7e03fc71941b3897e06ca157c08928a1058602e8160854b51dc642429f8d0a4852134c2210491099e11092e0827f017425f92dd027d098616582ea84af17cc5c2422d85a21f7a113d1491002201c3a387590eea09549b28e5527590896825931884031ab400341f181021644976801d0271077629f90d6839b175432b9428838f4cac0e0c8010eb21eac99941b788e202e20d9c05d1cda0f9a04ac09504ee25a20d7cc85081906b64e581a994e204844ff41a586c60dac67d419b88321dec1c841978bf217d46ef418386aa4dc20bfc141231105d62fa8aaa82cb0ccc9904163990a10420a3caab0a5e17d45334145894e1294950411b987a313a08bc3bd088104562978f0e82271aac79440e78bf217cc6c040e1841e0a5a06acbb926063992067c3db0301033632a8a8e8183163420485c8817f0d64106876281730ebca8940818062007c09c406f812601bc15b8b9680eb1abc1ab839a80e30a8c4ac406d82424cb4259406b8d0a1494033c65122d1) (q (ReplayFast.packedGroup 6 0x8c1ae8359025201ec562412986b2010c01289fb02520d544f781a9140902e6345869706aa0d641ae8023008619d408f80b90252009408e822d940217cc4fe411d83ae215424b84c1276e4b541ef822d0d8e0472116c1d717962f241a18abb178e070c0ab83a8804b02e408f802306ba0d5434b868b004a08b4191849709824edc1ef8831122e282408ed34d0dfe3ad49c1811c86470d540128a3b06aa0d74012895e845b00941aa8a4106aa00942f98a44838f0d9419141a98a7615b2012c35d035204a416580b9023e008c1ac89c5136e26f401289c9038e2704116800d035908b624585d9129627320e3d2d5137e17d44e6402586ba26f440788130bb619f458087eb03ee011c2ce81f90c160eac9e489cb092600920d4c1c70252070c1fe822d1542047c0e38121045a10540e18359083e003408f81a925aa108653085f51545107e31f9330882b294452692d5078b292c2fa8a54845b164c0b381c30bb623120e3c1290086008c1ae8a85138e055c1848a988253010c515835d00460d5450f80b90252288450389b91452070c0e3853b1469071e2b193bf0f7a1efc51787470fda49fc0fb93c882530d644f640b986ba02e44dc83550172287c18180431456070c005911e8173008c1aa835d0252196c1ac80b9038e2bbc55e848b1dee421c33d81f70b2a15fc3f58af30c163c542d341c782422f9c0ab848b05a2196c33d87eb0eb208b41a885e9140102e6021802306aa0d74094865b06b21a5c33d87eb0f56071c11680b91a162bb40ab850d0bce343205cc69706aa0d641ae80430252008c24b80b91489071e24380b9038e0ffc69341c78cb619ec3f987c1060619d40eb8343038e0ea69c19146838f071c5788aef0a06158a0e3c157147d02e633a811f0cb619ec3f587590be617d41e283a90172055c6858cff25aa346a05cc30305a20d44a3585e50bd6071c26081d70686467c8cd847301710ea61d4836b28190f165768af31dce2baa1d4c65b137619ec0b883a882530b4432d84c304e60d8c1e29283223e45c43f587e90fea040c94d87590f561d3c3ba86f70dfa4974a12830b070a500c9b793b9011205c472a82a303c603cc3188263085a141c24589751dee04a21e2c4c306c60b44941911f22e21fac3fa81ab02064a6c3ac877527824974a1283850e36022414d81711caa03cc318853903910db610885a90c360d369e7845b05710d2e046829086470e1c9d28bce85a730849978ac68587337c2f98ce8823b1914321814b0239098667a85db1a35089e2f98a0082f3055c0908178838f34845f88d11058607820dfc1590dc9056e101820f006905661698afb06d62b3203dca6b024227e2021c55f00460d741ac84ef09d6010c0ac81bf038e089c32a867b0fd61fd44e289c11372204c40789bd082a1d64305877503c20eac09182cb06ca08941fe947b02b60f14079807a844f2c8c1c88b1103c22b920e3cac5158e2b0c55f86550cf61fac30583ab078e11fc56041bf82b2010c277835909d6008c1ae8273044e27e44f68a0306ca055c0e385470a8a19541b2881b07fa19ec8fc81bf0fd61d649d6834f05aa0a9c2f282ae844f09841c88121044e0c240ab8a6a84c3098453a8bc3144909866e98a8d1466427416581570f3250bc9d6415989d613bc1ac8159140a29dc0908dd3155905661ae835915920d64277835d09d6008c58989c502b20c8c572415983c205641c841e1a65a42720acc97f1ba501ee1a6834b02b2078403d404389d613bc011835d06b20d5402189bb09d627bc1308f95147509862778d3a80870d541ac835d04e627bc52389bb0caa28fc4158a3b143e055c2458121095e1e643d0928725ee50bc38a874d0a1a142494893dd265e3a8c130854706da112402180eb0df510564e889b5061226e21c8ca75139e048450140a181d6028218bc36328490b4e1b2836315b1086e0e1936482cf2944061c5f314a901be2f98a7280470b4c2a8835d018619cc011849f0d2e30fc1aa84db02ce13f419c806f227901b61e5806c82cf086c0b382d306ba154429a80c30046107c1ac83551696363c6c48b091ae6341c6038d43079615a498a421b85a61544011883480df0d5496d835d08f24d3403780af041e0a420b3c2d30aa2008c27e869706ba008c24f821b0062162423c8f0902cd086e1ae82d30aa214d4412869709b6030c339849f187e0d5410d934d067244f210dc69706ba0b4c24f801b0436059c89683dd0b510c26442851485a7030c24f835d0d2e3c7418b8ee50a2e3cec0118b4b02ff11fc27e40c380460d741ac835506120e4416980c306c60d9456c881f18ca01b41e083cb109a152a061c27306aa0d641ae841f00460c2416982cb07220de434b84db09fe130c227817f0abe4aec71a855109de05541a1813d27ba448c91b90e10eb622440d3841508421fb4061907b263214442268c6c82ff113c1aa835d281a113c169839106aa0d641ae80230612127c27f84c30d2e13640e181c5037a15549ee81550a3214d40bf89b68aab09cc1aa835906ba008c18482d305960e4426189b70a231d643b78761100e1d6c3a992ef1db64b8473282e9070a4e241558e2689b30b2c27f84c3142605fc29a81ab1e3a05549f1875b0ec24bbc3a9880705d23b6c73284650829113e1aa835906ba008c18482d305960e4424f84ff0986) (ReplayFast.packedGroup 6 0x5164198144831f20cc0c7458f9066163a2f5c833278517a64198e328bcf20cc99445df90663ad22e3c8331951170e41990ca8b7f20cca1d45bd90661ea221ec833087916de419938a85bb20cc16e45b5906642e22d7c8332699169e41992248b1b20cc882426590660992072c83301c900d641980348aeb20cc9404571824227c21e6c3cd149515b60fb8eba8ad317dc50045638bee35aa258c4b104af17ec12b428b8516374a0b2c95b02c90a5605882948aab135c2e645518aa234f42f98d408aa317e42fa8d628a9b31947ec8b888a8f353488e8d648a8b398486845398a5a4a2a288c6af06ae500200bc135002e191ca1e45098a463bb2283c363277a4972281c35d051d0fae1ae83ea839306ac0e444e38d56019a26dc1cf25a1136602e91e08963358c2fb8b80894f17e465c42f387b214bc179410f8c9e043c25c840883d3162c0f485a4894b52541474493811e039223cc68d0d2a0e82231c27520b1113e9dd812105d51136042808b2089112632c84e2888f0224042808b20d910d694084c0882b021c21a43f1891e342a1d4c6850c920a8e25384a50069098e0a181a7221e06d48a741e383c60a8c1314105820a1b3417a40779f0a403a01cc077007200ec000437d81e2018c150846327550d3669f8d6f0796362a0dfc0f11c1a39ca0acc1bf02b22b9a191c64f0e31078694192891cc906ee935920d0bde499a0c8c1ab036a44420bcc0ef01d24142091c647093612749128016823b18ec32285ca819b02c48ad40b997824872050c3d91099011624785370f4d008e022835d004a008c06680438d220d32011c043004a01140118a9680db373c2fa8d82804701b420a81c3004a008c022811d151a055c1d4406d808a00945194045882a0474276804500da028405c81230242122c25787a10e2a06445a58a0682472d2c50640b983860b2405c837d144902e6245812123810286036835d017213b420a811d04e602844e089b9139626f4245866503c2048c0bc87990f421d3ca17903d0e9a4d8492e85810b062ee4111819282f3122c1d590c9078221344e440a1969626da036c02306ba2714276802314d613b408e8045082a070c0118323109a0f041f893ba808b008c021835d09da105408e8273008a2c6c6d08ccf1ab601b42248dc2808b13b45158045161622040f0404594da055c261848b024205e48c681bb0e8a1d2c97b942f0e261e7c74b85090a2a3a8c258845d088e0114050854d0aea1b5a20ac02306aa0d7408e8025082a347c5778ca309da342c2268d1b00da33d2226c41500460d541ae80251a3e13b46858ca315de0474224c571109910563488415069b0d3430d4415804a10541aa842d9a6217cc69b4415882a0d54226441586aa0d7408e8a1f12be07821fed1a121390df60ab83fc85a7094c1a7411d823a010c011835d06b20d544f789fb136a27e44f68b4b08290476021802306b20d7401283550d2e1a2c5638c2517de30845ee81c302ae0df4500842d0e1a1d643d582d3062e4c3c08f8c15023a30b2216c02506b20d541ae804306fa2fbc5638c250f7a4c521bec359008600940118c21085a30921a6c35d042204a61a6884c81730094021802306b20df40948c25184202e4216c53b186902e61ac802506fa04a45ee80b9004630840ab835517de010c61281c30d922f745f78365186904a6021802506ba008c1be80b906b20d542168cad1a3e055c22488991a1e04a46948d3a88930d54012837d085a34dc2f985f51a620d1c683442d8172008c012837d151a28cc0ab8043152e070c1d4d3e115590df61be842d01720ea41aa8449089e0484226444f83c211362768a3a88930ea405c837d085a010c1ae8355089209540ab87450e9650bc3898515281a4cba224c0b9085a010c09084ed14da10b405c812107520df40ab81c309da4f8453b437d885a010c1ae83550d22287c2768c1306f910b61ac89ed06b20d544f78359008602e41d48691182627ec20ac157038627ac1fec3630eae0c5a1d4c0b900460d6400684ed13f20c8e5148a6b150e01b452740b980460d7405c89c4819b2cb42f98b3081730d7401289cf06ba010c4e384ed001a0d741aa89bd1392270424583cb095a17cc1ff83f0804b0d741aa802501720c8c1fe80cd075210540068af30bb63e1a20ac8b915e90ea601180cd07fa02e4191802507523e1c1aa85d90bb610b42248157082911260068d1a885b0d741aa869106da34b220ac3550d220034699861b0a7618042b0869f0f750ea606683fd064602e4012804306aa0ea42ec85db1a4a003469143a99be234aa066c023004a02e41918415085a09543a2942f25ee010c87d861f019a055c750850d0bd60ea2216c2550e96107e3e093e4882b02e4012832304aa1d343fa83fd06ba4c6433e93310bb6272c1ae800d165d0ff605c8323004a008c1ae83fd082a26f412a87470ede1d2c389821b0322357220ac355146d0ff6021835519ee02e419182cb004a008c1fe841f02ae105220fc04306ba2bfa20ac0cd12190ff605c8025064609543a2942f0a2a010c6b043a98a2a3762191c04314560d5450f835d137202e401281c30c7e19ec31082e920be1d2a0d4c839196d04a684e92f9261d02e605c804300460d641aa802513da27e44fd89ef02ae204438987730436281205cc35906ba26d2012c0b9004a)))) (q (q (ReplayFast.packedGroup 6 0x184c20585cc8653090412283288ec7010c78945bb8b0e48041d69134883f25dc2d4438f8546145a1c4c207042e00d2088c111236d08e62c4858b050102d61c4838e808f011c20f82390a521d8c2dd8675002a11fc24180b5008620ea3b1c01b07be11d43b145bb808e08e420f847f103a16ec3c985d90f531c9c52a47a786be044a3c9c7270c5f364c2fe8bbe8b77161c2dd458f9ace17dc5c14475903a193401092e30c8618f431b8474883f19d4023801504721aac1b68047047218bc23f841f042e1aac30d870508fa120c2c7864d004219cc3c9814b0f6603942ef8f5f28be4b8c9a287a186221fba393c5f50bee276a20fc239008e19d400a847f0b52107c1e08727173518be33890c30b0e08dc1b783d50c5e44d2393d3190e4e1faa3c9c47f08fa3b642b58ee5081e4ac4765462f8b0e08ec3398495004218ba3c8c84d0086084422d82968e4f1c9c3c5478d967a2e445cd8225180a33045b4478b8c1612cc5d04777a66a12b211dc6710c2a08ec2e542659a222bec75b8bf0847308e41328a590bb22a9a20fc20700420cc416c82152566169417e85890502441a132c675008e005411c82650f06081c01087770f1620d440e8d05006a294c98c87e9250e19d427d87d712de14d48478b05083e357a3c5ccef0bea33e23bbc675008e08e41328783040e00842ec84fd103a34142ba80350f1619d427e881d0caa13ec0a5877706ca1f5c4b78535180a335a3c5c5d914851e164e581c315251e0e356921b1dc5107e98c841f0fe51dee5818d491f2a2fe23bbd3090a6a1f5c7724585a5c616142d247719f6a0a4a3b2c6ad06c2361c8fc4763804216a42d283df0bbd1afe01086be8e4f22242fb930a8d7f00d42ef82eb87aa4b8a132c2390cea011c00a802109fa13ec40e83d905e619cc2d492e30fae016c17781f70b16177c140814b12de14d4132832706c24c24a0682eb0ee230c2132c14b0ce60c9c771935504c901f6771807d063511ee29e93148643120423d80e485d734d42ec8cfa847319d402390c326a2017c2c386710b560c0c01087630eca1dec40e91350b5e08e412083ed05d600d42ab912928fe50dc38181010e4e103419087010eee1afa3bdc36f0ecb430c2c383d511491d8e861935100be161c338864d0042125427e881d092e179c3add3cd286d1d5e23f8b928e874c643fa87750fd61d641b28225275251ea3a0cb9f0bfa35b239bc9c914be026c4f146e78be62a8a023c6e7008e17645284047808e1b9c54d472d8bea362a395c5f514bd1c765db85f71bb51c6697693128e2f17d454e46f793c617dc54e46e7808e17542ed8a528dcb148434c458f8b1e0dd436dc0211dc611b4317458f80420cd4771839708da03fc07282b72531139624b84e8892b184c20585c888ef1ab430086130c2a47e4072836108ed11e601083fb9dc6185407243ed8c9e1a1424c864885d7193c2ba85e685633bcc4004197832e3642140c13707d9050e241847d01c9011e3388021046e050c22f8047066a0bac158824901b601442d7821f064a0ca424a837509ca102c072946d268e11e471c4047808e06bc4f885db13f9011e023807e8327195429d8c04823b1a3c30d407f9482176c51b4047808e01fc355861a80ff180438c86f0808f050c338823700fe04742e686f109be0cb41b091f926321fd43ba838505421fac3ac86550e2e059c11290fb07f6176c02382810bca064a03fc143046e117c33886750042180430986150de247e41b093870dca516c0a580e509ca13f4327858f00fe092c204815b0db5139632184e511c51b960a193190fd61d1c32a823708be19d40108647058e16bc48682e7023e07dc9e484fd0db7033c5c9447588121302130cbd10bb62f620d7c2370ce21b6a0a1c6e50e561b9c3798237035e1c7498c87e90f464a1c37b86550ce247e489d836104c2050c29085170a321cdca0b92f0835f08dc29a86c50c02173423a81ae8e571bcc37887190e3b180423e81ae8e3347e41b28717945a176c51047058cea13e2317c48301c906be11b8671268204742e585cd0c5e06ba372c2370ce2008419a82b123de036c02886e528da4a3c10f46db85b20cc436d46fb97fa176c61746f98be6306237bcd150bb633ca379c67509f51bc655085db14b11bbe2f98a808dcf33ec2ed8d32860f0c1c36a46e5805e0b7c9bf46db864a4d7494c46d98bf6277a243d457270d0fb60978034828719c424386430c8e238c19683ed0286134236bc12d08691b569108b7685d70b6400286d502160ca2126c48902420bac257422f845e081412646d58b4e4faa368cda918523e5459446cd8942163a364c0ab07c907061b58e590a76055c0e046c786a65152091c09702451aee1ae86b7816214cc0cf469f8be6318a0d4c6b91d75001e35781d1000d01c61b582d10caa07849418e830fd61fa43fa87dd03561d643a7877508ca50d4185947b01e601c20d2c1a9034a312a01ec03d04b506960d481a5193506a60d483631072319234dd4210869197624b858e8c7f50741f246318bee276214ac35d052918b6a3b81ae8c431cc45658e708ae315c44de428b85162fda308c1f707d5043e419810e886b20cc21a44939066124a1d4c83307510a8e41982a2881320cc20441239066048a0adc83302b51006419840080fb20cc03e43e990660fa2158c8330561) (ReplayFast.packedGroup 6 0x163a20fc0250cea176c2ec841f185200542ed85d918521e442ec849e883f17642ed80250cea13dc20f80151bb617642ed80470cea0054645865b0cf61fac3a3872d0bb2176c0238c8b1eca0faa2a6c54d0c5e17d4340cb951a06182465f44f7883e00943c885d90bb62a6a20fc495004a176427b865b0f2601fe03f83d905e6047c20f44f78bb213da24ac5d90bb6009438e425786ba1a0203fc07f0cba095a145c67517f2175400a8bf684af125403f8273004a011c1458d4918be352c49889330baa351c1b686ad1a9e095c67846d58ee20a3a145c49500fe00943bd85d50f220a2a368c12120c901fe24a85d90bb6009403f835d0da230a4108868187d60a5c05586808da319d400a85d90bb600940238c8b1bb6196c33d87eb0e8e2ee42fa81f707d6362a03fc495004a1e4403f434d878e0d3227bc0470a99125624a8b3b092a13dc32ec6750ba300540b3450598c617dc5a944f7892a14144458ab3024213da282c04718be3e545674495804a125428285858cea00522a6cc910bee2d72282c5d90bb61c7224ac5d9004a125424fca010bee2d2224ac0250bb2011c24a81ad1115125663a8f9515a901fe2ec85db0da1009603f800d004911e607b829284c309845f2447798c617d462e4025804a059a105c20b0ae901fe23b802500fe0d1c3d44477804a12c216dce8302e24f8a060c0212566174499f83d705b60a02012c0c1001a00942ed847f04c908c608c8343057208c4124402581820034012426181f20a4a012c0c1004a0834130444f8c9e1972130c0c1004a0d6423b412b9596092a08cc34315960942012c675004a13ea087c0f91f6900962ed80c1021e19d4023807f004a125c33783790a96193c1a18a151dea153432d92c70cf60a4c3f48acb0e9e093c11091a706160b44130410f8182043c0608ee30c2a184c1aa820304e20a4c07c8478821f3b8c3098bdb1d7603e424280af292a3b22060c07f01824d440878119042a20740238675002a1aac30d861306f20d7c9c381128233043c355861b0c2a1b6a087c0c126a2085422786750182005403f84fb008e00841bc86750686075c8618587135642ac9a881f7103a19bc24a9153270e0fb4095810f058e141408c88ed281a0b8c5738e8315f5113e24f844f0181127e060807f0b0e26ac9a8804705c6085432a935103ee161c4d5878d0b0e26ac9a881f7103a19bc77184950c2a0dfc9c3812b058e04621f6c4970a46147472683ec889f4d440fb807f042a11262c389ab0de10b8e63785fd16c1030606085db0b56011c50a865b0d3e19ec3f5875905c601c60388a2c85c72ddc6978013194d09963958a9c8183030402385cc81831b545a3865b0d5a176c77b867b0fd61d6430d8601018217dc13e8ddf286a3372060cbbd16da0dac8fc407f80fe003403f9351042a127c03f9351018207dc0238b3f1dee313461d8b570e8631e2060c07f1d22030208cd3190eaa2cf2060c07f040e1bec355849f0cea00549a881f721860f04023844f04ca1804060844905c63bdc500877725d217dc5a040c1a6a2430c02f85870cde030408c844b0b0909961718ef714021ed41328bdf0c122d3237dc67500fe005424f804726a207dc86183c10df6112430d860105c61ed43bbc7771dee122460e47b583c23bdc5f646fb8cea00541af837926a207dc86183c10b0e19343378495286e3abca0e85850996149422744f79a9617dc5be449f80fe003403f804726a213dc7718601042a081c0fb849f0df611fc5d046fb8df63bdc6058c0f22a2305a24fc07f2186366433a801526a207dc02f8587008e19bc24f81190df63bdc6078c1715862f540e08c0c8df72d5c2fb8c7689ef01fc006807f26a207dc86183c10cea0054023821509ee11fc17186f19dee2cf227bc4f700fe430c33a80150de20094771861508b64c6c14946f18cde01fc9a881f72186017c1e08675002a161c0238207042a366408c849f089f0b8c2278ef71401113e2fb8ef7169a2d145a18b3703822aba171c44f05c5127e2c3866f092a4d44861805f0c9a11fc1f1875b28390b8e6238a0105c62b5a227c5f7169e2cd455882e38596113a08cc64d00421a1424f83a9283a0b8c2c281191d11095e1b381e104ae4c2203fc07f0e091a7e6998ddf177a3384304c25910cd095e30482e880ff01fc12b80250abb083423bd46f052e2b2c2ae42e9a5061fd43ba81e108ca3a0493d81ab283501fe378825700fe29bc34f86fb13fa4c643fa87750fd21d3c94387eb0e8e09cc26182e908ee18a234fc047142901fe12b869f0cea1bec03f81e10c02186c35584fc8df73b8c309876527d203fc23c469f8bb6011c34f447783c21194740927b035603cc15082c10e7e4f0423b88d1119e4f4223bd2ff27123b6a174cd2f26321fac3a393df15e63bdc0fb83eb1a01095e174825720d50ba617482570b56011c23b85cd86761b1c1bf854d81ae08d494c4477808e173423b854c8dab176c02385cc8a9b2ddc0388b6c88ef17dc697807119b90ba617486fb20d6011c2ed854c84af176c12b42e98daa16ac12b8bf708ee0ba236ac5ab0bb61b545a382e9808e0ba42e646d58bb611de5a380470b9a0b2432a8021121a457c23b8ee285d34c643f4874f250e1fac3a384c305923bdc17486d51cca18a476d92e1036a4e249ba91fa8b9b2d6c2fb8c8c8817)) (q (ReplayFast.packedGroup 6 0x92605d80250cb619dc3f58747015209249a881f717720a42124c67506860094054828b0176196c33b87f10f121fac00b82cf0e8e13ac0eb919d281a0b342d4824907b208841628460859f04f424e90e6859b07dc5dc89ee817702a400b86750422003405d428b8b0a02a2123c211001a04c405dc02309ed02a605d80a9041a091c94187eb0eb2005c0119453051502a62f992830fd61d1c05484a9059a457c97f89fc859b02a40128675068612a477f8f0100c213f2054c0a9059a4a0c3f58759051e12e2166c307051f001409541af8bea32f2054c0a9060e009432d84ce8153009432d86770fd61d1c05485f318222ee497f81f722be0fac7cc40a9802e009432d86770fd61d1c33a83430be61cac4fe84970c9e008c5dc92ff03ee047c05480cf0f66110c26d866f035e4b1c147411982320a5a098c54902610a2e2f98a2c824717dc4e94017802e1c1204dc5f713a9010e118919c802f010c33a85d10136010c0918675002e108c24d801500fe19d41a1828b004a19dc3278bcd059a4aac2f98c7d07ee3be403084fa859b160c29887e90f461fc43c487eb0e8e189c3ef82cf059a139c1fb8433264616e42688605036a4de224dc1231431108e0918043013616142114017808619d400b849b00fd108e64585f31921048e33a80430246174220fd20f2485091e2f98a408247010c33a80150cea048c1a185cd0b6a160c2ae80430a62026c14580250cee1fc43c4876b0fd61d1c30483f70b7208842f989fd1772107c0fb83c1084601cc12346098be61822091c5cd0b6a1574021809b0cea048c09a835b002e50f495584fb0be6188430483f70e02044a304c5f7174916d62e68043013616d22e6c55d008619d488b80151539005e10a80168abb157432e80428abb010c1ae809b0516009433b86750b9a126c1a180150b6a160c2ae86f90866180c502455d8fd61d1c5dc81f70aba13ea2dac675002a16d22e6c04306ba026c14580250cee1fac3a3867509360d0c5008bb903ee136e14782970e5e1ae212cc3d90b51010e02182590cea35c423f84fa852317dc59c42598cea13ec021825909b618c4148804304b2026c01284db0bea19d41a1881d08fe1044530924307ee29722dac5f31535136e50089e722323bdc44581f7023e0a0c2fe8a62883f1fac3a387e90c4e40f212cc04309b6085411c82591ae109e62fa8b5484b309e426d82150472010c2da82590bea33ba12cc2150472026c01285a5040e058c2fa841f193a09bc5b98cfd04b20fdc90845b58bea085411c8a230c12276a13cc67509f6010c13c42399da607d411c4279948a026c14580250cee1fd43ba847f0a9a0d8c433838504f2279a2a6ccc116dd08e611c828289b7010c03f82918086026c1488c2b004a0a2c267c6770fd61d6425cc5f313c6202c5164291a232010e04d86750522010c108829702560462148c67509f60a4416dc4b114310a4633a816709720d0c04d828b004a133c26d829103ee17cc2a689fc852319dc3f587590522222c2f98a2d05b62902148c6770bea1fc43c489ff0b0616d4110824715960a4412987e310ce27b22dac5b907ee11fc5ff455d852e044c565844289b717cc4e444cf953a17e423f8a62897319d424dc4fb092308341ac829702260de49b3816c88c31e142fa8d02845f0cc4117423586aa136a0f9c65f099d025e31981f2802f08d404b8016822312e4088442b8d1210aa175c58905d51136043844c8877126c2304109821212420cdc03f03350aa6079899a801f0aa400743f1aa2a10ea1f4c1f507d1026e04d864f000a19d41a180251e0213ec030801507e112762fb88888137026c382429b8b6617cc118c9c91dba290204dc67509f60014118867506860094294809b1e021aac143c35f1d5d026e04d8231017717cc2fb89e281370014118867506860094500867d22321fac1a393511a0a1d1c0fb80bb13ce2ee48408ad7013631aa118c67509f609cc32780050cea0d0c01286ab0c363c0490f85730af215ac2418231050e467492391212532480c07981ab1fd61714044829b00c651749214235812e16d20d7c235048d02a6054829681b749547fa8419249d01c61e583c914b5001600283590ab9001674881af251e01c40028331283e036a0d7c1af00e111d6323849d0936169c17e43f186f2009446a923880e317342d5830700fe01c410ec5f3222d01c60388474836f05b496c81b709d1082e1f88d08802f04d400b943d043a082a0f0c60303c1163e05380e48a9b15343a687f50cf6196c32b8c8a8a9b30cc5dc8c4289ef5114397828e896317cc50a44a5894a092a24ac3550ee22f6a1bbc37711cd0a2e32b828a88eb1a7c647443d84a2093c01382b71dc505060a082fa8403193496740c181ae073c1bf820080ff01fc5ad85f316bd01fe2fb85fb1919009603f80c1004a11d43188a548183009403f8475018104c621e85a50c8a04c223ac04702570d64a37820d0e5e04ac14b428b8cb2196c63f40c1804a17640238475051601fc24a80c10a9911d6145807f092a14bc1ec82f30b5204bc23a449f8bfa17d45df441f9b261a04634428b804a0a2c2ec8792851711fc41a407f883e009403f8bf90baa2fdc24f828b0f21127e20f8b3b00ff107c33a85d100fe1e4420f816680ff107c3d484b1093e195c03f44b1883e12c224fc41f004a) (q (ReplayFast.packedGroup 6 0x4c8476a868b0e32169a0e6cb9308fe1bca0a0c0670662005a095c1cd02823a4409541cd80ce013c19f8017039a11fc5cc41cd809e0cfc03380171732013c19f81cd0283019c0a0804f067e0bda0a0c1d300ce0de4027833f0ca204540a0820d06b20a5c56581ff09963d0a0e9c067009e0cfc00b8aad00ce013c19f8017086a074c033804f067e005c1618141041a0d64a37829704a60bec0588f4285f7005c17d414180ce013c19f81408587019c027833f002e0b0a0e9c067009e0cfc0e942fb939e286c431821a84bb0974430889a85a33dd46ee41d3802e10b206dc17704b5026604c89ce812f05cc06d404f809e1a44168809711fa074a17bc017114d074e30d83490825025e95982f705a2013c1ac86970d22019c04b931d0cd618e431d84c105fa47a490788d5040a11fc1bc81d2840b120c89041d3a47205cc069923082e705cc7f6841b249105ce20e84171fdd034e52683cd14a1025e033804f06b20b4404b83a108fe059c46a837901a648c40b082050bb20d32069c8d506f2493c0b3807102e60f1c52f409785ee019c027837906b61a5c04b8017011e023406988a7112a074c82742f7809e0bdc48382f98ff60942168c04f0d220b4403383591d22050204bc4750981013e02780970ca20ebc17c84cb0c6a190498e82fb026a13e217cc2f9042a08345c943af812e11fc033809709de0be410a8167002e229c275837907c2058491842f9809e025c32882f90c823b3204bc3af1e6251bc04b812a875f019c02783af002a05021d7d31d074218ec90c437199ca33b2180d2df22c90a062f98dce84bb336c69583631911046e08d88188067007c0198093075210fa109c6610d420ed4401411b82360dac61e8ca0840b17642ed8da882e71d042fc85fb171505860b081731b55070640f8c9f06ca0d9c61d4173878e0f2c6c7416187920f2c6b94141802e02e208ac067002d026654b81c3148d013e02791f101320bec31d931d0281026608a81410ed2058404c847f0282026435382d109de1da40338115263a18ec17c82131f7204ec01884110aa20de400580db02e62a6c39b8a7d07ee420a0b9c5d70dcd056634286e48283019c0a0411580ce0264248809909e214a403383790d56005c453811503fe3aba08ac7570133019c0eb81150132056412e882310a221b441488150382212a0acc08d011e002c8278814822b0ebc1d08423040a08541098281022a10ec5c94141802e0d4a08ac4230426385425e84bf0846081410982810aea085403381d70e6605640b984fb022a4c7433486370826483c0a083bf01c60c0421f4173802e13b4416415986f207fc1b886cf07f205cc0ac442384a2013e07e804e875f08348f88acb052d0e8627a84fd0cd64c721b4c78514850d4e1d78aa886772aa42fa8a64862f37cc183855909d10c068c7851885bb108c2de41958be62a7a027d1210f66013c180406786764a3c0338353062d019e19d83690a22019c1b4833b21120cdc27e407581e2066a033c3690676019c0e8807527020da429c806785ba0cec1b480670c820d4c17d8135074213f2033c369067610e435680670d820c6c0ca8e95016d10e61b4833b05ba10e41d0801488730b7494b84fd06a61ab41918b92886b37546eb43a18cd641c21b4c43906a60cec21a86af074219441b444358676110c21a4439a79a1b1a21ac435252e0b7221ac4fd086a14bc35a443586760d4c35683a1259a0dca19ecbfb0062110218bd46d08690b7619d833d06a60b7418b80fb251d01f603e86c0884710e407242dd85ba0cf41a986c7279a044a16ec42309f50a0616e8280886714bc22b42b3856609aa19ec35308660cf4947833b086b507c180443386a60cf4122946d1d7d0cf627c833d0847428419b843c86d315bc3b3409b8136286203ec92f00f9075606b81d483770dfc0dd841906d10ebe2fb89e886ff40347ea85ef20210da6938926d0bde484218bd1210f6604dc180428185020bea186c55b060f038c1bf416180ba0584018813a85a319a419f8682859f177c2d786fe84130a0c0fa83d90a5e4edc8ad8057086a082470a4279893209e41d7851c859b195c32c8d16858b14542bd8254828339340a0429186d2513c072428fa62a147c408420b9a26082a145c3d90a1109e624c934f039509262f98c66848f17d451141e18d0a1484271411986f23bd2054c95f1475010e099812d0bbd005e0548a190086005c23f80a904f1005e1478675002e008c05482470231073610a823909f9010e0f0828f002e008c05481cd004a19d4123834303ae13dc00685f30085091e10884b0839b07340f0c0a90135073605480170cea091c25840a9804a196c05486770fd21d3c3f5860b0eb2005c26181e104920734148828b0eae4acc1e0847f0f1615345d082d106c60c5c74183ab1caa0c32148c01709d60a2e054828b039a16cc7408aaa851719d400a80a903c24462124c1e1004a196c05486770fea1dd43f587590e8e280416482e7148a279c2838a3083c30a3c00b8023004a196c05486770fd61d1c33a8a01177207dc08c41cd8152291205dc1f7039902a605d80a9000a04ac0f086750bee17d40bf89da83c3085411c872681770a2c05d80250cea0d0c05481e126a207dc22482ce83c30a2c05d82490cea0d0c00b8025059e19d41a184eb03ae46743c281e12819) (ReplayFast.packedGroup 6 0x1ce2258c365016212c43b787470eb2095471b93dc89634d940dc86b707d605542d144a18d62396224fc33522f10c9e19a847f064e13ea24ec53d24fa131224dc00514011246292854522650f9e25a83e688f30c841e4447589fe155a134c1f704d10ebe8a18016861719841858c512619030e3058747075d004e23c847519e6030c6a88d5909364fdc0fb849118c22ee43a2942f16fe32c40098d54892311d467980c31aa2124424d93f7042e38547718b7f066a2d2c3cd8d57008e1b7a24dc49108ea33cc35680c306da3542248c47519e6030c6a8801500fa12445bf447588ea3562248c5f71aa911d665884750f2a0b2c1b284911bce1a840fb8801100e1d643ba82c5260e51ec57e825304ea140c5bf449188ea354c3018d54890f0d942ea81c71c1e17ec94687fd0d8603cc0d58f9e80fb0d0403e4479800a2fca23ac47510123542136c26d216d11d61db85871082318423a8d590cc235543008b7f1962004c1b587e688eb00145f984751aae009423c88091aa2450ca138c6088f335540fb935108f111d66aa847508f317cc6a844759ab20fd46798669000a2fcc2c3800d2286172c5bf8c6104420b2497087510e8e2ee40fb81fb26a23542162c7750e9a1d84162414d8cf22f3c32b8d688207040c0a642b1938e270c4e882b1138103de07b8fb488e3068c0cf810d2829013e02f804e8823104420b841d1f45119e1bc816c884f18b42064411a34a106c7d041ff86f205b421381ff04721cf2040c0810821050612c814085070a0c0a044618d1e45ca0a1c46108ae0dd40a14461866a0e5c2bc8457969613ea224c0472519110675e8292887312845f484e908e2156221ac35508f21b52219c6850a4a2322216c7811df90e36339838c8353084419794950351108e33686a70d050fe63538c1287e711f4a2f80e4864f0c9c9a88217046e117c2d78be107110c9e9fb8ee308da0c9c1758782864f085c33983890b5e052c9b68326876f19c486182370b750e6e1ea83dd0b5d0e3e1ae91d8810302041db438d85c22ed21a5c08108750b0e298813309b250f2085c2e102160b0a158c2b109890cae70a8432858708dc800420381220d2a0e7c0ad002d056e075832a8183080c10786d702b502b60028025015902ee1f990b6815b0e3c0b480bb0a660d5c33a80ad03a2073c356832307360f7c94e8e8d01821ecc221838d02da119ca1b40c18a6606040c68df308ae13ec95792d909c902b61c780bb02d20d5c05686ad01820b0c19140ad826602b21f9c5bf1dc50f7e31a862a871f20d423f80ba86b717cc50c40bb92023b8c1ad86010b2605a41ab91b5251a0d842f993e91402446c2df85c3219e0b245ed80bb19c505a600b81690bb6030a0b4c5f3155617cc00283f314020f7c1c7821d179e1fac3ac874702d24f7ca1381f717b6094ca1a8cc7030633640c98cd282d31ab41aa8f9518ee060c1918c4702d2320a1f9c47f071d0f7e56b821d14022f3c3f58759284e07dc5ed8253286a2b8a1a4c03106910f3602d8e5702710f261df8215071e297a1dfc215071e1c5a1dac7eb0fea1d1c3ac877505890d7e011835e875f0484176859d1ea90e3e2fc85f314c50d6e2fc8a6686b317e44f9434d94be29bc1e38a5081a701c406942dd98224bfc6394279805a0b7210cc52304f104c610c8130821301940844349805a1b3219fc65f07e50c26a488ea085f751dc1dd42f7811e024c28d428d86ae0a7a10ad351028105d62db838e8283161410a8141004a16a414686770fe21dac1e081751af6365493b8d44842b1e4400293f7004a050414682fb1272169433b87e90f461fc43c487eb0eb2085429193fd02aa0c245b342158f520cfc17b8214867f127c2fa85fd17524c445d742f78bee2e344558b94842b364c6c093111af105060a08791173505063c882f7004a169417d84eb028208542d44141a136050210ac3df0ce6177c0a584bb0692050619f8141172214ec10a4349a1a214d40a0433f82822e442fa85fd0a762eba184c36506123ba494685e514010bf624793b485f71e4417d407b89660eac03d89c485f700140128ba1167a0bf417d85f7160d010e321804328790c6e19a831a859f0f7c1eb82ce866305b46e64325800a2cf217ec12121b22fac33b42fb956a2ae217bd3f7002d0a2e2be87228473046c0d283f706ed08be3558158842b2e3c2fb8d80841b1abc0ac42098c1e1bf20f1c0a71c39074e1d9812a828319f43f98707172104de6fd940503c504ae0f68de2819b047c1458208817f14cc066404f80b20a5a002c005169604aa002c00502560cc409b804e800b04ac0278141017e00120a0c215047102e647e824a800b001405c40dd84820bdc3d9404f8282013c5a58141009e02fc06e41cd82c2151a0a0c331025504ee2fa8aa8822b041c20d8f5a81bb2e64002c005017e0452002c00501ba085408a8331047204de23f83a0825f385c8ad40dd800a4acc0028215022a0cc476a805d05b2227403380dd0276042c783913c81bb001410a811506623b5402e812f0b4a0dec2ef4005800a045402382d90282019c5c981cd041a04dc015802d01ba164424386fe826f4224297867305b219440e98137025e1ccc70a822f07a6115c06891da845f08bc01a42f7a6ba0c920e9c43b03a508365c9847f04190b0e3d980d0841b05041d041d38ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc501822713fa08542fe8038813703a404d89f281d303a4501822713fa004c1ec90c3004a27fc73487e9250e01ec502941927fe2802074ca0509da27dc08189fb044e03a44fe4103802608b204dc445013627ec0098f2e81371114502835913fa026c00a84ed13ee27b419f836506d6040c4f7409b888a0d644fe809b140613b44fb80e981b603a204dc6551d8a26d404d93e50ac227bc29d818313f104565008a0509ea045408b8122822b08b4500811b13f21a9408a81238bea27ca08dc9fb0a76089c4fe90c313fe49f4847411793ea28144fd83c1022e27e429d91e2822f1a9411389fd022b1a142928eaf0046048a081c33713d501ee4fd8a01044e27f408189f5140a280c00a86550cf626d43f587f50c1617dc3ba89d3004621341e0807b0d0a14944f68eaf04361ab44f74103940a280424b92d507b214bc276811f2186280c00a89ff0caa009433d89b50c061fac3f981890e1a17dc3e0853b13a627e4147818313dd03a64ff8a010c06127206dc5870cd2169486186a50b7608fc83a409b8bfa274a01cc21113a500de24181e70f66448400e82b88027004c290847f007200dc3c3407791fa44842d440379bde00da01cc4991db100de23f8f588027026c01b85a50d5601dc00980279826009a009c09b022e0574277847f225203a403b80db0072004c20d84d914fe16c47e040e9807211fc04d8077022a11fc1e240db807200dc102847f022e44a404d84ef02ba15ac32680d100ee13c407480db022a046c0819272822b0fdc2104103899244fa074d2dd09de0544211866d0f41036e54085f514b9027625e81ad07ee4bea03bc47f0d5601da01cc09b08fe1aac01c807789e2141a01cc09b07f200dc102847f0c9a026c0ae84ef241e1c0403b84f10072045c96e809d0cfe0014a0e83e2813b05743808037040a11fc04d84ef0af219342af8f2523323f940a8803b224a15cc2e980db20f901de08b803d88fe001409f403982ba026c277920f0e0200dc102847f022e193427890e507c600141fc867f283900de23f8117013613bc27892dd006e0fe40a840378072045c04d84f108fe193431e86450c6e1fbc02c86ab25ba1624883858709de058c2d0858b0cea05742b585790abe01dc01b8001007a02747b58f570992040c2d885ad1eba03a47b741039b7e36cc2148d76813b164c439403d8abe3d9c85e90a3218a00f408d40378abe1aac2bc847f0ad6057404d84ef0b16161c08b85a102c618dc2c484f1220e193431e86450fde00dc02c803900ee4b7433a8593013903a615b8c130479027626c811b01d202741fb8aa3151210a4530409d9e9e3e8c7bf8fb102ee069c04e827304f609ac7e740e981d2040c20d814f007a036c82d403d807a05bc0b58114829f40d40bb82f5288244e438d81c88237293c52a84291495040e074811b029e040c439910a829f21cc8d641038116117426481b522f652e43bf82990d961b4c9d787c9020617741818f63047a461a08dd05502364142074c17901de03a482a811b899240c203bc4d900ee50b408d91b3212e45040a791c68237064408d84c9211a46bc8e2814f82ee00f208dd039222244540bb89908073026c2778637000a045c278847f0c9a18f432287ef00b200dc96e8589220e161c0b191290cea05742b585790b26157c735814f007243dc93991b124da424c89f81910235053e277814e807339ac0d2803902de0d2420d91ab21e205dc84540398382106c01c88450bc107068d5825b226d06967358fa520163da48018f511f0206ac08dc4c9099d045e04d83f9109a1aac04d85a921864b8c31b84ef000a186c23e936d04161804278847f022e483c0fb867502ba164c78590c702260cec0e081a5023614fc1bb4349827a12f400088dd1ed10cee92c8ff1012e2374842428793ea28ec53b80d51419082e04d92e30c6e431c355809b0b52430c97184ef000a186c23e84f10afe483c0fb815d08fe304c300936d02260a1c26c833b17720b2433387450d7a082c24780d5151d0cee50c842914210a1e500842918462f9c5fa8bc906ce025a089ca3914ce27cc06a8a0a813711fc19d847f042a08441b7811322ee11fc10a81f7000a009433b809b0fd61d1c5dc8b3c82270dbc143815d004a03441a48483022611f440683fa8693161c10290c306de11fc0ae802501a2001432683e328ee0d2427c436f88fe0dbc143815d1dc60cd4241843107e50dbe1db84eb06dd0a1e00280150d56057401280d1050e193434b85728a7f0f1c1fb925e840b4e542d2415d840a057229cca010c0630d2294d41712fa391a135cc9704d5147e0ea92b90825147626489de81db2b2c23840eb81d603b48c943a981be0ea228dc055021a061409c43dd8c86168426042958a660d7405883dd0529141e33490c326a21a0c1cf805f1c8113de0ab946a89cf0d942244027804e0adc30d44e38f6e1832154c6dd05521cea0f3c1e700c2013226dc005027113668b18a78851709fc145431d863a13f2268c0050279133e0bb8735253510be7288e4f0d310e669cb839887bb06841298e7485a70d745e781c706ca1fac0dc87590d6e055416990b685470a8c98f80348753084410a43a5808e1ff21cdc3eb074a42da0f4c66d0c961a14861858707ba0e6c32483a903d210ba265c66927a912f62b88a4c8973037c1b644b38a7e) (ReplayFast.packedGroup 6 0x7b47b6824503ae130c04c829b00eb46c47d491a9235e01d48c9409983ae011c04c812302cd02d633984eb03ae014412286cf00aa011c04c405180a2110a016c02900ce13ac0168687066a127c95c8442805b03e402780490ce6125c32786ff03a607c401640559e020914068402d81f2008c24b84c10aee1a3c07b402981f2083c11b80490c9e00b433980f9016e14bc06b802902960e34194832d016a042c08780550816193c339804902960cb4297838d016a13ac0eb80f9092e013c011832303da0c0c14d8dfd021a04042d5827301e250fc99c855481e3130c4c385590c3203c4887826321f903c60788fab1f363e9456d8f9c81e303c48c091852316460c8ea81be81e304dc115872928964b2439f8149221203c41604137853a0aac8ca410f809200b43278673092e02dc01180d7046e052c196852f071a02d426084530881042e096822c81af00b40118049236a113a05bc4970092193c01690d50ce603e4027802309d60f9405b84c101ae102426d892f0ca5035e02784eb09da04b4085829b1e86361402388c4816f14c407c810f004603e424b80490c9e00b486a82370ce607b48da80b701ae00d207bc49f066a03dc1cc402d81f2125c34490db026e04e4016803102ba110c11f80f9026e117c09c415d8482171a09cc49702ba05d4275813882eb1a1431e867301b2448422185cf06260c640db415d8d1218f4339849709d6130409c80d90ff6473c22141398d0a18f433993870ab2540427241378d0a4b6418240e18d9250f206bc673029637f419640a59faa3f141bf813680b703bc0cd40558dfe10040bc404f8046084405240498c8a013c43484ed01c2047c275804905c20b7c16c86730046016c3e98531026600d407c81f70272035c11987b3049e117c188815d21a2135c02a872082bb4cec35d815d008e3d0a0aecf431d363cba09cc05b0046144c95e804900b6038409982df05c20b6401187d3006a144c85b804f09d6191433987b304f20574127831f0271057602d8049009e13ac070813305b2008c3e982df05c200d413c8513216e1914339831102731214203843881f3008c052405b81c20b64170813905de016c1e48f4281c3013c2758023092e50f42bb80a5021e07aa052c2971596129202ac04f00920b8416f82d90c8a14bc722805b0aee00d409c8be90d7610dc11e404f85c201540468641059e0b640d982e100aa0234275804f05be00d41e985b70c8a19cc052852307da05d40539006819f2a941b888b10a7102960248023047a0294298819c814b116c02ac4eb009e008c25f8055087603e202ac02303d60a5a027c023009d0126024805b09da13ac011804f01c2015405280ab02ba07542898494815f507c260405b8046125c05780cf00b60a5a024c6410046193c0248f29048e19040248dcd03ad091e320802300920c8c6e681d50a2610d2024c4eb0046012407cd1b50b5d0126356802303ae01240c680f880931a3c0eb80230876458402480f983b6035c07c41eb83d60a4a11ec2e1267508b69eb8f3882f312fc268410b866a042a07cc513052502ce95c846080af03e402b8fb501661154464414f8be636fa08ac0051835040e1a5812e808b053c0b18103145a053408a8a2f000a00e45a58a0714620b242768a27002628ac2c1804514521a140bc822c822b040c516814f068e04520a7c103145a28c40a7822d8bee275a105c0050685058e0818a2d146a28cc5188163002628aa0f3c3eb03ee51920dac0470cf105ce023867c82c7058c2f98efb0bee1d643a38025000a00e40b98bcf0fea1dd40da8a2d139230cc6f8821b03ee455c5208bdb0306094c18441b58be600140128efb0e8e17dc0b1879102e700e44f189d7186637c40fb811f036a22220b1c0251df61d1c2fb85f302c6001433a8173002a278a0b9c03901be02c451682d3186615b452041638bea17cc0128a5f1446001410a803903ee2f8a038c4ed08ad00de01b847f11e900de27882e500fa11fc5a588eb09de164c1f0814d00e2192c0058379249e058c782803682c711b43718173241e1704213414d94aa29640b38005007205340b18a3703ce1a946c382c901aa39940fb88030b521d4c13380b882c7079c0b381630c61079e0b381e70bee17d44ec80df1495079e0028039137a295c52c81e7146e1ab42fa8a4b1f2a17dc52689d902ce0d540d2832283cf26f40128bcf076a2882091c4110245078e1fe92fe83930ec41f340dd86ba078a001c0f90005014602880dc82eb0bdc0ba41c186ba0a420d2c687097105360d2814d02cd06d69a88282835b084425c8214829b2d2c00a8791035a430c2d481f7029a06d45c3414d804a05343f58747186632d42fb8b64836b2d2c2b141ad969600543c880130f520f645a584fc834b059c0d287910a0906960d28505029f08440a741a587d211da0c4c047179d05e6352836d042237340a7416ba79e23ac925876282a34f3c0b58ee308da1ab41b981511bfa4fa20b5c6ad0971058e197821127d901de07e807682bb0c740eb415186aa09820a7c2570f2104fe79584191e3d048e8d791a908323ea208dc445077d045e2128038822b091c51841038be628c2074c5f313cd026e002803880f7126428c850921be3a1a01cc09b0072089c4fe801309ea01ec11380e913f900e604d80391e5e03a600981148073)) (q (ReplayFast.packedGroup 6 0x5ec385942f00ae243a004c009121e002400288d700a222ec0438089116207dc1f589430bea269a028c0510013013c02d8009013d00c62fb890a801f237c1b288da801302fc03a80a7010a022c044906d001242149ae858c8013022c053808500ea003c84a80c1071e11349ac90370176424400480c9018a031c05b869d098624b4489894706c605242fa8208801f02fc1c78075014e11349ac80bb0116021499c9085019e19ac00784e909464cea007c4c3011602142269359206e003c20780312675003e05e80c9011602142d585c5001e418a067c075010a022c053838f0176482484840c18116029c04280751c5a0d748e140bf871e01d4053844d01160214044906d01c63352053c0a700ea0d7414940a7871e37ac75e80a701760e3c03a8087011602148239049208202dc34e84ed125a244c4bd895506c63a5c47787b10ec240fc263833311b102de34e80b7131a14dc4bd40bb871e4ab205bc91b12ce0d9447d407586ba476403a84b70d4a37340588087011602dc489897b128e255474b87b10bf21d844ce84c70262236205bc35d23b201d425b86a51b9a02c405b80ab0f3202ec49e85f512e502ee043808b0a1614ec3d887af0ec2201405d88f31232131c280848b1186059446f40bb810e022c28587b10ec202247748826816f021c0458089123e25ac5158a6d1bf23ba203ac6a500e902ae0438089285e02ac48e897b1dd223fa055d42f25ee021c04580890a161434760891280eb062c1ae864b00ea1a6202dc05b06ba01d473340a79cf24cea03ac08b010a022434284b700ea38840538e2c80eb12dc9fc8685016252f46fe827102da038c21f405b902e17ec0098856809f013c02d84f100ce01d41ab81d10a5a03b404580891cce1a1425b86e10e06029e73c933c80eb013c02d8067014e00e403a86af102e0d5405540b5a70a12da055c64b02b2204c7618848814f013c02d84f1107901d6278883d00ce01d413984f110260d5c0e8852d01da399c04484b725ae1b8203ac0750e1e4bbc3ce803902421f9203ac087010a3a8c01c405b809e012602480131331015e263805a809f213c0278865000a021c4248057107a13b4421814d091e14dca4287ad0f4a4c8c03a40578072022c0438e970f621d842638826809f015c027407587ea217202bc07500ad029627680da80af015c0528433013d029603e8b9280af1a1404f84331dc64f3c9d981292496015c223409f902e01e62fb885e80eb0d5c354864b053d013e342804f1126149c4d385f304022662027c04f00b7001446b404f809e22ec028c5f7134d013e027818312a1013e04380851d461c2ca1784c7121d01262f989a6806b0fbc3f0403380720954022402d805a14c40118035034202c424b943d033a00a410c9129006601249ad8395066101262988035092e00b40118033058650f40288443009100ce01980358052013c01a8378809f013c01ac0350091013e25f84eb004614c401684970586013c01a813509da00a4327820b002e229c9188fe1029a106491980dd03b211a426e84d7054a1c7c8f2404fa83e1ecc07a819e806b13b401685310052125c27584bf006a082c00b88a7023100d6342863d0c6a08d401a831702da0cf405f8df3087100d634292d923ca0762016c04f030a008c14b812d005a0a4c02d802900ea1a94105868703ee41fc099812d011e00d409a81550c9e005c12994772496229c91180cf247501d699e8dcc809f00cc027803100b7060c99d40518e621ecc07a81a2809f125ca1e84ed009e014400a83e480a3125c29880230156436c14b404f806602ec79c4033805200cc014801709da13ac01188a700a2013c0588f39278e211c85b405189da0052027c02906f213b41058497287a05bc13983e501c2014c04f907a806713b400b8497287a10ec1eb8f42805b528414b402981f200b4014803300931ab46e640338d0e0cd424f946d088500a6016802901f2013c0248673092e193c019805103a61a1c21584052695014607c84ed009e00a401680510d0e01540238aa50c360e6c05a4051805a193c2988673009213b402780f9005200cc01180050fa603041dd91e5016e00b432785310ce6012402780f900a200cc01180050fa603041dd91e51b9a18646428497287a08fc1228303098609cc03a805b08b211ac2728315014e0a2428d80a50aa2018c8b38099012e06ec1548079244e066c91540a781f219cc024802d0c9e14c40198023000a1f4c06083bb23ca13ac0f5409981de03cc7ef405b8c9e00b42988673009203e40198023000a1f4c06083bb23ca13ac24280a703d500ce01480f9009e012433984970c9e00cc0e986870c3636649a24033805a14c407c80490ce6008c24b864f09d650f423793c725be0634060805b07760ef4136803280b747941b94051805a00a407c804f009219cc24b864f00a21bfc0f681d31eda13ac8f293c5005a03e402784970a62193c339804900a207b401481d30dfe3db48f2812b07721c6427680230986026402d80b7808e2a9405ac2d10bae4d7a04ccacb0652067c294933a805b00a407c804f09da012433984970c9e00b405a86ff03da04ac0e98f6d077213ac05b809901fa448204cc4c303ae026402dd19d1fd6490c922805b247d02de016864f092e19cc024804f01f200a427680b503a613ac37f812b0772) (q (ReplayFast.packedGroup 6 0x1dc01886851696010c103800f0d4a004c32684d70aa6009c17586b325fa149424087b306be0de405182a30896025a03bc00f0026431c33593268087003c35280db20ea135c1cf4031801e004c95640278d4a004c9ce8484801f01dc007864d0d4a081c30d8b4b0cc6092c01382eb0fae161c236840d2186112c18288c7058e134c2288517068e093c1a083c103ee1804021809b05ce01143a5879f095a0eac30f8a8f1bce28fa013c2170d4a186c0098be5004e430c9aa4027824a13b4720400f806237bc7ac80310126004c225800f004e13d2007c207000a05ac68285750a5e003c0c04043800a0a1a018c6a50efa00c48de92e30c3605ac009802709ea10c49aa804306562f92013c6a50c362d2c3be802706824b8c321867f09d2023c240917d091a025e00580970299023e352877d00264e7a018c6a50c36009c1a09345004e0d04352861b08da4f5c01882990c2d009e352824f004e0942018c6a50c3611b400980310e42185a018cb4b00260f6427a866b0922004c1ec84f508a23c3c0b58e1b169600140188df31cc206641af403180260f6427a866b0d660f540b58e1b040e00142748643094604442d283890d7e48b4047883f006243d485a90f9082a429a075c1732525038607080eb1aed038608a814f1b76038406f8b1701e2367c07a8f950d4a2a9207ac14f1b7612e407040f1829e36ec12c814f1b760844070c0e1174d03ae2fa8dbe81c317dc6df40dd8a560694279400380060aa206bc003090d034600182e8819f000c1be40cd80060422065c0030dd503260018960818f000c48440c5800632ca060c00327a102fe27d802909f902f62fb8c8281772a2c2f98a86816f011c04f40b5844e307a055cb9d1f2a2ada04ac0951b45029e0658bad014b17dc6e440a196423e546d2409f8cf21fac3a380a105da033404f40a18cf21fac3a38c3315be3e54662409f804a19e43f587471866334c04cc5f5197102567ca8b1c811717ec60f408989aa47aa043c08704f609fc76340879d4a09dc754408592d2025413d91ba810713840a9407b804a015a03cc6610ffd01d60098f4280b702c49ec4057955206541a980130276299405084fc80a3047c14a4031813203ac82b400f87b216a41f482eb00f604ba004c67502c5000e00185f300121fac0284009800a1d6402b40038012000c1c08017001e021c04489ad03121fac3ac805a801f0024012800f0f9a1fb433e400f8012000c1c08017001e2174018809f0012000c1c080170b0e4d4411d8009004a022c04493932766485a018c00900060e0400b800f10ba19d4041808701160224018857f0c3a188c31281b50fd61d1c3ac87ab00ea193400a9351016a07dc10282eb0a1a179c1a882e700f205144604079800a232a03ac003011226749838902806300240018381002e003c42e808b011217c43008031133a01d43f5818880eb000c04380890eb23ba448140318012000c1c083ae801f0024001808b0112195c45481b5133a1fac2fb85f500261c3445f8947131a037c0bd8896800700240188003004a003c03a8e5d11c9003e0048031001e02b42f98189135901d6004803103122674001c009004a003c00486ad035a01d477180850112000c785840320dd000e0078ee308da081c00486ad035a000c045808905d6544c135921680eb00240458085004a08542d4844b1c36424a001c0090062000c0c4886a8007003c03a86ad0c9a0a34004808b010a02240d6820700f209ac8378003242d01e6012800880eb002400780ad00624a0c4724031801e00c43f58759000a01e403a409f8bea24fa03cc7590be6015a03ac54111a100c632687eb0f561c34043808b010a01d4356801314560014460803106aa244c28588ff051a4dc47784075800a1fac3ac84c7007101ae0098150806300c444f40579402131c485400f80a2003c3f540518012013e012867c801f1d64002800e801301e4004881680931db4a3d400990d60144004884e801f230c26388f28013015c024800f001201ac009804e80d7021c04589731d2e143c4a684eb12c5013e043808b0be625c474b84f1129100260248009010e02143d887150ec2004c02785f302fa13c4002915e809f013c0438089124a016e774890a80a3003c00480870116016c44b88830a161ec43b0805080b7003c027805b02f602ac385400f808a0024409800f0092027c03584f1131901ae0078087010a255403a875f0e263a8c0354075801e01d204fc00f00b605ec385942f00eb131c035c00511b1016e027882e801f09cc024804f010e022402b800f12162494774875f0e2605ec4c2801303c2265401b8a00801f012402780870112016c03a86a500d623cc461834f286a5024007406b810e022477488c10bea01ac47b407580b6131c03a85f3120501d6024805b098e013c47980570106022c0448013145605ec38887130bea1f1c3b988f7115243b442e81e911b5016e02b8049010e022c04280890eba1d7c3e387130be622a442e807500723a8c02d88f9014a240a03ac04f288e24840bd81e11301016e024804f010e0214751805b124225240bd84f11301016e043808926a207dc45840578012021c045808910ea223c028875d0f8e17cc454888710ba4d44a2381f7116221c2028c009009e021c04488751dd221da024c0091126013c49480491312) (ReplayFast.packedGroup 6 0x11fc21f8d9108523cca013c0ad15420004012835500da02141068003004e2f3c3f5875909ee0112013c00100da02141aa8027041a000c29590ff270a02b40128c4302ae3a2a013c0ad004d021601280ad15a62cac1648bcf0fd61fa494380010eb219541aa820d15c2000c867850106d650d42f6937680db019c01c406980020d5c3568193053e000a018c2c906ce1d22001c031151e021c036801700d217dc0348003010a024c04a8cd101be026204ac0930006021403681730fd61d1c04b8c3303ee0fac10a8094812f024c002808500d2000c60f80df20ed024e2f98068810b2dac0438b7500da011c0e381730fea1dd4a3d80f3115a1fa494392bf0356139c15080690c0e0302034c08500da05cc3fa87750fd24a1c3f887890fd61d643a3804706061954043800302de34746698baf038e51ec27392bf03560aec15e8465000a01a45008275186501ee61982cb00f502160498dc9000602142988087219a001468e800306ba334c2588a00810b0004001809728e20184049809f19a2001403681730fd61d1c3e2804700062f5c51580851989027e04b8093094e334204bc06d02e61fd43ba87e9250e1fc43c487eb0eb21d1c02383030caa000c0b7809f038e51ec27392bf01e606ac150846500d2094c28181f71866025a04fc0871a39025e002809680d30d94983834f0c4a0b5c16a815f0e124e9c3db80c50192183403485b8812f024c0368047010e000c60f8be705a63002049c06d0752000a045cbcf0fea1dd43f492870fd61d6428a8e0f038e4afca3d84e703620a9c0798465055d021e5478005010e022c60f8cd1012602560368003004a37245e78df117c61fac08f81f70eb20a546bf4093810e022c5d68087014a022e2fd89e1014601b40568047151e022c0fb8be30be6334a045c00307d6039a043c015000502065f18b6680db01b400182811b96037c5d8406387960532001c00301ce018a001c47f000501ee3fa87750fd61d649b2947b10fa4c1a031c00300262a1a001c0030063003c05d4003800600c468f8003000a2f9c5778f951476005c68e80250bea17dc2f98cff16ea346c014834702820b340fb809e8063000c002803100722c6c6e3801702e62a3c1da8a2a806300c40318cd30bee1e445b540638062334c2f98cd0806300140188ac51842070c01281c7151d00c601881f718661d1c3b780631646086c547406398661d343fa800302e6005a018c057023600c42c99351004a03ac54781dd0fea0b141b281c70e8647e43ba887f163e0e140de81c50c060a842ff80ca80630204018887f163a17ec54785f3012500c60b983b5151d000e0188087000601ec0318bab0bfa35f42fd8dc312da0c9a043c063010e004c83c408780c6004c8694063a452021c0318a86810f001403580b480c701ec02b806301ba0f240fb8a8f0caa02dc0014063806225b40028039000601ec02b8a8f008e0c6c1ba8a2b17c607dc23c4031800601ec02b81730fe61f04547803100c6021c0188095151e14f403584cc810f02542af8db50062000c03d805702e61fcc3e08a8f00c70e941b0838a8063022c00280630062021a045c09500f6015c5478003000a022c04b834517460e9462c8361037250c204bc095000601ec02b81730fe61f043f58759151e011c2fd8cd1163a36c41658df117c63b7c0b8827d06a1022e0458b42812b001404a8a010be617dc60f806b1685025600180870052029c018c07b00ae2a3c32a8003008e001404f81f700620f22043c07b00ae02842f985f7010e01ac055408780f6025402b407b9696000e03d8003010305a4543400380f6000c6e58003050101ee03d800300d62ec203dc07b00d6009404b80bd16b101ee0028003184205a460f806b00c715a45a14003800a00e400184ef09e205340318c7b162a3674164800f0da20f2c6d840638006018c4e28a110592003c1268a8703f600da031c00309e229aa001c00309da0d041d0400394f22a3c542855709ea14f40a6800507ea0d0454483f72482449c08e8080800303d4043806300f6000c34986950c96193c3288245159603b41c880d7048602e4000408780c601ec00186950c9603ec12287b31596007414b89e90566021a000c695052e1a4c326868d0c9610bc71e8e431c9200042cd827f1775035e32786510279018e0f2807b0006091401fc47f0791000e001864b0c9e15ac27e40038c9e1934001864b02fe0f82001c2f101e2053406d8003083a079474f864f0c9a192c0a6847f02c2107401f868d01de3bbc30d86010efe1b4c9dc86dd23f2034c55040038c96193c0bf864b0c9e13f406b800308ba3cec78b400385e23a6423e84831dc2018c07b8f231e3e008400185e91e0503de3468d8681af035c0a640f181b63cdc775814d0c9a193c20d841d1e4e3c6c37a83ad07c238bc85d844501e103d6346861a81e30a2c75940db8c9a192c32781e508fe0f846ff81cd004a382a043c0871c46386413a8e1e81af01cc09f80d7024e380a06bc417083637fa03dc64b00f63bfa051c5f30935025e9fd9426812719540b987e9250e1fac3a3804718664afc70784e701ae07e425940859ba6021425581e6811f16642cb8836810b011c7144077843a1bda021c969010a118c8394031870614bc14183d90205009e01283c903ee509c1248c8c801f00140078013264e)))) (q (q (ReplayFast.packedGroup 6 0x14f4185920b044248ba037c00d01c20c0c0ff8aa7152614f403783690aca1eec9438629148501be1818dcd06ee1bb4400874713fe36344f24069969601a2035c341087901a60078a15001a2d2c50b405f89e2002202bca15001a285a02ac4f90d4e13e4265868280a3106c0a6404f882e0532025c3f70299011e27f843e807f13fc99d40038a32000a01ac527000500ce2918002805b1a14001402980fa0022013c59301a500660908f4c802b048c0a64011969600260048056801b175c0a6400980a2009c1e48259002a006401481d7001208c40288027079200141a5800d008e0c0c08d84a90cea00b401987d70b5608dc8c5917f2352077c11484fb09ae012c39287290986137c8d98779259244440c883d100220522019c02d002a006401481d7001208c401383c9029a19d409187330f1d00b60288015004e0f241ed80190052075c0048231009e1fcc3e0800d008e00b48bf8e1520ae159c1428bb2805300fc013c027001a011c002802d002a006402880550f4d009e0198027006600b400a8005079a00d40028033005a502c16f81ef00be07243798673005100d60198051006a15dc3794035805a2e4a019c1f7005a01440068047006601a403592e307ba051c040803480d700340b987eb0e8e011c0fb80510cea168403582e7058e015437f84fa80d700cc01a4069806600340b987eb0e8e07dc08f82ed006b00b41924033801a05cc3f5874700a207dc002811705e500b601683c9042200340b987eb00121d1c0fb809b186601ba016c00d0cea11fc05f4015802a16140048a9d0bee161400480510de600b44f1402b8932000a00ac47f002a01443428675005600b403084fa805716145c940158cea00540018051001a05cc00c800500122e4c601802d032e00ac2fa8d2f00f63372015c00d02e6053400480351ae900a6019800d008e015200cc0290032002437b40198032003401480050cea0c9c0354019801a0cd40148051000a00240158091003202341bd81f5043e010c4594029801a01a40288029008e0014004807703ee022c48288d317c6267a045c0510052050a03bc203028501a619a81a880a3014404c807680a3022c0048a4110a62a84516836500a2002404d8069011720d403b805b0012022c537409987521e42028c0470caa01dc1398449074a3ab436184650356014203bc835002601da03dc7eb0e8e01ea045c009000a457c6e9809a80d72cf403581730fd61d1c10a81f718662d9a01ac7e9250e1fac3d580350a8649e42f1913a80df06bc66e406d8a12000a028c0f3013100260e78005001205cc3f581f70be61d1c33a8a011866058a004c3c9029a028c0e781730fd61d643a38047043a00242f9806d00a2332c0168611198e0f2c2cf406d80da17cc00480a305ca073c0b987eb0e8e08745718b1904aa00a4985406d8be601bc29286850146073c0b987eb0fea08740458029018601b46d7408b8be62a04004c5f30012028c0e781730fd61d1c10e808b132e095404f408b8012073c0b987eb0c160534450806f01461d1c023821d023e022c61980aa8117022c004821d03ee0fac599408b8012073c0b987eb0c160534450806f01461d643a38047043a09cc053811f0be602ac0288c33161e22340fc808b03062bda055ccc7013e14241e0859e814f00240e781730fd6028c3a3821d132e09542f9809f8c222b8a004c1cf02e61fac305814d114201bc292868501461fd410e809f0be60024036ccc7058a01b451d4009839e028c04f817300de17cc3fa821d00120b140c18a44813f17cc555406f8146073c0b987eb0e8e1fa400180a7186601bc2ca809e80df01bc0e7821d00521bba037c1cf02e61fac001860b029a47f403740a7843a073c0b980a70052000c0a684450be6332c01a8cea814f073c0b987eb0c16053400191fd0be6331a052c517000502860e58002813f196417e40998542030201ac7e90f464a1c3f587ab2276150c01a82ad265500d624781f3264600d493c4075878e053202dc06b0a220d040e886af093e016c013807480db0d54356806c805f00bc34d40498092145204bc35d22250146619825503ee0142000c00105f50256000863e81270004213406180020182043c0012839021600083b280db000434c403380021922012c30f074d00360138013001a20d200bc525000500360138017001a08440a04017802e009c002806d068e0bcc0129177023e19dc3f58747006501b601380130cea0054771846d06e64fdc0fb800500da021c0428038810f3b8c30086ad0eca1b140c9839d276614d40018697057d021677b82e280db4fdc0fb8013007201b477b8c8880db08945154027804e005a034caa100da09cc03487f50eea1fa43a79287142a214c2a58a410c52469c93d829d01a101b603487eb0e8e1fd43ba8a150a96278c8048a40804f009c05686f680d34c64451402780da009c0348087079207dc0568085079207dc05693190fd61d1c0498eb71772321c63981830326000a049c3c903ee3bdc569408780d202b4013806d00ce2a84548819300060d540c180ad22be153c98c87eb0e8e182c16e909d0006000434285251d71021677b8c8e80d302b45508027015a01a45484027804e02143b2800680b700040e886af00b64a7ca2c86ba810b009c01280ad0002377c0e88355045e01849f48003060e) (ReplayFast.packedGroup 6 0x1c400a80390016018c2fd85810cca00fc00480e9000200e416486d10fa2122c01680070562008c42c801b802e01da00ac0010072002c164803f00222a8404880b700e20354732821303ee200440382210e8e1dd412592ff070e2b2c08f915f037206640aa80790089002e008803f05b5001e016800680070214000c011014e00cc2af8095005e00d4000873311fa03f43d9806d003e37b4005804724b6493402792528003000400d802f024a12fc01a80050066157c04a800b008a00e4001803d24aa468c8758ff50136283c5418047035600ec0828049019e01e2000c03500420254017801500160004786802b00790006019855f005e011c000801c807b016492d40158042001400a86cf007900ae002803c80030014016805d014200ac0368187000202aa01ac02f0066157c99340338066017c0614033805e0014019809b00be36e401a80388067017c5158095005e001454c80390042000c019811f00da11d4065924d24b6013c7869253007b11a40494033922a09540aa8745250e00ca001c02f0976049400d9255264e496c06584c9000644ba01ac02f00be01bc30080350cc20d9c16480d5042607dc1108a7b0172092c1d1873300d900d601f802f001e31f2012c05b161d000e01280028043028c001400f800601a41ad400d8b020d9c1648661241618a418591490f86097c0fc81fb03fa200411181a701e61d1c97f80cd2885000e008800301060302001c03f0005001e01a80bc8007010400784f5000a00e40178043001e000c53e8a1501222a4429e803c8007001401c802f008601ec007800300ae0034045804d0079000e0608635000600bc021807b001e001c5498a7b0096019a003c02f000e00bc92380210a7a14c405e86d8800f42941869243000e48e2001c02f001e1d9c298800f00fa02b404080c901fe030424986390005010e02180c1013e2a0a021c0430986012c550800d00cd010e03d8aa68083027c060403d85920d9c9058269061500868ce9247003b02cc05740198162025c1f5401383860062007c04300d6483c02f8005003a004c010806b0abe00f40208039013a3f94919803b269237448cc825b0242003a020c013003a017c0358005013a449201ec05f000a0074009802100d6027400e805f0abe44945658073246641f49a480411ba203448cc8177034e270403a815a8027001402f801d027a01ac0094021800a017c00e813d00d6004c448946906ce02a401c401d812a0084021806b003a00f4009857902de157c0058fe122460f0c8cb4021808601ac00e80a5241e022431b92e300a2017c23f802080a348fc91e80511fc5010e02f806b00a9007604a8acb0a5a017c03580050ad615e407e84710f6644841ae801d003e37b4021806b224646fc91b851d2465010e05a826f0085000e001800b008e48da068d23d27ea3f9203ed34900f9032e29b85431531001e00382388193001c9e34037800e119a004c0370011031600381128187001c12e40c1a63a0022054c007015102fe003829a817b0e4c00440bb800e0ffa05bc0070a95002e003800a816b001c45e40b3800e503a057c007281902b600392de81570fc400440a7800e4f5a052c6a70011028e33f8008813f19ac004409b800e28f204cc0071475025600383788123001c520408d800e2912045c00714850226341800880a71664029408780b62c32042c05b13810206003830080fb001c0ed402580120ce47308e53004901ee92b800880bb0364071846b00b901de787800880b7016c0078a77000e29b451d847b0f764a1c26280718c0201be4758008801f0024007809b14de17ec01b405b80b600240078a6e80d713bc004405b8012016c53684ef14d101a619c800880b729dc0028007147600442f98a0118ee3a9c4d7400780120d0402d80070741019e0049257083d016e02d88fd00122d2c00483f500d501762f5802a80b7002402d8067066e0d0486386390c6e0174034839708c24b8c2609349079a0be2034c00900b613c40ea90c70c720fd41a08337082602cc057405d80120fd41a0833700b613c4354851f22f1016e0048341001214c41ab86a907be1a0a029c597104101365498aa70a7a0382023c04725ce2a62023c5430a7629ea01fc00f001100ce32f86a30a6a150c050402b805600ca017c4ed001100a6046858e804f11cc02340258112000a003c00700110086013834c800f0d0428884ef09e20fd41a08005000e04f4009d0e70026438c95590e500a223f47b04013809e483c872400780be001c0028013005223c2003c11f27b2016c23f804d1e1611f424186e9000e039415a824a80370024007800909e201c400d80530011006e0048025003614c4034802100ba063c200803f005d0176004801b00d219a401085c9000a01bc01f83e480b33fcc028925280a713b40924025801213c427684b51b3200949938032804b00240348021004a50ac01f9420804b002403484ed0cd213c423a88fd1b321f3c0929257000a006c010803f07ca02540128084807f440c190401b801201a427883db096a017427693271b3200cc092805900a6006c1fa93c500ee00fc17f4077a85601dc4e689c3138e365c4df40779eb60144083403380660292037c46d0eb6021a034c0090d4a13b400780690606017c00288fd00d601bc53e8aa10a9600e45208a910592)) (q (ReplayFast.packedGroup 3 0x41f04013800229c2006c001002600341f08039027a005402d812100c6014c8774015801a2162009c265001b004c00689c880270044000800d010e00e4090800b08fe004c9ef81e30e961d1c01680170f3e1dbc03b84af091200546db89af1b7900560118edd215a41aa009c039001604846438c8f0386004c03f842d18fa008c016801a801b11fc000800d0be60092006c0a7007200342f9808f139900362f98039001a0484000813d017e4302006c00100722c9405d8ea7027a4302005c0910be60232004c0010a660062001c001002a002c01c801d013217ec53b8003001227740389131000e29b429d800c803b) (q (ReplayFast.packedGroup 2 0x2430086130c2a17e40e081f70189000600180130022000c54d800f002a00e400580030002482c1e780d5006217cc3cb81ab08ca0a84079806509c6031a000c039000607ec4f280170002002c00a836700c6003404a8f050006001c03084a11525005e01c81fb03ee00341f5800313c900560018aa68003) (ReplayFast.packedGroup 1 0x2803f00061bdc006835d000e0004053801100de00243098615004e00dc03081c1005207aa001c001014e003410e801100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35225 : (runProg 6 (evenMask 217) (s35225,get4 s35225 0) p35225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h88 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z6862,(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z7646 u28 28),(R Z887 u20 20)⟩,⟨Z1788,Z5365,Z1788,Z1788⟩,⟨Z2825,Z6000,Z2825,Z2825⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4090,(R (R Z6999 u28 28) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u54 Z1089 54),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5480 u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u108 Z3116 108),Z6266,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z387,(R Z4392 u93 93),Z7179,Z387⟩,⟨Z1340,(R Z4996 u100 100),Z1340,Z1340⟩,⟨Z2306,Z5602,Z2306,Z2306⟩,⟨Z3441,(R (R Z6564 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z680,Z4651,Z7411,Z680⟩,⟨Z1606,(R Z5252 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z5728 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6758,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3990 u12 12) u76 76),(R Z6891 u28 28),(R u65 Z24 65)⟩,⟨Z917,(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z7699 u88 88),Z917⟩,⟨(R (R Z1840 u40 40) u44 44),Z5395,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u57 Z2941 57),Z6056,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R Z4200 u93 93),Z7044,Z270⟩,⟨(R u7 Z1139 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5512 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6348,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z459,Z4447,(R Z7242 u88 88),Z459⟩,⟨Z1384,(R Z5032 u117 117),Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z5631 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,(R Z6624 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z703,(R Z4696 u117 117),Z7455,Z703⟩,⟨(R Z1658 u88 88),(R Z5273 u117 117),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2596,Z5761,Z2596,Z2596⟩,⟨Z3715,Z6785,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4014 u12 12) u76 76),Z6923,(R u1 Z40 1)⟩,⟨(R u84 Z999 84),(R (R Z4832 u12 12) u76 76),(R Z7751 u28 28),(R u84 Z999 84)⟩,⟨(R Z1922 u117 117),(R Z5424 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z6124,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4259 u93 93),(R Z7080 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4941,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2187,(R (R Z5538 u93 93) u117 117),Z2187,Z2187⟩,⟨Z3326,Z6428,Z3326,Z3326⟩⟩,⟨⟨(R Z492 u76 76),(R Z4540 u117 117),(R Z7290 u116 116),(R Z492 u76 76)⟩,⟨(R u84 Z1438 84),Z5199,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2412,(R (R Z5659 u100 100) u117 117),Z2412,Z2412⟩,⟨Z3548,Z6715,Z3548,Z3548⟩⟩,⟨⟨Z773,(R (R Z4741 u12 12) u76 76),Z7533,Z773⟩,⟨Z1712,(R Z5308 u117 117),Z1712,Z1712⟩,⟨Z2656,(R Z5810 u127 127),Z2656,Z2656⟩,⟨Z3762,Z6812,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4036 u12 12) u76 76) u117 117),Z6964,Z88⟩,⟨Z1044,(R (R Z4854 u12 12) u76 76),Z7800,Z1044⟩,⟨(R u7 Z1995 7),(R Z5445 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z6196 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4320,(R Z7128 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z4973 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2225 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3382,(R Z6502 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z623,Z4603,Z7334,Z623⟩,⟨Z1553,(R Z5221 u127 127),Z1553,Z1553⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R Z5692 u100 100) u127 127),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3596,(R Z6738 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4776 u12 12) u76 76),Z7605,(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),(R Z5340 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5868 u127 127),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3837,(R Z6839 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3895 u12 12) u76 76),Z6868,(R u1 Z12 1)⟩,⟨Z897,(R (R Z4800 u12 12) u76 76),Z7660,Z897⟩,⟨Z1805,(R Z5372 u127 127),Z1805,Z1805⟩,⟨Z2840,Z6020,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4100,Z7010,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z4878 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5493 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z6284,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4406 u93 93) u117 117),(R Z7191 u88 88),(R u1 Z402 1)⟩,⟨Z1360,Z5010,Z1360,Z1360⟩,⟨(R (R Z2318 u46 46) u61 61),Z5608,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z6578,Z3447,Z3447⟩⟩,⟨⟨Z686,Z4667,Z7417,Z686⟩,⟨Z1633,(R (R Z5257 u100 100) u127 127),Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z5736,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z6766,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3996 u12 12) u76 76) u93 93),Z6895,(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z7712 u88 88),(R Z941 u20 20)⟩,⟨Z1879,Z5403,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6074,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,Z4214,Z7056,Z289⟩,⟨(R u7 Z1146 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5516 u93 93),Z2136,Z2136⟩,⟨(R u126 Z3303 126),(R Z6358 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z463 u12 12),Z4463,Z7258,(R Z463 u12 12)⟩,⟨Z1391,Z5042,Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z5636,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z6644,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4716 u117 117),(R Z7466 u116 116),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5281 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5774,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3733,(R Z6791 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4019 u12 12) u76 76),Z6931,(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R Z4837 u12 12) u76 76) u127 127),Z7769,(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u54 Z1934 54),(R Z5429 u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2964 121),Z6138,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4278,Z7100,(R u7 Z310 7)⟩,⟨(R u57 Z1239 57),(R Z4951 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5550 u93 93) u127 127),Z2207,Z2207⟩,⟨Z3341,(R Z6452 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z519,Z4567,Z7298,Z519⟩,⟨Z1464,Z5203,Z1464,Z1464⟩,⟨Z2423,(R Z5667 u100 100),Z2423,Z2423⟩,⟨Z3566,(R Z6720 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4745 u12 12) u76 76),(R Z7567 u88 88),(R Z780 u12 12)⟩,⟨Z1724,Z5319,Z1724,Z1724⟩,⟨(R Z2660 u116 116),(R Z5824 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3799,(R Z6819 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4046 u12 12) u76 76) u127 127),Z6973,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4859 u12 12) u76 76),(R Z7815 u116 116),(R Z1070 u93 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5459,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z6208,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4354 u117 117),Z7139,(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4979 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R (R Z5582 u93 93) u117 117),Z2241,Z2241⟩,⟨Z3388,(R Z6512 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4620 u127 127),(R Z7347 u88 88),(R (R Z649 u79 79) u93 93)⟩,⟨Z1564,(R Z5226 u93 93),Z1564,Z1564⟩,⟨(R u104 Z2482 104),(R (R Z5701 u100 100) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3611,Z6742,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4782 u12 12) u76 76),(R Z7616 u116 116),(R u65 Z840 65)⟩,⟨Z1763,Z5345,Z1763,Z1763⟩,⟨(R u54 Z2726 54),Z5960,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3858,(R Z6845 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u12 12) u76 76),(R Z6883 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R (R Z4805 u12 12) u76 76),(R Z7671 u116 116),(R u84 Z903 84)⟩,⟨(R Z1815 u100 100),Z5376,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2850 u56 56),Z6030,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),Z7024,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4883 u12 12) u76 76),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u57 Z2097 57),(R Z5499 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z6300,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R Z7200 u116 116),(R u65 Z422 65)⟩,⟨Z1370,Z5019,Z1370,Z1370⟩,⟨Z2323,(R Z5616 u127 127),Z2323,Z2323⟩,⟨Z3455,Z6600,Z3455,Z3455⟩⟩,⟨⟨Z691,Z4674,(R Z7438 u88 88),Z691⟩,⟨Z1642,Z5261,Z1642,Z1642⟩,⟨(R Z2556 u117 117),(R Z5742 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z6771,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4000 u12 12) u76 76),Z6902,(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z7733 u28 28),(R u84 Z947 84)⟩,⟨Z1893,(R Z5411 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z6092,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,Z4230,Z7061,Z293⟩,⟨(R u71 Z1169 71),Z4922,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5523 u93 93) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z6380,Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z4473 u100 100),Z7265,Z483⟩,⟨(R u84 Z1422 84),(R Z5052 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),Z5641,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6664,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4732 u127 127),(R Z7477 u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z5790,Z2623,Z2623⟩,⟨Z3741,Z6799,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u12 12) u76 76),Z6939,(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R Z4843 u12 12) u76 76) u100 100),Z7776,(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u104 Z1961 104),Z5435,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6164 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4291,Z7109,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z4959,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),(R Z5560 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,Z6468,Z3355,Z3355⟩⟩,⟨⟨(R Z543 u76 76),Z4583,Z7308,(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5209,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R Z5674 u100 100),Z2428,Z2428⟩,⟨Z3574,Z6725,Z3574,Z3574⟩⟩,⟨⟨Z800,(R (R (R Z4750 u12 12) u76 76) u127 127),Z7577,Z800⟩,⟨Z1737,(R (R Z5328 u93 93) u100 100),Z1737,Z1737⟩,⟨(R Z2664 u116 116),(R (R Z5834 u117 117) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3817,Z6823,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,Z6981,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4863 u12 12) u76 76),(R Z7832 u116 116),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6236,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4368 u127 127),Z7152,(R u7 Z340 7)⟩,⟨Z1325,Z4984,Z1325,Z1325⟩,⟨(R u108 Z2280 108),(R Z5588 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3415,(R (R Z6528 u88 88) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z653,Z4627,Z7364,Z653⟩,⟨Z1577,(R (R Z5234 u93 93) u127 127),Z1577,Z1577⟩,⟨(R u104 Z2489 104),(R Z5713 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3616,Z6748,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R (R Z7633 u28 28) u88 88),(R u65 Z849 65)⟩,⟨Z1768,(R Z5351 u127 127),Z1768,Z1768⟩,⟨(R Z2745 u61 61),Z5972,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,Z6850,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3984 u12 12) u76 76),Z6887,(R u65 Z20 65)⟩,⟨Z908,(R (R (R Z4809 u12 12) u76 76) u117 117),Z7677,Z908⟩,⟨Z1822,Z5384,Z1822,Z1822⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6046,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z265,Z4192,Z7037,Z265⟩,⟨Z1129,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5508 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6318,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,Z7221,(R u65 Z430 65)⟩,⟨Z1375,(R Z5025 u117 117),Z1375,Z1375⟩,⟨Z2344,(R Z5624 u127 127),Z2344,Z2344⟩,⟨Z3470,Z6608,Z3470,Z3470⟩⟩,⟨⟨Z699,Z4687,(R Z7446 u28 28),Z699⟩,⟨(R Z1654 u88 88),Z5266,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u54 Z2573 54),(R (R Z5749 u117 117) u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3707,(R Z6777 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u12 12) u76 76),(R Z6915 u116 116),(R u1 Z36 1)⟩,⟨Z958,(R (R Z4827 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),Z958⟩,⟨Z1908,(R (R Z5419 u93 93) u100 100),Z1908,Z1908⟩,⟨(R u121 Z2956 121),Z6108,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R Z4240 u117 117),(R Z7072 u28 28),Z297⟩,⟨(R u71 Z1175 71),(R Z4933 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z5534 u93 93),Z2171,Z2171⟩,⟨Z3321,Z6416,Z3321,Z3321⟩⟩,⟨⟨(R Z487 u76 76),(R Z4506 u100 100),Z7275,(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),Z5195,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,(R (R Z5649 u117 117) u127 127),Z2403,Z2403⟩,⟨Z3525,(R Z6704 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z758,(R (R (R Z4737 u12 12) u76 76) u93 93),Z7506,Z758⟩,⟨(R u65 Z1701 65),(R Z5299 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z5801 u127 127),Z2637,Z2637⟩,⟨Z3757,(R Z6808 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4028 u12 12) u76 76),(R Z6949 u28 28),(R u65 Z68 65)⟩,⟨Z1032,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R Z7785 u116 116),Z1032⟩,⟨Z1977,(R Z5439 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6180,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4311 u127 127),(R Z7119 u88 88),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R Z4965 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),(R (R Z5568 u93 93) u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,(R Z6488 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z615,Z4592,Z7323,Z615⟩,⟨(R u126 Z1544 126),Z5214,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5679 u100 100) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3591,Z6732,Z3591,Z3591⟩⟩,⟨⟨(R Z808 u79 79),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z7590 u28 28),(R Z808 u79 79)⟩,⟨Z1755,(R Z5334 u93 93),Z1755,Z1755⟩,⟨Z2674,(R (R Z5849 u117 117) u127 127),Z2674,Z2674⟩,⟨Z3825,(R Z6831 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4072,(R Z6986 u88 88),(R Z164 u20 20)⟩,⟨(R u54 Z1080 54),(R (R Z4868 u12 12) u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2023 71),(R Z5472 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6252 u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4383 u93 93),(R Z7170 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1336,Z4989,Z1336,Z1336⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5594 u100 100) u117 117),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3425,(R Z6544 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4644,Z7385,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5243 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5721 u117 117),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3633,(R Z6753 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z873,(R (R Z4791 u12 12) u76 76),(R (R Z7641 u88 88) u116 116),Z873⟩,⟨Z1777,(R Z5358 u100 100),Z1777,Z1777⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5988 u88 88),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3868,Z6856,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z6863,(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R (R Z4797 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),(R u84 Z891 84)⟩,⟨Z1789,Z5367,Z1789,Z1789⟩,⟨Z2836,Z6002,Z2836,Z2836⟩⟩,⟨⟨Z194,Z4091,Z7002,Z194⟩,⟨(R u54 Z1092 54),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5484 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3119 u116 116),Z6268,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4399 u93 93),Z7181,(R u1 Z389 1)⟩,⟨Z1341,(R Z4997 u100 100),Z1341,Z1341⟩,⟨Z2308,Z5603,Z2308,Z2308⟩,⟨Z3443,Z6570,Z3443,Z3443⟩⟩,⟨⟨Z681,Z4654,(R Z7412 u88 88),Z681⟩,⟨Z1614,(R Z5253 u100 100),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z5730,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z6761,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3992 u12 12) u76 76),Z6892,(R u65 Z25 65)⟩,⟨Z935,(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z7705 u88 88),Z935⟩,⟨(R Z1842 u44 44),(R Z5396 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z2945 57),(R Z6058 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,Z4204,Z7046,Z271⟩,⟨(R u7 Z1141 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5513 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6352,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z460,Z4452,(R Z7248 u28 28),Z460⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z5632,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z6626,Z3498,Z3498⟩⟩,⟨⟨Z704,Z4702,(R Z7459 u116 116),Z704⟩,⟨Z1659,Z5277,Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u118 118),Z5762,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3716,Z6786,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4015 u12 12) u76 76),Z6925,(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R (R Z4833 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),(R Z5425 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6126 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4263,Z7083,(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),Z4942,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2189,(R Z5540 u93 93),Z2189,Z2189⟩,⟨Z3333,Z6440,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4547,(R Z7292 u116 116),Z493⟩,⟨(R Z1443 u76 76),Z5200,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2413,(R Z5661 u100 100),Z2413,Z2413⟩,⟨Z3550,Z6716,Z3550,Z3550⟩⟩,⟨⟨Z774,(R (R Z4742 u12 12) u76 76),Z7549,Z774⟩,⟨Z1713,(R (R Z5309 u117 117) u127 127),Z1713,Z1713⟩,⟨Z2657,Z5817,Z2657,Z2657⟩,⟨Z3763,Z6815,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4042 u12 12) u76 76),Z6965,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z7801 u116 116),Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6200,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4322 u100 100),(R Z7129 u28 28),(R u71 Z332 71)⟩,⟨(R Z1282 u93 93),(R (R Z4975 u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2226,(R (R Z5577 u93 93) u117 117),Z2226,Z2226⟩,⟨Z3384,(R Z6504 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z4607 u117 117),Z7336,Z625⟩,⟨Z1554,(R Z5222 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5694 u100 100) u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3608,Z6739,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4778 u12 12) u76 76),Z7606,(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z5341,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2722 54),(R (R Z5871 u117 117) u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3840,(R Z6840 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3947,Z6871,(R u1 Z13 1)⟩,⟨Z899,(R (R Z4802 u12 12) u76 76),Z7661,Z899⟩,⟨Z1808,Z5373,Z1808,Z1808⟩,⟨Z2842,(R Z6022 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,Z7016,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z5494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R Z6288 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4407 u93 93) u117 117),Z7195,(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5014,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5609,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z6580,Z3451,Z3451⟩⟩,⟨⟨Z687,Z4668,(R Z7421 u116 116),Z687⟩,⟨Z1635,Z5258,Z1635,Z1635⟩,⟨(R u121 Z2542 121),Z5738,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z6767,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3997 u12 12) u76 76),Z6898,(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R Z7716 u88 88) u116 116),(R Z942 u20 20)⟩,⟨Z1883,(R Z5404 u117 117),Z1883,Z1883⟩,⟨(R u121 Z2949 121),Z6076,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,Z4218,(R Z7057 u88 88),Z290⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R Z5517 u93 93) u117 117),Z2145,Z2145⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6360 u88 88),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z472,Z4464,Z7259,Z472⟩,⟨Z1392,(R Z5043 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z5637 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z6646 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4718 u117 117) u127 127),Z7468,(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),Z5285,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z5777,Z2613,Z2613⟩,⟨Z3735,Z6792,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4020 u12 12) u76 76),Z6934,(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R Z4838 u12 12) u76 76) u100 100),Z7770,(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u104 Z1951 104),(R Z5431 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6146,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4283,Z7101,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z4952 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,(R (R Z5555 u93 93) u117 117),Z2208,Z2208⟩,⟨Z3351,(R Z6456 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z535,Z4570,Z7300,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5204 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R (R Z5668 u100 100) u117 117),Z2425,Z2425⟩,⟨Z3569,Z6722,Z3569,Z3569⟩⟩,⟨⟨Z782,(R (R Z4746 u12 12) u76 76),(R Z7568 u28 28),Z782⟩,⟨Z1726,Z5320,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z5826,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,Z6820,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4047 u12 12) u76 76) u127 127),Z6975,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4860 u12 12) u76 76),(R Z7817 u116 116),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5460 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3047 121),Z6212,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4356 u117 117),(R Z7143 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4980,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2269 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3390,(R Z6522 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),Z4623,(R Z7355 u28 28),(R Z650 u93 93)⟩,⟨Z1566,(R Z5227 u93 93),Z1566,Z1566⟩,⟨(R u108 (R u104 Z2485 104) 108),(R (R Z5703 u100 100) u117 117),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3613,Z6745,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4784 u12 12) u76 76),Z7620,(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),Z5346,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u54 Z2729 54),Z5962,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3859,(R (R Z6846 u28 28) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3975 u12 12) u76 76),Z6884,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R (R Z4806 u12 12) u76 76),Z7672,(R u84 Z904 84)⟩,⟨(R Z1816 u100 100),(R Z5378 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2857 120),Z6032,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R Z7025 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4884 u12 12) u76 76),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u57 Z2100 57),(R Z5502 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z6304,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4419 u93 93) u127 127),Z7209,(R u65 Z424 65)⟩,⟨Z1372,(R Z5020 u127 127),Z1372,Z1372⟩,⟨Z2330,Z5617,Z2330,Z2330⟩,⟨Z3456,Z6602,Z3456,Z3456⟩⟩,⟨⟨Z692,Z4676,(R (R Z7442 u88 88) u116 116),Z692⟩,⟨Z1644,Z5262,Z1644,Z1644⟩,⟨Z2560,(R Z5743 u117 117),Z2560,Z2560⟩,⟨Z3666,Z6772,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4002 u12 12) u76 76) u100 100),Z6905,(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z7734 u28 28),(R u84 Z948 84)⟩,⟨Z1894,(R (R Z5414 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2953 121),(R Z6096 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,Z4232,Z7062,Z294⟩,⟨(R u71 Z1171 71),(R Z4925 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5525 u93 93) u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6390,Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4475 u100 100),Z7266,Z484⟩,⟨Z1424,(R (R Z5053 u117 117) u127 127),Z1424,Z1424⟩,⟨(R u126 Z2394 126),(R Z5642 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z6668 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4734 u12 12) u76 76),(R Z7486 u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z5791,Z2632,Z2632⟩,⟨Z3750,Z6803,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4025 u12 12) u76 76),Z6940,(R u65 Z65 65)⟩,⟨Z1023,(R (R (R Z4844 u12 12) u76 76) u100 100),Z7779,Z1023⟩,⟨(R u104 Z1963 104),Z5436,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3018,Z6168,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4292,Z7111,(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),Z4960,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2217 108),(R (R Z5562 u93 93) u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,Z6470,Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4584,Z7313,(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1539 126),(R Z5210 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2438,(R Z5675 u100 100),Z2438,Z2438⟩,⟨Z3575,Z6728,Z3575,Z3575⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4768 u12 12) u76 76),(R Z7582 u88 88),(R (R Z805 u76 76) u79 79)⟩,⟨Z1743,(R Z5329 u93 93),Z1743,Z1743⟩,⟨Z2665,(R Z5839 u117 117),Z2665,Z2665⟩,⟨Z3821,Z6826,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,Z4060,(R (R Z6982 u28 28) u88 88),Z141⟩,⟨Z1076,(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z7840 u116 116),Z1076⟩,⟨(R u71 Z2019 71),Z5467,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z6240,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4371 u93 93),Z7155,(R u7 Z342 7)⟩,⟨Z1326,Z4985,Z1326,Z1326⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5589 u100 100),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3417,(R Z6532 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z654,(R Z4635 u117 117),Z7367,Z654⟩,⟨Z1578,Z5236,Z1578,Z1578⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5715,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3618,Z6749,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4788 u12 12) u76 76),(R Z7634 u88 88),(R u65 Z854 65)⟩,⟨Z1770,(R Z5354 u100 100),Z1770,Z1770⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5976,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3863,Z6853,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3985 u12 12) u76 76),Z6888,(R u65 Z21 65)⟩,⟨Z909,(R (R Z4811 u12 12) u76 76),(R (R Z7688 u28 28) u88 88),Z909⟩,⟨Z1828,Z5385,Z1828,Z1828⟩,⟨(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),Z6048,(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨Z267,Z4196,Z7038,Z267⟩,⟨(R u7 Z1132 7),(R (R Z4889 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5509 u93 93) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3230,Z6328,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z431 65),Z4435,(R Z7225 u116 116),(R u65 Z431 65)⟩,⟨Z1376,Z5029,Z1376,Z1376⟩,⟨Z2345,Z5626,Z2345,Z2345⟩,⟨Z3471,Z6618,Z3471,Z3471⟩⟩,⟨⟨Z700,Z4688,(R Z7447 u28 28),Z700⟩,⟨Z1655,(R Z5267 u127 127),Z1655,Z1655⟩,⟨Z2576,(R Z5752 u127 127),Z2576,Z2576⟩,⟨Z3708,Z6780,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),Z6920,(R u1 Z37 1)⟩,⟨Z961,(R (R Z4828 u12 12) u76 76),(R Z7740 u28 28),Z961⟩,⟨Z1919,(R Z5421 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z6112,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,Z4247,Z7073,Z298⟩,⟨Z1184,Z4937,Z1184,Z1184⟩,⟨(R u108 Z2173 108),(R Z5535 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3322,Z6422,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R Z4508 u100 100),(R Z7276 u116 116),(R Z488 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5196 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,(R Z5652 u127 127),Z2404,Z2404⟩,⟨Z3545,Z6708,Z3545,Z3545⟩⟩,⟨⟨Z761,(R (R Z4738 u12 12) u76 76),(R (R Z7512 u28 28) u88 88),Z761⟩,⟨(R u65 Z1703 65),Z5301,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z5802,Z2651,Z2651⟩,⟨Z3758,Z6809,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4030 u12 12) u76 76),Z6952,(R u65 Z69 65)⟩,⟨Z1034,(R (R Z4849 u12 12) u76 76),(R Z7794 u116 116),Z1034⟩,⟨(R u7 Z1990 7),Z5441,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6184,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4315 u93 93),(R Z7121 u88 88),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z4966 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,Z6492,Z3375,Z3375⟩⟩,⟨⟨Z618,Z4596,Z7325,Z618⟩,⟨(R u126 Z1545 126),Z5216,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5680 u100 100),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3593,Z6733,Z3593,Z3593⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4773 u12 12) u76 76),(R Z7591 u28 28),(R (R Z809 u76 76) u79 79)⟩,⟨Z1756,(R (R Z5336 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2680,(R Z5853 u117 117),Z2680,Z2680⟩,⟨Z3830,(R Z6832 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4080,(R Z6992 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,(R (R Z4869 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5473,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6256 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4387 u93 93),(R Z7172 u116 116),(R u71 Z365 71)⟩,⟨Z1337,(R Z4990 u127 127),Z1337,Z1337⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5597 u100 100) u127 127),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3427,(R Z6548 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4647 u127 127),Z7404,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5246 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2499 108),(R Z5724 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3642,Z6755,Z3642,Z3642⟩⟩,⟨⟨Z882,(R (R Z4792 u12 12) u76 76),(R Z7642 u88 88),Z882⟩,⟨Z1779,(R (R Z5359 u100 100) u117 117),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5992 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3875,Z6857,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,Z6866,(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4798 u12 12) u76 76) u127 127),Z7653,(R u84 Z892 84)⟩,⟨Z1791,(R Z5369 u117 117),Z1791,Z1791⟩,⟨Z2838,Z6004,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4098,Z7003,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1095 54),(R (R Z4876 u12 12) u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5487 u127 127),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6270,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4400 u93 93),Z7182,(R u1 Z392 1)⟩,⟨Z1355,(R (R Z4998 u100 100) u117 117),Z1355,Z1355⟩,⟨Z2310,(R Z5604 u117 117),Z2310,Z2310⟩,⟨Z3445,Z6572,Z3445,Z3445⟩⟩,⟨⟨Z683,(R Z4659 u117 117),Z7415,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5254 u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z5732,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,(R Z6762 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3994 u12 12) u76 76) u93 93),Z6893,(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z7706 u88 88),(R Z938 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5401,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z2946 57),(R Z6060 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z285,(R Z4206 u100 100),Z7047,Z285⟩,⟨(R u7 Z1143 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z5514 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6354,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4455 u117 117),(R Z7250 u28 28),(R Z461 u12 12)⟩,⟨Z1389,(R Z5038 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2382 126),Z5633,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),Z4704,Z7461,(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5764 u117 117),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3719,Z6787,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4016 u12 12) u76 76),Z6926,(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R Z7757 u28 28) u116 116),(R u84 Z1010 84)⟩,⟨Z1924,(R Z5426 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6128 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4266 u100 100),Z7088,(R u7 Z308 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4944,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2200,(R Z5543 u93 93),Z2200,Z2200⟩,⟨Z3337,Z6448,Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),Z4548,Z7295,(R Z514 u12 12)⟩,⟨Z1458,Z5201,Z1458,Z1458⟩,⟨Z2415,(R (R Z5662 u100 100) u127 127),Z2415,Z2415⟩,⟨Z3563,Z6717,Z3563,Z3563⟩⟩,⟨⟨Z778,(R (R Z4743 u12 12) u76 76),(R Z7550 u116 116),Z778⟩,⟨Z1714,(R Z5313 u93 93),Z1714,Z1714⟩,⟨Z2658,(R Z5819 u117 117),Z2658,Z2658⟩,⟨Z3776,(R Z6816 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4043 u12 12) u76 76),(R Z6971 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R Z4857 u12 12) u76 76),Z7802,Z1047⟩,⟨(R u7 Z1997 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4347,(R Z7130 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,(R Z4977 u93 93),Z1288,Z1288⟩,⟨Z2230,(R Z5579 u93 93),Z2230,Z2230⟩,⟨Z3385,(R Z6508 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z632,Z4616,Z7337,Z632⟩,⟨Z1557,(R (R Z5223 u93 93) u100 100),Z1557,Z1557⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5696 u100 100),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3609,Z6740,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4779 u12 12) u76 76),(R Z7610 u116 116),(R u1 Z825 1)⟩,⟨(R Z1761 u100 100),Z5342,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u54 Z2723 54),Z5956,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3841,(R Z6841 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R Z6872 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R (R Z4803 u12 12) u76 76),(R Z7665 u116 116),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),Z5374,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2848 u56 56),(R Z6024 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4105 u117 117),(R Z7020 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z4881 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u57 Z2091 57),(R Z5495 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),Z6292,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),Z7196,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5015,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5613 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,Z6592,Z3452,Z3452⟩⟩,⟨⟨Z689,(R Z4671 u127 127),Z7428,Z689⟩,⟨Z1638,Z5259,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z5739 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z6768 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3998 u12 12) u76 76),(R Z6899 u116 116),(R u65 Z30 65)⟩,⟨Z943,(R (R (R Z4820 u12 12) u76 76) u93 93),(R (R Z7721 u88 88) u116 116),Z943⟩,⟨Z1885,Z5406,Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6080,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,Z4221,(R Z7058 u28 28),Z291⟩,⟨(R u7 Z1149 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5519 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6364 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z473,(R Z4467 u127 127),Z7262,Z473⟩,⟨Z1393,Z5045,Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z5638,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R Z6648 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4719 u117 117) u127 127),Z7471,(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z5778 u127 127),Z2619,Z2619⟩,⟨Z3737,Z6794,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4022 u12 12) u76 76),(R Z6936 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4839 u12 12) u76 76) u100 100),Z7773,(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1954 104),Z5433,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6148,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4284,(R Z7105 u116 116),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),Z4953,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,(R (R Z5558 u93 93) u127 127),Z2209,Z2209⟩,⟨Z3352,Z6460,Z3352,Z3352⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4575 u117 117),Z7301,(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5207 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z5670 u100 100),Z2426,Z2426⟩,⟨Z3570,Z6723,Z3570,Z3570⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4747 u12 12) u76 76) u117 117),Z7571,(R Z783 u12 12)⟩,⟨Z1729,Z5321,Z1729,Z1729⟩,⟨(R Z2662 u116 116),(R Z5831 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z6821,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4048 u12 12) u76 76) u127 127),Z6976,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4861 u12 12) u76 76),(R Z7821 u116 116),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5462,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3048 121),Z6224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,Z7145,(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4981,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3412,(R Z6524 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4624,(R Z7356 u28 28),(R (R Z651 u79 79) u93 93)⟩,⟨Z1568,(R Z5229 u93 93),Z1568,Z1568⟩,⟨(R u108 Z2487 108),Z5711,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3614,(R Z6746 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z7621 u116 116),(R u65 Z845 65)⟩,⟨Z1765,(R Z5348 u117 117),Z1765,Z1765⟩,⟨Z2732,Z5964,Z2732,Z2732⟩,⟨Z3860,Z6848,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3976 u12 12) u76 76),Z6885,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R (R Z4807 u12 12) u76 76),Z7675,(R u84 Z905 84)⟩,⟨Z1817,Z5380,Z1817,Z1817⟩,⟨(R u120 Z2858 120),Z6040,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,Z4116,Z7026,Z247⟩,⟨(R Z1127 u118 118),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2102 57),(R Z5504 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3206 126),(R Z6308 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4420 u93 93) u127 127),(R Z7213 u116 116),(R u65 Z427 65)⟩,⟨Z1373,Z5021,Z1373,Z1373⟩,⟨Z2336,Z5619,Z2336,Z2336⟩,⟨Z3458,Z6604,Z3458,Z3458⟩⟩,⟨⟨Z693,(R Z4679 u117 117),(R Z7443 u88 88),Z693⟩,⟨Z1651,Z5263,Z1651,Z1651⟩,⟨(R u54 Z2567 54),(R Z5746 u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3668,Z6773,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4004 u12 12) u76 76) u100 100),Z6910,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R Z7735 u28 28),(R u84 Z950 84)⟩,⟨Z1897,(R Z5417 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6100,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,Z4234,(R Z7066 u116 116),Z295⟩,⟨(R u71 Z1172 71),Z4926,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3319,Z6404,Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z4494 u100 100),(R Z7270 u116 116),Z485⟩,⟨(R u84 Z1425 84),Z5193,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,(R Z5646 u127 127),Z2401,Z2401⟩,⟨Z3522,Z6672,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4735 u12 12) u76 76),Z7495,(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5294 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z5792 u117 117),Z2634,Z2634⟩,⟨Z3754,(R Z6804 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u12 12) u76 76),Z6943,(R u65 Z66 65)⟩,⟨Z1025,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R Z7780 u116 116),Z1025⟩,⟨(R u104 Z1965 104),Z5437,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3019 57),Z6172,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4300 u117 117),Z7112,(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),Z4961,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2219 108),(R (R Z5565 u93 93) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z6472,Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4587 u127 127),Z7314,Z599⟩,⟨(R u126 Z1541 126),Z5211,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u79 79),(R (R Z5676 u100 100) u117 117),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3579,(R Z6729 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4769 u12 12) u76 76),(R Z7587 u88 88),(R (R Z806 u76 76) u79 79)⟩,⟨Z1744,(R Z5330 u93 93),Z1744,Z1744⟩,⟨Z2668,Z5841,Z2668,Z2668⟩,⟨Z3823,(R Z6827 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4067 u93 93),(R Z6983 u88 88),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R (R Z4866 u12 12) u76 76),(R Z7842 u116 116),Z1077⟩,⟨(R u71 Z2021 71),Z5468,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6244,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4372 u93 93),(R Z7156 u116 116),(R u71 Z361 71)⟩,⟨Z1328,Z4986,Z1328,Z1328⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5590 u100 100),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3422,(R Z6536 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z4636 u117 117),Z7370,Z657⟩,⟨Z1584,Z5239,Z1584,Z1584⟩,⟨(R u104 Z2495 104),Z5719,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3619,Z6751,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4789 u12 12) u76 76),(R Z7636 u88 88),(R u65 Z856 65)⟩,⟨Z1771,(R Z5355 u100 100),Z1771,Z1771⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5980,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3864,(R Z6854 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u12 12) u76 76),Z6889,(R u65 Z22 65)⟩,⟨Z910,(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z7691 u28 28) u88 88),Z910⟩,⟨Z1834,(R Z5389 u127 127),Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6052,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4197 u93 93),Z7041,Z268⟩,⟨(R u7 Z1135 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5510 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6340,Z3231,Z3231⟩⟩,⟨⟨Z436,Z4439,(R Z7227 u88 88),Z436⟩,⟨Z1377,Z5030,Z1377,Z1377⟩,⟨Z2346,(R Z5628 u117 117),Z2346,Z2346⟩,⟨Z3472,Z6620,Z3472,Z3472⟩⟩,⟨⟨Z701,(R Z4691 u127 127),(R (R Z7451 u28 28) u116 116),Z701⟩,⟨(R Z1656 u88 88),Z5269,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u54 Z2579 54),Z5753,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3710,Z6781,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4011 u12 12) u76 76),(R Z6921 u88 88),(R u1 Z38 1)⟩,⟨Z969,(R (R Z4829 u12 12) u76 76),(R Z7741 u28 28),Z969⟩,⟨(R Z1920 u117 117),(R Z5422 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z6114,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4248,Z7075,(R u7 Z302 7)⟩,⟨Z1196,Z4939,Z1196,Z1196⟩,⟨(R u108 Z2175 108),(R Z5536 u93 93),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3323,Z6424,Z3323,Z3323⟩⟩,⟨⟨(R Z489 u76 76),Z4523,Z7280,(R Z489 u76 76)⟩,⟨Z1433,Z5197,Z1433,Z1433⟩,⟨Z2407,(R Z5657 u100 100),Z2407,Z2407⟩,⟨Z3546,Z6713,Z3546,Z3546⟩⟩,⟨⟨Z768,(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7516 u88 88),Z768⟩,⟨(R u65 Z1704 65),(R Z5302 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z5806 u127 127),Z2652,Z2652⟩,⟨Z3759,Z6810,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4031 u12 12) u76 76),Z6953,(R u65 Z70 65)⟩,⟨Z1038,(R (R Z4850 u12 12) u76 76),Z7795,Z1038⟩,⟨(R u7 Z1992 7),(R Z5443 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z6188,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4316 u93 93),(R Z7122 u88 88),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z4968 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R (R Z5573 u93 93) u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3376,(R (R Z6496 u28 28) u88 88),Z3376,Z3376⟩⟩,⟨⟨Z620,Z4598,Z7326,Z620⟩,⟨(R u126 Z1546 126),Z5217,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5686 u100 100) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3594,Z6735,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4774 u12 12) u76 76),Z7599,Z811⟩,⟨Z1757,(R Z5338 u93 93),Z1757,Z1757⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z5858 u117 117),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3833,(R Z6833 u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4084,(R Z6994 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u54 Z1083 54),(R (R Z4870 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5475,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6260,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4390 u93 93),Z7173,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1338,(R Z4993 u100 100),Z1338,Z1338⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5599,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3428,(R Z6560 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4648 u127 127),Z7405,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5248 u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u104 Z2500 104),Z5725,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3644,Z6756,Z3644,Z3644⟩⟩,⟨⟨Z884,(R (R Z4793 u12 12) u76 76),(R Z7643 u28 28),Z884⟩,⟨Z1782,(R (R Z5362 u100 100) u127 127),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5996,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3880,Z6860,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z6867 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4799 u12 12) u76 76) u93 93),Z7654,(R u84 Z894 84)⟩,⟨Z1802,Z5371,Z1802,Z1802⟩,⟨Z2839,Z6008,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4099,Z7009,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R (R Z4877 u12 12) u76 76),Z1107,Z1107⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6272,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4404 u93 93),Z7185,(R u1 Z398 1)⟩,⟨Z1358,(R Z5008 u117 117),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z5606,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z6576,Z3446,Z3446⟩⟩,⟨⟨Z684,Z4666,Z7416,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5256 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5734 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3652,Z6764,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3995 u12 12) u76 76) u93 93),Z6894,(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4817 u12 12) u76 76) u93 93),(R (R Z7710 u88 88) u116 116),(R Z940 u20 20)⟩,⟨Z1871,(R Z5402 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,Z4212,(R Z7051 u116 116),Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5515 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z6356,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4456 u117 117),(R Z7251 u28 28),(R Z462 u12 12)⟩,⟨Z1390,(R Z5041 u127 127),Z1390,Z1390⟩,⟨(R u126 Z2384 126),(R Z5634 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z6642,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4715 u117 117),Z7465,(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5280,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z5773 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3722,Z6790,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4018 u12 12) u76 76),Z6929,(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4836 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1931,(R (R Z5427 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6136,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4272,Z7095,(R u7 Z309 7)⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨Z2206,(R (R Z5547 u93 93) u117 117),Z2206,Z2206⟩,⟨Z3339,(R Z6450 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),(R Z4551 u127 127),(R Z7297 u28 28),(R Z515 u12 12)⟩,⟨Z1461,Z5202,Z1461,Z1461⟩,⟨Z2417,(R Z5666 u100 100),Z2417,Z2417⟩,⟨Z3564,Z6719,Z3564,Z3564⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4744 u12 12) u76 76),(R Z7564 u116 116),(R Z779 u12 12)⟩,⟨Z1723,Z5314,Z1723,Z1723⟩,⟨Z2659,Z5821,Z2659,Z2659⟩,⟨Z3789,(R Z6818 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4044 u12 12) u76 76),(R Z6972 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z7806 u116 116),Z1049⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5458,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),Z6206,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,Z4352,(R (R Z7135 u28 28) u116 116),Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4978 u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R (R Z5580 u93 93) u127 127),Z2233,Z2233⟩,⟨Z3386,(R Z6510 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4619 u127 127),(R Z7341 u116 116),(R (R Z646 u79 79) u93 93)⟩,⟨Z1560,(R Z5224 u93 93),Z1560,Z1560⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z5698 u100 100) u117 117),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3610,Z6741,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4780 u12 12) u76 76) u117 117),Z7612,(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),Z5344,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u54 Z2725 54),Z5958,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3854,(R Z6842 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3973 u12 12) u76 76),(R Z6881 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z4804 u12 12) u76 76),Z7667,(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),Z5375,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2849 u56 56),Z6028,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4107 u117 117),Z7021,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5498 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),Z6296,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),Z7199,(R u65 Z421 65)⟩,⟨Z1369,(R Z5017 u117 117),Z1369,Z1369⟩,⟨(R Z2321 u61 61),Z5615,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,(R Z6596 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z690,(R Z4672 u127 127),(R Z7437 u88 88),Z690⟩,⟨Z1639,Z5260,Z1639,Z1639⟩,⟨(R u121 Z2548 121),Z5741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6770,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3999 u12 12) u76 76),Z6900,(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z7722 u88 88),(R u84 Z945 84)⟩,⟨Z1888,(R Z5407 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2951 121),Z6090,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,Z4224,Z7059,Z292⟩,⟨(R u71 Z1167 71),Z4921,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5521 u93 93) u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6368,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z476,(R Z4468 u127 127),(R Z7263 u116 116),Z476⟩,⟨Z1421,(R Z5046 u127 127),Z1421,Z1421⟩,⟨(R u126 Z2391 126),(R Z5639 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6652,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4720 u117 117) u127 127),(R Z7472 u116 116),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5288 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R (R Z5785 u117 117) u127 127),Z2620,Z2620⟩,⟨Z3739,(R Z6795 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4023 u12 12) u76 76),Z6937,(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z7774 u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6162 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4289,(R Z7107 u88 88),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z4954 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u44 44),(R Z5559 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z6464,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4576 u117 117),Z7304,(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5208 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2427,(R (R Z5671 u100 100) u127 127),Z2427,Z2427⟩,⟨Z3572,Z6724,Z3572,Z3572⟩⟩,⟨⟨Z798,(R (R Z4749 u12 12) u76 76),Z7572,Z798⟩,⟨Z1735,(R Z5323 u117 117),Z1735,Z1735⟩,⟨(R Z2663 u116 116),(R Z5833 u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z6822,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R Z6980 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4862 u12 12) u76 76),Z7822,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5463 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z6232,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4367 u127 127),(R Z7150 u116 116),(R u7 Z339 7)⟩,⟨Z1322,Z4983,Z1322,Z1322⟩,⟨(R u108 Z2274 108),(R Z5587 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3413,(R (R Z6526 u88 88) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z652,Z4626,Z7363,Z652⟩,⟨Z1574,(R (R Z5231 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u104 Z2488 104),Z5712,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3615,Z6747,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4786 u12 12) u76 76),Z7622,(R u65 Z847 65)⟩,⟨Z1767,Z5350,Z1767,Z1767⟩,⟨Z2735,Z5968,Z2735,Z2735⟩,⟨Z3861,Z6849,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3983 u12 12) u76 76),Z6886,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z4808 u12 12) u76 76),(R Z7676 u116 116),(R u84 Z906 84)⟩,⟨Z1821,(R Z5381 u127 127),Z1821,Z1821⟩,⟨(R (R Z2877 u117 117) u127 127),Z6044,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z261,(R Z4119 u127 127),(R Z7034 u116 116),Z261⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z4887 u12 12) u76 76),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5505 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3209 126),Z6316,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4422 u100 100),Z7220,(R u65 Z428 65)⟩,⟨Z1374,Z5024,Z1374,Z1374⟩,⟨Z2342,Z5620,Z2342,Z2342⟩,⟨Z3469,Z6606,Z3469,Z3469⟩⟩,⟨⟨Z695,Z4686,(R Z7444 u28 28),Z695⟩,⟨(R Z1653 u88 88),(R Z5264 u117 117),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u54 Z2572 54),(R Z5748 u117 117),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3670,Z6776,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4006 u12 12) u76 76),Z6911,Z35⟩,⟨(R u84 Z952 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7738 u28 28),(R u84 Z952 84)⟩,⟨Z1902,(R Z5418 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6104,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,Z4236,Z7070,Z296⟩,⟨(R u71 Z1174 71),Z4929,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3320,(R Z6408 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z486,(R (R Z4498 u100 100) u117 117),Z7272,Z486⟩,⟨Z1427,(R Z5194 u93 93),Z1427,Z1427⟩,⟨Z2402,(R Z5648 u117 117),Z2402,Z2402⟩,⟨Z3524,(R Z6702 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4736 u12 12) u76 76),(R Z7502 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5796,Z2635,Z2635⟩,⟨Z3756,Z6806,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4027 u12 12) u76 76),(R Z6944 u116 116),(R u65 Z67 65)⟩,⟨Z1028,(R (R (R Z4847 u12 12) u76 76) u100 100),Z7784,Z1028⟩,⟨(R Z1975 u118 118),Z5438,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),Z6176,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4307,(R Z7116 u116 116),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),(R Z4962 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2220 108),(R Z5567 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨Z609,Z4590,Z7320,Z609⟩,⟨(R u126 Z1542 126),Z5212,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5678 u100 100),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3589,Z6731,Z3589,Z3589⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z7588 u28 28),(R (R Z807 u76 76) u79 79)⟩,⟨Z1746,(R Z5332 u93 93),Z1746,Z1746⟩,⟨Z2669,(R Z5848 u117 117),Z2669,Z2669⟩,⟨Z3824,(R Z6830 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4071,(R Z6985 u88 88),(R Z163 u12 12)⟩,⟨Z1079,(R (R (R Z4867 u12 12) u76 76) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5469 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6248,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4379 u93 93),(R Z7161 u116 116),(R u71 Z362 71)⟩,⟨Z1331,(R Z4987 u117 117),Z1331,Z1331⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5591 u100 100),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3424,(R Z6542 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z663,Z4642,Z7377,Z663⟩,⟨(R (R Z1600 u79 79) u93 93),Z5241,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5720,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3620,Z6752,Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z4790 u12 12) u76 76),(R Z7637 u88 88),Z864⟩,⟨Z1773,(R Z5357 u100 100),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5984,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3866,Z6855,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3988 u12 12) u76 76),(R Z6890 u88 88),(R u65 Z23 65)⟩,⟨Z915,(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R (R Z7695 u28 28) u88 88) u116 116),Z915⟩,⟨(R (R Z1839 u40 40) u44 44),Z5391,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2940 57),Z6054,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R Z4199 u93 93),(R Z7043 u28 28),Z269⟩,⟨(R u7 Z1137 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z5511 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6342 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4443,Z7232,Z440⟩,⟨Z1381,Z5031,Z1381,Z1381⟩,⟨Z2347,Z5630,Z2347,Z2347⟩,⟨Z3489,(R Z6622 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z702,(R Z4692 u127 127),(R Z7452 u28 28),Z702⟩,⟨(R Z1657 u88 88),Z5271,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2584 u58 58),Z5756,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3713,(R Z6783 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4012 u12 12) u76 76),(R Z6922 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R (R Z4830 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R u84 Z998 84)⟩,⟨(R Z1921 u117 117),(R Z5423 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),Z6120,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4251 u127 127),Z7076,(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R Z4940 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2177 108),(R Z5537 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3325,Z6426,Z3325,Z3325⟩⟩,⟨⟨(R Z490 u76 76),Z4531,(R Z7281 u116 116),(R Z490 u76 76)⟩,⟨(R u84 Z1435 84),Z5198,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2409,(R Z5658 u100 100),Z2409,Z2409⟩,⟨Z3547,Z6714,Z3547,Z3547⟩⟩,⟨⟨Z772,(R (R Z4740 u12 12) u76 76),(R Z7522 u28 28),Z772⟩,⟨Z1706,(R Z5303 u117 117),Z1706,Z1706⟩,⟨Z2655,(R Z5807 u117 117),Z2655,Z2655⟩,⟨Z3760,Z6811,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4035 u12 12) u76 76) u117 117),Z6959,(R u65 Z71 65)⟩,⟨Z1041,(R (R Z4853 u12 12) u76 76),Z7797,Z1041⟩,⟨(R u7 Z1993 7),(R Z5444 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z6192 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R (R Z7126 u88 88) u116 116),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z4971 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2224 108),(R Z5575 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3378,(R Z6500 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4602,(R Z7332 u88 88),Z621⟩,⟨(R Z1547 u93 93),(R Z5218 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2454,(R (R Z5689 u100 100) u117 117),Z2454,Z2454⟩,⟨Z3595,Z6736,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4775 u12 12) u76 76),Z7602,(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5339 u93 93) u127 127),Z1758,Z1758⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z5859 u117 117) u127 127),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3835,(R (R Z6837 u88 88) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4089,(R Z6995 u28 28),(R u84 Z179 84)⟩,⟨Z1088,(R (R Z4871 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5476,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u108 Z3107 108),Z6264,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4391 u93 93),Z7176,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1339,(R Z4995 u100 100),Z1339,Z1339⟩,⟨Z2295,Z5600,Z2295,Z2295⟩,⟨Z3430,(R (R Z6562 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z679,Z4650,(R Z7409 u116 116),Z679⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5249 u100 100),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2507,Z5726,Z2507,Z2507⟩,⟨Z3645,Z6757,Z3645,Z3645⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4794 u12 12) u76 76),(R Z7645 u28 28),(R Z885 u20 20)⟩,⟨Z1787,Z5364,Z1787,Z1787⟩,⟨(R (R u54 Z2795 54) u56 56),Z5998,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3881,(R Z6861 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35225 ok35225)
