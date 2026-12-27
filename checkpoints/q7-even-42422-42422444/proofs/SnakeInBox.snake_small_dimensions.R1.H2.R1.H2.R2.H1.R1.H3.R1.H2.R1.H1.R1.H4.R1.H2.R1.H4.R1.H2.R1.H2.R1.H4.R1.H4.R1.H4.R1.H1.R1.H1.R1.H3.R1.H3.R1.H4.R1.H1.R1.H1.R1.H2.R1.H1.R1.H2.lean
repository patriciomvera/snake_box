import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23344 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864790090541957172) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 1130484879457419272) (lf 58827831894059) (lf 58827831894059)) (node (lf 7181475939) (lf 855785095008075808) (lf 7181475939) (lf 7181475939)) (lf 131950455947288)) (node (node (lf 1400971) (lf 100064014549046) (lf 1400971) (lf 1400971)) (node (lf 103915996995749) (lf 138001058578458) (lf 103915996995749) (lf 103915996995749)) (lf 131957436039342) (lf 131950724382810)) (node (node (lf 10182728842672787832836) (lf 131949851967546) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691389089) (lf 1130534361105285182) (lf 106115691389089) (lf 106115691389089)) (lf 3350935) (lf 8412490002516081475612)) (node (node (lf 6375596055) (lf 131948912394312) (lf 6375596055) (lf 6375596055)) (node (lf 6375989323) (lf 8191237149027105013768) (lf 6375989323) (lf 6375989323)) (lf 3408193) (lf 8855247897879028072492))) (node (node (node (lf 1335431) (lf 98963160662068) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1130484879725854732) (lf 95119232770189) (lf 95119232770189)) (node (lf 129757741613220) (lf 114354578571312) (lf 129757741613220) (lf 129757741613220)) (lf 1035922481624170540)) (node (node (lf 385041) (lf 100063612059702) (lf 385041) (lf 385041)) (node (lf 105015777091751) (lf 1130517866417356832) (lf 105015777091751) (lf 105015777091751)) (lf 974899) (lf 1035922479140667416)) (node (node (lf 84023517546408279781031942) (lf 105561170034752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (lf 3293455) (lf 85766739279900)) (node (node (lf 2885984291) (lf 1080990361923141708) (lf 2885984291) (lf 2885984291)) (node (lf 16174948559) (lf 7010528436916257636364) (lf 16174948559) (lf 16174948559)) (lf 3178845) (lf 864785693569187884))) (node (node (node (lf 2483200005) (lf 1080962874669400116) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1130488178797658132) (lf 7449600047) (lf 7449600047)) (node (lf 6913040457) (lf 936856480001867844) (lf 6913040457) (lf 6913040457)) (lf 126450682773515)) (node (node (lf 1187857) (lf 5771952186) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 137999849930790) (lf 34638576115755) (lf 34638576115755)) (lf 8121147479) (lf 105557948629016)) (node (node (lf 85232590957989897477251082) (lf 105561572851776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 40136939708425) (lf 828744803935240200) (lf 40136939708425) (lf 40136939708425)) (lf 3162407) (lf 85767678918684)) (node (node (lf 15369281699) (lf 1080989262411497562) (lf 15369281699) (lf 15369281699)) (node (lf 65427317907479) (lf 828750302298767380) (lf 65427317907479) (lf 65427317907479)) (lf 3342703) (lf 1080958476085805100))) (node (node (node (lf 1122439) (lf 8855301946572114755638) (lf 1122439) (lf 1122439)) (node (lf 11216124835161333678096) (lf 1130494776001740822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1957999) (lf 126450682888199)) (node (node (lf 14027071633) (lf 131948912263226) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 16844898352) (lf 69823350956087) (lf 69823350956087)) (lf 69826975096895) (lf 8053800984)) (node (node (lf 88521223348365) (lf 131948912230472) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 747672309632122888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3391797) (lf 85769960767516)) (node (node (lf 15503646887) (lf 1080989262411546724) (lf 15503646887) (lf 15503646887)) (node (lf 69825364451359) (lf 828755799991205910) (lf 69825364451359) (lf 69825364451359)) (lf 3416479) (lf 1080958476622889004)))) (node (node (node (node (lf 548875) (lf 864790092555223092) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1130493675550572552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15369789603) (lf 999887084515278880) (lf 15369789603) (lf 15369789603)) (lf 9060728856)) (node (node (lf 42333143932933) (lf 1080963973643976758) (lf 42333143932933) (lf 42333143932933)) (node (lf 103916265447573) (lf 1130514567479771162) (lf 103916265447573) (lf 103916265447573)) (lf 7584210993) (lf 1080990361923141643)) (node (node (lf 99516339626117) (lf 105559156654144) (lf 99516339626117) (lf 99516339626117)) (node (lf 9445602264933595545760) (lf 138002668585030) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 3383707) (lf 810733700873879580)) (node (node (lf 35736342732825) (lf 131949851967560) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449862223) (lf 1071931485487415304) (lf 7449862223) (lf 7449862223)) (lf 3162439) (lf 8412535047308448284716))) (node (node (node (lf 1335443) (lf 1080962874132316212) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 1130493675819008012) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6912794663) (lf 999903583229689918) (lf 6912794663) (lf 6912794663)) (lf 94567329153068)) (node (node (lf 647215) (lf 100064014827574) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 1130496975964553252) (lf 105015642742935) (lf 105015642742935)) (lf 2023635) (lf 1080962874132037656)) (node (node (lf 18143619768341) (lf 105561170067520) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 5682263782215928414216) (lf 15369543813) (lf 15369543813)) (lf 3162391) (lf 1035913683047759900)) (node (node (lf 11476967587) (lf 131949851967564) (lf 11476967587) (lf 11476967587)) (node (lf 6107619411) (lf 882806691430170636) (lf 6107619411) (lf 6107619411)) (lf 3514795) (lf 1026915279751938092))) (node (node (node (lf 13221568645) (lf 100060390441014) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1130496974890811412) (lf 12819226791) (lf 12819226791)) (lf 8121098341) (lf 9329000506)) (node (node (lf 5435957261) (lf 131948912115770) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814563866) (lf 1130534359494672422) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8523800631) (lf 6040387608)) (node (node (lf 10403070090) (lf 5771984968) (lf 10403070090) (lf 10403070090)) (node (lf 5436416069) (lf 8191029983444245594120) (lf 5436416069) (lf 5436416069)) (lf 3309863) (lf 85769021095964)) (node (node (lf 15369412773) (lf 126451891093594) (lf 15369412773) (lf 15369412773)) (node (lf 6376087627) (lf 7674566191972782178324) (lf 6376087627) (lf 6376087627)) (lf 3424627) (lf 94566053789740))) (node (node (node (lf 9739988966106397196292) (lf 100061598515254) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 1130507970141470742) (lf 3959857203) (lf 3959857203)) (lf 69826572574823) (lf 9328869452)) (node (node (lf 1812127763) (lf 125351439925306) (lf 1812127763) (lf 1812127763)) (node (lf 96111964126363120197550110) (lf 138004682096688) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1720444884563509310) (lf 125352782102552)) (node (node (lf 846764701413228692) (lf 126450683035720) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 113263322349706) (lf 74771488702472) (lf 113263322349706) (lf 113263322349706)) (lf 3408183) (lf 1026906485001322524)) (node (node (lf 11208532105) (lf 1080989263351119972) (lf 11208532105) (lf 11208532105)) (node (lf 105785658223678075989245982) (lf 936849887629803542) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3441023) (lf 8412535051706494795828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798449204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 138001058430984) (lf 95669055742090) (lf 95669055742090)) (node (lf 6778806309) (lf 7231979450987862016036) (lf 6778806309) (lf 6778806309)) (lf 1035913683047514123)) (node (node (lf 81000834017446539126980612) (lf 1026920777712959542) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828761849185206420) (lf 1130493677161185312) (lf 828761849185206420) (lf 828761849185206420)) (lf 141303419363537) (lf 9060728938)) (node (node (lf 810733704834072708) (lf 105561169920064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 1130525565817438282) (lf 1597507) (lf 1597507)) (lf 3293449) (lf 8855247889082935050268)) (node (node (lf 10625612834976808796176) (lf 126450683035724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14966972619) (lf 828744804203675660) (lf 14966972619) (lf 14966972619)) (lf 3293511) (lf 864785690750566444))) (node (node (node (lf 1089541) (lf 8486529193584326639668) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 138001058463756) (lf 3288719399) (lf 3288719399)) (node (lf 135255904018658) (lf 114361557975110) (lf 135255904018658) (lf 135255904018658)) (lf 1035927976698888203)) (node (node (lf 1433745) (lf 105559156588602) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1130514568150859812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056371) (lf 100064014286872)) (node (node (lf 1261025489527685140) (lf 8855464081656258527296) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 56630151028807) (lf 7010429355525432049672) (lf 56630151028807) (lf 56630151028807)) (lf 3326231) (lf 864776895194464284)) (node (node (lf 12013887651) (lf 8456454230) (lf 12013887651) (lf 12013887651)) (node (lf 1728709) (lf 7231979437793722482700) (lf 1728709) (lf 1728709)) (lf 3359083) (lf 94566053642284))) (node (node (node (lf 11074183301) (lf 100062672142390) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 137998641971220) (lf 35737416622125) (lf 35737416622125)) (lf 61030076604459) (lf 1035933474257109003)) (node (node (lf 3288604689) (lf 126450682921018) (lf 3288604689) (lf 3288604689)) (node (lf 12953559197) (lf 1130511270018580522) (lf 12953559197) (lf 12953559197)) (lf 25233924214) (lf 131948912115736)) (node (node (lf 2214830107) (lf 7114162248) (lf 2214830107) (lf 2214830107)) (node (lf 12101424440460528091144) (lf 6125039683181291503624) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 3244331) (lf 1026906483658948636)) (node (node (lf 1368103) (lf 8456585306) (lf 1368103) (lf 1368103)) (node (lf 52232909840411) (lf 101165002440724) (lf 52232909840411) (lf 52232909840411)) (lf 3408249) (lf 1026915281094344748))) (node (node (node (lf 9731907717) (lf 100063611781174) (lf 9731907717) (lf 9731907717)) (node (lf 12282405043) (lf 1130517865746268182) (lf 12282405043) (lf 12282405043)) (lf 69826438324271) (lf 8053686283)) (node (node (lf 12013723795) (lf 126450951569466) (lf 12013723795) (lf 12013723795)) (node (lf 12886466734) (lf 138002669437008) (lf 12886466734) (lf 12886466734)) (lf 3187075) (lf 131948912394264)) (node (node (lf 2214846491) (lf 125351439925320) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 936849886690279432) (lf 42336231399437) (lf 42336231399437)) (lf 3359035) (lf 1035913684256079900)) (node (node (lf 12349391012) (lf 126452293779558) (lf 12349391012) (lf 12349391012)) (node (lf 1826977) (lf 999881586957139990) (lf 1826977) (lf 1826977)) (lf 100064618266635) (lf 98960878813236)))) (node (node (node (node (lf 1335429) (lf 98964100153396) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1130514566271811592) (lf 26941055131685) (lf 26941055131685)) (node (lf 129757741859012) (lf 7231979454286396899370) (lf 129757741859012) (lf 129757741859012)) (lf 94561892663303)) (node (node (lf 774698310208405636) (lf 8855473083357955145782) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 138001058627616) (lf 34638307581975) (lf 34638307581975)) (lf 1153054011731837136) (lf 9329164408)) (node (node (lf 47830836387863) (lf 1035933474257207360) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235326147) (lf 1130534363252768862) (lf 15235326147) (lf 15235326147)) (lf 3162383) (lf 8412535038512355262492)) (node (node (lf 12953329809) (lf 1080989262411497548) (lf 12953329809) (lf 12953329809)) (node (lf 1712209) (lf 693631313126834188) (lf 1712209) (lf 1712209)) (lf 3195211) (lf 94565114003500))) (node (node (node (lf 4630585349) (lf 8855473082258443518004) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1130517865075179532) (lf 4228243499) (lf 4228243499)) (node (lf 135255904018598) (lf 7674728344649111994430) (lf 135255904018598) (lf 135255904018598)) (lf 9328754746)) (node (node (lf 1433735) (lf 1080969471201902650) (lf 1433735) (lf 1433735)) (node (lf 12416639157) (lf 137999849750566) (lf 12416639157) (lf 12416639157)) (lf 1126035161941164210) (lf 126450682773528)) (node (node (lf 50031738724379) (lf 8855473088855513284672) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 8191020976244990836744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3293467) (lf 8486367050803601473564)) (node (node (lf 55528894275619) (lf 126452293746774) (lf 55528894275619) (lf 55528894275619)) (node (lf 52232641470535) (lf 675621312663830548) (lf 52232641470535) (lf 52232641470535)) (lf 3162479) (lf 1026915279751970860))) (node (node (node (lf 73735) (lf 864791189114060854) (lf 73735) (lf 73735)) (node (lf 62126769446929) (lf 1130534358286712852) (lf 62126769446929) (lf 62126769446929)) (lf 16175177957) (lf 9060319304)) (node (node (lf 10805715085) (lf 6040502330) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 1130525563669954602) (lf 1564735) (lf 1564735)) (lf 2105581) (lf 126450682920984)) (node (node (lf 88521223397517) (lf 6040502344) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829174300739) (lf 720650711867850760) (lf 58829174300739) (lf 58829174300739)) (lf 3244337) (lf 1080949679992782876)) (node (node (lf 88859811120685952352403462) (lf 1035953265735155812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 191321063653404) (lf 7231844335302459260950) (lf 191321063653404) (lf 191321063653404)) (lf 3506553) (lf 1035922480349102124))) (node (node (node (lf 352267) (lf 1035927976699068470) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1130493676758532122) (lf 12282388627) (lf 12282388627)) (lf 132507192058063) (lf 126452897726550)) (node (node (lf 29138736029715) (lf 131948912394298) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738356162593) (lf 138001460543550) (lf 35738356162593) (lf 35738356162593)) (lf 3252619) (lf 8456699928)) (node (node (lf 2080595991) (lf 126450951569480) (lf 2080595991) (lf 2080595991)) (node (lf 5436465223) (lf 7674701293364533772296) (lf 5436465223) (lf 5436465223)) (lf 3522875) (lf 1080949680932519964)) (node (node (lf 12349374600) (lf 131949449314410) (lf 12349374600) (lf 12349374600)) (node (lf 2105505) (lf 738675004505620506) (lf 2105505) (lf 2105505)) (lf 9060319256) (lf 1080962874132086836))))) (node (node (node (node (node (lf 286725) (lf 8412580087702768582708) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 1130485978969063432) (lf 58827831861283) (lf 58827831861283)) (node (lf 7181492323) (lf 882806692772347936) (lf 7181492323) (lf 7181492323)) (lf 8053260295)) (node (node (lf 1663115) (lf 1026920777310224438) (lf 1663115) (lf 1663115)) (node (lf 103915996995733) (lf 1130507970409906202) (lf 103915996995733) (lf 103915996995733)) (lf 131407076245678) (lf 8053800971)) (node (node (lf 99516339626131) (lf 8456699962) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115557171361) (lf 1130525565414785092) (lf 106115557171361) (lf 106115557171361)) (lf 3416479) (lf 8486276978811053899804)) (node (node (lf 6375858207) (lf 8053932104) (lf 6375858207) (lf 6375858207)) (node (lf 7449731147) (lf 909801896486158344) (lf 7449731147) (lf 7449731147)) (lf 3440961) (lf 810742499382820908))) (node (node (node (lf 1597575) (lf 1080962874132234292) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 1130485979237498892) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1892455) (lf 882809992917844030) (lf 1892455) (lf 1892455)) (lf 94567328989228)) (node (node (lf 253963) (lf 100064014712886) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 1130525562998865952) (lf 105015777091735) (lf 105015777091735)) (lf 1666396739890462770) (lf 94566053412888)) (node (node (lf 100065692762246) (lf 1026926274868363328) (lf 100065692762246) (lf 100065692762246)) (node (lf 42336097181763) (lf 7231754255613330292744) (lf 42336097181763) (lf 42336097181763)) (lf 3326223) (lf 85767007715356)) (node (node (lf 2886000675) (lf 126451891093580) (lf 2886000675) (lf 2886000675)) (node (lf 16174948497) (lf 7231889365801174908940) (lf 16174948497) (lf 16174948497)) (lf 3211615) (lf 864785694508711980))) (node (node (node (lf 9463472261) (lf 1080962875072053300) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 1130491477332590612) (lf 11745452199) (lf 11745452199)) (node (lf 8121098343) (lf 999906875724578884) (lf 8121098343) (lf 8121098343)) (lf 7114014727)) (node (node (lf 1140957193) (lf 6040387642) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1130514568285077542) (lf 34638576050203) (lf 34638576050203)) (lf 8121147447) (lf 105561169854488)) (node (node (lf 85232590957989897410068490) (lf 1080969471739166784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436416071) (lf 7231799291609604079624) (lf 5436416071) (lf 5436416071)) (lf 3211559) (lf 85767947354140)) (node (node (lf 12148121765) (lf 125352379449434) (lf 12148121765) (lf 12148121765)) (node (lf 65426780905495) (lf 7010483405318030360596) (lf 65426780905495) (lf 65426780905495)) (lf 3482023) (lf 1026915279752085548))) (node (node (node (lf 1237127) (lf 864791192066850870) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333661712) (lf 1130496975025029142) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 62129856929895) (lf 131948912115719)) (node (node (lf 1204243) (lf 8053801018) (lf 1204243) (lf 1204243)) (node (lf 34638576148511) (lf 138002265882672) (lf 34638576148511) (lf 34638576148511)) (lf 69826438225983) (lf 8456454168)) (node (node (lf 103914654638221) (lf 8053768264) (lf 103914654638221) (lf 103914654638221)) (node (lf 113263322349706) (lf 7674593206973476683784) (lf 113263322349706) (lf 113263322349706)) (lf 3424565) (lf 8486529180390187106332)) (node (node (lf 127005875298467) (lf 125352379498596) (lf 127005875298467) (lf 127005875298467)) (node (lf 69825364418639) (lf 855785094336987158) (lf 69825364418639) (lf 69825364418639)) (lf 3359103) (lf 1080958477025542188)))) (node (node (node (node (lf 286739) (lf 98961147363380) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1130494775062216712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15504007363) (lf 7453250307880231714852) (lf 15504007363) (lf 15504007363)) (lf 819740903148535836)) (node (node (lf 42334217805837) (lf 100063611928630) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 1130517866014703642) (lf 103915996881045) (lf 103915996881045)) (lf 62129856716849) (lf 126451891093515)) (node (node (lf 10537312389) (lf 1026926274868215872) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231151776) (lf 138003608223814) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 3178761) (lf 8412526031313100505116)) (node (node (lf 35736342700049) (lf 8456699976) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027448523) (lf 8191291192222633558024) (lf 14027448523) (lf 14027448523)) (lf 3211591) (lf 819749697295401004))) (node (node (node (lf 1597587) (lf 98964100268084) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 1130494775330652172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61029808136231) (lf 1071961177267748926) (lf 61029808136231) (lf 61029808136231)) (lf 98965375254580)) (node (node (lf 81605370723245044590002182) (lf 105557948629050) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 137999715532836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2023603) (lf 100059450884120)) (node (node (lf 13745439023113) (lf 105561572720704) (lf 13745439023113) (lf 13745439023113)) (node (lf 125357547602052) (lf 6124985639985762959368) (lf 125357547602052) (lf 125357547602052)) (lf 3227927) (lf 85769020981276)) (node (node (lf 12013838499) (lf 8456699980) (lf 12013838499) (lf 12013838499)) (node (lf 5839151171) (lf 101164465569804) (lf 5839151171) (lf 5839151171)) (lf 3375461) (lf 1035922479140896812))) (node (node (node (lf 10000375941) (lf 100060658876470) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 137998641790996) (lf 16040452263) (lf 16040452263)) (lf 7584129097) (lf 9329115194)) (node (node (lf 2214731785) (lf 8053653562) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 138000118186026) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7986798679) (lf 125351037042712)) (node (node (lf 1286173) (lf 6040420424) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 5903651732698609958920) (lf 44535120437257) (lf 44535120437257)) (lf 3326247) (lf 1080949679992668188)) (node (node (lf 15369281669) (lf 126452293746778) (lf 15369281669) (lf 15369281669)) (node (lf 6376087579) (lf 747678906701889556) (lf 6376087579) (lf 6376087579)) (lf 3539315) (lf 94566456442924))) (node (node (node (lf 79791760533807327459983364) (lf 1026920777310076982) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 1130511268676403222) (lf 3959873587) (lf 3959873587)) (lf 69826572574799) (lf 125353654517836)) (node (node (lf 10134659219) (lf 1080989262411497530) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372719) (lf 138001461477438) (lf 106115691372719) (lf 106115691372719)) (lf 2105585) (lf 126450951569432)) (node (node (lf 846764701413228684) (lf 131948912263240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535388921925) (lf 855785093397463048) (lf 44535388921925) (lf 44535388921925)) (lf 3424567) (lf 1026906485403975708)) (node (node (lf 12416508041) (lf 125352782266468) (lf 12416508041) (lf 12416508041)) (node (lf 1827022) (lf 999900282413105174) (lf 1827022) (lf 1827022)) (lf 3473791) (lf 819754095341912116)))) (node (node (node (node (lf 1106053) (lf 1035926877187407924) (lf 1106053) (lf 1106053)) (node (lf 94569476931722) (lf 1130507969201946632) (lf 94569476931722) (lf 94569476931722)) (node (lf 6778560549) (lf 101166210400294) (lf 6778560549) (lf 6778560549)) (lf 85769960259591)) (node (node (lf 95118293082253) (lf 8855464076158700388406) (lf 95118293082253) (lf 95118293082253)) (node (lf 846776247694688404) (lf 1130494776672829472) (lf 846776247694688404) (lf 846776247694688404)) (lf 1153054011731837136) (lf 8456585227)) (node (node (lf 1237015) (lf 105561572573248) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1130534361910591562) (lf 4765294659) (lf 4765294659)) (lf 3178765) (lf 819740898920677404)) (node (node (lf 106113677893777) (lf 8053801036) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040714443) (lf 6051225687487578062860) (lf 16040714443) (lf 16040714443)) (lf 3342663) (lf 94563100737580))) (node (node (node (lf 872488965) (lf 1026919678201331764) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1130507969470382092) (lf 4228259887) (lf 4228259887)) (node (lf 1108016365720846502) (lf 122058139484230) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618692662)) (node (node (lf 1695889) (lf 1026926274868150330) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1130517866685792292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859795) (lf 105557411708952)) (node (node (lf 1261025489527685128) (lf 1026926276210622528) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 56630687899719) (lf 7231790284410349322248) (lf 56630687899719) (lf 56630687899719)) (lf 3375385) (lf 864776895462899740)) (node (node (lf 15235113123) (lf 1080989262411497558) (lf 15235113123) (lf 15235113123)) (node (lf 1728661) (lf 7453367388276404027404) (lf 1728661) (lf 1728661)) (lf 3391851) (lf 94566456295468))) (node (node (node (lf 13221666949) (lf 1080963973643714614) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 1130514567077117972) (lf 35737416605713) (lf 35737416605713)) (lf 1630363545429098570) (lf 105560230330379)) (node (node (lf 5436088337) (lf 7114162234) (lf 5436088337) (lf 5436088337)) (node (lf 12685058221) (lf 138000118366250) (lf 12685058221) (lf 12685058221)) (lf 2105595) (lf 8053653528)) (node (node (lf 15944730714125) (lf 131948912148552) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 828750301493461000) (lf 50033081294923) (lf 50033081294923)) (lf 3309867) (lf 1035913683047907356)) (node (node (lf 10846928735012479320070) (lf 131949449314394) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 745549) (lf 936830091722801172) (lf 745549) (lf 745549)) (lf 3424633) (lf 1026915281496997932))) (node (node (node (lf 79174032212100) (lf 100064014434358) (lf 79174032212100) (lf 79174032212100)) (node (lf 12148170915) (lf 1130525562327777302) (lf 12148170915) (lf 12148170915)) (lf 69826438291535) (lf 9329115212)) (node (node (lf 12013756563) (lf 1080990361923141690) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550638) (lf 138003608961118) (lf 105565935550638) (lf 105565935550638)) (lf 3195139) (lf 8053932056)) (node (node (lf 2214846487) (lf 1080989262411497544) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 999900281473581064) (lf 44535388872717) (lf 44535388872717)) (lf 3391803) (lf 1035913684658733084)) (node (node (lf 11141415048) (lf 1080990362460094566) (lf 11141415048) (lf 11141415048)) (node (lf 14966988961) (lf 7010483408616565243930) (lf 14966988961) (lf 14966988961)) (lf 9060401163) (lf 98961147248692)))) (node (node (node (node (lf 1597573) (lf 98964502806580) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 1130517864806744072) (lf 26941055131661) (lf 26941055131661)) (node (lf 129757741858980) (lf 8781505956480817807402) (lf 129757741858980) (lf 129757741858980)) (lf 94567328596012)) (node (node (lf 774704907479523466) (lf 1035927977907241014) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512784544503578662) (lf 1130507970812559392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140753663541456) (lf 85766739034136)) (node (node (lf 47832447000599) (lf 105561169952832) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 5534653800828964536328) (lf 14161633475) (lf 14161633475)) (lf 3211535) (lf 8486322014807327686684)) (node (node (lf 105563922071696) (lf 125352379449420) (lf 105563922071696) (lf 105563922071696)) (node (lf 62127843418185) (lf 7010483400919983849484) (lf 62127843418185) (lf 62127843418185)) (lf 3178833) (lf 94566053527596))) (node (node (node (lf 1409392645) (lf 1080962874132480052) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1130525561656688652) (lf 7449468971) (lf 7449468971)) (node (lf 1108016365720846502) (lf 936853181466984510) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 6040272903)) (node (node (lf 1695879) (lf 105561169854522) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 138001058676774) (lf 12953526455) (lf 12953526455)) (lf 2023543) (lf 7114014744)) (node (node (lf 50031738740763) (lf 1035933475465379904) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 5903633718300100444168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3178785) (lf 864776897476165660)) (node (node (lf 55528894341157) (lf 131948912394326) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232641470487) (lf 7674521155976508391444) (lf 52232641470487) (lf 52232641470487)) (lf 3244399) (lf 1035922479140929580))) (node (node (node (lf 188423) (lf 864791190053584950) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1130488178931875862) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16175177901) (lf 9328754760)) (node (node (lf 14026940557) (lf 131948912230458) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 1130534359763107882) (lf 35738356244535) (lf 35738356244535)) (lf 2105533) (lf 131948912148504)) (node (node (lf 103914654638235) (lf 125351037157448) (lf 103914654638235) (lf 103914654638235)) (node (lf 58829979639883) (lf 7674566185375712411656) (lf 58829979639883) (lf 58829979639883)) (lf 3260721) (lf 85769960734748)) (node (node (lf 15503515811) (lf 8855473108646722584676) (lf 15503515811) (lf 15503515811)) (node (lf 1826911) (lf 720658408449245206) (lf 1826911) (lf 1826911)) (lf 3539321) (lf 1035922480751755308))) (node (node (node (lf 614411) (lf 1080963973643862070) (lf 614411) (lf 614411)) (node (lf 169328347856932) (lf 1130494776270176282) (lf 169328347856932) (lf 169328347856932)) (lf 132507192058031) (lf 126450683002891)) (node (node (lf 29139004497941) (lf 8053932090) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 1130514569895690302) (lf 175926223028272) (lf 175926223028272)) (lf 3285391) (lf 774704902646890524)) (node (node (lf 4228112411) (lf 1080990361923141704) (lf 4228112411) (lf 4228112411)) (node (lf 6376005711) (lf 882780298453483528) (lf 6376005711) (lf 6376005711)) (lf 3244351) (lf 85770363666460)) (node (node (lf 1400875) (lf 8456700010) (lf 1400875) (lf 1400875)) (node (lf 17248690337) (lf 936833390257684506) (lf 17248690337) (lf 17248690337)) (lf 9060401176) (lf 98964100038708))))) (node (node (node (node (node (lf 548869) (lf 864790091615698996) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1130488177992351752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15504023779) (lf 999900283084193824) (lf 15504023779) (lf 15504023779)) (lf 9060679704)) (node (node (lf 1155085) (lf 1035927976699183158) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1130511268944838682) (lf 99517816152213) (lf 99517816152213)) (lf 1974385) (lf 9329115226)) (node (node (lf 10537312403) (lf 105558217130048) (lf 10537312403) (lf 10537312403)) (node (lf 869299194305118368) (lf 1130534361507938372) (lf 869299194305118368) (lf 869299194305118368)) (lf 3514795) (lf 774704905868115996)) (node (node (lf 1318945) (lf 8456585288) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 936823494653034504) (lf 6375989319) (lf 6375989319)) (lf 3522881) (lf 819749695013699628))) (node (node (node (lf 1335435) (lf 98964100186164) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 1130488178260787212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449927751) (lf 104465953243198) (lf 7449927751) (lf 7449927751)) (lf 94567329103916)) (node (node (lf 253959) (lf 1080963974181027894) (lf 253959) (lf 253959)) (node (lf 101717107859607) (lf 1130534359092019232) (lf 101717107859607) (lf 101717107859607)) (lf 2056439) (lf 98960878764056)) (node (node (lf 10134634630) (lf 105560230543424) (lf 10134634630) (lf 10134634630)) (node (lf 55530505183301) (lf 630578719320277000) (lf 55530505183301) (lf 55530505183301)) (lf 3178773) (lf 85767947239452)) (node (node (lf 6644097059) (lf 8053932108) (lf 6644097059) (lf 6644097059)) (node (lf 131955422773392) (lf 7453250294686092181516) (lf 131955422773392) (lf 131955422773392)) (lf 3277151) (lf 94563100852268))) (node (node (node (lf 10000343173) (lf 98964503199796) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 1130493676355878932) (lf 12819226795) (lf 12819226795)) (node (lf 7584145481) (lf 999913472794427462) (lf 7584145481) (lf 7584145481)) (lf 9060565050)) (node (node (lf 2214731789) (lf 125351037042746) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629418) (lf 1130517866820010022) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8523800679) (lf 105561572507672)) (node (node (lf 10470252682) (lf 1080969472141819968) (lf 10470252682) (lf 10470252682)) (node (lf 44535120453641) (lf 675614715594063880) (lf 44535120453641) (lf 44535120453641)) (lf 3227943) (lf 1026906483658915868)) (node (node (lf 15369347237) (lf 126450951569498) (lf 15369347237) (lf 15369347237)) (node (lf 12618104422856248672326) (lf 7231844334202947633172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359091) (lf 1035922479141044268))) (node (node (node (lf 1368199) (lf 100060658991158) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 137998776008726) (lf 1466419) (lf 1466419)) (lf 69826572574827) (lf 131948912115723)) (node (node (lf 1543675923) (lf 8456454202) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 138002668585008) (lf 69823216705591) (lf 69823216705591)) (lf 1720444884563640414) (lf 1080989262411497496)) (node (node (lf 103914386137229) (lf 8456421448) (lf 103914386137229) (lf 103914386137229)) (node (lf 13826089098) (lf 7231889363602151653384) (lf 13826089098) (lf 13826089098)) (lf 3522869) (lf 1026906484061798428)) (node (node (lf 8486322024707295297670) (lf 125352782151780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12913148743045081579550) (lf 882806692101259286) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3383707) (lf 94566456688684)))) (node (node (node (node (lf 548883) (lf 98961818452020) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 1130496974085505032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15504007331) (lf 909817289648767012) (lf 15504007331) (lf 15504007331)) (lf 85771235721244)) (node (node (lf 80999653353768227677749252) (lf 100064014581814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846777897163571364) (lf 1130525562596212762) (lf 846777897163571364) (lf 846777897163571364)) (lf 7583965233) (lf 126452293746699)) (node (node (lf 12147990677) (lf 1035933474257174592) (lf 12147990677) (lf 12147990677)) (node (lf 1153027620231119008) (lf 138004682096710) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 3211529) (lf 8486313007608072929308)) (node (node (lf 87045020344130017658339344) (lf 8053768268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14966989007) (lf 7010429357724455305228) (lf 14966989007) (lf 14966989007)) (lf 3227975) (lf 8855256905078282829868))) (node (node (node (lf 1597603) (lf 98964100300852) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1130496974353940492) (lf 1433647) (lf 1433647)) (node (lf 131407143526567) (lf 909834889216999492) (lf 131407143526567) (lf 131407143526567)) (lf 98965375369268)) (node (node (lf 1187979) (lf 105558217064506) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 138001058660388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056419) (lf 864791188308672536)) (node (node (lf 18143619768329) (lf 8486529200181396406336) (lf 18143619768329) (lf 18143619768329)) (node (lf 47833655337027) (lf 6272559592575707807752) (lf 47833655337027) (lf 47833655337027)) (lf 3277079) (lf 1080949679992553500)) (node (node (lf 15235063971) (lf 7114276950) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 909828289194442764) (lf 1728707) (lf 1728707)) (lf 3424613) (lf 94565114118188))) (node (node (node (lf 11074117765) (lf 100061598400566) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 138001058529300) (lf 16040583343) (lf 16040583343)) (lf 8121000009) (lf 105559156588551)) (node (node (lf 3288473609) (lf 8456306746) (lf 3288473609) (lf 3288473609)) (node (lf 12953559221) (lf 138001058709546) (lf 12953559221) (lf 12953559221)) (lf 7986667575) (lf 126450682888216)) (node (node (lf 18143888236565) (lf 125351037075528) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899512329) (lf 7231817306008113594376) (lf 4899512329) (lf 4899512329)) (lf 3162411) (lf 85769960620060)) (node (node (lf 125906229436549) (lf 131948912394330) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107521051) (lf 765693305211404308) (lf 6107521051) (lf 6107521051)) (lf 3252619) (lf 8486529189186280128556))) (node (node (node (lf 9740205138888510980100) (lf 100062672257078) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 137998776188950) (lf 3691405347) (lf 3691405347)) (lf 69826438324327) (lf 126450682920971)) (node (node (lf 10403094675) (lf 125352379449402) (lf 10403094675) (lf 10403094675)) (node (lf 105565935550638) (lf 16845832262) (lf 105565935550638) (lf 105565935550638)) (lf 17248952513) (lf 1080990361923141656)) (node (node (lf 846763051944411276) (lf 8053801032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436448843) (lf 882806691161735176) (lf 5436448843) (lf 5436448843)) (lf 3506487) (lf 1035913683316555804)) (node (node (lf 12416491657) (lf 1080990361923174502) (lf 12416491657) (lf 12416491657)) (node (lf 1827025) (lf 882787995034877974) (lf 1827025) (lf 1827025)) (lf 3506559) (lf 8855256909476329340980)))) (node (node (node (node (lf 1138821) (lf 98963160629300) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 1130511267736879112) (lf 95668988559498) (lf 95668988559498)) (node (lf 1603336999258325028) (lf 936839987327451174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85769960259595)) (node (node (lf 6346382602072256233604) (lf 1026920779055136822) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846777897163456660) (lf 1130496975696117792) (lf 846777897163456660) (lf 846777897163456660)) (lf 140753663541484) (lf 9329164394)) (node (node (lf 30238247673875) (lf 105559156686912) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033746499) (lf 1130525566220091472) (lf 5033746499) (lf 5033746499)) (lf 3195149) (lf 819740899189112860)) (node (node (lf 10805813393) (lf 8456454220) (lf 10805813393) (lf 10805813393)) (node (lf 16040845519) (lf 6272586616372495335436) (lf 16040845519) (lf 16040845519)) (lf 3375433) (lf 94564040261676))) (node (node (node (lf 1409359877) (lf 8855464075059188760628) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 137998105100300) (lf 7449485359) (lf 7449485359)) (node (lf 130857387704486) (lf 936859785516154954) (lf 130857387704486) (lf 130857387704486)) (lf 100062672109579)) (node (node (lf 1433739) (lf 1035933474257109050) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1130534359360454692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859763) (lf 4832313368)) (node (node (lf 1269787) (lf 1026926276613275712) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 666607516339306504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3490073) (lf 864776896402423836)) (node (node (lf 8338730055520019054755) (lf 125352379449430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613973) (lf 8781532961585907662860) (lf 1613973) (lf 1613973)) (lf 3441003) (lf 94563771973676))) (node (node (node (lf 13221798021) (lf 100063611666486) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 1130517865612050452) (lf 62126769446957) (lf 62126769446957)) (lf 1630363545429098538) (lf 105562445267008)) (node (node (lf 5436219409) (lf 8053686330) (lf 5436219409) (lf 5436219409)) (node (lf 12685058205) (lf 1130514568553513002) (lf 12685058205) (lf 12685058205)) (lf 2056429) (lf 8456306712)) (node (node (lf 18143888187405) (lf 8053686344) (lf 18143888187405) (lf 18143888187405)) (node (lf 50032947060803) (lf 7010483398720960593928) (lf 50032947060803) (lf 50032947060803)) (lf 3178801) (lf 85769960652828)) (node (node (lf 10847144907794593103878) (lf 131949851967578) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 745501) (lf 999880487445512212) (lf 745501) (lf 745501)) (lf 3449251) (lf 1035922479409578028))) (node (node (node (lf 106507) (lf 100061598548022) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 1130534358420930582) (lf 12148170899) (lf 12148170899)) (lf 110620845065368920025317422) (lf 9060434006)) (node (node (lf 14161240211) (lf 126451891093562) (lf 14161240211) (lf 14161240211)) (node (lf 12819284142) (lf 138004682702958) (lf 12819284142) (lf 12819284142)) (lf 3219847) (lf 8456585240)) (node (node (lf 4228128799) (lf 125352379449416) (lf 4228128799) (lf 4228128799)) (node (lf 1695823) (lf 7231979435594699227144) (lf 1695823) (lf 1695823)) (lf 3440955) (lf 85769960898588)) (node (node (lf 101166211170440) (lf 1080990362862747750) (lf 101166211170440) (lf 101166211170440)) (node (lf 2105553) (lf 720660607472500762) (lf 2105553) (lf 2105553)) (lf 85770966892568) (lf 1026919677798334516)))) (node (node (node (node (lf 1138823) (lf 1026919677798481972) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1130525561388253192) (lf 24741897609229) (lf 24741897609229)) (node (lf 125909249589412) (lf 104465953177648) (lf 125909249589412) (lf 125909249589412)) (lf 94564040146951)) (node (node (lf 774704907278172292) (lf 1035927978309894198) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11437512784544503578646) (lf 137999447277600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140753663525072) (lf 1080949679992307736)) (node (node (lf 84022336846697872777953286) (lf 1026926274868330560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 5682227753418909384712) (lf 15235375299) (lf 15235375299)) (lf 3244303) (lf 8855256896282189807644)) (node (node (lf 1335331) (lf 125352782102604) (lf 1335331) (lf 1335331)) (node (lf 12396576851988690042896) (lf 720652910891106316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211601) (lf 94566456180780))) (node (node (node (lf 2483134469) (lf 98964100431924) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1130534357749841932) (lf 4228243495) (lf 4228243495)) (node (lf 7584145509) (lf 999903577189695550) (lf 7584145509) (lf 7584145509)) (lf 9060433978)) (node (node (lf 1695919) (lf 105561572507706) (lf 1695919) (lf 1695919)) (node (lf 12953526453) (lf 1130507971215212582) (lf 12953526453) (lf 12953526453)) (lf 8523817079) (lf 8053538840)) (node (node (lf 85231410240267290920763402) (lf 1080969471202246720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453701) (lf 6124994647185017716744) (lf 44535120453701) (lf 44535120453701)) (lf 3244321) (lf 864776898818342940)) (node (node (lf 11611185315) (lf 8456585302) (lf 11611185315) (lf 11611185315)) (node (lf 65427317907527) (lf 7010456383720266088468) (lf 65427317907527) (lf 65427317907527)) (lf 3285391) (lf 1080958476085723180))) (node (node (node (lf 319495) (lf 8412580088802280210486) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 1130491477466808342) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906676909) (lf 9060433992)) (node (node (lf 10805715081) (lf 126450683035706) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244511) (lf 16845832240) (lf 35738356244511) (lf 35738356244511)) (lf 1941693) (lf 8053686296)) (node (node (lf 86322065875085) (lf 126450683002952) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 8191075019440519381000) (lf 58829979607107) (lf 58829979607107)) (lf 3309873) (lf 1026906483659063324)) (node (node (lf 12282355879) (lf 1035953266674679908) (lf 12282355879) (lf 12282355879)) (node (lf 69825364451415) (lf 7674566193072293806102) (lf 69825364451415) (lf 69825364451415)) (lf 3187075) (lf 1080958476085968940))) (node (node (node (lf 1155211) (lf 100063611813942) (lf 1155211) (lf 1155211)) (node (lf 169328347856916) (lf 1130496975293464602) (lf 169328347856916) (lf 169328347856916)) (lf 131957436235982) (lf 131950455947350)) (node (node (lf 29138736029701) (lf 8456585274) (lf 29138736029701) (lf 29138736029701)) (node (lf 175926223028256) (lf 1130517868430622782) (lf 175926223028256) (lf 175926223028256)) (lf 3293443) (lf 774704902915325980)) (node (node (lf 6375596059) (lf 126451891093576) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 7453367386077380771848) (lf 7449747535) (lf 7449747535)) (lf 3350935) (lf 810742496027377708)) (node (node (lf 32438747504683) (lf 131949852033136) (lf 32438747504683) (lf 32438747504683)) (node (lf 140752388227232) (lf 747685503771656224) (lf 140752388227232) (lf 140752388227232)) (lf 125353386082328) (lf 864790089333997620))))) (node (node (node (node (node (lf 286731) (lf 8855301945472603127860) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1130491476527284232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369789635) (lf 882793492593016864) (lf 15369789635) (lf 15369789635)) (lf 8053260299)) (node (node (lf 42333143965709) (lf 100062672404534) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447589) (lf 137999044624410) (lf 103916265447589) (lf 103916265447589)) (lf 7584211025) (lf 9329164378)) (node (node (lf 12147925139) (lf 105558888218688) (lf 12147925139) (lf 12147925139)) (node (lf 1153027620231151800) (lf 138002265882694) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3547567) (lf 810733699934355484)) (node (node (lf 35736342749209) (lf 131949449314376) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449731143) (lf 999873890375745544) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 819749695282135084))) (node (node (node (lf 1597579) (lf 98964502839348) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 1130491476795719692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449927719) (lf 936853188446388286) (lf 7449927719) (lf 7449927719)) (lf 94566456066055)) (node (node (lf 385055) (lf 1080963974583681078) (lf 385055) (lf 385055)) (node (lf 100617327796375) (lf 1130494776941264932) (lf 100617327796375) (lf 100617327796375)) (lf 2023651) (lf 1035926877187244056)) (node (node (lf 12215050374) (lf 1080969471202115648) (lf 12215050374) (lf 12215050374)) (node (lf 15369543875) (lf 5534689829625983565832) (lf 15369543875) (lf 15369543875)) (lf 3195157) (lf 1026906483658801180)) (node (node (lf 11208532131) (lf 131949449314380) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 855785093665898508) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 94564040376364))) (node (node (node (lf 11074084997) (lf 864791188308705334) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1130494775867523092) (lf 16040452267) (lf 16040452267)) (lf 8121016393) (lf 7114014731)) (node (node (lf 3288473613) (lf 126450682888250) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629402) (lf 1130525563401519142) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8523800663) (lf 5771952152)) (node (node (lf 85772310036618) (lf 105561572966464) (lf 85772310036618) (lf 85772310036618)) (node (lf 4899528713) (lf 7674521149379438624776) (lf 4899528713) (lf 4899528713)) (lf 3260711) (lf 1035913683047874588)) (node (node (lf 12148056197) (lf 1080990361923141722) (lf 12148056197) (lf 12148056197)) (node (lf 12618104422856248672278) (lf 720657308937617428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391859) (lf 94565114265644))) (node (node (node (lf 1122313) (lf 100061330079798) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 138001058545686) (lf 3691421747) (lf 3691421747)) (lf 62129856929871) (lf 9328836684)) (node (node (lf 1812111379) (lf 1035953265466703930) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705567) (lf 138003608223792) (lf 69823216705567) (lf 69823216705567)) (lf 1720444884563640382) (lf 125352379449368)) (node (node (lf 720662262378037388) (lf 125351037190216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624688778) (lf 765686708141637640) (lf 13624688778) (lf 13624688778)) (lf 3359031) (lf 8855464061865049227292)) (node (node (lf 12416508069) (lf 1080989262948466788) (lf 12416508069) (lf 12416508069)) (node (lf 12913288357382577569822) (lf 101165136658454) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408255) (lf 819754093060210740)))) (node (node (node (node (lf 548899) (lf 98962086887476) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 137997836484616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1876069) (lf 855785095276511268) (lf 1876069) (lf 1876069)) (lf 85771235835932)) (node (node (lf 81000833945388945089052676) (lf 8486529194683838267446) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846777897163571348) (lf 1130534358689366042) (lf 846777897163571348) (lf 846777897163571348)) (lf 132507192107217) (lf 9329115242)) (node (node (lf 12147925125) (lf 1080969471201968192) (lf 12147925125) (lf 12147925125)) (node (lf 1153027620096901280) (lf 1130517869235929162) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 3227913) (lf 810733701947621404)) (node (node (lf 10625473221738958618640) (lf 125351037190220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16040730831) (lf 666609715362562060) (lf 16040730831) (lf 16040730831)) (lf 3260743) (lf 819749698234925100))) (node (node (node (lf 7158066364012550996100) (lf 98964502954036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 137998104920076) (lf 3288719403) (lf 3288719403)) (node (lf 135805726941351) (lf 936856486981271620) (lf 135805726941351) (lf 135805726941351)) (lf 1035926877187244043)) (node (node (lf 1187975) (lf 105558888153146) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1130507971080994852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056403) (lf 100063611633688)) (node (node (lf 18143619751945) (lf 1026926275271098432) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834058006599) (lf 828743704423596040) (lf 47834058006599) (lf 47834058006599)) (lf 3293463) (lf 85769960505372)) (node (node (lf 11476983971) (lf 8053801046) (lf 11476983971) (lf 11476983971)) (node (lf 1728659) (lf 936849886958714892) (lf 1728659) (lf 1728659)) (lf 3539301) (lf 1080958476085690412))) (node (node (node (lf 13221601413) (lf 1026920777309962294) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 1130507970007253012) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8121098313) (lf 105562445135936)) (node (node (lf 5435957257) (lf 6040420410) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1130507971483648042) (lf 12953559213) (lf 12953559213)) (lf 16577781943) (lf 7114129432)) (node (node (lf 18143888236557) (lf 126450682921032) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416009) (lf 693629114103578632) (lf 5436416009) (lf 5436416009)) (lf 3195179) (lf 85770363273244)) (node (node (lf 8412526040113556504708) (lf 8053932122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232909905947) (lf 855785094202769428) (lf 52232909905947) (lf 52232909905947)) (lf 3375481) (lf 8855464070661142249516))) (node (node (node (lf 9740205143287027277830) (lf 1080963973643829302) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959840787) (lf 1130514567211335702) (lf 3959840787) (lf 3959840787)) (lf 69826438324303) (lf 131950724382796)) (node (node (lf 10403111059) (lf 125352782102586) (lf 10403111059) (lf 10403111059)) (node (lf 12886466742) (lf 138002266783818) (lf 12886466742) (lf 12886466742)) (lf 2105537) (lf 126451891093528)) (node (node (lf 846764701413179532) (lf 1035953265466703944) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535388921869) (lf 101164197134344) (lf 44535388921869) (lf 44535388921869)) (lf 3522871) (lf 8855473069064303984668)) (node (node (lf 101166211170440) (lf 126451891126374) (lf 101166211170440) (lf 101166211170440)) (node (lf 2105567) (lf 936831191234428950) (lf 2105567) (lf 2105567)) (lf 3539327) (lf 819754096281436212)))) (node (node (node (node (lf 1204357) (lf 1080962874132201524) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 137997836664840) (lf 1417261) (lf 1417261)) (node (lf 125909316706469) (lf 101166478835754) (lf 125909316706469) (lf 125909316706469)) (lf 85771236081692)) (node (node (lf 702640716170477700) (lf 1035927976967716918) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 137999447097376) (lf 1499191) (lf 1499191)) (lf 132507124990160) (lf 131950724448368)) (node (node (lf 30238650343447) (lf 1026926274868248640) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624713411) (lf 1130534362313244752) (lf 13624713411) (lf 13624713411)) (lf 3293453) (lf 819740900128636956)) (node (node (lf 12953329821) (lf 1035953265466703948) (lf 12953329821) (lf 12953329821)) (node (lf 1071978771065200842) (lf 7010456379322219577356) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3457353) (lf 1035922479140782124))) (node (node (node (lf 2483101701) (lf 1026919679543509044) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1130514566540247052) (lf 3154468903) (lf 3154468903)) (node (lf 135255434215590) (lf 882809985267433534) (lf 135255434215590) (lf 135255434215590)) (lf 5100748807)) (node (node (lf 1695883) (lf 105560230330426) (lf 1695883) (lf 1695883)) (node (lf 106115288719541) (lf 1130496976098770982) (lf 106115288719541) (lf 106115288719541)) (lf 1728691) (lf 125351036928024)) (node (node (lf 32437673631771) (lf 1035933474525855808) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195163) (lf 8412580074508629049372)) (node (node (lf 1351717) (lf 125352782102614) (lf 1351717) (lf 1351717)) (node (lf 14094467220) (lf 828744804740546580) (lf 14094467220) (lf 14094467220)) (lf 3457387) (lf 94564040409132))) (node (node (node (lf 1105927) (lf 864791188845625398) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 1130525562193559572) (lf 62125695672337) (lf 62125695672337)) (lf 1630361895557480490) (lf 1080969471201902599)) (node (node (lf 9731940489) (lf 8456339514) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 1130517867088445482) (lf 12684992669) (lf 12684992669)) (lf 2056381) (lf 125351037075480)) (node (node (lf 88521223397525) (lf 8456339528) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 7231844327605877866504) (lf 58829979623499) (lf 58829979623499)) (lf 3211569) (lf 1035913683047989276)) (node (node (lf 10847144912193109417990) (lf 8456699994) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 630813) (lf 828750302432985110) (lf 630813) (lf 630813)) (lf 3473785) (lf 8855473077860397006892))) (node (node (node (lf 221195) (lf 1026920777310109750) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 1130491477735243802) (lf 12282388643) (lf 12282388643)) (lf 110621361578709332567638062) (lf 9328869462)) (node (node (lf 1220629) (lf 126452293746746) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1130511271360757822) (lf 1581121) (lf 1581121)) (lf 3227907) (lf 131949449314328)) (node (node (lf 6375612447) (lf 125352782102600) (lf 6375612447) (lf 6375612447)) (node (lf 5436465227) (lf 855758700689211400) (lf 5436465227) (lf 5436465227)) (lf 3473723) (lf 1080949680529866780)) (node (node (lf 12349390984) (lf 126452293894246) (lf 12349390984) (lf 12349390984)) (node (lf 1712289) (lf 6272631660065350516762) (lf 1712289) (lf 1712289)) (lf 9060286488) (lf 98963160514612)))) (node (node (node (node (lf 1204359) (lf 1035926877187440692) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1130534357481406472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062975421309026468) (lf 12348604464) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 94567328858156)) (node (node (lf 253969) (lf 1080963973644107830) (lf 253969) (lf 253969)) (node (lf 11437512780695877238806) (lf 1130514567882424352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 974947) (lf 85769960259608)) (node (node (lf 84023517438318590189256710) (lf 1080969471202082880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1017928978064244931) (lf 5903588682303826657288) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 3260687) (lf 819740902141902876)) (node (node (lf 2617548835) (lf 126450951569484) (lf 2617548835) (lf 2617548835)) (node (lf 12396716465226540187664) (lf 7453223273088327909388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3490135) (lf 8412580083304722071596))) (node (node (node (lf 4630618117) (lf 98964503085108) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1130485979774369812) (lf 7449468967) (lf 7449468967)) (node (lf 8121016421) (lf 8191291221909447508030) (lf 8121016421) (lf 8121016421)) (lf 9328869434)) (node (node (lf 927837190414745734) (lf 5100863546) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105565532897460) (lf 1130511269750145062) (lf 105565532897460) (lf 105565532897460)) (lf 8121147495) (lf 8456192024)) (node (node (lf 85232590831888008332066826) (lf 105561170198592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528773) (lf 675614714117668872) (lf 4899528773) (lf 4899528773)) (lf 3277089) (lf 85767007830044)) (node (node (lf 12148056227) (lf 131949449314390) (lf 12148056227) (lf 12148056227)) (node (lf 52232641372183) (lf 693635711173345300) (lf 52232641372183) (lf 52232641372183)) (lf 3309935) (lf 94566053675052))) (node (node (node (lf 581639) (lf 864791191127326774) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 1130493676490096662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 131957302001836) (lf 9328869448)) (node (node (lf 14026940553) (lf 7114276922) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 138001460478000) (lf 69823350956091) (lf 69823350956091)) (lf 140754267504828) (lf 126450683035672)) (node (node (lf 103914386186389) (lf 7114244168) (lf 103914386186389) (lf 103914386186389)) (node (lf 99739700883462732043010058) (lf 7231871349203642138632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3375413) (lf 1035913683048022044)) (node (node (lf 15503581351) (lf 1035953267077333092) (lf 15503581351) (lf 15503581351)) (node (lf 69825364451407) (lf 828752501456273430) (lf 69825364451407) (lf 69825364451407)) (lf 3219847) (lf 94566456573996))) (node (node (node (lf 1269899) (lf 100064014467126) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 137999044444186) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 131957436235950) (lf 9060679766)) (node (node (lf 83417800140907063963435012) (lf 131949449314362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691421881) (lf 1130525565012131902) (lf 106115691421881) (lf 106115691421881)) (lf 3318163) (lf 774704903854850076)) (node (node (lf 4228112407) (lf 126452293746760) (lf 4228112407) (lf 4228112407)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)) (lf 3375425) (lf 8412526040109193527340)) (node (node (lf 58827831877675) (lf 1130480481410842632) (lf 58827831877675) (lf 58827831877675)) (node (lf 1859683) (lf 87965628235808) (lf 1859683) (lf 1859683)) (lf 126452897726488) (lf 864790090273521716))))))
set_option maxRecDepth 524288 in
private def p23344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35c1b28b17154a0c3c50f8b13197a0a8402c807b159208c46574ca78bbe146a051c0a315e91ec60558cb10a75187603f8144866312c4252806300ca0ac43d840a3997e2b6c051801d003e018405780b90fa2287c6298a8f154a329c1988ae88147187462980a315d1314e18082f0814732fc56d80a304322ad410d8a3d009a01f4117861d154a32f40f68a1f0662052c04a87af028a0a5c15182a1151e29d456480e90346314a651c0ab0a3213c429d818e866308bc03c82f505e20a8c15082f714ea2b2409681a3066118760518cbf15b601e405880b5045a09245648ae90346086410d8ab5147a013404a814b0c3a0bbc17b8301154a32840f68a1e99430cc4097812d14b229d407581228663034465e805d031a14ec29e84f109f214642a0850f0156075403783311619187605880b5197e2b6c0518ae904322ad410d8a3d009a02541248ac9034608b414b82a314ea07b450f8c57154a05640b0861c98af01740e9854109e2142c0668cbd18a604b4000806898a70174096811d0f97074c3e3c52d0b7a151a30eca8f01d205e402e8a5903da287c0958035019a142608e80690a52177428540a38c3a0bbc65085090f9618740518cbf15b60b6453a8ca3098e1f242738c53189d187617b8cbf15b614243ca87c70402187c30e80a300f233540588ae9195e32b458b8aa507e62c643ec8cb7018e033451e8a1f0c4f010c6354509814632fc56d8cc10c521e743ef82010a120bdc31380b115d232b43d3caa50f070c0457a450985de328465f8adb19820bc412482ef0fbe1e7405187a70a1212c42528a750562328c15c83a90fca1e0c2608c4f04d2315c2e785e50b89189e65f8adb19820bdc65f8adb0f3a1f7c100862700f2028c5748caf162e135c26982f505760c3c1f98b190fb2336465b4cbf810232fa660ccc105ee332c0518079198e2c6466d80b1016a08b41248ac915d201746694cdb85ee0bd414b82a9159201740d1823703a61504278855515d2336412d4cc780f2332c05187d9198e0bd414b82a9159201740d1823703a6151427c851d015633660608ae9018e033451e8a1f00fa335e0218098998f02d405e8cb9198d33066608ccb99962c6466b82f119a302f41f54ca399a2038c0748ca299af332c58c8a7500b6028c17b8cd5016202d4116824515d22b6c03c8cd3995a32bc55283f3162d332e53a805b01461f641ee8ccb00f60f44547807f029232fc0718adb19a20bdc6698cd585ea0aec57a4cd380fe051405180b1045a2ba46568cb7154a031c0ac8a3c99a3016c17782f1052e08b412481211592333e29781a303a6333627f854899970f6c2698b1301060f2c5478145029200ac1b480bd07160bc4664c19707f9331e54783d106ca2c4a662c5e70b6717842d94cc38a9202ac27f8520998332841774cbf848a0842051ccbd154a028c547817914ea2bd409bc2a306020bba051ccbd154a028c04f807f028a055c0a5815914b228f401d808d0a2a13d42ab80a7013e04dc17882f704b62ba265ec17102e62a3c53a8cbb80fe32e2052c0a7014a32ae0d181d2826f02d4124824519762b245748adb1632068c09b82ef19562a3c0a480ef14ea05cc1f88aa4995705e43d5cca114e904de05380a3013e0bdc09b47a78f4e0bbc17b87af195602d41168249048a2b245748adb00ba068c03c87ab013e04de12d855509e215341028cbd151e04ec0b88137154a065c37f4cbd828a05240cb80ef154a05cc53a4cbb830205f453a8a8f197303bc0a447ab85ee32b45528caf162e0fcc58c87d9196e031c0668a3d143e1eac04c4cb784b632d60558cb38aaa32c62ee8518995f035412d855509e214640558379161932b6068825b0ab613ec29f81910296329c0a28a8e99571e9c17a4ca9862e1062653c14b029a053c52c8a3d194b012c04a47d9870a2c323d8c0b905e91ebe05882f48f5b0c3c17847ab89aa12b40238049083d1e9e26a84d3095a10643d887d90f561ebc24983630f4e1eb458983570f491eae25684a5088610c43d547d9888e113c26a84d3194a12543eb47b18f6232943ec84d509a6111424a87e0994b12b425281e10865328e3e88a8e993f072463b47d180fe0522284c2d90fa61f4425e84e70bc614242e78c9e99430a8c57a4c9f990e1f4a64ec24d05e1326e26a84d305d6326624a849d0adf0e3c24145078a0e15ba640cc810ae1325e6428c8b9916178a64ac4bd09d131f663e8570992709a4648c4d104fa323e2e88c8d8bc21582645c5090b9e1342644c271051d321e25e84d08aff14242bf4c85899213a2641c5090afe0bf22b3c5e50acd32062f2855e98ff099c13e45c982360a7229ac5c909451416282853498fb17942e745638baa158a63dc11b078d0836122820c98f3090c1074c77857a0b341464999933231dc21e8449134531de4d3843f134126664cd89990886265a63ac25d18e71504638c5dd0aa931be03080dd00e531b62c781ad8b7a14b20d5c1ab035a12e2635c06101c201ca634c0dd0335319e1ca80be98cb0fcc63143fb87f6137a631ca1907a22872630c1c908410d8e041831706c5317e03080df00e50d8e1c5836298bb0b5c26f4c5b85a2137a62cc2470421315e20084a298ab139c629c5cf18a317942f14c4f89821342626c4c309a1312e1d683af005d312613582db0589311e0d7824303c9) (q (ReplayFast.packedGroup 6 0xbd411082a303dd34d6677823519e229f45698ad7141a0e1c24589c711e604ec699c0ab0a32147427884f90a16163467cccf900d934c62e6858c9a4f32ec17882f505ee0a5c130855509e214642a080ab03ae349a697c221042134ae03c8d29094a12b421d823509aa134c24c8d251a5618a42a0854509e213e42aa851d1a5a122c5848a8b162a0e1c0be80aa9a5b27b447981ff04b934ae03c8235158a29ec563837d091605f42aec9ed11e602ac0ff85210aba0972694c05d00be2b02692c079046a34941be848b13da271c47981ff04ba155427885190a8202ac3148d27827629ea692cac5161218a41c3854909fe164419b8315161e348e1c883ea9a3707543ebc19d042904de551813715e518a60d181d489f716e431487d7018213ec0318d1b008601ca68fc38d07d5346e50780cb152e04dc0fb4d0b80fa0d9227dc7d70182027c31480a30b722ae411f805d14ca346c56581a31a3e283c0658a9718ae342c53f81d301d2151c27d852d023a04ac56e8a4b060234860b0819a9a3f16e43148d1b0fae030456e804300fa135c26a8d1d83da33a268cc1ff11e5344e26b84d309621294158830f05dd33a6112809899730c541df833a8faf18a403e85b91572028c68c8d1b15961f5c6748d128faf068c11f805d1a2232ec53f8d09047e01742a284f90a3a02ac65c817d0fad346e03e82450422088417882f5057607c268cc07700f229fc56587d1048a345e01482149a27342411f805d0156147427c85451a1e0a5c17a82451596068c6884d0f80ba074c655819d1596091410a4d0b852e342c1774ce980fa32e467487dd98ae2a5a314c0a31a1216e455c823f00ba331c5178cbf00ea2b2c3ee82ef1a1e344c05582f5016a32e454b862919d234560cb861c8c5332ec53f817d0c5132e60b8817314fe32e45324d13834608fc02e851d09f21514688c42703a9343e3ee82ef145e031454b8d0b86022b723f1c04900e51f762dc80a30fc62b9455c8cc7197e2b2c0d1823f00ba0a5c0e9854509f2147451780751a121f7405580c507ee2a5a684c38715c11f763ee8cbb14fe05f40b88ae707e62a5a3f1cab9198e32fc56581a3047e017414b81d30a8a13e428e8a2f00ea03241be80ab0fba32ec53f817d02e21f5a3eeca6502e606043ebca970c530fc457345b9814609242dc8cc71a1618a417882f505760aa40f08add09a6135c18782f7013e08ec03c80651462086c310825b0aaa155c27884f50a9a14543eb83f301c233f405f861d02ae0e2c0a5808d000600ec103845114a51f5e26a84d3093212243d6c7d70fc61f72314c0a31a1616e4663824900ca1eb462982f105ea0aa40f08add14620bdc10d8d0d06ea18840cc80be8c4318a4311846d0c411f8e23687e28f5b092426b84d30f5a09246844d0d80f2086c0638cf49a1716e46638cbf04922b34684c2a105e9341e07180e90fa229f267fc06900020472673c0d506fa339a12fc25f015533de67b837d143533962ef85568b7333940f385b8928b33fc055493d8b9a14aa49cc945127a11b449c4d0589aa134c24a4d038a5634062e6851c99ff147c676c1ad023916e6124878319ca01f466e80650146135c26982f105ea02fc17b830f0552315c67682170b7133de11a8cef1436339e055848b04bf148412f855d89fe15722dcc37509aa134c67b809f014e339c674825b0aaa13c42dc8cfd07e60e4424c8cff02f229c4537848b08a223e409d89cc99ff2a2c5448a8709161144212847499fb33ec546818114b533ee0bc817d14e533de67b8adc99f3001419b4cf799e20dd467a80cd09aa134c0f481e1140a285c6778495071631942448425138d33d611a8cb700b633ce02f8a6c99e301dc03c8a7c99df03540668a1a99db0134675c07d01313396124807d19ba019405184d709aa134c11282f105ea0bdc15082a90f060c3c05f8c5719ca2b345338add150208ec0bc807706ea01f402d8cb7019a335c5084ce994fe05e45324ce794fa05e45314ce595ba338e6718aac994b01f40b08ca499c708645664ce180b6328a66fc069015632c6658850a99970efc090478389ae134c06c87ac8147135c26a80a3199601f43c18cad0492089466ec1af042932b63c18ab51592067c02e80a3042e135c26a8cad013e029c5748225048a0bd41788cdb852e0bdc66c4cad95d21e0c55a8ac9033e332c03e80a3042e135c26a8225048a085401487d1151e01dc6568cd501a22a946298af4995b0914665807d042a00846568375017d3356118805d015632dc28e82f709f20bbc2a2829703a5328665582f7052e0bba3c1cccb0f06052c0268cad0f5701f404b47a782f204723c1c783052e332c0518ae919b6287c06680590f562a941108adb045e32b43d382f1033609240b08ac914b232ac01a854109e2142c0348af502560a8c53a47a78f561e9a62bc1590c391e0e3d58aa50f060bba3d5c7ab19b6287a3d5cccb0146088456d8cd504922b240d180b915d208bc03c87ab05de0bdc65047ab9996028c574822115b6068c117829718ae1eaa66dc1ed15e9336612d8c7303a533560c284d709a60bd417882bb061d334e2ef85369997028c663c4d709aa08a41158081048a32f2656c0a309ae135405680b1195a08a4660c22b197b06a410a4cad814602c41788ae905ee1ebc05980ad042e135c26980db01b2) (ReplayFast.packedGroup 6 0x2d405e82450dda0da400d802b06220c5c3e887c514da29ac5318387085618a42a484ff0b220cdc1a0807314051f1667882f700ba08d45668aed1502068c1c3842b02f207546868545146213e4685851d15e21eb606a80aa8ddb1a242818aee8d1301744f685030b76028c27d82350b72135426984ad094a1eb40f6849508661a245378a190912109c376812d153e314c1228ad50faa1f12344c1ed036e017411a82d91aca109c6888d37038612244fa8689138e23cc41c846f196a09a409d8d2184f632041634d11884e35ac6b28235091201744fa86890dda1f542378a0d15a6298c688812b068e2a545248d4118a60c0451680b11a411eb628185bb09f616e405184d709aa134c25684a5092a10cc3d68d6b0912109c1128aa90faa34da3d6c4d503e6135c6b38d6b044a122404187ad0432087c51680d719ad35ae1228d699ac20bc26b3c19f00ba08d426b84d51aa6359c0ea8d370912150411284f1048a15546ac825d01a22a7a6b3c217043232fc56a4d65819a031c6778d0b13fd358615d82f493db13ec2dc80a309aa134c25684a5092a10cc6b08489158210944f64ca181a2033450344f583460174103854d0a9e13c427a85550a86328412d4d1180ba05cc055851d09f2151428c84f10a1604b403480031a21140e28180a309f616e426a84d3095a129424a84330912109c4e389ed06ae26826b1c17302f229da672cce504b9358626a84d3095a129424a84330912109c4f64a29843228a268ac04518dd140e2dc850315751bc601a80688ac305e468a8a7a8a07028c2dc84fb0b76358455b845105b21bc4549830105de0ae426a84d3095a129424a8433091227b447c89f9107624e421f826905fa27842c0841b0a0606dc2b0827a8de3028c2dc84fb0b76358455b845114c2016c1c1807b046a135426980d102e612542448cb504322a9c0f68a0b025a1bc26b0ca6100b60e0c03d8235010209141088215042e00a43e88a7b02f235645498d5f81a235762448cb49ab312c42528c5305620bd26a9cac308562c1a2ddc5bb1aa635626adc5df0a2932d665a825c9ab316e405184251581355e06a80c7158a342c5154d559a1612626a9c0a3084e16ea6a8c2971955353e2138a7a9a9301f43cb4d2d88562b4a695c0db009a025268cc07900ba068c3148d01840e150c2ef854e98eb34042a24ad1832e0c3a3f1c07d009a1e5e06d80988c43017431445bb9976028c27d82350b72135426984ad094a10ec3f1862100fa1e5c10b821909121f5424c80db1a1616ec22887db156116ee2918d29138a11d42dd84f90a8a18a453d83cd15851f6e02680988fab34644f647978c421f8c03c85b91a521294256843b1976028c27d823509aa134c3cb8a7b034618a42a0854309e213d42aa854f040e11445448d0b09322a2c06a848b1a591e5e26a87e30f2e188403c85b91a521294256843b014613ec26987db09321f54568848918e9349e23289ca98eb01f465d82351a9227b44e388f313ea024c6a3846f19de0d9405e8d2695a301e458785231586035424581a319aa271c09d88f28fb71f8c31085b91a521294256843b1976028c27d823501b6342c68287d5091235246a387c48fab11441e689c48f8b2b0c50c8629019a31d23cbc6210fc601e42dc84a5095a10ec65d84fb0146135426987c50f2e1f543ed8d3704061144237849901b6342c5618a89027604e466a870301a203346a38c65153d18863f180790b7234a425284ad087632ec05184fb046a135c6638d2b02d6353c6a8821b018e2b4405e86209aa301e45158a25144e18a406881711985188631087c50f2e1f54381845102720d945444d4f86ea148c69cc08306c934ae27d8d2b01aa031c1fb8a389a5734ac058819905e134ae66387e30b721294256843b197613ec05184d509a60fdc24c8d2b1a6e086c51a8a251472122c1a28d491a8e27fa69bc7d50fb611943d64ad1846a1f143cb87d50fb6119469347e38b7234a425284ad087632ec05184fb046a1f8c69b8ab715a628341c380cd1a7228b40198d41068a0d0456b8ad106c62b541fb8a2d14fa33c426b816b152a053c6a7876d06ae1d7a6a7c171029e02ac0478d4d8a3217742894d399a9a1f8c2dc8d37141a2b4c03e8d39068a0d0456b8ad101b6013c04c4d4d8fc616e469b8a0d15a632ec26b84d5198e089403e8d39009a0d141a08ad715a2036c04b83b507ee05a269bc081048a084469b8cc68fc7018c3f18081048a084410a8cc70032035c03947e38b721294256843b1976028c27d84d509a629f43f180df1a8e122424a8d489a9701f4021809491ef23dc23288f09a93271c47981390edd351e0318d4580e6350e26b8043008a05b23f1c0a315a60e1c65d8cf10b7234a425284ad0876018c27d823509aa134c24c8ad701aa122c4e388f312f6349c19e80b10fc62b426a0c03319f201b40ea850b001e13c42c483369a7f020c69ec38b06c9342e1c58d0a8a470e0c1c38b068a03164c05585010a4533e62a0854909e213fc285859119f134e62dc8d3700fa34a425284ad087632ec05184fb046a2adc5698a0d070e033469c80db1a7a02f46858ad5062a0cdc2c4859109e213fc285854900da000c0ea4d3d997629f4678806305ea02fc14b838d03ae2b642a2817d09f234ee28e80aa9a73135426984991a6934de03e82450422))) (q (ReplayFast.packedGroup 6 0x2a046298d2d0a4a1aec53b8a5b025a281207fc4b1094a03fc6bc815903fa32ec2a382b105e2078464d84f083fb2a040accd0d01ff0b0456f80ff05822a0c65d8a69042e1fac56781fd04de15c42f2855f0432086c519815d149e03940ac879784d209ea07fc2c104de15c42f2855f042e0a5c13587970a8e1fac56780ff157a2bac63bc1e718ee2aba07fc2970a8e085c3f58acf01fe31de10c8ade955334e457d493795f60e0c58047eb80fe1faa07fcaeb00fe085c557827b03da284c56f80ff1466086c56788058352084a07fc0cd1afe32ec534815d149e039409585031ae603fa3cbc29705822a0c2a3cd7905e90b0610b82c10a8e0a5c13582e505b61a5434889410f2e29f41098029035e29ec14c812314b51e5e34a82d9042e12c46c18c77107e1e5c3f5c21300521f423cbc4ad09aa24dc554454785820b6413785710bca157c26b84b1094a134c3f5854705be20143cb8cbb055e0c1c42f454785820b642a38cbb0f2d201625684d51af60aec15c880504f606dc20d8d8c9af712b426a885f1af609ec0db8d808fd70b0416c84b1094a1faa137c4b1094a09bc16c82c1059609ac3f5c2690f2e32ec2a382df1b121fac0f38d7b056a217a3f5ccbb00fe135c25884a5055e1fac14780ed0291362625884a51b1235ec63b82af0fd5362626b84b1100a217c15c828c8f2f085c53e80810426084400c81a9016229e453f821f01322892160c21703fa0b046c58d8905be363c540852503ce281453d8a7f00b20334655821b0a8228942ee807d009a1554130848d0f2e2a2a6c7ca79150212b426a841b1b1a217c44881bb1af5363615d82b9100a06ec4974d89895a13544518d8d14f2363c15c8d889b1f135c25884ad09aa0a346c44d8d95021a5410b82bb14fe250410d82f9144a363453b4d8b85820b6410b84d709a60b9416d86951282362c53f830b043628946c6c0d90fb5362e25884ad09aa29e463b8d89907e24de0dd841b13c90b0616082d9126e0b9416d89411b061bd42588c77107e32ec03f84ad09aa05240768d87083627940dd8a451521361e0fd8c570ac228bc10e8aaa9b0701fc26b84d31b0636160db82bd13f620fc4f8c27b0aca161c2ed8c4c926f32ec16082d9096212942a382df126e06dc6c281e7056a217c6bd88a104f612f44f84d85997601fc26b84b1094a134c6c24937997601fc26b84b1094a134c49b8d85855e217c6c1c309032e051249bc4b1126e0ae463b885e926f32ec2a384ad09aa24dc3f588a1097a35f46c0c1bb083622426bec27b13e315942c385db09a124de25884ad094a135415a82bb03c224fc20d8937087e24ba2a3c4b1095a129426a88a3055e0ad40f381e113f6106c4f88529887e2792137c2c7059209bc135826903fa05666be81591a0e2814540852583da29fc10c8a7882b3085c5418a13197629a46c08a3301ae352c0ae8159149e2a6c0948cbb14d2035c6a58159153605cc0ae8a4f00b60474294852d0bba16f4292854701fe32ac0208abd03d22aba6becd7d150601fc65d8a691b0a2a6c0a48c5701da28cc52780c30256360a6c2ccbb14d2032c0968d839afe0164034850d0bbe149c07f8a331b03086c56f40ff80fe057452780ff029605120aec07f02b935fe03f8033006a28cc527815d81da05740a34d7d9af2341c1788a811af70aec15e87ea9af309342784d699ad20c3a683ccbb09621294278824d1ad20bd41788d07056135de13582e5058d35d606c8ca4944304b40958a4318ae28822f1c5e50bc632526b9c5270bbe14326b8ca7d08a22a22631cc6314090f861ba8393071e0e541f08cb701aa2c5458783d115150f8609d83e11519358e24e848099df13c412682f5197e34346ab84f1049a0a5c17882f71ace358c06080c701aa35bc05b838f19de335c51c4d6f895a12946b6c437090535ae1c780be9acf08bc1188ab69ac734a412d85590b9a15146b18cab1575358e6948ab715a610a40eb4d5789e2093464e82f51a0f078464dcc9b08fd332e02d8ad915a6341c0c08cca9a8334e45834d37870a2b02696c2a305e9348606b8d4a9a2703b43e84d119a22344c510814d1449344e0aa814f148134465218a7702a6289a522ca450252297a67ac06319e93436278824d1ad133d6151812299db09a46904a299ac6296c0b88a5c83b333b402e851f0a8e02ac23981d88ac315845148a2c99ab02041228211042a085c0ce8cd494d701746558d2d03ad27b605587d598ea32aa3e2c5cd0a891bc65318a49141a1bb6095811c8b77033406389fe8ac3087c10d8aa88abb1734287450380ba1bc227fc451158513ee1c38ac089f3016c0558d03024113c62dc80a3095a129427d82350b76140c27f8ac314c2355c041805b08762b041c384f11ad62adc03c856105de0a5c2ae8a9318a602f41b4802b0fa229ec0bc80e90156147427c852b02421a261df83eb158d157603c838700b608d426a84d302e6125424484250ab9158627f85b90a062b0c05184fb0b7613c46b58ab700f22b041c384a5095a10ec6ab8a6113da135426982f706022a4c0b98cf5092a07fc244842511e513c6560838714c2016c6ab8235096212941588d1305de356417b82450ac22adc6868079145602ac6858519158a13c4245855504c113fe2dd80a309f608d42dc84b1094a017434483310562344c17787af1ab2) (q (ReplayFast.packedGroup 6 0x3b40b7455185be0bea2a6c5e70a6717842b9452980b2032c0b9818d023a24f429e414589ae01fc0a287d101da05bc0428cbb144228fc0978a5c8a4b0b8c2c14243835e090c10a44fd8b4e13f227aca7309c629d2239c0ab196201aa1f0c7b103210df62de851e86ab320c2b842e38baa174a16eca83197629a2103ca6719762a020d0c59f0b5217b2099c26904f903fe07f84f5026632ec16e8a6903422a6c0b9805b15be0df426b8149028a00a400f802b01da05bc1aa8acf040e0b8c58083e106ea0e0c1b48afa87c308bc03c8d5e85c7134c171838f072a0ff2171c4d309aa02fc24080db0939081e56f8acf045e01e4068837d017a0da457d82e304962af468c81a30846081c23e854f090a3392171cadf159e08bc03c80d105c62c021aaccbb14d205cc068805b042a02f4116824706ca2c0457d807b05c70e0c6ae41a186fa0b7465d8a6900b62b7c0a4814518ae00a401580ed029628cc5278075018e00ec04685150a26177c2ee851b0aae15340d08215017a08b4123836904ba2c0457d848b07062bf405583f303022bfa0d0ca3300ea2b7c567822f040e068c0d08abd155e079c57542dd99760df426b84ad094a134c26a82dd05c60d541f0830706160af40a48c57005208a4115821503ce0714123843308e6149441f88a304d23612292c47305ca2284448843f112d11ce47d88e9087e23c2171c37d09ae12c425284d5056a0abc0ee8cdd03ce0aec112855085bb0df426b84b1094a135417b855102b20ad415781dd19ba1e2a099c4f5150611cc099815985ee14940ac88fc826703fc27a8a8308e60d5453f823309ae134c26a83e1060e04cc53e8cf10a52089453d81ed0346281410380cd0a9a31c412d413389a6135c27a8a8308e60f841858185060e0af416e8a7f046603fc0fd8243048e29ec547805d0c6615fc349883f0dea228c13482e305320b2c6738571151617941f98533151a0e2465b80cd026515fe11982e505ce138c31a8a8d19ce0fcc545447385ba29fc27a8a83046603fc25884a5052e077453d82ad00ba0aec15c847303f6091c547857f14ee05d417c80d10ca632dc1c38a868aff2a3c53f82330c6615fc4a082e709c62a341f98a8b0ca6339a319ca8f14fe134c26a88fd09c62a341f98a8b0932188e24588f88aff0b7c41f89fb04d20b2c2b885e50b9e313c4de45518f321f7c16f87a088e7017453e8cf10346340465542dd89ea03fc23982dd14f511ce541837d09ae134c66e852908e61e643ef82df0f420aec183447389ae135423945299506135c26a835508e708940f38a8087c3149445b43558afe1e6216ec0ff06fa13d426b84d303a20b7417b830706160aec1aa437d89ae1354040807d0452188a1aac05d14fe13d4541823301fe0d541be8633114618d444387d70a8217742aa825b0182035405f8a8b07c20fcc54784e315190df61aa8a7f09ea2a0c11980ff09ae135417282990fbe1a444fd8a5b024600a410a8a7d044a34640e2852886ab29fc27a8a83046603fc26b84d50f32191442888fb0532296c0918029042a29f41128d19038a10fc47442dd94f6017453f84f5150608cc07f84d709aa11cc53b82dd11fa237c3cc86490c8e22dc17088510fae2a042a485450572169c2e687f70d7613f42a8820914fa0854016819d035208ac06c819b02c229041b388d301fa03e4544835500210b762398a7709ea1e0c0318a7b14fe2a0c07f82dd018203340cd8d4714090b76292829700ba08cc32a82df05ba1a543eb85490a82169c2ee85210aaa0974242837d0d2602aa1bec375017e12040708a8f06fa2a2a3ebc05d0fad195602e865504b615642e685450faf32ac0e987d714f911ce27a8a7b00ba29fc541823301fe05d417c80d1116e194c4a0825b196e0b942ac83750b9a15140eb8d6f08e62a3a3c1ca7b150612c42528a5b056a0a64292885089eb35e417880ff1a0e29fc6ab8a7b046201746778cc700fa13c46bc82f71a1a0cc43c182f5017e0a5c1c9838f15122a2c03d80d509ea096c53e8559042a17340ce854503a51e2e0f382248aff1f7c172878a8a4b149416d82e51281149645182df10bd09be17d857f0ae10566170885081ff03fc47e84b1095a129426a815904de32ec292880515be27c445b82e110a20ad415c81e70fee2aac20d81bb11d127c610b87eb159632ec5328adf0a4a135c26982bb061621446c3829903ce2ae2402c525042e1fac26b84d3100a22dc15d82bd0616214447d87f704ce315c2b081b713e131de647827a900b149465d88fd0962129426984d504aa23e440282e110a20ad40f081dd193120161298251042e1fac65d86470c8629a45678c770432086c55e8aaf1466068c0f6815d0416284c52785511afe04ac2e6850f00d1149665d88fd09ae12c425284d3060e0abc45b885105c22baa137ca8114fe03fc0ac8a830c92085c13780b10a4a29e410c821f14fa289410980190131149607f8159150629fc1378649042e079c0f68a05019a201453d80bd150629fc11986470c8623f453e824f0346082c2a8854f0b9a177c2a28557195618a4170842305830984242847c84df08cc07f86470c92190c47e8217042229f410c852514f228140f380cd14f6068c10585510a9e17342ef85450aae32ac31482e10846109c1308a8f03fb121423f4159842e32fc6bc8d0714fa) (ReplayFast.packedGroup 6 0x32d211fc235047e2ae22cec05900ce2b2c55b842b1a690e76019836f011e14542ef859d0739368e1c68b08806304dc0188d958196033c0668d8c91a72c3c58b845111a5363654b83f315c9234e25684a51b1a2b12018c1371a4600c21a9c24b1ac500c609b803104722c1c6ca803105860d4c1ad88d29b3f0b6426b84d316122b841f98a9d0616363e17c88b684730dfc1bc8238806300c46cf4d2d80b234b2581c17b00ee2c0a018c13700620faa44cc34504730fb458740319b2a08e401883cd026e0e34587834500ee05ec02c80ab0a3a17342c685190bba142c6c78059000a01b2104cd53113100c66ca82c3026e134c26a820900622c4c1ca824b0902186c24e42099b2a08e403b817b00b202ac28e85cd0a8a08245618da1885218a2104cd95047201dc0bd80590156146c2ef854f0a3217742cd82c3026e368c6d040319b2a08e403b817b00b202ac28d85df0a9e14642ee859b0a160b0c09b8da1068a0e741ab836f0062192410483eb042e02cc1ca80991479368e1ce835704160fac0d18395159136861f58d9d871a0e5458b439d868a0e726cac1371a4636526cbc39106c9365609b8d3d0a463654120817b026e01dc02c80ab0a3a17342c68d970ba62b5456983eb0ba60e3456b8425066d365e6ca81371b2e36746cfc3cd160d3676040824100ee05ec02c80ab0a3a17342a28d9b1586354c0ea81d7033a0a5c14c821514de02e40934d9b80ee016405583151b3633443d8c0810a36177c27985190bba142c03b8059042a06740d48aa7006e004403680e706821ec26cdc08100b210ac1f580bd042a36660ce87f69b2f090403b817b00b202ac28e85cd0b1a2b5455b8ad308560cdc6734d95826e34f42918adb0102090c16c885f02f601dc02c80ab0a3217742858b0d1a5f34bc1a28d9387da2c5a697c08100b201b4019803707d628f455a80bd1a5d364614c85089b17361c5838ad306ee34045844d8786fe0de456a8d01161d360e119823d1571346e02c8ac115a602041238d1a9a7b0e541f54ce787da2b5a63acad51a02339a581c0e9053213e209bcd870796360c5858c751606290457f8d3d19f605c409b4d3d9632362c11d838700ee01640d18cdd88561fda520cb0300ee05ec1618a409607030c0678cdc94832c6411d8b0316160e1c0418ae71482240469e8b149203134c26a839909161264480846d11f1363e2128d8098eb361c1e58b191b062c2c1c3808300ee2b641218ac7047e10ac6c88c7515fe05ec6c74d91879603345734d8f960629045854b0396160d041a28b0306c62c526c6c43b11e310ac4784d8b8b722b1a63ac0590102090c1228cbf158e085417a82f1042e08fc0ce829705ee074c2a085dd0aaa096c573447798ea122c23b83451602118c1cf4b0181062c046c04c7580b20d1404183dd066a2c0618883668147028c5804b0580b22c3463a8b049b1301646554d8799de360a6c2c0cd06fe2afa6c1c3cb079a2c42639c26118e632aa19bc37700b20c5419b4d8180b20cde1a283369af732ac2a08cf91ae7177421185551a9a11fa6b8c0cd018628ba6afc0cd070a10a455f461b871e351c6af861b017e01946b7461b95c6135c26a861a9a8f020410a80211a8d186e03e8a370452086c30d4d5f95c62b5416c84d709a6135407080db153e0c2c6aeca370452355e10d87909a8f135c26a80810422085405f81a91a8d3536242826093db08dc4f64d4781b608aa699c081048e0854016839306d134b621187f699cf016456a8b0f0102090c12380cf19cd34061c78cff895a12940408243048e35b2677c08307260d92673c215068a2b0c0d4823d156232f605580371979339658c83bf14e926c65678a6315b22b6c1df84e31361337651d8d0b1629331e56c8a2d15ae0f446858ad490b728bc5738d0b10b5330e53a8b0101d20b0c0a144f58a5e2b3c11d8b0087d333c41f488e5028603a427a43e98c8e0b0c5318ad909c60efc1f44cbd8a321774285806c99672a540a68a4899630d14095806a994f04ac08f403180b200c40364c9b877e29ba64cc0ff1ae22a3a647ca37147a0f44641c45106c114be11c852e98eb00e41a0806c98e308e4161800d001e050c1ae820a957f0d1c520c0591a6525061e688de88d70efc27c446788ce11ac4a04529825a14a2291c523161a0dfc58949f18a3202aa3c8c2f905861e424dec6f504662b3a474c0ab196a14642ee85550a222b3c10c8aae910f221c05548a399e229f444cc1a30fed225e1c28a86911b02ac17c88879966098242fc85f047e090455e485f959208f4580485b87a22b8a41fcacf15aa138c1e889ca900b10ac31447f7998607523efc3871539178608683b68b8f17842e384a28d271a4c3ecc2db05c223923ebc85b12560b9445847b1957e0ed452342e985860ba23d0c3ed15f91e2e21184828f07016466f46f5847208bc56f415d806600d4515815d148d14be1208ada8a230be4130450980b214442d3854903a6002c00185088a230164288852f19fd1aee1c487d88d2b31d40eb4693911a0b7c426469195be0a64532415982b222da32ac0110156329c27945538a4208142d385528ca72aac56580811979191e54782c315b519160758cf48b2715f42c946359a9a02aa319cacb05862b7a2e9c081048515fe44c82e513e915ce0958a4c8ae30df405545578fa2)))) (q (q (ReplayFast.packedGroup 6 0x1294256843b10be0e6426984d509320d1428c851d0bba1734285858d0a8a0ce41f5806f0f16339403182628f17122c2ce426380b22b24672806d0006074c14b812680df1294256843b15be2ae45748ae709c610ac4e5400580660e6426984d51ac60e640198353000a00de1f58d80800b00cc1a2807700b200dc37a80ab0a32146c28e85dd0bbe173428585370b1a151446c82c3157a36bc655806d00de108c14b800509060cd405c811b024e29a209bc07700b21bd4055851b0bbe14dc0fd80310c6618f40a180e301d235ca01bc037026e360c1188abc826f00dc019834500ee016405580011a66091c3c58136800301dc02c80ab0a3a17342a2851b0bbe14dc28c85dd0aaa142c0188ab7159e36bc03684230002000c23e814303a6121416d8260806f2b7c5658d33048e3722019c3990062134c26a80330ba600dc2dc84990ca6098c0bd8d8101462b3c1c8848b15f611444e64263806200cc2e980370b720e6426984d50932194c27a834500ee016405585190a3614742ee85df0b9a142c2cd85370b1a098c46c82c31b4e028a46cc03100ee01646dc46538c662ba446f88e50c8f119447042638732134c26a8499159e2b2c56d848b13aa2734271846d15b20cdc1c88ad4806f00cc05e8395006e36046928cfa806f0e4c1ca80330ba602f41a2803100b200dc17a829705420aa42988263045e164c4d6820111b1098e1a2807700b202ac28e85cd0b1a14ac6de8af304c6326a2c9cae7077e2992298cad915aa298c18a8ccb077e14c42c98334806f0e4c05e839900ee016426984d5006e1bd46e245898296025a01bc3930066174c05e839900ee016426984d5159e2b2c1198dc480670d141cc8031095a129426984d50066126421d823f006e05ec051859d0916162456f459d93aa273423689c68b13016455c8cbd085633e201bc03309e200cc11f803703f601dc02c80ab094a12b421d839909a6135424c83450b3a16245638abd15920e441618da91aa623ca2cec1fb047e00c42c48abd1b8e2b222c4c07700b202ac28d85df0a6e14642ee850b006204d46d7806d0856000405186470285143e56f8dc715d108fe42f823f195900de05e80b7026a0e641a28033006e084410a8217005a01dc02c80ab0a3217742858367072e366c6974037894a12b421d84d309aa12642ce8ada806702f41a28059072a00cc053817d1b022b1c57382f105ea0bdc14b80371af62b6201bc0bd016e0854108819d042e3362019c395017a01dc02c803305ea0a5c01b8ac715ce08c405587d51a1d00de01b81fb0a1e15666b382371571143e01b80bd00660bd414b839300ee0164055851d0b9a15141318d891585098e03b805903fb02ac28e85cd0b1a14642ee859b068a0cdc2118c74806f02f401982f105ee0e4c05b834500ee01646528215042200a40d482171a1e194c1188ac3154e00dc036850b0a1e17742e685890ab20cdc131842303f9194e05e80bb00b22b8c3298315006e01b428585dd0b120cd41df8d73824a2992687c0bd016e0d1417882f7194a084410b8059015614742e68545196e32f605e82f5052e02dc6878ab8994b01645658ab7046202ac6d78d730a3100ce1ca834500ee00cc5638aff047a10a46d74033872602f405b834500ee01646528033042a06a46e48abd15be2abc1188cbc9b930e6403b805909a613546c18dc5815604dc2118cb3893a11fa652c393017a0d1403b80590dea02ac28c81370bba108c2cd8c7588fe12141cf4033872602cc05e803100ee01645658acf156e08cc0558daf0a32146c65984230bba177c1df847f0a16155429b8a63090a01b412e8c75006600d410b8a2d194a29226a0c37506f20ddc6a04da39b462b4c6e28af91616371e16184e311c937165868dc3871e2c226e0c395071e2c526dfc451160d2906018807716322b645208b1119070c546414dbd866a003418a812114dd36ee0bd8af89b73050c000806c9b0305ec0be8afe826f14742e6858d0a36177c29b83371b0204dc57d46958d2a02aa6dbc237195536d61ba8d390a4510962718425139536ce2c58db18bbe166219cc059068a0ce26d7c059015614642ee850b00da000c3fb4339866a0ce4188831511fa354c5894d9580560d9a659c0590a3614742ef85cd0a6e163409b833498eb02ec092817b017a02dc03b802901c603ac10a8143027e0b0c659413782f600c403b800d062a050c1618c74806304dc6ca80309ad3028c12682f109ae134c1f98d6886a7134c26a83529b5b02ac681811e9b57134c26a8d63849a358a1b2c36515f535b625684a5045a35b26d2cafd07e62a6a018c13700620faa692c2a905e9339e2e98ce691fb020c1b44331866202fa11dc48511fa11a44794031806204dc1ca823b09e22be211dc031026e0e541c6823b09e22bf211dc031026e0e541c8823b0b720f3457d423b826e0e541c684d309aa126401880a31b4a08ec1a2839106ea01dc09a8059095a129421d8d2508a236a4055813b11e623f423488f89a4b01645718d531a4936a628e85cd0b1a14642ee859b068a0cdc2158ab91b4f122c1cf4da5826e0e540188da50ba616e45674da5826e0e541c684d309aa12641a2803101460e441ba80bd016e04d425684a50876167410882171b3604ec479842b12022ae2479c8f711e5366e11f807700b2366c5718d358916) (q (ReplayFast.packedGroup 6 0x34fc57d400d826e00dc002865300ee016401980010ba626f4055851b0bbe16642a7853700620b0c31f81430282003400580e70296081410b821b04320a941f480511b8e0fac520405194b228f455a805105810fa601882c30c7e239403b80b3071a0e2c5208c8f09c6025452c805115690a9647288df09a6135424c8647162d04de00085d3159a04dc569426389c6125424489d4826f04dc00085d3000a2b5c56780370ca601dc02c8033137a02ac28f85bd0b4a146c2ef853700ca00c409a84d709a6098c34987d706160fcc09383e884c7174c15283eb136104de00085d3000a2b5c567803715b6194c03b8059006626f4055851f0b7a169428d85df0b3200c41c68a4109c60f9a01bc0050ca601dc02c80330002174c4de80ab0a36177c2a78537049600dc09b8afd071e120c2118abf15f104de1258065000a00c403b82c30c7e050c0a0800b01ce052c10282170436086409b838f19de120c05f861b0846036c6c28a34826f295451c8ab306a601440598094806f092c2e98ad7071e120c2118abf15a500060028653006601dc02c800110be02ac28c851b0a3a17742ef85cd0aaa14dc2a28037026e2be4018800503f6368c42f82c311be34e413184f589fe2b22131c0050ca601dc01882c30286038c31e88e500b232ac314829704c6048c6614137806e04dc57c4425895a12942194137806e2b0401b80050ca601dc02c800110be02ac28c85dd0aaa00cc01884d309aa109409b8b0d04c62744231849513a9098e236846904c6237a212c03715a504de04080ab0a3217742aa86950fee0a5c0ce86930426085c12d4037800a194c03b80590002217c055851d0b9a151428d85df0a9e14dc28c85dd0a1600cc0188137006e10941618abd100a028a212c4a5095a10ec018807711be239431f81430282237400580e7029611b41028a59160a085c10d8053147a0b0606d8094806f129400084ad0876217c0028653006600c403b8059006e2af456780a3010210ac4e287f7139606742328213042e32d201bc031000a000409b84a5095a10ec329807700b2217c055803715922adc16083eb084a2b1a160c0bd07161ec418a8ac2806f00c40028001094a12b421d865300ee016442f80ab0a3a17342a285190bba155401982c1010200dc2428cb504c2085c3498213052e06740e94037894a12b421d8031006e001403b80331b26357c58c42c195b629ac21588dd05ca272a09bc4a5095a10ec26984d5158a126458b8037885600dc4e34001800a194c00081370dea13d457c807700b202ac28d85df0a9e14dc0028dc3006600c416188e50c7e050c0a0800b0296081410b821b04321f6402c80ab0a3a17342a285190bba15546558d2d05c20b0227ac0050ca601dc02c81370dea02ac28e85cd0a8a14642ee85550002370c0198031158a2bf40d18cab1a5a0a5c23e86931a9904de00286530002370c09b8cff159d04de09b80050ca600046e1803300ee016411980ab0a3217742aa8cff09ea121428883f7152913d60028dc309e9194e0bd81711b4a3602000c0010ca61bd4019803100ee0164055851b0bbe14dc2a787d5157a0b0c31f81430282002c0a58205042e086c10c87d9945634ac55347d58a3a17342a280591b41194e37a800500ee01645628afd034605ec21487f6800300cc09b838f1a0235b4567817b068e000227ac48101620e9209bc033000a2b1456b8afd047a02041238215042205ec0ce821709e900ce019813709e10ce61228d46826f00cc0028ae5049a0e3c24182f5095a129421b82a115b900ce0198ae080df10cc4e5403395be05ec03b805900662ba412080ab0a36177c2cc800515ca00c403785d31596143c1f68a4080df2b9468f806e80672b7c0bd800515ca340409b8aca800b350401984f10009098e16f8260800b098c002833915f2174c1cc84d309aa00cc24c800500622c34569848b0586238219cc2630732134c26a803309320014018833889eb01dc02c80ab0a3a17342a28031196e1f640e943658916138c4ea4339895a1294586843b0f15098e0028ae0806700141cc8033049a0bd413182a115d9098e5708dab049a0bd414b807700b20e545608b0b046205f466a80ab0faa2b4a019c005073200c403b805915c200cc2e98353137a0e541c98d81160e2be456980ab0a36177c29b854f0b3231c41b6835e806700146dd800515c200cc03b805904c62af467f8231159e068c696848308fa02d40588485196a085c10d821914661f6c55742638732134c26a849d00ee01640028ae1046602ac28d85df0a6e00cc018847d04c60b0c0a1800b1a5a2b02131c00515c200cc2408247069e0002019c03100ee016405b80bd072a36045608af9047a02ac28c851d0bba17342aa85450066108c23f8485196a098410b869304220a5c6558ad280672b0402c86291a3500161cc8031095a129426984d5000a126401985b9195a10ec3c5859d157210ac01bcd27138900ce0198037000a098c2e984f500620e6426984d50932194c019807700b202ac28d85df0b320ce40518acf0916320c34083648673001413185d309ea01dc02c80ab0a36177c29b85190bba166c28580310732134c26a84990ca60d1419c82c311b10ce66d38ada84c70e6426984d5000a1264019803100ee016425684a510be10ec13180ab02f6028c3c58ade84c7) (ReplayFast.packedGroup 6 0x141f58005001a0b0403f8cbb0c3a18f40a4801f01da1f541238d8300b21f5c55b815d14c2291c5638079025634dc66f47d7801a0b0403f8cbb0c7a05240768d830de11f5626984d5090202fc3d8849c8de329b43788a508f63135c3ea400d800a135c006807f0c3a052400f80ed0f620d4c12580bf0fab038406d816e8f6300140068cbb0d1218f403f814901da360c6b7824703fa1bd65618a6f14a61bc614c812b0a111a26000817f02ea00c41f88a5c8c7b032c06687dd1ae107f618a837f00f6360c03f814901da038c65d80590156146428d851d0bba177c2e6850b09e614ac2a281fd0c7a194e5308a470d12329a31ec07f029203b40718cbb00b2068c0088035147e0a6465541fd80fe05240768cbb1492298c31e8ab6801b00140008a7f151208cc03d800d06a6092c24184231b0a05d401883f314ed00360008a7f07d6000453d807b046600c46af8a8c800b000402c80b7017a0dd41c78395000a00c40fe8cbb029200a407682150dda00345838a6d14a201ec01a812b19bd003605e80b703fa052401482150dda03b465d8001072a00c41c7865308460032376c6f5137a2b2a006c00d15ae2c3c57280791b09194e26984d51965191e00280591492298c56b8035196118f6095850283fb00041ca8031071e00141ba80bd00b229fc5448a8b150e08cc03d81fc8a5b016453a8adb159205fc14c8ccf08e5030e03f814901da038c65d800101fe016403d838308a22adc5248a6302560a6408e852d0b7a147c05580cb01862a5462b8a2c8a1f0004018807f029203b40718cbb00b22b6c58c847300f21aec29685bd0a3e143c055461b80fe05240718cbb000200c453a8ce515920a6427c850f8196030c12145018002326227fca630a522a5227ac0bd016e000407f838d1b3a0e445458b0f02921144014821515ad050625284ad08762b64120814080cf0dd400080ff00b2019c03c80ab0a3a1734295847308a22b0c537833114a511ce02c8a7514b20cc4564406786ea02f405b805900ce00dc55b8a6300f60a640558d030de10b060008a86801b0d140678375017a02dc02c800d006e29bc5298079006a04ac23941d9817a02dc0a48029042a03b40718cbb000203fc25884a5056a0b041c881d9084b05fc53a8a6f072f114453141d98a5e033c1ba800101fe01640ec824100f202ac28e85cd0a5613d402c842b14ea2964198c2990dd9076625284ad0876033c1ba80bd016e01640068b13158600dc5378a53034601e40ec42c1816e0524015839906ce0e5a121caa518ae28f20ecc2990256076444e424195b610ac55b414195b62adc53184e30532227209bc001151e29ec21584a5095a10ec12080cf07320dd402c8031072e2a34271868d015614742e6858d160103061df8ca6815300d4050c12b00d100de0008a8915aa345c0a4403182fe060c5398cbb1519003602c807b0a020cda000c0010182032c06680cf001a35c454b8ae500fa13c4126838f18a60cc2006c001019e03340658031001a00dc6c6850f15cd00de0188001019a033c00680cb1ae2363456f8ae9159601f4573824309c62ae401b8427139500de00080cd001a35c403e8acb04861092006c00d071e000406680c11ae201f401880cf006e2b7c161863d017e092c55c80a1109a049c34840a1801a0e3c00080cf019a00dc56f82c3006203046b8807d0c7a02fc1258ab901962a5c04f80a100ee016425884a5052e0ab465582bb02821522006c001000b033c0668ae4800304dc278813700020dd40028461049a0bc417a848309020bdc14b8485001a0b0467781e105b202a46b484ff0b3234dc563459980b231ca27fcae307022b9a160c001026e0dd46d5400d88c20b641ba803700a200346778ad5070235a456c423985f222c209bc23915f208e427f82c1026e00c426b84d3058616641f9830b11620be454e45998b3208e4585459980020dd411c8d3900020e0458341418b4e066c29c814b028108e627f82c1026e00041ba837f155200041c2837f00620b0c2cc8d23047116660fd84d709aa2c446858229147614c610d879489ff00145848001000a0dfc1c28b0f1a462c52160c2c115c111ae34987d6858300041bf838515c6348c5734137826e0b021f4c2f90fad0ce61f68b18858336d400042a59a122ba209bc00100a22b4c1c28d871a462b62028c37519fd00de5728acb0067091c6a34001800200cc278400d95ae09140064033800200cc002824d05ea00dc1178051026e0e3c24181e10002093400282f5006600dc1178051026e0e3c240848505e20bdc23082d900ee01646b48ac702fa221a09bc29700ee2b14154835314e2370c6e080e902f211aa028c033006e08bc000824d05ea0a5c17882f7000a01dc02c8cab0a9215042d385dd0a421554055826102fa12146e08480806f000412682f5052e00cc0028059001a0e3c6778339006e0aa46738ad3068e14c201bc033000a0004126800d071e35ba006c2f5052e0bc417b805915ae02041218cbf042a2b1410b819d04623362000c033000a00c403b80590ca600042e989bd0156146c2ef85370a9e00dc09b800d15f2368c4de865300ee0b0c46f863f02860504152800b01ce052c10282170436086469c8dbf00a1003609b8037000a194c03b8059006600042e989bd0156146c2ef85990062003457e80a31906))) (q (ReplayFast.packedGroup 6 0x12b42528ad30876090441f400387a22bca000c00d000200e4001400d8006341c001800104920bd415485d3001a28a467e806b0a0100161ca83528003000c0008083000a32ec0a4802b06d202f41c882f105ea356417b8297006d001600280018002000c278800319760b64230824d05e20bd46ac82f7052e00dc1ca8d691b5500de03f814901c618740a58cbb001a00dc2948181154500de52e817714e50006006809f014e000c000805914f629fc01b8081197e091410a821705e20bd40ce8cda806f0004544800d013e029c001850114fa093417882f505ee0a5c2cc80a5090a1524240847f0b4e0e3c211859115160cdc543400d800600340368037007333bc2dc4037801a020c01b814900560da405e8375072608fc01c4037801a0016001800114f629fc118800509e100360368003001a174c01b8d07000229f41178a7e806f000c006824905ea0a84178806500b2135c26980a100fe18740a48d1301c60c3c0c980bf06ea02a4055807900f600da054c00304920bd4150829700b214742e6852b015215cc08e40a98006092417a82a10002081a050c003001a092417a82a100022a02006c00d00db18f4066800114fd0036001800d045a0bc417a82f7052e01b403f8cbb0c3a05246ac814b0052038c10a855909fd01b60008a7b046229fa006c00309e201b41ba800d00fe052400f861d0006344c12680bf0f6236aa036c003001a35e401cc07f0292038c014861d029632ec001805905e20bd46ac821505ee0a5c0a284ff00f202ac28c851d0bba173429d852b031a047452e400d80060b640008a7f151229ec006838107060ddc5468d69151500360008a8900f6000c02c80ab19aa14742808a7d0b9a09342a28d5105e9000e0008003150601fc0a4802b001a0d9c57d400d8002000c16e8a8300fe05240768a4f025618f46bf80ff00f600e455e85d3159e1bb422880a3001a1e0c0c0817315fe2a6c035c39507e60d4a01cc07b0002000c16e8a8300fe05240768a4f025618740a5863d1afe140c28685df0a2a00e40c0817315fe2a6c6d28c5714660dbc047403980062b7c00082dd150601fc0a480ed149e04ac31e85030a16177428c823100f60164055800d86ea0e041f58afe800700040018083001a01942e986ed19de00e46cb80308073020c000803900da2a1a01cc08300d600e4036cd95029100e6000805914fe296c6788a8f019a0e1c05585190a3a14842ee85cd0b4e166c2c685bf007223f41888317150a0d0419a83bf07d62a32035c00100b232ec53f8cf1151e03341c380ab0a32147429085dd0b9a169c2cd858d0b7e00e447e802b024900e60008a8f070e29fc06684d309aa0e2c1c88a8b09322a3423b8364801b000c000800d1a4600c2006cd830006020c000800d15c22a1c56080cd1976052407686f0801b000c6c18005010612c4252800d1976052415a802b06d207641c5839114e22b1458b8b150532138c1df8880801b360c002800100b22a3c53f8a7b1a9e0e1c066800d11fa0c5c54283411b5e33e400381d4801b00041c58391026e2a2a002c00100b20e4c69988fd00560c5c3e88a8514fe2a1c53d8a7d00720d04066806d0a1617742a08da08007000407f80050006174c2808cbb084a003458380050006174c280807f029203b431e8cbb0a5e016403d806b0a4602aa035c00101fe174c0fe80590a321774285806b08a202a4524406b8a321774285805901522962001c00d058232ec001817f14d9000e002800d10be0b0403f814901da18f465d86f5000a217c00682c1197612c425282b500d6000c1c0838306ee0ce458b40038fd601ec03f814901da038c31e8cbb00b202ac28c851d0bba1734285852b08e60304001815d14c20284523400380f60164055851d0b9a151428c85dd0aaa144c10b800101fe097465b84630d261fdc0eb83570006067c14c809114be088451140c180b229945258331157101ae03f814901da038c65d80c30a590036002800101fe00342e98501197618f403384250a0201fc0a480ed197614bc29180590182050456a8a6f14a601e401a812b015614642ee850b113201aa0a0c3eb0a5e016403d80ab0a32177429d850b000203fc65d81fd00fe0524076861d02960e3427a8647073a1144510824305f20632060c50100fe052407680e31976148c00080ff00b2050403d80ab0a3a173429581fd018211446728ca714b1030602c8a4901822b620fec39714e9050602c8ad514de294c588807902560efc6d6406795c62b2c2288ae8801b001442f800d19761a24002885f001a01fc0a480ed01c600a465d863d00ce0fac002885f001a01fc65d863d029200a407180ed00ce148c02c82e7015614742e6852b0ca6001442f800d19760b9c03f814901c612c425282b50c7a148c0a081fd0fd6085c10442e7894a12b421d807b162629bc5888d53077e19ea104c4a5095a10ec02c861b196e32d421588f705b61a520fecae30d2229942c9807b09f10506006807f197618f40a4802901c603b4033852300b207f40a0850f00f20822033c0bd042a019a006c4a5095a10ec291800109a613545478a7f151229ec215800d02ea00c453b83f309322a2c479848b05ce27d2006c42b00f6000453f80cd157d00160008005001a1f54032835304962a1c03f861d029202fc07687b08fab00341608cbb0d12) (q (ReplayFast.packedGroup 6 0x10cc244842713e9003626984d7060e002c02884ad094a1354006806f01ce2b1c04cc49508660262073c06f007212b425284d309aa0aec24a84330912109c2bf88f2813f087c0638cb681330f44271859d13a2118c4e5406f80720bdc6c1817b00ee000425684a509a6135450f8ac9163207b402e86bb07a201bc51e804305761254219841b013e0a6404c8a74813f2214444843d110502660008a1f00c2020409180290426085c6578c6b162d01be55a80c7043e026201ccae915ce0f442718ae9157212b4252842700dd00360058001013e00345058ab7027a189c0ec400d80160564028800d0072189c07341598016027c02881d90019030610c8794813f00045078ab91596090407340999592017465b406d80ce18cc0ac400b89a6135c18580511b0605ec03b8001001628645618ae316262a7c02e82f901a201b40408099018214fc2de851f0ab602ac233851081332b8c54f80d100ee135c51b816b029e1cf439d846f07c101b65718a9f05f2000450c80611626134c26b830b09aa093c56a823f058601f406b88b7117a090c05f8465071a126445c400b80a2360c0bd80770016027c036809903162a4c55283eb00ba1f7c04080bd071a0844550821701aa34d20c5c0811b0605ec03b800105f203440c58ac9141613ec060853f0b7a147c69480aa8317034417c808102f601dc02e818b070602ac28c85dd0a7603040bd807700ba0be41f58081000202f41c68211042e33da0c5c05d01a20be4040817b00ee000450f80c10a7e16f428f80ab06fe2c32060c0d7008616240c8406d89a6135c18580510182067417c818b159213ec56383d10c9a01b20cec4d309aa2a9455183d104c5062e26984d706160be40c583cd124a24ac2328d05124d062e068805d1b0605ec03b8b190d760f4405581d707d2147414b85cd0a8a07b40e9819f156903060008a1f140e318c50e82f909c624aa04fc4d309ae0c2c6c1817b00ee2ae454b82a515d201740368ae7013e0faa054c05d03a9027e02e8a97010202f41c6821515ca2b840ce80d319b90266668808109ae1354660821080db360c0bd807707a2138c49586e303160f9c055837d0b49002e26984d7061601446c1817b00ee12b425284d5049e026404f80a900c2030403e80d7017e0e3424c8d2908760814161806d028a146c2ef85370a9e081c00583cd0285081e1058451154a0be424688b8840b2b6c54a8ad705f2122c49c40c180a2134c26b830b013205ac06082c309aa08a41e682068183360c55b805d041102a60008a1f141a281c22882c31b1d026603386331281014626b84d5013202041238211042a00840d4822b00a2036405f8037871e12b425284d309aa127401b40518132135426b8081048e084410a81a90456008410b8d8302f601dc000805101520e5405f80d7040a283a054c4d31b0605ec03b80c1015208160008a0b140e328402e82f9196d030600084d3141e02a606b80bf071e0ff204fc0c1013d02666c1817b00ee000426b84d5015228645618ad500ba068c1618245040a026411281ed15dd0a86030807284bb03541bd80aa840b2b5457184d709aa08a451b821b018e1e54102879d0a9e177c28d80ab07be2c441f98b0f06f22c1a122cad505862b8c26b84d306162a7c17c8d3d048722c445e8b1107ba22ba11fcad515c6135c26a8d5c815302a41fb823e83b30b0c6c1817b00ee135c26a82290486076410d80c70f2a18643cc83d106b62b1c05581a30aa5090e0008c630a6227fa120c2c301c20fcc00084d709aa283c57383d103ae18fc0f6822515561e5410e8cd7145d08b6161822c847f02a41c783eb018108b617c88b7045a22c211cc2f9116e08b61ab88ac841305ec03b8acb145a2a540a780c705f2064439d87350a7e0d6c2b841fd8a3e02aa060c4d309ae0c2c060815d0086317a0aec4d709aa08a40b5815d058607f410383d11546355c51d420791621e5417c821b144d07f654b8a2f15ce053c1e8872482bb2b2c5168a9515b2053c17c83d10e6903060008a0d141e281c63182c3047102a626b84d50182057455b82c3015207f404c822503da2aea0fecab9156e2b1426b84d5045228ac1b7821b0f2504f609e8ac682bb030405483f101cd05161bb87ac8133010c03e80dd0131039e02e8d8302f605140fe82c3034604f458a837701cd04f60a2804300fa037426b84d502b9039e06e807715ce0354055851b0bbe14dc2a78205042e352c6ba814b14ae039c09e41fd808601f406e84d709aa2b640aec3d11a3a075a0a2c4d709aa08a40a282c303b205745728b1504360f443ca41d989ae13541148a2f14760f443ca856103da075e26b84b1094a134c156830708d505761b78793119e086c1e88ae6828b135c26a8229096212945658a2d15b22b5c1e8836f0f6e233c4ca856105ca07b4156887482830ddc05580d501a62a5a09bc0430187035c67540c19b0605ec03b80011416286c5068a0f00ba03541bb82c3034602ac28d85df0a6e153c1028217043608644ff8a0900fa01340548d7501b2280404a80e7029604f2054cd3d013d029e26984d509262c5c51e836f1331028642880a11099000e001846a801b003456c40a58c6a0242050c3571095027e26983fc80db234c5844039800212b42528a0b1426286450f82c308a210ec4788a16806f10dc23f400d95b6) (ReplayFast.packedGroup 6 0x14ec0c68129148a0864524406b800a2ae45258aab0d22067c3e5803880cf32ec52e8a6514be05d406882f9196e085c10c87eb14c501460008a13141e00ec1198050807701ec30e81570296315c65d8001141e280c2dd89ff140208cc02d817f0076019c04685150bbe146c0a280ab14360e041f98a1c80cf000410b821b0fd62832028ccbb0002283c6508a03140e05fc17c8d13140204a40008cbb1406016c03d861d0296063429f85bd0a3e02ac1ba838107d6287201cc0e502520472006c0011421002e235835714ce002c14c8aba801701bc42c400580b6017453040038002002c0018a0503d62a02001c00b0002003400181850016174c26b84d309aa0144161800503d607a41128aef00720fcc24e806b00ce134c26a83f3093a1294256843115ea2bc448088f280cf019c5748d8d090e23e201cc2c315ba2bcc1e8879504322ab2002c0510586000c00585d3000200e4002806d03ce2842036c001141e135c26a8a09044a0302002c00118c6319400240398002283c50c84d309aa287c09e83f3093200e2028c00b0ba6000450681eb1599000e001800b0002003650981eb15d5000e26984d70616002c2e9800109aa000c50c8ae3153e2b5411f82f9058622f445b8243001a2c4c23284951171003602185d309ae13541ca8353027607a411240038016134c26b830b001a000c028806d0586026406f85d30dda1354291808500fa07a46744085858605ec2e98cf1095a12940f581e90862028c04284d709aa08a45748aa50ac21e42036c17b09a6135c18585d30dda33c426a8acb15b62a541c180d105f207a424a84890cae23a2028c0030016134c26b830b001a174c26a8051058602640f48225013e030c036409f86ee0e0c58b406d8016174c26984d70616000c02882c300da18ec32183570c6d01b626b800b0ba6134c185800d03d207ac0018051058605ec3768cf1014e027c0f0806d091a2bc2053c4ad09aa106c0538085813e114411d405189a6135424c8acb15b62a5456b82f909160f3449340038016134c26b830b001a05ec2e986ed19e21354125800307320e3c2408483090a014404282c3013207840f581e908d6089405180e70276027e04f8141152e031c513414181a20314517413b81be33aa073c37f06b6367a051c05f15d9027e05585190bba144c04f8a97155628bc0a7803d043a023204fc5611969026602280431a863444392872b06ae1c8a042cacb152a362c56980d100be2232028c24b071e120c1cc84d309ae0c2c2e9815d010a078423583d1198e216c55182c30471000e005824b09a6135c185800d09aa0d4c1ca8cb303c207ac001400d8ba600045068a0f045a281a005c09907e202640058a8900f62a0c546800d151e138c0288a81151e29fc0008a05095a134c26a81ed014229e424a841b150a122420989e880a32a3c2718a8914fe03fc26984d509322a2c1b2848b06ae26a2006ca8300a2027c5408a7b14fe0e3c5468897006200045028d83095a13540f680a114f2106c5428413001a028c0638a25008631ba051c19f00ba1fdc65a84230432039c241400d94fe0e3c26b84d5090a0034240825904ae091c112879e813f29ec53f8a8d112e2a0c0188001140a01746c184d709a60bdc18381ed14f2027c3138a2480a32a0c53d8d830002281454580a300a1039e1238a7c81472a0c0188a7f00ba2a3412e85190bba155406a82f7091a098204cc00b14f60174544807b1506360c53f80ff14ee05d417c80d1013232645478081070602ac28c85dd0aaa32dc288821708c636641094099950629ec04c837f150d0266068817500f60264242848d001a2a2a04cc0d102ea0174446403381023162006c05d071e120423e82470846228a005c4d309aa01dc0058afb157a2b7c00681850066028c49b809907e6369424c80d50276039c575413b81462af425684a508762be43c5842b027623ca073c001142607b4557819f0462017421387f681330264019c3f1157a01dc6c08aff07020f445758001142612b426a81ed0066028457b841f1a022abc56f84d709aa2b3c112821908261f0a050c04918bd00ce56f8001142607b4557819f0462017426984d515fa03543fb84230066091c659403395be03545578acf0432123465a400d80162bec00683cd0065026657f83d10067028c56f84ad094a134c26a8495086612242ce400d95d62af4006803307321e82019cadf153603440b88abd0462017403b8afd06ee050428c85dd0b36123457e839f06862be2006ca9b02e201dc57f8381001a0e3c019800114260e3c56f80d100ba08c4055851d0b9a1514567809903da23a204cc23100ba121423e84230c51003654d817100ee2b7c068805d04622bfc1c080ab0a3217742d083d115fa05441b683d88017002c1f8800c80df028416f887e80a303740308d45033500e60008a0d14360b0c2288622801b01440068b131622138c5898ae3158612b425284d309aa01ba006c00d00160144073803901322b1c25684a509a6135424a84330912109c49c88f305be27d204cc4ad094a134c26a8098827b00045068c631b8e2872073cd8302f601dc00084b1094a287c5648b1900c201741e881d708d607b414b82b5156a31a40cf814b03a615242d38539027e038c092400d80a212b425284d309aa00345618ae316262c44271806f892a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c030850d82522d02281c0630a0201845a945018a0204b40978bb68a032f040958bd68077018c0308b2700ca2cac05c801f00420bdc16782d105fe04040638b31165a2ca414c803a89ff2d1c0948b3689fb04ac5f444fb825a301227bc06300c22d245ae8129167113d60cf85ee89e706dc0f944e3825a04bc5dd449b831615b224bc5ff0bee0ccc2fd447580ca101421b40d78462084a021c04301ae0a8212bc0b30162120a0a1c3d10285057618e84b88153125c26c849a80d301ec22881a3042602a4034854b04ae057423a42a589ba05ac152816889c3101420c44b184ea041c14944a585c20bf2251c04f013906360c685ae8943070c14a43e987d2124e243848d8c1e0f4c306448787ae0f54334442b80fa0204215447784ce03ec13e447380fa01fc0b6446b8ba232343cb4467899a17221f4c2d1032e0fa221dc40103fe0d5c22b443380fa020403f8b9317ee086c5fc442b88b608a21efc17b0aed06ce0d983de884b130c21241b383662f0c0a98b9a87bf0f7c5f943f387e60a72212c29d082713441f9c5070bb508e6261826b04fa08e414e43e980fa01fc0b543e783ca17a21f0c2cf061d0f7e5de8155172d06ce0a6814f171906c60d881b309710f666a482d70f5508161bf8315041236cc102439f898a139a1cec04705410e5e226844912f50e462218447087e25ca1c6c5e30b9d0e1e200841485d30ba4626438381e61f421bec40b099e12e21bbc27105aa0a3a1b6c5630b050da60ff846518350d9e1728c9686cb070c146436181da031a19cc46509cd09ee19c868a831b063413d4339867219b21acc2df05910ce61ac85d10a660f5c30883390c810d7e276849486bb0b340e4829486b713ac26f4359990e1a321a9c27105210cee2ba856302650ce6346807700f20b2c6bb82c904d218c416c82df0c5e194415b82d509de0cde0cb8308866b137426d8492866313b418743138ba21342186c30d04f90c462048407005d0c3625084d0860b06541fe42e98a4a0bf20cac195017d0b9e086829285bb09a4165405d8802115a003c05d0b2234c46668d3b000e02a2161cd5b0b15048602d83bf041a31b409042c1816602c4240411d82fe0a6408e4091819200fc1b980908567013c67542af85aa0a32155c27105190a960258cea84c7004c3d542618f8a0982105c3130415098614b814484bb0934633425b84d20b1212cc0b105e1089e08181bf005d06ae14b82ec80db06ac0e7406780ce00d40364223844e1374111424f81b233aa0a0c1450f8e0502122c24d017d090e2ae80588483012c04e423f806a01b402c423b833e0bf211cc5670abd01460258050845b0aac25582b2842b05f4670421380ba1fda108c05d0d29083e11e8b02841b0e0465c403982e600e201bc0bd006d01a611b8d1880030004631405980b201a20e9c05d03a5024603a8090827f01dc09f414380ee050a105c05f0669082602f833a8243016c090411f80b6047a08ec05b0239081e03d835e811f01d4047420580f60d820f2c5d50a6907662ea856a83af17542d640118b9a00420eac5dd13e1067e2c38584833b161c2bc418d8b0e15920c5c5a90b3d05ee2e185b682eb170c2cb41498bca05220b0c5e50b6105762be85c082b316f42d241578b7a14fa0a3c5df028d05462e584a282931714251401189ee00420a3c4f30021051602e8db6828303a402d87a6827b020463c413b8102083204ec07d0139049e0418366824b01940f2412381020852080c081041d03fe040821281cf018c093409580fa025204dc07d0135038e0318124818f01fc0a3403182f600c2061c065188d03060008a1e8157000450e40a78002286a052c0011431028e0008a16813f000450a40998002283a04bc001140d02360008a02810b0004500407380022812037c001142501460b0805080db14342ef8527020101ae031812280cf0334281405180fa036404b403d89c2134201dc23d00ba05ec1748cab0a8a17342bd400b861a136c1824003807a2bbc001803d15d5000e02880030c3a055c62b807b026a12c42528cbb007a0abc07f84d309ae0c1c01d846b06b60d5c00585d30dda299c02d817f00ce07a42b08aad149a28c402080c70149019e01e8adc80a300f45758003007a003403d81350962129465d82af01fe134c26b830708d60d6c00585d303d21bb402886ed15ba2a640bf805b01a20be46718cb680a301ec65d8cf300cd002e00181350962129465d803d055e03fc26984d7060e002a01ec003197600040288a1915f62b8c53781eb03da360c02d8ac315620a640cf81d30a92169c28b806b18ae187451b814b00ea031c10f803d011901ae0018051000228640f58ac303da2ac40cf8afb1b0632ec537805b0532074c2a085dd0aaa12c425282b515c604d407f84d709a60c2c54f80d105f2211c12d81ff042e1fac56a405180fe014403081eb03da01ac06e8149002e01ca035ccbb000a04d403582dd157a2a6c56f8aaf02e603443e8819f046201ec09a80ff01c603b4527804100de1fdc0ea835900d901be2148af880d7134c26b830b197612c425282b500f604d407f846b06b60d7465d80051b06019c03f814901c603b40358a931522290c14c819f0082074c036c01109fa1522035c07f029203b430e814b02fe360c65d800500d6034417c80ab196e146410b85dd0fd6) (q (ReplayFast.packedGroup 6 0xa642f8894480d30f2c09f40678002002400783f701720194033812b00d20c041f8834f182a30846228231019a06040d5850880d3019c032834f182a308461d8231019a05fa033c063010900f61a6855c801f01a45ff800100d2002400f8067029600f4000800900d2003c033c06317b6039407b852b00ca019c5fe4085869e2fba034c085011e01a4004800100c62fbc072812f019608fa047c0690002007c0a5814d010a031c5fd4085869e0022034c06902e6018c0bb83ed17e101a60048001025e032c01a8069048614f2034c009000204bc065801f031e052c007803d818e054a01cc3f509bd003e0a58262801301840518001015e018c0098b6f168a0394007803d16b204a40b9811f127a14f40048b850072031459283d900d100e60308063168a05cc09480a3031e00e40aa8069164900260308063168a05cc0728129023e24f429e80af0026034c004403d80c2018c5a280e5007a065c1fb83f1170a2e1c2f98b6900c2018c5a2818106f601945b080b90462035427c829705320bb201ec06500c22d840318b45015e007c1f8819b170e0c041fb8b6916ee2e1406a837b041e1502007c061001e2e140008063168a2dbc0518023002600f408d812902322d641fc83f1170e0dec04784df01761174195808481770dec032806116c202ec293811100ca01845b080b900ae008469d87c5028a0322088c0b900c2008403c80c982022d9a05dc0af00c2004c0648ceb1649023e032806116c202e4057805700420c0c0cd816305ae2c940808075019227b45b3403d801e00f41fc806500c22d840318b4516de028c05c80af0042181404784df0606066c16a82d702b60afc0808b4f052e05045b3408f80c2023c5bd844f0a461802047c321010900f6302803d09d6113c300403d800201845b78b59001e2e1406980390146137c2fc839b0c02148c28e8b7b06d62e0a01cc06100c62d140b980e500ca2d8405c8057007a063c29e893d0072047414b82ff16ed00f6030801f029605342a0400f80c2018c5a2800107ee2d6409483ed170e0f0403083ed170e0e64302806509c2111c19085ff06a210d42ca817508c2182462885d7007a139a004c18f029605543d58b24800f10a411880d1000e0824004800f01ad0216030803b887202145bd40018a1600ec0308001007e2dec5ac83f7010b0d245c2403f80c20cfc5ab83f708710006285803b00c2000429d8b6e8003144c285803b0a6201840008b7b007e2cd2034c3f5010a137a01fc06101460d245c283f5007e2c9404284df0aa614b201fc06106922e141fa8063168a028c0bb80b900ae008403a80c5007e01a426f82890aa604440a5815f0a3204045a7829716ce03a411b81a303a6150c6ad81470646023a034c0b900c200842a4845b091e14745b4810117122e0c1188b670712109c03440018076142c29881850a260f6c032800109b20ff40b28429077e19e433f8435089e123c33e408589b202ec057853f0749000629880010076142c289808509be0fd42aa83bf0a891556031806116860cf45a34439868610e22a2c03b0a1614c40008513010a137c275855480030f6c05d806300c2008c00f808d11fa1f441df80010ce905960318061067e2d0a042c38502ee0184214833f16660a24088854502ca0b4403c823716460afc06280848a27142c01d806500c22d8419f8b5e8a170d342894111803e004c08840598a160162289c3470076144c2aec34f1881144e01d834700c62fb41fb8c07025a1814270c447089e11342ff86010bfa053e22c84e0810b0a5c108403b8a6215740a7834700c2008c00983b5010a0cac0328063164e2cac28983bf166e10a42a583f50cf2137c23a84050076133c20d81c9057d1586031806102ee060459d414f829e0ed45e98061069e2cd2130c1ff1891053e2ae8531076a0184051854b07ea137c1fb80af00c6007c0098b3517722f1c0c0812d07b2053c0638061166a018c5dc812d019601945e580b90042052c16b82d105aa063c08082bf0a7a09845e6455d80c20ed4597834717a1156e05d80b9004623f462980028ab30efc2aac67d089e19fa2a9c01f00260b4c16b81108427068c109454f846e18822a5c0bb015e148c1d24549815e02ec1d2417f82fe36422a0c0c7169d14fe057801307b2352429bc45b09bd14b605780130a590bb61768b768a6314dc030853f0a620fb45c3833f076a2e02298c5370a7e14c42a045458172018400f801300420a2408883b505ae04045b2453180c20d0c29845418a7e14dc0308b8506920ed45bd453f869a14dc29f83ed076a0d3c1a38c408a7f0d1c1da8c428a770cfc5b645398ba2323463f453780c214dc59a8539069e2f4a0a7cbbf178e059c0a78b8e8a7314dc1f68bd48a6f0d1c29b414f829e17d229bc061167201841f68513166d14d6202841a8a630ed421cc33f16fd10d621c84a7086914be5f2812d180514b60b2809484c702bc13141538a5a2fd40a98b9c8a5b05540a68b988a57018c5ed812b178d14a625e84e48a4f08c45b445238046004c22c832a8a430b7c64a451f803e1f4228ec0bb004623f228dc0b905ff0bfc179451985120b4415f45178a2e2c7c0a98b4a8a2f05540a68b1c8a2b01841a18b6e8a2701841a18b348a23018c03083431689140e03180610a05143e08b81150ca9140e2808503165e) (ReplayFast.packedGroup 6 0x59c09a8483049612c40f980f3036e105c25c84bb072e083408c834902760e7c06780d507e90e7e1e988d4872f13442e88c8d072e0dec3cb8456872f13442e88c8d00ea098c1cb82df073e111c46e83d311a10e5e205839682431164275849d074204841e044bf88b2072e19481ca882b0b44276835f093a065c1d08415061512c61fb87d102cd125e33983d30d0904661f88118885f10bc25c447f85a2065c0b7447d85be1aaa1dec329077910e623d81228807100c4a343919a72000a031c0630721040e16a816f02d6040c21c435983fe0d6223ac50116a61434597434986921efa22bc8d707a623920b1c35702c5114e0ad8002887b0c9c1d683b68433086412d443980fe00ba10dcb9f181a086c605440b8f2e102a214c2df058d087e60e8ba7043e303a0d4c1a901fd109e07182b0827720b43e488e30276273a1e7c5330b8e0f3c1634415849a120a205c8b5088e22aa1f8c3f10fc9100e48182db11510fce16f82fc82b7056c69c43b9897a0fcc643413b83fe04ea13cc4cf04f212e21ccc39907710fe616f884887eb1fec0ff883c87e327ec0ff890287b3106c25a840708120a4c1e3c103005d0f0e1398275005d0ef616a8327077909e613b8279005d0f06275835b092a32740014263897a098a03ac4bd00e90ef608683a6877322ec1728862874f12c41498273005d0b2647d846d11e9046648181191089033e16f80cf05910e7e46183dd11810e6e16d86be87330b8416f885482771e5c16f813a872f20041ee87fe872312fc4dc438d901e0f4c4054385897a130c453437b905e0f4c413436d82de0d9e06d82b286bb1b841e986dc86a302c4179434f939e0f4c4d2434987a61f22191c8410896206218ec1f7073a07c218dc44113e50c0e1ee8302862f0af4198431385c20bea181c3a918f50bfe3f081bb10810be627a84e682af0b840ab814085db02cc1f542e9889a1ff201cc40b007106860d083c6822312f408842dd89da0c1a0c6c18d070d0a660df81c7005d07f61e9899a82ff130c0bf415983fa05641f241a5874e069214bc13502d10a26086828e81cb0394143c40108a909fe1b6827c84db117c26f426398aa13420e6c109039a0a4a0f2c13503c9093e202841c8487133c21b423f88b214d211ec459084108ee0b4824f02d908c602481f28397072c210422d84ce130c14d4227886e10c40ef84808423113c409420f9076113c40a420d92520f4c48d4121824223f2104c3dd0a5107960c28168824f0c5c09341d783ae1124227897083af2784226898083ab1c3c1eb882083a7118424a41af905a0f4c41241ab84ce32420d2c56303ae09fc0d28414834f10240e0841a834b0c8407b83b6834731446424191903a0f5c385412188b204820b1c46d02c633141cf418f82c6331423684c509c905fe13385c7062505d6202815f899e057a0aac155189905961338d7c82bb0c6c0ae4163880611b4229404d809a1eaa0afc1e1086d056e1c583930931055e11d85ee82ab099c63b41538892113440b4151889211343a5414d8312050a0a3c4490896260a0a2c2db05d1050e17082e88283132417084e6827b078421a413b9902096a090c31d1951047627583fc82330b74640879682230e34268410183ca16d422b40f585be23b205cc0b9005d03be29c8c4c81cb05ec2f584e681af11a41cf40d585be33b2069c74d08921d2a067c54d09cd033626483668197071c11340c983020482063c17d0285031621f83968177017c10640af89da0f82047c2e11909021606d83d880cf0af41ae402d816202cc080802d11f9019625a843680c7132c26084c713ed01862258445089e277202cc05912fe118c4c2405988d211944bc4057887a112c224897c807f25d41c8896e807310340174035835e04f2011c0f50fa100860778cf480270b5c007c4eb0a6d00260d38124800f11f405e847e800300241a3800f00c60184009808d0012008c01c805900422c6c03180610026003c1fb83ed1692158459d8001018a0554030801300c6019459e800908520e1402b8b3f000e08c406b83bd077207f4108826d034a05440ab850703220be414e40238a960592007c06300c2004c0078511168d004e0048347000200240098085025200fa009c067006a002400080f700ca018404780850256004c0118b5116b610a41f68679077e13da011c06500c20fdc5b1842907e219e41df8b8a802704ac03080230026148c2a58b5b07e215645c5402380c20322009c12b017602bc03280610046007c00984df0656101423a841b099e0a1c28d82bf06060b445a88b550f56031c14c85170c1503261fa83f916b502ee030855b012d023e0008129010b002403285fb092e18141df83c3086a1184304807599161392033c3430011008603b807500f202e4030801f0042016458e8b2102020b5c0634059815e004c1ec4035800203dc01a850300c20024031805916820d141fb84fc80b3018401a8001025603dc28183f700b100d60078061006a016628a8b70806b0184031800f168200242fd83bf07da2dca007c34700130004031806717ce0024095800f006a0fdc61880cf00b2019c004800100c62f9c09580e5001e0fdc61880cf07e230cc0c0837b010a307c0328c1300c2015c010823103aa01e403a8c17175607bc110813a810b018c5f380651826015c1168c25047a))) (q (ReplayFast.packedGroup 6 0xe9e00083a68533000414c41958002065212ec00104b902fe00080be805f000401745138002312a20ac533082a05a2286c2bd059a070c2864511918a1124464450f90de1124438450d841607e468a830e8a170f4c4b543bf87ae0f544a54091877e02421e3c00102120f1a23bcc8d08ed117627782d115a109fe0fd82928307045c0c1842483f712dc1db4001800219641e9865c83af11740fd40cb88b609fa00fc02b003e0ddc0658246828f075c4f1814713f1128662583b689330e8c24c42c391d624c429089e8818f031c5b5420b85a61282048c20b05860242215c94d07ae1d12154c2a907d11086215842086ef0ae41bb4503857a0352173c4b7075a0ebc14c82e689f700ac47e435587a61d82191c2db06aa0c8a26cc0bb11991316262873507a61cca262c3d507ae245224bc909089a248a249c76908961dda186c74f089a1daa171c2fd0b02160c64682e306190dfe1bf86f686470b6c265415382a60c8a246cc27183a122c6154487898a11b417c43c59aee1534642420385be0442100c201040505460a8876686f30ea41ee83c480d305f4034420b86f2082a1ecc2d507b10c0e263830280c712f40314009801207da23ec3f30a4a321a239c45b18b911ae16d846288d30b440c9830e881f0e5c20783d083ab075441e446384d6119a107c4c705be154427a84e883ab0754107429781ee0a5a0eac1d5107a2054082844d106510ce12581f6885f0624627852507e510b616782dc885710ac4f9846d13f110ae232846913dd10864fb89fd08c627ea064c0c916d5105e0918222881f0e3c16782dd06620384122440383a207c21fcc11b053d0fa6124812487bf11ac643431b89da0ada178c44b0892262a126c24d05e23274168855685e3139417840d98162066a04dc0d9013505ae16d82e51225012e0b5804b02d1018622a83df058900fe01f80610636113422389da863701844f3840f00c20c6a1e8c4ed08b612721dcc41d084212d426e8292873714142ec439985a6070c123437f8eee03ec420433789b21374183423789de0b4419b4079846e01e2173c2d505cd0cee172826b02360ee211ac1ff0555071622e81c50a6905e6068823482af055c0bc82e105ca1aca15bc2d10615031616682b6807f00fc0628057130d08d611a8d3a842710b4217420b867a082a03cc07904250c5619d839e8437127406f81f8840f0f544c7420588b6140a07ac0f51265080e44a893505b623ba100c20110ba0b94459420185c20b7c427417982ae0e6c3624009801207e20abc1570d61059e1cc840282af11f4356410381be011205dc2e107f102e60c48156811321941eb8712810f072429a4015810e02e400a4027989a31f4624402583fe020c03e808100fe022c5d28b9506ae04e4324401d839208fa00ac01d00fa009c00a8025090e0224081848c8173021c24b80b901ee02ec1e9863f082e19da05dc639082e199a05cc07d00fe059c2494087810e125c05c8681089e197a05cc087092e0f4c337844f0cb5022631683d30c55021e05683e9033602e40bc8015004a021c0e782d70855021e1f480b902f2061410080f7010201f41118083011202ec1e9866b0c5606ec04340bb8c9e18b431f80bb0d0d0806040807d044602b41f4819b09d6005403f823b09ba0fdc24e41ad854207e205cc3e9015a066c05c8179815a0fa40cd813f85aa0434239408f89f6023a08fc4ab096a10c208cc1e103ed0326600812d17c5031e0958bce817709a408c403d868e00f2044c16507a6187a032c4ab00c9021e21983cd0435016e0bc80e9062a0dfc1df83d1019202ec102858b0b1e334c6d881ad018e04fc103811f0402080c043808900b5142626d84dd093910e60f0845b03e6010c115822309b6127424a80df0872006415045078fe623540aa884a8a070b4c0e1822485f30b7c17c83f281bb03741ce450188f6125215ac4cf05690b2e13481ff059513f615e82dc83f731240fd82248343131c0d084e885570b9413582c4848f0ae4155408582ce02140b44123848e048a137cc4905b609ba20dc2bb083513ee27a84a489f3093424044f787a61bfa272c2d102d5138626184c110cd12c600b84b0899709ac16344b180560caa256c71707a61c52241c0eb00d505963df84ad0f7e1ed426084830efa1e9422684470f721eec202823f036e05940af878689071efc24184b10f7211343d244bf85c2098a258c1c9047e12b63de844f0f49120e3dd84470f490f9e1f384e887cb0f9409f8cd30b4510661668418883707840f8420d849a083215bc2b71911106615b82aa882f13046494415826a0e7a205cbeb09f62dca1fac26702410e7e13482c6829309a40a4439788b60d7a1b2c7ab045506c60d88122862f0b3418b41cd85aa073210ac4ef1991016e02d850e80ef01dc10a4045808a0a821a4c2d306c909fe16984de841b03846b5414f88b2106a09dc269024303ec648411984fe0fca082c45901720b540e4841b096a0b9a05cc45901720b5c0e2841b095a0d6a079c407064e106206ac2d1032e0cc2067c1ff04b502e622c84bf0172053c2758495093a11e423d83a31a920ed41fb816700fe147c05f40b9897e11640d384eb092a12741d080cf083212cc20383b70906041405a80b8819f1164275849d082a048426b83a3097e352415083a1092a11841d883b507ee) (q (ReplayFast.packedGroup 6 0x2c00880e106ee054c031813d088e20443d4813b118904f63e6883111ce04ee64385db033e174429982df07be08642a840e18022011c06a8447085503563b183d7132d0046005804701aa0ddc21f827b089a25fc330890d12ba1b344098011118d0356226843f008e026e3a383d7129d018e49684471215002e00f8047002a002c17582bb081e035407083310332026c05f83a1015211841c98063018a0ed409d813d088e0dac4a6413d86d6265a09dc43f089a1442080c77307aa272a031c2d900c604041318152820310fc2268747118e040409d881281c3005426e850906be0e3c0a4400b803e005415d8151027a002c1c780e1017e092c18e41018d721a9c35086df0db21bac13481bb0201054e4bb844713bd012e0258ceb09c905462768337092904f62768509060d03ae07582b0826313b400a8501017d0486289827881d709c415180e301d60a3a08cc10f0611015602a8230808f007c02381190226048417488028243007c0238119022605e409e846104c60b7c3f8844d0fe9044e0f084cf0225046600f80470232054411c8c870b9e31440b58209092d04660f081190262048423084348243098c16f82d9190e176428284bd02a60484393844d0e41054e35b844d0d6904c6098830d02a603ec0c482e305b21304627839b0241046600f81e1023211e421a4119803e13ac00a813d08c211ec08c807507b60c140a4c3a3017d04660a98c4f0ba216cc646801f027a118408c844d130a2334143879703fe06dc21c87b28233313c2e885b3191a04f423081e113ca23bc3cb81b708721f4c12181ff0a3d011e0f084cf002a0aec207841b0232011c0a480dd062e073a089c2710572044a0bcc81b089a20da0b5c91d089a241a0a9c9b7089a2592098c6e9089a1b52090c0fb02420624098826505690546489844d126905260148277084d044e1568259063903f61e989c6803f00fc0d08449089a25840f081a10892113400f82bb02d603f44b5401f803e0684224844d02d6243c368842f094103f62678113096a090a00fc01f034211241788150803f068400f8449089a258200fc1a1089205440d0801f02a60684224844d02d61994331890f0da21284008c47d030e313c2ed819f0b9e31442e88c8d0982324c3cb852105be15440a480fd01f206e41f184e702f20eac00841498f2e10440a441a183420c3c16183030ecd0c3e0d089e9061e06844d986e5099e1304161876703c20aec475813b106a09c408989c0861f0684372893105861d9c4d989e9085e23aa184c107005d068622181a105861d8c181c3d713310aae3ae83d30ea10686227895b09820aac267844f0586078415d816b0e8a1284365813b102209c44b3811387ba0ea415682b105b2044c0d042c3807e0c0c4f489b30982007c41a82c305a20aec2778197061223ac16c826913820ea41ee83e707fe057a161c3031366313c2e789c118a227a41ee82c286070aac178c2d1032e0aec277830e8557113c0b5890b05560b7c46241e383c6090a00fc4cf05aa09c400a801f0572078421342b582260ad2155cc870bb6067c131848905f508e6230813c83070664187418192a20f5c3a4417f8df60f5c3d240d381a60446034811102fe321c2e885330302060c17284cb02721b2419d8958830714640c0c7210d360cec3a0417f80d20ada0bbc2cd09f90446034808880ef22ac390814d0d6901a603b8069030608e40bb8c870b9e159c2e884c3029604441318389055609ac14e82f10a06060436786c70d4a10041dd817e83030604135853309860cec08a895f101a10041cf83cf07c90bc6365833b12b508e646680e905b20b4436a81970a06206c4b2820384d6046c23382390ad203dc20a418380ee21cc07482d90222219c1ee886882ef0b6407440cd827e0b9a03bc203055602ec0bb80770d820cec4834077829609ac62680cd097e01dc21285d103060e2419d81150a6610a44a483d307c90aae45f83d3118505de46686d504d6109408d896480ef09ac62680cd097e11f421285d10bb60e24299819f055610a42a8822f00ed05160ff80e480d301a4069c8cb131625b443886d312c60b94181849b08c501de068807680d31284034814502d60bc4069844905ca05dc62642f180d210aa15bc74f07ae255a0bbc5d10a66132c09c896a828b0224034c4a10296051401f806902d50516250850f029625dc4358069007d03a62778197056d01e6172826b097a12fc62681450ba2173c2ed80cd02ee14cc2b3819f07120aac14d855101a201e2034c4c905ca09ac21184d1084a03342e885cf0a66159c26582c5053603a42a7854319a601a20b5c97705e2262205dc0bb10ae02ec0b588aa840721cc4388857109221a443383dd040502ee26c82db017621ca0d2c4b1000104060ff840108760d5c2da81a502010efe1df851a8a2f145c3a5451f87fe115228ec871189e219a28dc74307a61cfa28cc3d7117d145e1eb895286e71cc41eb890486e302cc0cd436f97222f7c10e8be086d70dc41b9836f06d62ea21b9cc2d06e62eb21b8cbaf186a0dc4617451592aa0f4c4b64511929e0f4c4b444a18a22232a1bbc10d06ed000600084a085cf0004173420d80020832207c001081d0c1600083048073000401c42458002091213cc00104f10c46000831087b300041ec43c380020f0a1dec0010779) (ReplayFast.packedGroup 6 0x6600c81bd06c9018e00a81c907b1011e03181c7037e011a031c2d5055e0a5408483c2808f0b541e383c3051d00f616e82f508f6077c21a40278162064c17a831a802300f40138011007e011c02cc1c9002a01e2023c02700c600f40138011007e072400a8079089e009c2238066804f009c02380110016005405d8068804f00f400880af008e01640e4814f096a327c044818106e60adc03b802702fd0226005804701110166023803d013610fc2154047807a00440578015008e016405dc45903920f640a784b503990166008803d015e011c223844d0016223c2818058815f002c03ac2d308b608140e180c30456010c0f94047888e1134008803d0016005406a845901e6072c1e18c9f008e0f5c38d876d0e061ce40138728808f267c05d88788023011c00880750886061a03ac03d00221442031c03d00c6145c1eb8443129d011e023810500220482023c3bf002300f42268447008e01d44188105088e0042023c447089e00f402380fc80cf00f40b5876e808f113401e8067019e116c082804702a602bc07440cf80ce04140338447089a00f4005888f00b2111c226800b026e223a05dc7bb1232009c4684067807a019c223803d01761d4c1e9875e817700f426183f50315019e223800b0e360f5c43c404d809a0892031c74708861d2a02cc447089a00f43e689d911ce009c031403d807a071408c403d807a002c069805900ce07240984067819e00f40058067071a02ec15f84c302aa05e40db8402819f00f4033800b019e1e14437885704aa14742ed819f01760bea02cc067007a002c06784e100b205fc1b981810a2e095410482b680cf00f400580d300ce03ba098c015077a093a077c03d001604c409d80d301de0e3209dc131007a002c3f381970f0a21b41688873097a051c4244131807a0efa02cc03d00b1033e06781188243002c0884119801600f408840598016022201ec059038a016401e844f089a002c4498119126231342e785670dca26cc23588ea8233002c4498385059e13bc372850d106a0fd43b3819701d20b644d9820311d501660058131089e00f4226814900b20afc1c28119024204ec0ea81510f0104ee26885cf0ace099c0aa81b703e2074414f829b0236055a08cc78d10c21fb4429813b114d016620280150392016429a8329064e13741d383c3006704640ed81b5006610d20a8c807004e1fe2090c12111b61f0401389ba8293278444987cf11d6009c498414385da0ff2098c44f007a11340988067007a050c226844f0262002c0a8814882f3104c116415181de07543c087f90332210a077c19705a203bc0aa80f7036e05bc12782b30162053617a80e88293113c01e814305a2065c0058385113e1e343f68853028f324c26880f70ba205a429981508287050c033803d089e002c0a48147029a1d6434e872d06761de20a6c4c307ae0fd436d414990f60f5c38e414790460f5c3884143889e00f42268131828e27a203cc3bd00b1019e00a805900ce327c1938273023100f603c81c500f213ac22d844d001600f41778201092a127423083a3019604c41ce82bf04c6003444a817900260864108413189d6002c177845b092a04c4065c0cb040a34cc001413182860afc20b81db03e100f622d839707a211e41d18130807700f401d4143857e010c0fc407980f2033e00e823f08b213ac08281b70016125423080cf028605541bd414382aa050c38383d30e11050e13182e507ae141a067c00b095a002c054c3d707aa21d203cc00b089a033c0a68149002a01e408682e7076e06440e982d5021a12fc2308143030a0db40544079819e11340a6800b0292130c26885cf0ace06440e9800b057e113421182e1097e01e423080a907460c740e8822d0fe9064626184d10ba214cc0c8893482931e244488895097a13442e885db0a66067c0a4810d05aa217444a8201109e0bf40f2835883231e7c497823511650536067844d041a053438087650e6e009c393414d83220f5c36b814d133906461eb8916819f033c0058177057a0682067c44d019e130c26885d10a6606443bf81d502f208d43fa4191819e064409bc4c309a2173c2b380e905b208b40e88155035606dc07b81f3026e11fa067c191089a002c3c480e905b2033c25e8894819f1fa444884d10ba214cc067884e8323113410681910556086626183f507ae1b5a108c76b0e4e0b94131420d889a002c38c83d710ed0826170831309ea0ce20e9c93513ca1f4c477802783fe009a0a4c1491129068617a80b103be0c720a3c00b0222113c0a388930f9e23ac0cccc4d18fa08d20a4c84f10ba1fa409d87888243241c227891e81c30c9c090407580ea110c1084075902e111c41c405983920522005c0e1089e110c005817512ba25fc02c807507ba25a20c5c3d70db1054609a82ca81c303840a88447030f142c4a9415182a2038407ec0fd134105ae1eb89a082a305d40054149802a10741dc84070812046209ec18b0bda13a2090c40506520482080c2d506b50386005810502ea13ac080800b08b2125423080e082030efc223810081c3038422383be81c3321c2e78c5101c21d5c104875e81c30f541eb8990809b013411440af89da0b640e98262803f02bc00a839707a2083421640118e1a0f5c40f400b803e002c0708011008f13ac22d82d7093a34fc1e04011808e)))) (q (q (ReplayFast.packedGroup 6 0x7fc238846f0aea14cc13781d90b02094c14e811905f90176008814880b300b401e80c3007a004443188bb128e1b0c041857503b2118c490404984d6132411a81ff0aea15dc0ce826f01ca07640bd85ef04a609442378467053a017464281170792056201ac9e3133627744f58163138500ce12b80ba805b00f401a81c9002200b44fc86f7128622944fe84c911fe00cc210814105f2179c0c485330eee08d416a81d70fc100ce47f88a5038a1f8411a857503b211ac4df402d806a01640088155007a00440b3802d0066021c06b85ef033e1114044403380222444222893a805b00d40e4803d0a6a101412781c509ba012401683270066033a043c011011a13d404340898da621c404d874c810f1bbc44d809b0ee1020e008893f10c61e8c11a88ba808f1cbc1eb88d4806b00fc0008035008607b402382d5021a04240b64035807a011c16a80830386022414982ef01a612ac25a801102ce047c113838f072a00d2041c083008e0b5401e808900220bbc069816700de021c22f84df07de00d2044c10d008d021e1b3845f07f605ba041c0cb008d01a60fe89c2808f004401e80470222261c3a68911131621c44c18465017101960ed81f2808f124c09280ea806b046c0a240098e3e0f5c43e4001808e137426d8001006a0194034800880ff00440b34009892a10cc004407780ee2dd41a38c3680ef0d3419f8b7680cb019401e804705de0b54044801100fe01f405681670c2e066c0d94065808e0a2c00084db09ba043c10d81ac806b00f402384db000200440b382ef09ba00d41da806909b6135c26e8065050212541d8821303ed0196148827500d6031c0b54035807a011c000801102ce0bbc01a8015011100d626d80cd01a60b4c00882d509ae1374141828b021e120c10d81f10542025401a806502e60ecc0ab833480cb1a8c37386dd064a0192034c0a10939001e00887e5002227ec481894704c222a2000c001000d00b619480908003011c26e8001010e034a000c02d00020e740f482c10869000601e804705a60124016828b037e07240e380010962011c14581c905aa00f403b4049802202d405b8130805b011c26d803d005a01a40248c6f0142050c15040698022059c17783b5052209d403580d8805b011c26e853509b600f40168083021e01a41508d15027d020e0fd829080d300440b382d305de0b540878483010605cc0344083802202740a9402d808e137429a803d0022059c16982ef05aa020c062802d011302241db402d81ce3484008816705de043c08182a1058200b424680fc818b03141c5806902e613ec035417387ee0322092c44d089604920abc21303e1051661f83431879047608e82ed0fa20a9208cc1731945001e003803d00220bbc0bc40dd8232037409fc1030285019660c8c11043a2ec2023c065008e0a22054c6f30d7a1b9c37c81450d45011e032804702ae02a2023c13f008d04c62408130815301941058275003602a20abc10d00c902f605e82f282630204177868f0c4a192c34c869702ce0da2091c2c9120502ce25484a7063d02a63e8823a811b004421089f71276050444d40719356022c3bd406982ee04c2032c08d023202cc01e835100860e4405880650692070c25b84ab02450196046811901be00f4032828d03920d440698157040211340b34065811a046406f80dd00ca0bb408e4065811a04640568071078601a414a843d03d2019401f4069811a046406f803d06a2010c07383b5050a01a41278011058205e2034c3b501660d441c8806907de09b2034c0a9043e01a2054c0d5098a0b6c054417982ce10846154177889e1134372416b80220d72046c03d011a0a5414781c904ea034c03bc06b05de01dc0b380d9818e0d7203bc44d00ed023601e82ef076a05ac06c83f70022059c0bb81c9049e0a3404681ee82ef0314069416b807a0044177848302ce03240a4406780ce0ff4691831e82af30941a18c2682ab26ac1eb877a82a70dac0a8c75507aa264a0a4c69f07ae1b720a3c26b027707fc2368060824b0f544e941238362088a063c0c717c500ee1da803a811b09cc092407382e205cc0398cbb011904261c1829281d71da41ea89c2818b03ac0628341069630ea075cc3916ea0d1461b40dd81ba048a01ec2bd007903165bb833d16f100f6166803d0212046201ec03d03ea00f4166841909de0c1c12482f4807b03ac06281f702ee06fc166803d07d1031606283b501d60c5c1fb803b026f004428a40eb839200fc07581f709de0b340ef82f5060d04c637b844b0dcd03ae0e4813101d600fa098c1e1007d044608886d28247345414a412197462ecc2288bb481d70b3413884cf055a09c426780ea8237046c22589b513860f744f5411b937e274c1ee89fc82330e74150810f05290426277818281fb1bdc4df87e1114a046c1b740f3817a0bd2077c0ef07ae13da077c6fd07aa1eda06ac0ef07ae0352077c8cf07aa1c8a076c37d007209e206ac3d30e49033e21e827f06520e9a066c45918c102a605484ac819703342f040c388b6070c169822b09d60d6c17780030196355205dc4eb093101ee263837880b701ec02d40af82fa0f9204dc1890949024619383c2811312dc1d783ad05320a4203cc19708fe03b4272407785560f5c10340198032048a034cc27184a2f8c6118ba7012230a2033cd3f063d) (q (ReplayFast.packedGroup 6 0x5c0f0801c802f00ac02a802b005200fc00a801703be01aa01fc04f021611fa015c015005200740ef81e1007e00ac0a6806b80fe0bbc039816b014201ac03b80c880e70e840ca403f820a0caa00ec015020a00a421a8461071e11ec248848f1ade316c2398081002200142008321003a13cc25d84cf070e01fc2d58c5102c211542738098805300fc0048073003701c4051808a801300fc0048010801b0ed41fb816b014211d4042803f001a005c00d806b099e01d2006c01507ee0ed4050816b08ea0034042803f005202ac1d8832b010e0c6403580ed054e090a055c0e101cd02161fb83b5014205ac23a8cbb00e6002400880710652025c00080850156026c5e8407587ee0ed4050816b08ea00341d8802900ea005c0714075802a00bc07884b9080a0caa014c02900ea01aa05bc32d026d02d6197813681670cf409b40af868204da056c34b026d02ae19981368153112c09b400780c6001a009c013008d029e16f805a814b04dc2258010803f06340024019864a04da007c26904ce00c2001c0030576007a001c003059e13b422d800f08a61ebc00c84f081470f4c0194069838a00fa008c01100d10246008809080bb004402e40898022022204fc011035d01b6008806c813b004417f409b80220dfa04cc01107e1025e00889be812b004445d40938022250a047c01113190236008891a811700444d3406f80221dda033c0111011016e00887fa80a300443f7403b80221e8a01bc011135500d600888d48063004442a402180221dea004c441026d0016008834e800700d400284d505a208942e9822b001207c402884af0602000c09383b680130b4426983e11a1a0c2a002c4d309aa0b4400281e9007607b4183846909e200dc1224005801a0bdc002806f0006028c02f8217013208cc6b28d3f1a72348c0538375072600c4046848b0181001626984d5042e0b4417b83010012079c01080670126088404c80051ace13c4650805b0156022c242815b011a0e04052408b800a0bdc27c83750115018e0cb84ef00c603a4079819709de018c07487af01d211740478d0d0025023e1d283eb0429021e01481a4803b01540f983b10039018626683f880bb20ac07d875a806700441ae805d1116238c04382e5008e025c4d782d7000220b4134808f0ad207640198583030a065c1f9892880bb04dc471809d00ba264c03089c3064a00044168269013606dc04a409d80c211044e1409b812e01844e181370872112c4e94097826e264c03089c3064a000441687c90376238c1348095831a273a030c04700c204144e9406180c2071402e8073888a04da030c0470f9201c44e988e3010e273c000882d04d2018403982d905be222c49482bb046d02460b382ef00ee2bac009408f898e0b942e44045808601140b7408381a2020a004c2d1001101365c38bf1025a302200cc0190099020e0418654811b020c12f408b810632da044c47506b9021e00889d68107004434183d30ce1020606f80be807f004402e402d805a00fa03ecbd916ae04ac5e2407780020afa03ac40d03c5002e005884080e70b940304071820a011e008804680db1e6c3f282df0f45002e005884310521fb43fc833b0d5101860ff8465058a01840ce849f0bde0ce2033c073012d018e15d83e080bb27241e989a280b7097403e824c80b30044452404b837609a40c6403f97922d6c0958bdc807b00a400b81ce8077020403e8228806732342998032806b13b4239403382660a5c1cf40218c8a00840b440258a8e000a00ec00100d900262ab84e4800f065c168804a8003001c01e8113001200741bb8000803b00f40088033039200d400e800900020e641ae810f004a06fc2898107053206a41458361048209c4038803f09d6037407780d5077e0ed4262809f09be0164213815d0076017424783ed00c601dc154852f08162c8c5a68b7d16862dec5b2844100b501662538067016500ce0048001003a043c02c824709ba00cc0d64071806a0efc192815080c7018c16f80710241019e03383711a71018e4fd893f05be23ea02cc009003a00fc000824709ba043c0838011073200941888058803b00240008c8909b601d400e84dd00660c7201ac063006901d6004800106a6072401f406381ea27aa012c68f0c2e192c3128673004a1a1202ec3f718de00ea02cc3b5083d011e0a883d706a900b627184fe803b13740ee84950ade1422004c2b9000f0024003802d003a01d2004c03d005a001c0e4801102ce053c25a83ff08b2069c00e823d05de03fc00484a3008e01643f2877b07e226ac0458ba080b3052402c805d0e3e228444d8189090d017602e826b01061dd409d877080bb1e3c041870480b3215439781230171011e00881670f4624ec49f8863128e051c45d4009839a018a003c03d00fe00f401680c3002200f4004890313d61f9400389fb135615dc0bd843b13ad0026008800910fa0f4c4454009805a00f41778009008e052c02e80590092021c0c2802d05aa0434065816f09620d9c08e408784d6132417e8323011e0be42c183cb07120764231829d022a02ba024c01111aa0f4c471404789d6114c08040098022002402e80590022011c04187750c26185438280490ed1020e0c482fd0646160c09c81d908c626ba02ec05900221af435186070d5e180c13584c900ba052c37980a9046a) (ReplayFast.packedGroup 4 0x157c22b81a30061003622e80468017003c13e4003801603dc0238197001a0b440b4847f0006008c1db82bb004e0aca005c0f70016011c006c47f032e0b44021816919760222005c0150576039c00b80f702d6000400583b7095212cc01980250136003400e81ed03d6107421b8057002100961db84ef07fa12a4259847f00c61f8c06d83a5071e10c420e800880430f4c01b400b802e13bc00583fc801b01741ee800c803b013400e8b4902522d7200ec0f7015e04bc03e4017802e0aec073401781ee05ac1f68017003a00b4010807d015a02cc5ac4021825e04a45a180b31689007607b8017076e12cc00081ed008611fc04d841d0149005e07b804708fe013c0318ceb01d202c46b04015832e011a006c37b01f60082005c029002e00541948053009e004400080a9012e002c0b5805503a2078402c800d04ce11fc030806f08ee15a200ac01d005205d400e8029038a0d9c1938015004a037c01c802f0056003201cc1c100c9009600b801d004a00a40e28367064e00541d2838f086a076c01780ab014200e4015816b00fe01dc0b9403986ce02f4015c079008d00961b18024803b00440548029002a12c401c815f003a011c031800c803b00a400b8015096200e40af80010016004404e805904ce0c8400f400d80ee003200bc0470052))) (q (q (ReplayFast.packedGroup 3 0x4400080670032000c04a800d0075005600a801d804200ca00ac16b0006005400bc0a3011900560198049002a00441e9808f05be007c263805f016a02dc00b801d09d1007e107801d87ba00ca00bc5e70bde3234299819f0f2e04cc12d839f07e606e402080f9045e05c404140158002027a007c00300020dec0538066801b06ec005c269003d001e0c780688007011c003800308ba0aec07482150f5e03cc1d2400788ba0aec0748003042a0b440cb800b000201c41d18045000e0bd412481f3007a1f42005c063008d000e00083db001a0aec023800301d20b643d78007026a002c1bd8051078a016a005c00b062a) (ReplayFast.packedGroup 2 0xb64004845b08a6004a004c015000601b40028009002a003c008803708ae0064025400980120b7c0244015803a005400fc0a3011d005600a84c700660f7409e807a801b022c12a801e8017004405180a901150026023801100060234006809500320004033800b036e02a4004809308720242006c003011a)) (q (ReplayFast.packedGroup 1 0x7426382df000a002c00483390bce14cc163803307ba0f34003400b8006005c019802107a605941e9803507a6002404780710019002600584eb002a) (ReplayFast.packedGroup 0 0x2000c00b809f009209a40038005003d001e00d8008800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23344 : (runProg 6 (evenMask 217) (s23344,get4 s23344 0) p23344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h88 h93 h99 h102 h106 h108 h109 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s23344 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5344 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5960,Z1038,Z1038⟩,⟨(R u57 Z2512 57),(R Z7444 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5480 u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1319,(R Z6256 u28 28),Z1319,Z1319⟩,(R (R Z2875 u117 117) u127 127),(R Z4640 u109 109)⟩,⟨⟨(R Z462 u42 42),(R (R Z5585 u93 93) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1638,Z6600,Z1638,Z1638⟩,Z3328,Z4931⟩,⟨⟨(R u7 Z723 7),(R (R Z5702 u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1992 7),Z6860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3615,Z5205⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5369 u102 102) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z6032,Z1108,Z1108⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7713 u88 88) u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z4236⟩,⟨⟨(R u7 Z305 7),(R (R Z5504 u117 117) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1372,Z6332,Z1372,Z1372⟩,(R u57 Z2941 57),(R Z4779 u76 76)⟩,⟨⟨Z519,(R (R Z5623 u107 107) u124 124),Z519,Z519⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,Z3388,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5744 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u112 Z2064 112),Z6973,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3742,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5415 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),Z6108,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u52 Z2669 52),(R Z7798 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R Z4403 u93 93)⟩,⟨⟨Z334,(R (R (R Z5523 u93 93) u100 100) u107 107),Z334,Z334⟩,⟨Z1458,(R Z6424 u99 99),Z1458,Z1458⟩,(R u57 Z3021 57),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨Z623,(R (R Z5649 u117 117) u127 127),Z623,Z623⟩,⟨Z1822,(R Z6754 u28 28),Z1822,Z1822⟩,Z3498,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z5825 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2208,(R Z7072 u28 28),Z2208,Z2208⟩,Z3825,(R Z5282 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5440,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u20 20),Z6184,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2825,(R Z4493 u100 100)⟩,⟨⟨(R u71 Z369 71),(R (R Z5563 u93 93) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,(R (R Z6508 u88 88) u99 99),Z1560,Z1560⟩,Z3230,(R (R (R Z4881 u76 76) u109 109) u124 124)⟩,⟨⟨Z689,(R (R Z5677 u100 100) u107 107),Z689,Z689⟩,⟨Z1897,(R Z6811 u99 99),Z1897,Z1897⟩,Z3564,(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R u84 Z952 84),(R Z5857 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2417,(R Z7228 u28 28),Z2417,Z2417⟩,Z3875,(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5350 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,Z5976,Z1047,Z1047⟩,⟨(R u121 Z2542 121),(R Z7471 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z265,(R Z5485 u109 109),Z265,Z265⟩,⟨Z1326,Z6272,Z1326,Z1326⟩,(R u52 Z2885 52),Z4699⟩,⟨⟨Z483,(R (R Z5590 u100 100) u109 109),Z483,Z483⟩,⟨Z1655,(R Z6636 u99 99),Z1655,Z1655⟩,Z3341,(R Z4944 u109 109)⟩,⟨⟨Z770,(R (R Z5706 u100 100) u127 127),Z770,Z770⟩,⟨(R u7 Z1997 7),(R Z6868 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3642,Z5216⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5387 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u88 88),Z6048,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u52 Z2623 52),(R Z7738 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u7 Z316 7),(R (R Z5508 u124 124) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z6356,Z1384,Z1384⟩,(R u121 Z2956 121),(R Z4796 u76 76)⟩,⟨⟨Z547,(R (R Z5630 u109 109) u124 124),Z547,Z547⟩,⟨(R u106 Z1758 106),Z6732,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3422,(R Z4974 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5751 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2095 57),(R Z6993 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3763,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5419 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6124,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u52 Z2677 52),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R Z5529 u93 93) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6448,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z3031 57),(R (R (R Z4841 u76 76) u100 100) u109 109)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u52 Z1830 52),Z6761,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z3505,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u84 Z905 84),(R (R Z5830 u109 109) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z2297 46),Z7077,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3837,(R (R Z5290 u109 109) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5446 u100 100) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1242 57),Z6200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2830,(R (R Z4524 u102 102) u109 109)⟩,⟨⟨(R u1 Z398 1),(R (R Z5573 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1574,(R Z6532 u88 88),Z1574,Z1574⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R Z701 u110 110),(R (R Z5682 u100 100) u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z6832 u88 88) u99 99),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3574,(R Z5045 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z5861 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2427,(R Z7252 u28 28),Z2427,Z2427⟩,Z3883,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5357 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5992 u28 28),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u52 Z2564 52),Z7531,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z4103⟩,⟨⟨Z270,(R Z5495 u117 117),Z270,Z270⟩,⟨(R Z1338 u122 122),Z6296,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2912,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R Z487 u76 76),(R (R Z5596 u100 100) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,Z6664,Z1659,Z1659⟩,Z3357,Z4949⟩,⟨⟨(R Z782 u48 48),(R (R Z5727 u102 102) u109 109),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u71 Z2018 71),(R Z6907 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3649,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z35,Z5403,Z35,Z35⟩,⟨(R u7 Z1135 7),(R Z6064 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7749 u28 28) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4351⟩,⟨⟨(R u71 Z321 71),(R (R Z5513 u93 93) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z6380,Z1391,Z1391⟩,(R u121 Z2960 121),(R (R Z4812 u76 76) u127 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5640,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1771,Z6739,Z1771,Z1771⟩,Z3430,(R Z4979 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7001,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3801,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5427 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z6144 u99 99),Z1184,Z1184⟩,Z2735,Z4451⟩,⟨⟨(R u7 Z342 7),(R (R Z5537 u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1542 126),Z6464,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4846 u76 76) u100 100)⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1840 u44 44),Z6780,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z3521,(R Z5006 u102 102)⟩,⟨⟨Z917,(R (R (R Z5834 u109 109) u117 117) u127 127),Z917,Z917⟩,⟨Z2310,(R (R Z7130 u28 28) u99 99),Z2310,Z2310⟩,Z3859,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5452 u100 100) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u121 Z1265 121),Z6216,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2840,(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u65 Z427 65),(R (R Z5577 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6552 u28 28),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,Z3318,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5694 u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R Z6843 u28 28),Z1931,Z1931⟩,Z3589,(R Z5049 u124 124)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5865 u117 117) u127 127),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7275 u99 99),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3915,(R (R Z5328 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5361 u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z6008,Z1077,Z1077⟩,⟨(R (R Z2607 u116 116) u122 122),Z7652,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4197 u93 93)⟩,⟨⟨(R Z296 u102 102),Z5500,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1358,(R Z6312 u28 28),Z1358,Z1358⟩,(R Z2928 u88 88),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z500,(R Z5603 u102 102),Z500,Z500⟩,⟨(R u65 Z1695 65),Z6708,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3382,Z4960⟩,⟨⟨(R u112 Z804 112),(R Z5740 u102 102),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z2030,(R Z6925 u99 99),Z2030,Z2030⟩,Z3663,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5409,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z6084,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7771,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨(R u71 Z328 71),(R Z5518 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1422 84),(R Z6408 u88 88),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨Z609,Z5644,Z609,Z609⟩,⟨Z1790,Z6745,Z1790,Z1790⟩,Z3447,Z4986⟩,⟨⟨Z873,(R (R Z5810 u107 107) u127 127),Z873,Z873⟩,⟨Z2200,(R Z7046 u99 99),Z2200,Z2200⟩,Z3818,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5432 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,Z6168,Z1202,Z1202⟩,(R u126 Z2809 126),(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,Z6484,Z1553,Z1553⟩,(R u126 Z3201 126),(R (R Z4854 u76 76) u102 102)⟩,⟨⟨Z680,(R (R (R Z5672 u100 100) u107 107) u109 109),Z680,Z680⟩,⟨Z1883,(R Z6786 u99 99),Z1883,Z1883⟩,Z3547,(R Z5026 u107 107)⟩,⟨⟨Z943,(R Z5853 u117 117),Z943,Z943⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),Z7194,(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,Z3863,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5459 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z6240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2857,(R Z4602 u107 107)⟩,⟨⟨Z443,(R (R Z5581 u93 93) u117 117),Z443,Z443⟩,⟨Z1614,(R Z6576 u99 99),Z1614,Z1614⟩,Z3322,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5698 u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1984 7),Z6851,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3596,(R Z5055 u127 127)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5869 u117 117) u124 124),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z7309 u88 88),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,(R (R Z4006 u76 76) u102 102),(R Z5337 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5346,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1041,Z5964,Z1041,Z1041⟩,⟨(R u57 Z2518 57),(R Z7445 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5482 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1320,Z6260,Z1320,Z1320⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4643 u109 109) u124 124)⟩,⟨⟨Z472,(R (R (R Z5586 u93 93) u124 124) u127 127),Z472,Z472⟩,⟨Z1644,Z6620,Z1644,Z1644⟩,Z3331,Z4932⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1993 7),(R Z6863 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3616,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5370 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u88 88),Z6036,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2613,(R Z7733 u28 28),Z2613,Z2613⟩,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z308 7),(R (R Z5505 u117 117) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,Z6340,Z1373,Z1373⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5626 u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1713,Z6723,Z1713,Z1713⟩,Z3390,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u1 Z823 1),(R (R Z5745 u102 102) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u112 Z2076 112),Z6974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3752,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5416 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z6112,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u52 Z2671 52),(R Z7800 u99 99),(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6428,Z1461,Z1461⟩,(R u57 Z3022 57),(R (R Z4836 u76 76) u124 124)⟩,⟨⟨Z625,(R Z5650 u124 124),Z625,Z625⟩,⟨(R u52 Z1824 52),Z6756,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z3500,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u84 Z901 84),(R (R Z5826 u109 109) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2209,Z7073,Z2209,Z2209⟩,Z3830,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5441 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1208 u20 20),Z6188,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2826,(R Z4501 u100 100)⟩,⟨⟨Z387,(R (R (R Z5564 u93 93) u109 109) u124 124),Z387,Z387⟩,⟨Z1565,(R Z6512 u88 88),Z1565,Z1565⟩,Z3231,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩,⟨⟨Z692,(R (R (R Z5678 u100 100) u107 107) u124 124),Z692,Z692⟩,⟨(R (R Z1919 u102 102) u109 109),Z6813,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3566,Z5042⟩,⟨⟨Z958,(R (R Z5858 u117 117) u124 124),Z958,Z958⟩,⟨Z2418,(R Z7248 u28 28),Z2418,Z2418⟩,Z3880,(R Z5311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5352 u100 100) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,Z5980,Z1049,Z1049⟩,⟨(R u121 Z2547 121),Z7506,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4062⟩,⟨⟨Z267,(R (R Z5486 u109 109) u124 124),Z267,Z267⟩,⟨Z1331,Z6276,Z1331,Z1331⟩,Z2888,(R Z4703 u124 124)⟩,⟨⟨(R u106 Z484 106),(R Z5592 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1656 u88 88),(R Z6644 u99 99),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z3351,Z4946⟩,⟨⟨Z775,(R (R (R Z5707 u100 100) u124 124) u127 127),Z775,Z775⟩,⟨(R u71 Z2007 71),Z6875,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3644,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5388 u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u88 88),Z6052,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2632,(R Z7740 u28 28),Z2632,Z2632⟩,(R Z4272 u102 102)⟩,⟨⟨(R u7 Z317 7),(R (R Z5509 u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z6360 u88 88),Z1388,Z1388⟩,(R u121 Z2957 121),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z548,(R (R Z5631 u109 109) u127 127),Z548,Z548⟩,⟨(R (R Z1761 u100 100) u102 102),Z6735,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3425,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2097 57),(R (R Z6994 u28 28) u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3775,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5420 u93 93) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z6128 u88 88),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u52 Z2678 52),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6452 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z3032 57),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z652,(R (R (R Z5655 u100 100) u102 102) u109 109),Z652,Z652⟩,⟨Z1831,Z6764,Z1831,Z1831⟩,Z3506,(R Z4999 u100 100)⟩,⟨⟨(R u84 Z906 84),(R (R Z5831 u109 109) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z2299 46),(R Z7100 u99 99),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3841,(R (R Z5291 u109 109) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5448 u100 100),Z163,Z163⟩,⟨(R u57 Z1248 57),Z6204,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2833,(R Z4532 u102 102)⟩,⟨⟨(R u65 Z415 65),(R Z5574 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1584,(R Z6536 u28 28),Z1584,Z1584⟩,(R u126 (R u112 Z3304 112) 126),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R Z702 u110 110),(R (R Z5684 u100 100) u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1925,(R Z6839 u28 28),Z1925,Z1925⟩,Z3575,(R Z5046 u127 127)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5862 u124 124) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R Z7254 u28 28),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,Z3884,(R Z5323 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5358 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5996,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u52 Z2576 52),(R (R Z7590 u28 28) u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z4113 u124 124)⟩,⟨⟨Z287,Z5496,Z287,Z287⟩,⟨(R Z1339 u122 122),Z6300,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2925 u116 116),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z493,(R (R Z5597 u100 100) u127 127),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6672,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3372,(R Z4954 u100 100)⟩,⟨⟨Z798,(R (R (R Z5730 u102 102) u109 109) u124 124),Z798,Z798⟩,⟨(R u71 Z2019 71),Z6918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3651,(R (R Z5224 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5404 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z6068,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2661 u116 116),(R (R Z7751 u28 28) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4354 u117 117)⟩,⟨⟨(R u71 Z322 71),(R Z5515 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z6384,Z1392,Z1392⟩,(R u121 Z2961 121),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5641 u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1773,Z6740,Z1773,Z1773⟩,Z3432,(R Z4980 u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5804 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7010,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3803,(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5428 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,Z6148,Z1196,Z1196⟩,(R (R Z2740 u54 54) u61 61),(R Z4455 u117 117)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1544 126),(R Z6468 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z3195 126),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨Z657,(R (R Z5660 u100 100) u102 102),Z657,Z657⟩,⟨Z1873,(R Z6783 u28 28),Z1873,Z1873⟩,Z3524,(R Z5007 u102 102)⟩,⟨⟨(R Z938 u20 20),(R (R Z5835 u109 109) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7153 u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3860,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5453 u100 100) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u121 Z1270 121),Z6224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2842,(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z5578 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6560 u28 28),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z3319,(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z5695 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,(R Z6845 u28 28),Z1937,Z1937⟩,Z3591,(R Z5050 u127 127)⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5866 u124 124),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u112 Z2489 112),Z7298,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z3939 u107 107),(R (R Z5329 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5362 u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z6012,Z1079,Z1079⟩,⟨(R (R Z2608 u116 116) u122 122),Z7659,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z297 u102 102),(R Z5501 u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1363 u28 28),Z6316,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2929 u88 88) u116 116),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z503,(R (R Z5606 u102 102) u124 124),Z503,Z503⟩,⟨(R u65 Z1703 65),Z6714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3384,Z4961⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5741 u102 102) u124 124),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z2042,Z6937,Z2042,Z2042⟩,Z3689,(R (R Z5233 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5412 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6092,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2665 u99 99),(R Z7777 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4389 u93 93) u109 109)⟩,⟨⟨(R u71 Z329 71),(R (R Z5519 u93 93) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1425 84),(R Z6412 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z3018,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z615,(R Z5645 u124 124),Z615,Z615⟩,⟨Z1791,Z6749,Z1791,Z1791⟩,Z3469,(R Z4987 u117 117)⟩,⟨⟨Z882,(R (R Z5811 u107 107) u117 117),Z882,Z882⟩,⟨Z2202,Z7048,Z2202,Z2202⟩,Z3821,(R Z5263 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5435 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),Z6172,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2813 126),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨(R u71 Z364 71),(R (R Z5556 u93 93) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,Z6492,Z1554,Z1554⟩,(R u126 Z3203 126),(R (R Z4856 u76 76) u102 102)⟩,⟨⟨Z681,(R (R Z5674 u100 100) u107 107),Z681,Z681⟩,⟨Z1885,Z6788,Z1885,Z1885⟩,Z3548,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u84 Z947 84),Z5854,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2401,(R Z7195 u99 99),Z2401,Z2401⟩,Z3864,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5461 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6244,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2858,(R Z4603 u107 107)⟩,⟨⟨Z452,(R (R (R Z5582 u93 93) u117 117) u124 124),Z452,Z452⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6580,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3324,(R Z4925 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5699 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1986 7),(R Z6856 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3609,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z1023,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1023,Z1023⟩,⟨(R u112 Z2500 112),(R Z7378 u99 99),(R u112 Z2500 112),(R u112 Z2500 112)⟩,(R (R Z4014 u76 76) u107 107),(R (R Z5338 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5348 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z5968,Z1044,Z1044⟩,⟨(R u121 Z2535 121),(R Z7450 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z247,(R Z5483 u109 109),Z247,Z247⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,Z2878,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u106 Z473 106),(R (R Z5587 u100 100) u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1653 u88 88),Z6628,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z3337,(R Z4935 u124 124)⟩,⟨⟨Z758,(R (R (R Z5704 u100 100) u117 117) u127 127),Z758,Z758⟩,⟨(R u7 Z1995 7),(R Z6864 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3619,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5371 u102 102) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u88 88),Z6040,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u52 Z2619 52),(R (R Z7734 u28 28) u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u7 Z311 7),(R Z5506 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1375,Z6348,Z1375,Z1375⟩,(R u121 Z2954 121),(R (R Z4787 u76 76) u100 100)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5628 u109 109) u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1724,(R Z6724 u99 99),Z1724,Z1724⟩,Z3412,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5748 u102 102) u117 117) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6976,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3754,(R (R Z5247 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5417 u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z6116,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u52 Z2672 52),(R Z7824 u99 99),(R u52 Z2672 52),(R u52 Z2672 52)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z336 7),(R (R Z5526 u93 93) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6432,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3029 57),(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5651 u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1825,(R Z6757 u99 99),Z1825,Z1825⟩,Z3501,(R Z4996 u100 100)⟩,⟨⟨(R u84 Z903 84),(R (R Z5828 u109 109) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2210 u44 44),Z7074,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3833,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5443 u100 100) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z6192 u88 88),Z1235,Z1235⟩,Z2827,(R Z4503 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R Z6516 u88 88),Z1566,Z1566⟩,(R (R Z3232 u61 61) u64 64),(R Z4891 u76 76)⟩,⟨⟨Z695,(R (R (R Z5679 u100 100) u107 107) u127 127),Z695,Z695⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6821,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3570,(R Z5043 u117 117)⟩,⟨⟨Z969,(R (R Z5859 u117 117) u127 127),Z969,Z969⟩,⟨(R Z2423 u48 48),(R Z7249 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3881,(R (R Z5312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5354 u100 100) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),Z5984,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2548 121),(R Z7516 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4080 u102 102)⟩,⟨⟨Z268,(R (R Z5487 u109 109) u127 127),Z268,Z268⟩,⟨(R Z1336 u122 122),Z6284,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u52 Z2897 52),(R Z4707 u127 127)⟩,⟨⟨(R u106 Z485 106),(R Z5593 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1657 u88 88),(R Z6652 u99 99),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z3352,Z4947⟩,⟨⟨Z779,(R (R (R Z5723 u102 102) u107 107) u124 124),Z779,Z779⟩,⟨(R u71 Z2012 71),Z6892,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3645,Z5219⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5395 u109 109) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z6056,Z1129,Z1129⟩,⟨Z2652,(R Z7742 u28 28),Z2652,Z2652⟩,(R Z4284 u109 109)⟩,⟨⟨(R u71 Z318 71),(R (R Z5510 u93 93) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z6364 u28 28),Z1389,Z1389⟩,(R u121 Z2958 121),(R Z4800 u76 76)⟩,⟨⟨Z551,Z5638,Z551,Z551⟩,⟨Z1767,Z6736,Z1767,Z1767⟩,Z3427,(R Z4976 u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6995 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3778,(R (R Z5254 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5423 u93 93) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z6132 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u52 Z2680 52),(R Z4437 u109 109)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1539 126),(R Z6456 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z3034 57),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z653,(R (R Z5657 u100 100) u102 102),Z653,Z653⟩,⟨(R u52 Z1834 52),Z6771,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3517,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z910,(R (R Z5832 u109 109) u117 117),Z910,Z910⟩,⟨(R u46 Z2304 46),(R Z7111 u99 99),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3854,Z5298⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5450 u100 100) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1250 57),(R Z6208 u99 99),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2836,(R Z4535 u102 102)⟩,⟨⟨(R u65 Z418 65),(R (R Z5575 u93 93) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6544 u28 28) u99 99),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u126 Z3305 126),(R Z4895 u76 76)⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5685 u100 100) u109 109) u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u46 Z1926 46),(R Z6840 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3578,(R Z5047 u117 117)⟩,⟨⟨(R u84 Z1010 84),(R Z5863 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z7265 u99 99),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3885,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5359 u100 100) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6000,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7613 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4115 u124 124)⟩,⟨⟨Z294,(R Z5498 u127 127),Z294,Z294⟩,⟨(R Z1340 u122 122),Z6304,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2926 u88 88) u116 116),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z496,(R (R Z5600 u102 102) u109 109),Z496,Z496⟩,⟨(R u1 Z1672 1),Z6680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3373,(R Z4955 u102 102)⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u71 Z2023 71),Z6920,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3652,(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5405,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z6076 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7754 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z5516 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z6400,Z1393,Z1393⟩,(R u121 Z2962 121),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z599,(R Z5642 u127 127),Z599,Z599⟩,⟨Z1787,(R Z6741 u99 99),Z1787,Z1787⟩,Z3437,(R Z4983 u109 109)⟩,⟨⟨Z859,(R (R Z5805 u107 107) u124 124),Z859,Z859⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7015,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3805,(R (R Z5259 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5429 u93 93) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,Z6152,Z1197,Z1197⟩,(R (R Z2741 u54 54) u61 61),(R Z4456 u117 117)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5540 u93 93) u102 102) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1545 126),Z6472,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z3197 126),(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨Z663,(R (R (R Z5661 u100 100) u102 102) u124 124),Z663,Z663⟩,⟨Z1876,Z6784,Z1876,Z1876⟩,Z3545,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R Z940 u20 20),(R (R Z5836 u109 109) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7155 u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3861,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5456 u102 102) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z6232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2848,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u65 Z431 65),(R (R Z5579 u93 93) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z6568 u28 28),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z3320,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5696 u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1977,Z6848,Z1977,Z1977⟩,Z3593,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5867 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7300 u99 99),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,(R Z3974 u76 76),(R Z5334 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5367 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z6020,Z1082,Z1082⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7688 u28 28) u88 88),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4221 u109 109)⟩,⟨⟨(R Z298 u102 102),(R Z5502 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1364 u28 28),(R Z6324 u99 99),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2930 u88 88) u116 116),(R Z4748 u76 76)⟩,⟨⟨Z514,(R Z5619 u107 107),Z514,Z514⟩,⟨(R u65 Z1704 65),Z6715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3385,Z4963⟩,⟨⟨Z811,(R (R Z5742 u102 102) u127 127),Z811,Z811⟩,⟨(R Z2052 u48 48),(R Z6939 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3690,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5413 u117 117) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6100,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u52 Z2667 52),(R Z7779 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u71 Z332 71),(R (R Z5520 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1431 84),Z6416,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z3019 57),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨Z620,(R Z5647 u117 117),Z620,Z620⟩,⟨Z1819,Z6751,Z1819,Z1819⟩,Z3471,(R Z4990 u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2206,Z7059,Z2206,Z2206⟩,Z3823,(R Z5265 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5437,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),Z6176,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2816 126),(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R u71 Z365 71),(R (R Z5561 u93 93) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1556,(R (R Z6496 u28 28) u88 88),Z1556,Z1556⟩,(R u126 Z3208 126),(R (R (R Z4857 u76 76) u102 102) u124 124)⟩,⟨⟨Z683,(R (R Z5675 u100 100) u107 107),Z683,Z683⟩,⟨Z1888,Z6790,Z1888,Z1888⟩,Z3550,(R Z5030 u109 109)⟩,⟨⟨(R u84 Z948 84),(R Z5855 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2413,Z7197,Z2413,Z2413⟩,Z3866,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5462 u102 102) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6248,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2872 u117 117) u127 127),(R Z4610 u107 107)⟩,⟨⟨Z454,(R (R (R Z5583 u93 93) u117 117) u127 127),Z454,Z454⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6584,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3325,(R Z4926 u102 102)⟩,⟨⟨(R u7 Z720 7),(R (R Z5700 u100 100) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),Z6857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3613,(R Z5197 u102 102)⟩,⟨⟨Z1025,(R (R Z5872 u124 124) u127 127),Z1025,Z1025⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7416 u99 99),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,(R Z4026 u76 76),(R Z5340 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5349,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,Z5972,Z1046,Z1046⟩,⟨(R u121 Z2541 121),(R Z7461 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z262,(R (R Z5484 u109 109) u117 117),Z262,Z262⟩,⟨Z1325,(R Z6268 u99 99),Z1325,Z1325⟩,(R u52 Z2884 52),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u106 Z476 106),(R (R Z5589 u100 100) u107 107),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1654 u88 88),(R Z6632 u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3339,(R Z4941 u102 102)⟩,⟨⟨Z764,(R (R Z5705 u100 100) u124 124),Z764,Z764⟩,⟨(R u7 Z1996 7),(R Z6866 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3620,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5372 u102 102) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u88 88),Z6044,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u52 Z2620 52),(R Z7736 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,(R Z4249 u127 127)⟩,⟨⟨(R u7 Z314 7),(R Z5507 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,Z6352,Z1381,Z1381⟩,(R u121 Z2955 121),(R Z4794 u76 76)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5629 u109 109),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u106 Z1746 106),Z6731,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3413,(R Z4973 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5750 u102 102) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R Z6992 u28 28),Z2083,Z2083⟩,Z3756,(R (R Z5250 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5418 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),Z6120,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u52 Z2674 52),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z337 7),(R (R Z5527 u93 93) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6440,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3030 57),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5652 u124 124) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u52 Z1828 52),Z6759,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3503,(R Z4997 u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z5829 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2212 u44 44),(R Z7075 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3835,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5445 u100 100) u107 107),Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z6196 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2828,(R (R Z4520 u102 102) u107 107)⟩,⟨⟨(R u1 Z392 1),(R Z5572 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1569,(R Z6524 u88 88),Z1569,Z1569⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R Z700 u110 110),(R (R Z5681 u100 100) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6822 u99 99),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3572,Z5044⟩,⟨⟨(R u84 Z998 84),(R Z5860 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2425 u48 48),(R (R Z7250 u28 28) u99 99),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3882,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5355 u100 100) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R Z5988 u88 88),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2560,(R Z7522 u28 28),Z2560,Z2560⟩,(R Z4092 u109 109)⟩,⟨⟨Z269,Z5494,Z269,Z269⟩,⟨(R Z1337 u122 122),Z6292,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2907,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u106 Z486 106),(R Z5595 u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1658 u88 88),Z6656,(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z3353,(R Z4948 u117 117)⟩,⟨⟨(R Z780 u48 48),(R (R Z5726 u102 102) u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u71 Z2013 71),(R Z6894 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3647,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5396 u109 109) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z6060 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2657,(R Z7743 u28 28),Z2657,Z2657⟩,Z4295⟩,⟨⟨(R u71 Z319 71),(R (R Z5512 u93 93) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z6368,Z1390,Z1390⟩,(R u121 Z2959 121),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨Z557,(R Z5639 u117 117),Z557,Z557⟩,⟨Z1770,(R Z6738 u28 28),Z1770,Z1770⟩,Z3428,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6996 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3783,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5425 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),Z6136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u52 Z2683 52),(R Z4440 u109 109)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z6460,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z3059 121),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨Z654,(R (R Z5658 u100 100) u102 102),Z654,Z654⟩,⟨(R u52 Z1837 52),(R Z6772 u99 99),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3519,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨Z915,(R (R (R Z5833 u109 109) u117 117) u124 124),Z915,Z915⟩,⟨Z2308,(R Z7128 u28 28),Z2308,Z2308⟩,Z3858,Z5300⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5451 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1254 57),Z6212,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2839,(R Z4544 u102 102)⟩,⟨⟨(R u65 Z424 65),(R (R Z5576 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6548 u28 28),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u126 (R u112 Z3306 112) 126),(R (R Z4896 u76 76) u124 124)⟩,⟨⟨(R Z704 u110 110),(R Z5693 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1928,(R (R Z6841 u28 28) u99 99),Z1928,Z1928⟩,Z3579,Z5048⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R (R Z5864 u117 117) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z7273 u99 99),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3886,(R Z5325 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5360 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z6004 u99 99),Z1076,Z1076⟩,⟨Z2596,(R (R Z7645 u28 28) u99 99),Z2596,Z2596⟩,(R Z4116 u124 124)⟩,⟨⟨(R Z295 u102 102),(R Z5499 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,(R Z6308 u88 88),Z1341,Z1341⟩,(R (R Z2927 u88 88) u116 116),(R Z4724 u124 124)⟩,⟨⟨Z499,(R Z5602 u102 102),Z499,Z499⟩,⟨(R u65 Z1692 65),Z6688,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3378,(R Z4958 u109 109)⟩,⟨⟨(R u112 Z800 112),(R Z5738 u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z2024 u99 99),Z6923,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3656,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5407 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z6080,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7769 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4377 u93 93) u102 102)⟩,⟨⟨(R u71 Z326 71),(R (R Z5517 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1421,Z6404,Z1421,Z1421⟩,(R u121 Z2963 121),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z602,(R Z5643 u117 117),Z602,Z602⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,Z3443,Z4985⟩,⟨⟨Z864,(R (R Z5806 u107 107) u127 127),Z864,Z864⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7043 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3806,(R (R Z5260 u102 102) u109 109)⟩⟩,⟨⟨⟨Z88,(R Z5431 u100 100),Z88,Z88⟩,⟨Z1198,Z6160,Z1198,Z1198⟩,(R (R Z2744 u54 54) u61 61),Z4457⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z6476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z3199 126),(R (R Z4853 u76 76) u102 102)⟩,⟨⟨Z679,(R (R (R Z5662 u100 100) u102 102) u127 127),Z679,Z679⟩,⟨Z1879,Z6785,Z1879,Z1879⟩,Z3546,(R Z5024 u107 107)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5837 u109 109) u124 124) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7192 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3862,Z5304⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5458 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z6236,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2849,(R (R Z4592 u107 107) u109 109)⟩,⟨⟨Z440,(R (R Z5580 u93 93) u127 127),Z440,Z440⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,Z3321,(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z5697 u100 100) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1981 7),(R Z6849 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3594,(R Z5054 u124 124)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R Z5868 u124 124) u127 127),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7308,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,(R (R Z4002 u76 76) u100 100),(R (R Z5336 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5368 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z6028,Z1088,Z1088⟩,⟨(R Z2611 u122 122),(R (R (R Z7690 u28 28) u88 88) u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4224 u109 109)⟩,⟨⟨(R u7 Z304 7),(R Z5503 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),Z6328,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2939 57),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z515,(R Z5622 u107 107),Z515,Z515⟩,⟨(R Z1706 u99 99),Z6716,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z3386,(R Z4964 u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z5743 u102 102) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2055 u48 48),Z6953,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3722,Z5241⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5414 u117 117) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z6104,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u52 Z2668 52),Z7788,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6420,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u57 Z3020 57),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨Z621,(R (R Z5648 u117 117) u124 124),Z621,Z621⟩,⟨(R u52 Z1821 52),(R Z6753 u88 88),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3472,(R (R Z4991 u100 100) u102 102)⟩,⟨⟨(R u84 Z892 84),(R (R Z5814 u107 107) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2207,(R Z7061 u99 99),Z2207,Z2207⟩,Z3824,(R (R Z5266 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5439 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,Z6180,Z1206,Z1206⟩,(R (R Z2821 u102 102) u117 117),(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,(R Z6500 u88 88),Z1557,Z1557⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z4878 u76 76) u109 109)⟩,⟨⟨Z684,(R (R (R Z5676 u100 100) u107 107) u117 117),Z684,Z684⟩,⟨Z1893,Z6810,Z1893,Z1893⟩,Z3563,(R Z5031 u109 109)⟩,⟨⟨(R u84 Z950 84),(R Z5856 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2415,(R Z7205 u28 28),Z2415,Z2415⟩,Z3868,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5463 u102 102) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6252 u88 88),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z461,(R (R Z5584 u93 93) u124 124),Z461,Z461⟩,⟨Z1633,Z6592,Z1633,Z1633⟩,Z3326,(R Z4929 u109 109)⟩,⟨⟨(R u7 Z722 7),(R (R Z5701 u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3614,Z5202⟩,⟨⟨Z1032,Z5956,Z1032,Z1032⟩,⟨Z2507,(R (R Z7437 u88 88) u99 99),Z2507,Z2507⟩,(R Z4030 u76 76),(R Z5343 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23344 ok23344)
