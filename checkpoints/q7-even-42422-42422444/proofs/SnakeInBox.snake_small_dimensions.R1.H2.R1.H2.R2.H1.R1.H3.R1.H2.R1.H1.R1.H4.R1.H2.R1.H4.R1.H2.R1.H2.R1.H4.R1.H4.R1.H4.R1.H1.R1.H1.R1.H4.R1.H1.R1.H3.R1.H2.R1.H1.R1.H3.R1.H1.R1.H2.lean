import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139650057355275) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1035951071677956192) (lf 11476967587) (lf 11476967587)) (node (lf 909391) (lf 1130514567077117972) (lf 909391) (lf 909391)) (node (lf 2056437) (lf 8560145025396877279270) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 1116978479696379928) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 125357211287624) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830104726) (lf 1103492970520854566) (lf 135254830104726) (lf 135254830104726)) (lf 3326211)) (node (node (lf 99516339626131) (lf 100066027700278) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1080983764853276744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612367) (lf 6051198663690790535176) (lf 140202699612367) (lf 140202699612367)) (lf 3309887)) (node (node (lf 981871590588432522) (lf 1008922876307046484) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 8781695088973470040072) (lf 57731273498697) (lf 57731273498697)) (lf 3219847))) (node (node (node (lf 1204359) (lf 12886040682) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 139650057355370) (lf 99517413499043) (lf 99517413499043)) (node (lf 7584096329) (lf 1103509462121775126) (lf 7584096329) (lf 7584096329)) (node (lf 2007269) (lf 1044939574134489150) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 1116991673835913240) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 116561118314580) (lf 16040583343) (lf 16040583343)) (node (lf 15101272217) (lf 1130507971886301232) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 30238247673875) (lf 125354795368520) (lf 30238247673875) (lf 30238247673875)) (node (lf 516139) (lf 1117019159478976584) (lf 516139) (lf 516139)) (node (lf 123709958062240) (lf 7969669054559328321544) (lf 123709958062240) (lf 123709958062240)) (lf 3342673)) (node (node (lf 2214846491) (lf 1144046258291196016) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 1103464381204840456) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 738671707447132180) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 83571943997464))) (node (node (node (lf 2483134469) (lf 981896878281670732) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368157466630) (lf 981884780365283382) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1728659) (lf 1130534358689366042) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 8781695136252470034526) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 1080947480969412632) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1080989267780304996) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 1130534361105285182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 18143619768329) (lf 100067639132214) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144030826654) (lf 9150593979034708475980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727339044) (lf 8560009900915381501960) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490145)) (node (node (lf 14966579355) (lf 12886376554) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 137997836664840) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584177088541573198) (lf 792716002487304214) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 131951865454704))) (node (node (node (lf 319495) (lf 1035951066443415563) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 1008906379203444790) (lf 11879620745) (lf 11879620745)) (node (lf 121510330671253) (lf 1130496975964553252) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884563640414)) (node (node (lf 1812127763) (lf 11544002632) (lf 1812127763) (lf 1812127763)) (node (lf 12148170917) (lf 112157300195400) (lf 12148170917) (lf 12148170917)) (node (lf 69825498701915) (lf 1130531063375659082) (lf 69825498701915) (lf 69825498701915)) (lf 3309863)) (node (node (lf 14563877013) (lf 116561118855252) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 9372026969911710318676) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 8781505937789120135176) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 123705863938201) (lf 1008918478797406284) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 7969849211738563002400) (lf 7584210993) (lf 7584210993)) (lf 12080734280)))) (node (node (node (node (lf 548871) (lf 1026920777309929483) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 1144037462735044704) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1130488178931875862) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 999890383050162214) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 954857689203769368) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 136352327729224) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287332377) (lf 1130531060959739942) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 117108525703317) (lf 112163072213068) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953510041) (lf 1035951066443415624) (lf 12953510041) (lf 12953510041)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 86322065875085) (lf 1117015864433901664) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 1080990361923174502) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 8560145011103226118156) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 1335435) (lf 139650862661643) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 918839889314283574) (lf 11611185285) (lf 11611185285)) (node (lf 1513271053890732104) (lf 1130493676758532122) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 8523817079) (lf 972885277557702724) (lf 8523817079) (lf 8523817079))) (node (node (lf 253959) (lf 105563317403672) (lf 253959) (lf 253959)) (node (lf 20402012209) (lf 1008926176184107098) (lf 20402012209) (lf 20402012209)) (node (lf 1117015867454554264) (lf 1130522265537675312) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3293455)) (node (node (lf 10256632912558071889926) (lf 136349911810120) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228210715) (lf 139646433312840) (lf 4228210715) (lf 4228210715)) (node (lf 7181475939) (lf 7231817306008113594376) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 2080595991) (lf 954863188640956470) (lf 2080595991) (lf 2080595991)) (node (lf 4899528713) (lf 1103472077786349576) (lf 4899528713) (lf 4899528713)) (node (lf 1630363545428901930) (lf 882786895523250196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008889888475185176))) (node (node (node (lf 9463472261) (lf 1080976069815566412) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 100062672257078) (lf 15503515811) (lf 15503515811)) (node (lf 48933972369477) (lf 1130500274231050272) (lf 48933972369477) (lf 48933972369477)) (lf 206716307161192)) (node (node (lf 1695919) (lf 8412670144302153367576) (lf 1695919) (lf 1695919)) (node (lf 16174817457) (lf 1080990367291932774) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956382669815962) (lf 1130534361507938372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 10330573015638421438472) (lf 119858848432218) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9371810785588483047582) (lf 9371981929517390020684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108474425509) (lf 7231871349203642138632) (lf 128108474425509) (lf 128108474425509)) (lf 3424613)) (node (node (lf 8191210140627843104918) (lf 112162266251336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 8560172038198548529174) (lf 140203907735759) (lf 140203907735759)) (lf 11543863368))) (node (node (node (lf 1368199) (lf 1035953265466703883) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 8855464076158700388406) (lf 1450121) (lf 1450121)) (node (lf 9003002017000365523092) (lf 137999715713060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443678942)) (node (node (lf 10403094675) (lf 12080873544) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 981901273039798344) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 1130534362850115672) (lf 15101321435) (lf 15101321435)) (lf 3244331)) (node (node (lf 14563877001) (lf 12886311018) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 8855473103149164445786) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 8191237149027105013768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 123708011454617) (lf 1080976072835465292) (lf 123708011454617) (lf 123708011454617)) (node (lf 1495237412451287052) (lf 1130514566540247052) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186152) (lf 972865486348402720) (lf 16175186152) (lf 16175186152)) (lf 123157382692875)))) (node (node (node (node (lf 548883) (lf 12886040648) (lf 548883) (lf 548883)) (node (lf 160531180961796) (lf 1117018063994028132) (lf 160531180961796) (lf 160531180961796)) (node (lf 16040714443) (lf 1130496975025029142) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 7969876242132420296752) (lf 2056419) (lf 2056419))) (node (node (lf 95117487743109) (lf 105565197107224) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 1026932878112227404) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 1130507971483648042) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 117110136283269) (lf 12886179946) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953493657) (lf 1144037459110920264) (lf 12953493657) (lf 12953493657)) (node (lf 1585320401457315872) (lf 8191020976244990836744) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 121506840682637) (lf 1144039661221429348) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839556) (lf 9372063008604333998182) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132506789404901) (lf 8781695091172493295628) (lf 132506789404901) (lf 132506789404901)) (lf 83571943604235))) (node (node (node (lf 1597603) (lf 116557561364552) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1026926280371372086) (lf 15369281669) (lf 15369281669)) (node (lf 5704933395) (lf 1130507970409906202) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 8781695121958818873412) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 105563317682200) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1080983770222166106) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275482) (lf 1130511271360757822) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277077)) (node (node (lf 12282175639) (lf 1117018062383415396) (lf 12282175639) (lf 12282175639)) (node (lf 8523341855) (lf 8265096220299510841420) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 6375596055) (lf 1144014372990861366) (lf 6375596055) (lf 6375596055)) (node (lf 7047028805) (lf 1130496974085505032) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574827) (lf 999880487445512212) (lf 69826572574827) (lf 69826572574827)) (lf 1080947482513244184))) (node (node (node (lf 11074117765) (lf 1080980467862077524) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 8855355989767643299894) (lf 11879637157) (lf 11879637157)) (node (lf 1531272257522515988) (lf 1130514567882424352) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1121531563521933528)) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 136352327729258) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 138003205521478) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 88520954929289) (lf 12081004650) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691323553) (lf 9150593983432754987092) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 8560036922513145774088) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 1297089471455674392) (lf 125356405981256) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 113813212455107) (lf 1130531058946473992) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144046262788341966) (lf 720660607472500762) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 126455380754443))) (node (node (node (lf 9740205143286557491204) (lf 1144040757645852683) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 1080963973644107830) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16577716441) (lf 1130531060825522212) (lf 16577716441) (lf 16577716441)) (lf 3162371)) (node (node (lf 12013723795) (lf 123157383184480) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 116555346772040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 1130534363923857512) (lf 15101321423) (lf 15101321423)) (lf 3260721)) (node (node (lf 6107127827) (lf 112161729380424) (lf 6107127827) (lf 6107127827)) (node (lf 55530505183301) (lf 9372026973210245202010) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 972852292208869384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481)) (node (node (lf 8265006124671624773784) (lf 116560313008212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 120960038027460) (lf 1130485979774369812) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175136944) (lf 855774093852000292) (lf 16175136944) (lf 16175136944)) (lf 126455917625351)))) (node (node (node (node (lf 1138821) (lf 125357211607140) (lf 1138821) (lf 1138821)) (node (lf 160535408844804) (lf 1117019163505655910) (lf 160535408844804) (lf 160535408844804)) (node (lf 7583948873) (lf 137998776188950) (lf 7583948873) (lf 7583948873)) (node (lf 1859763) (lf 882809985267433534) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 1008905282778824728) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 1144026468424073292) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 1130522265135022122) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 112160655638600) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2040001) (lf 1117018059967332424) (lf 2040001) (lf 2040001)) (node (lf 123709890961569) (lf 6124994647185017716744) (lf 123709890961569) (lf 123709890961569)) (lf 3391821)) (node (node (lf 990879889489084556) (lf 131952938975338) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106405347334) (lf 1103458883646619656) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803301) (lf 693635711173345300) (lf 136905372803301) (lf 136905372803301)) (lf 131950455947275))) (node (node (node (lf 1409359877) (lf 126450682888203) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1116998272918945846) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 1044957166320730182) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 954846689523990552) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 1035951072483262560) (lf 16174686383) (lf 16174686383)) (node (lf 122610379350219) (lf 1130522266477199422) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)) (node (node (lf 1253401) (lf 139648446742634) (lf 1253401) (lf 1253401)) (node (lf 140200686117039) (lf 8265123241897275113548) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 720650711867850760) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 12819112095) (lf 119859653804122) (lf 12819112095) (lf 12819112095)) (node (lf 7047159881) (lf 1130507969201946632) (lf 7047159881) (lf 7047159881)) (node (lf 69826438324327) (lf 7969714098252183502870) (lf 69826438324327) (lf 69826438324327)) (lf 12080873611))) (node (node (node (lf 13221798021) (lf 1080983766665396314) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 981884781439172662) (lf 1368201) (lf 1368201)) (node (lf 119311307530389) (lf 1130531060557086752) (lf 119311307530389) (lf 119311307530389)) (lf 2007261)) (node (node (lf 792721505079361672) (lf 9150666008041444212760) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170899) (lf 954875276826345544) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 138004279394374) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 14563877015) (lf 105565331488822) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 8855473099850629562452) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 855758700689211400) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 106113677910169) (lf 136351522422856) (lf 106113677910169) (lf 106113677910169)) (node (lf 927853687049044106) (lf 1130488178260787212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9372026984762097385646) (lf 8560172040397571784730) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 100067638165515))) (node (node (node (lf 106507) (lf 98966516727832) (lf 106507) (lf 106507)) (node (lf 94569476931722) (lf 112163071557704) (lf 94569476931722) (lf 94569476931722)) (node (lf 122060287918230) (lf 1130507971215212582) (lf 122060287918230) (lf 122060287918230)) (lf 3252619)) (node (node (lf 1220629) (lf 131953476206704) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 1008926169741606984) (lf 12819292311) (lf 12819292311)) (node (lf 140202833862815) (lf 630578719320277000) (lf 140202833862815) (lf 140202833862815)) (lf 3391803)) (node (node (lf 711654513434574986) (lf 126455380754504) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 1117015860944126048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 8560199052099731406856) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473785)) (node (node (lf 1335331) (lf 1026940573888315482) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1130500273425743892) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 972867685371658276) (lf 811059) (lf 811059)) (lf 131953475846155))))) (node (node (node (node (node (lf 155653) (lf 105565330522119) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 123157382774880) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 1103509461987557396) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 882796791127900198) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 98967590469656) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 126456722931784) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 117108525670547) (lf 1080963976596946998) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953510069) (lf 1117012562409111624) (lf 12953510069) (lf 12953510069)) (node (lf 17114587343) (lf 6124985639985762959368) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 88521223397525) (lf 1117009267364134996) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 1144039658134257764) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 666609715362562060) (lf 66528037642343) (lf 66528037642343)) (lf 3416479))) (node (node (node (lf 1335431) (lf 131954281341040) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1117024661063794800) (lf 125905692565667) (lf 125905692565667)) (node (lf 1513262256589733960) (lf 1130531059885998102) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2007253) (lf 1071961172301365310) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 1144013271600185368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 1080980471687282772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711884953) (lf 134701986136112) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 30238650343447) (lf 126454307012680) (lf 30238650343447) (lf 30238650343447)) (node (lf 516123) (lf 1144040757645852744) (lf 516123) (lf 516123)) (node (lf 123709823844512) (lf 8191029983444245594120) (lf 123709823844512) (lf 123709823844512)) (lf 3375445)) (node (node (lf 2214846487) (lf 105565331554358) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 1130485978969063432) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 747678906701889556) (lf 61030076604459) (lf 61030076604459)) (lf 918817895927611416))) (node (node (node (lf 4630618117) (lf 1008918475777507404) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140550) (lf 1008906378532159542) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14698569923) (lf 1130493677161185312) (lf 14698569923) (lf 14698569923)) (lf 2023607)) (node (node (lf 1695879) (lf 1116976278525247512) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1117018064799334500) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 134703328313412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 18143619751945) (lf 12886376620) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019871287656622) (lf 8855464088253328293964) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603336999258325028) (lf 8781370829800298774536) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 12819095703) (lf 131954281709680) (lf 12819095703) (lf 12819095703)) (node (lf 58829174300739) (lf 1103492968507588616) (lf 58829174300739) (lf 58829174300739)) (node (lf 13503584177088541540430) (lf 855766397270605846) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 136349911965816))) (node (node (node (lf 581639) (lf 1080987064931844192) (lf 581639) (lf 581639)) (node (lf 1351817) (lf 9150593966940080570422) (lf 1351817) (lf 1351817)) (node (lf 9003002018649834406084) (lf 1130500274499485732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884563640382)) (node (node (lf 3422740499) (lf 119858311430234) (lf 3422740499) (lf 3422740499)) (node (lf 12148170901) (lf 1080976068271767624) (lf 12148170901) (lf 12148170901)) (node (lf 12913153249393756454942) (lf 1130534361910591562) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326247)) (node (node (lf 10805780617) (lf 119859653738586) (lf 10805780617) (lf 10805780617)) (node (lf 14161584323) (lf 9372062998708729348180) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 882780298453483528) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 106113677893777) (lf 1026932877306921036) (lf 106113677893777) (lf 106113677893777)) (node (lf 5167996997) (lf 1130507969470382092) (lf 5167996997) (lf 5167996997)) (node (lf 7584161841) (lf 8560145022098342395936) (lf 7584161841) (lf 7584161841)) (lf 116560312827915)))) (node (node (node (node (lf 155659) (lf 100062672109579) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1035953270701211748) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1130491477466808342) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1044926379994955814) (lf 2023651) (lf 2023651))) (node (node (lf 147335430619140) (lf 1008900884732313624) (lf 147335430619140) (lf 147335430619140)) (node (lf 95119165653132) (lf 139650862661704) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865737) (lf 1103512761730449446) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 99516339626117) (lf 116561118724180) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499289) (lf 123152416637000) (lf 1499289) (lf 1499289)) (node (lf 6510338137) (lf 666607516339306504) (lf 6510338137) (lf 6510338137)) (lf 3162439)) (node (node (lf 121506572230797) (lf 1035953270164340836) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 1117019159479009382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227529) (lf 7969876222341210996748) (lf 62129454227529) (lf 62129454227529)) (lf 3441023))) (node (node (node (lf 1597579) (lf 116553870278663) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 954868686333313078) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 999906875724578884) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 954868684320047128) (lf 647199) (lf 647199)) (node (lf 20402012209) (lf 1026940574693621850) (lf 20402012209) (lf 20402012209)) (node (lf 1794139) (lf 1130525564072607792) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 10256632915856673923078) (lf 139648446742600) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371210584090) (lf 1117024657037197384) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 7181492323) (lf 693629114103578632) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 4228112411) (lf 1008906384169500726) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7969876226739257507860) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026904286984699928))) (node (node (node (lf 10000343173) (lf 1117004866834595916) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 1080963973643829302) (lf 12282355879) (lf 12282355879)) (node (lf 46734814781461) (lf 1130507970812559392) (lf 46734814781461) (lf 46734814781461)) (lf 206716307161176)) (node (node (lf 7600842271574581133446) (lf 9150539907251877609496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 1117019164310962278) (lf 16174686353) (lf 16174686353)) (node (lf 15101305051) (lf 134703730999366) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 88520954929301) (lf 123157383315552) (lf 88520954929301) (lf 88520954929301)) (node (lf 1144019320927797406) (lf 9150666036628746534988) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 747672309632122888) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 1318945) (lf 116560312827976) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 1103503963624030216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 909809593067552790) (lf 140203907735727) (lf 140203907735727)) (lf 112161729863756))) (node (node (node (lf 1122313) (lf 1080989264223535204) (lf 1122313) (lf 1122313)) (node (lf 1908913) (lf 1035927976967716918) (lf 1908913) (lf 1908913)) (node (lf 9003002018649834291348) (lf 1130514568150859812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1148555360443678910)) (node (node (lf 12013707411) (lf 112162266906700) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1008922871206674504) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 1103509466953613406) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 7969714099905612644488) (lf 131954281644144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 9371981937213971415130) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 8560172030501967134728) (lf 128108608643239) (lf 128108608643239)) (lf 3424627)) (node (node (lf 123708011454609) (lf 1144026467618766924) (lf 123708011454609) (lf 123708011454609)) (node (lf 121509793849541) (lf 1130525561656688652) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124957360) (lf 999887084515278880) (lf 132507124957360) (lf 132507124957360)) (lf 125356405981191)))) (node (node (node (node (lf 548899) (lf 116561118134279) (lf 548899) (lf 548899)) (node (lf 160535408844834) (lf 1144039661758300260) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 972874282441424944) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 98966247637016) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 112163071803468) (lf 12819243183) (lf 12819243183)) (node (lf 53332287234073) (lf 1130511270018580522) (lf 53332287234073) (lf 53332287234073)) (lf 3260681)) (node (node (lf 6641530511650192507012) (lf 131954281513072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482905) (lf 1035953265466703944) (lf 1482905) (lf 1482905)) (node (lf 123710025212121) (lf 8559955857719852957704) (lf 123710025212121) (lf 123710025212121)) (lf 3342663)) (node (node (lf 121506572181645) (lf 126455380787302) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 1117024657037197418) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 7231799298206673846292) (lf 15638257893) (lf 15638257893)) (lf 100064618266635))) (node (node (node (lf 7158066364012550996100) (lf 119856096297032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1035933479626129462) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107586579) (lf 1130511268944838682) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 999917870841004102) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1116998270905679896) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1117012567241195610) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 134702925660222) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162391)) (node (node (lf 12282159251) (lf 1144039660147687524) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 8486457149184428113996) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 6125039683181291503624) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 6375858207) (lf 12886376520) (lf 6375858207) (lf 6375858207)) (node (lf 4899512329) (lf 1103478674856214536) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929871) (lf 1044916484390305812) (lf 62129856929871) (lf 62129856929871)) (lf 1116976279532273688))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 8265096208204882935862) (lf 1368229) (lf 1368229)) (node (lf 12544182333624451366932) (lf 1103500666699710496) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2089211)) (node (node (lf 10805715081) (lf 8855464059666025971736) (lf 10805715081) (lf 10805715081)) (node (lf 450611) (lf 139650862661738) (lf 450611) (lf 450611)) (node (lf 15101305045) (lf 134705073340486) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 10805780631) (lf 131953476337776) (lf 10805780631) (lf 10805780631)) (node (lf 12953460897) (lf 9371954912317672259668) (lf 12953460897) (lf 12953460897)) (node (lf 9003056068993060733092) (lf 7231916385199915925512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359083)) (node (node (lf 158336117121048) (lf 126455917625416) (lf 158336117121048) (lf 158336117121048)) (node (lf 120410416455883) (lf 1130534357481406472) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788341934) (lf 8191075029336124031002) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 11543863402))) (node (node (node (lf 1188989884648439812) (lf 139647037456490) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 1116992771199942710) (lf 1400875) (lf 1400875)) (node (lf 14967054487) (lf 1130534359360454692) (lf 14967054487) (lf 14967054487)) (lf 3187075)) (node (node (lf 12013756563) (lf 125356406440036) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1080980466318344264) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 5460866824533992112136) (lf 17114603743) (lf 17114603743)) (lf 3309873)) (node (node (lf 10404368998033136959498) (lf 116559775957064) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 8855464099248444571744) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 999873890375745544) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408249)) (node (node (lf 8265006124671624773776) (lf 1080980470881976404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120960038027404) (lf 1130491477332590612) (lf 120960038027404) (lf 120960038027404)) (node (lf 974947) (lf 7969849213937586257956) (lf 974947) (lf 974947)) (lf 126455917625355)))) (node (node (node (node (lf 1204357) (lf 126456722931723) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 1144040761269928038) (lf 11611185315) (lf 11611185315)) (node (lf 6510190665) (lf 1130514567211335702) (lf 6510190665) (lf 6510190665)) (node (lf 1728691) (lf 7969876249829001691198) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 1026919681288339480) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 1008922877649223764) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 1130525563669954602) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 116558702215240) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688345) (lf 1144039658134208584) (lf 16711688345) (lf 16711688345)) (node (lf 123709958095064) (lf 7010438362724686807048) (lf 123709958095064) (lf 123709958095064)) (lf 3178833)) (node (node (lf 990878240020267148) (lf 136350985551978) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 1130480481410842632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 7231844334202947633172) (lf 16175145189) (lf 16175145189)) (lf 85772108619800))) (node (node (node (lf 2483101701) (lf 9329000520) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1144019870683217974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 1130522264061280282) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 1071984262045827142) (lf 2089207) (lf 2089207))) (node (node (lf 1433739) (lf 1008889885857742872) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 1117015865776078944) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 1130525565012131902) (lf 122610245066955) (lf 122610245066955)) (lf 3293463)) (node (node (lf 18143619768341) (lf 1117024659453182064) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117023) (lf 981896876067078220) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531981545509) (lf 7453205256490795139080) (lf 55531981545509) (lf 55531981545509)) (lf 3318163)) (node (node (lf 14966595743) (lf 123158188687456) (lf 14966595743) (lf 14966595743)) (node (lf 5973286921) (lf 1103489669972656136) (lf 5973286921) (lf 5973286921)) (node (lf 61030076833871) (lf 8191075027137100775446) (lf 61030076833871) (lf 61030076833871)) (lf 12886179979))) (node (node (node (lf 1105927) (lf 1144034161180262490) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 8855419040162426601526) (lf 1908903) (lf 1908903)) (node (lf 121510599237829) (lf 1130534359092019232) (lf 121510599237829) (lf 121510599237829)) (lf 16779215068)) (node (node (lf 1204243) (lf 9372026936926361485336) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 981896874993221704) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 134706147213382) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 10805780629) (lf 100067101442102) (lf 10805780629) (lf 10805780629)) (node (lf 5033746499) (lf 9371981933915436531796) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7969849198544423469064) (lf 61029942616135) (lf 61029942616135)) (lf 3506539)) (node (node (lf 123708011454623) (lf 139650057355336) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 1130493675819008012) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 738678304516898848) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 12886376459))) (node (node (node (lf 221195) (lf 105563586494488) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 116561118134344) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568621060246) (lf 1130511269750145062) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3285391)) (node (node (lf 10182981044251920580612) (lf 136351522717816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282290327) (lf 1026940568519524424) (lf 12282290327) (lf 12282290327)) (node (lf 14967070927) (lf 7969624018563054534664) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 8043492070650799079562) (lf 11543593032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 9150666047623862812768) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 8191327221019652587528) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 2617548835) (lf 1080983769416859738) (lf 2617548835) (lf 2617548835)) (node (lf 647243) (lf 1130507970007253012) (lf 647243) (lf 647243)) (node (lf 679987) (lf 8560262117887677497380) (lf 679987) (lf 679987)) (lf 131953476067440))))) (node (node (node (node (node (lf 286725) (lf 105565330522123) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1080987067951743072) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 1130531059751780372) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 909818389160575014) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 105564660236312) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 12885770312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332425) (lf 1130525563401519142) (lf 53332287332425) (lf 53332287332425)) (lf 3482023)) (node (node (lf 117110136283283) (lf 1116992773615976502) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499317) (lf 1144034160575987784) (lf 1499317) (lf 1499317)) (node (lf 17114587295) (lf 6493920521460625080328) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 88521223397517) (lf 1144030865128407124) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 9150666049822886068324) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 675616914617319436) (lf 62129454243913) (lf 62129454243913)) (lf 3359103))) (node (node (node (lf 1597575) (lf 131954281373808) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 1144046258828066928) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513271052682756168) (lf 1130534358420930582) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 2007221) (lf 8560262132181328658494) (lf 2007221) (lf 2007221))) (node (node (lf 7527046280383705464964) (lf 864791194214252568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117009268706312276) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 138000521019440) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 10469851208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417819) (lf 131948912394312) (lf 417819) (lf 417819)) (node (lf 1859683) (lf 8559964864919107715080) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 4228128799) (lf 100067638313014) (lf 4228128799) (lf 4228128799)) (node (lf 5973286983) (lf 1130488177992351752) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545429098570) (lf 7969849205141493235732) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954846692946640920))) (node (node (node (lf 2483200005) (lf 1035940071326973959) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1026920777310076982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569875) (lf 1130494776672829472) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 1433759) (lf 1143997876692123672) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1144039662563606628) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029609626) (lf 1130522266879852612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 48930482233353) (lf 12081004616) (lf 48930482233353) (lf 48930482233353)) (node (lf 1144019871287656606) (lf 9150611993433217990732) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603338648727093284) (lf 7231862342004387381256) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375461)) (node (node (lf 14966579351) (lf 136352328220792) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735783) (lf 8560145016600784257046) (lf 140203907735783) (lf 140203907735783)) (lf 12081004683))) (node (node (node (lf 1122439) (lf 1117015861950873696) (lf 1122439) (lf 1122439)) (node (lf 1908901) (lf 9371954895824997842998) (lf 1908901) (lf 1908901)) (node (lf 9003002018649834406036) (lf 1130507971080994852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1720444884563509310)) (node (node (lf 5570224147) (lf 100067639001142) (lf 5570224147) (lf 5570224147)) (node (lf 12148056213) (lf 1117004865827602504) (lf 12148056213) (lf 12148056213)) (node (lf 12913288357932668928030) (lf 1103509466550960216) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162411)) (node (node (lf 119307817394313) (lf 125357211877476) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235326147) (lf 8486511200076538052698) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 7453367386077380771848) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)) (node (node (lf 123705863938193) (lf 1035940076561678412) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167996941) (lf 134699570216972) (lf 5167996941) (lf 5167996941)) (node (lf 1657386792662138928) (lf 882793492593016864) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 119858847760395)))) (node (node (node (node (lf 286731) (lf 1080963975187660854) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 125356406030436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1130493676490096662) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 855780690921766960) (lf 2023635) (lf 2023635))) (node (node (lf 1207006482449645572) (lf 1116987275789402136) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 96768634421388) (lf 954875284074168396) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972287513) (lf 1130534359494672422) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 117108525670533) (lf 123158188490848) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039991) (lf 1080987063388209224) (lf 2039991) (lf 2039991)) (node (lf 6510338081) (lf 7453151213295266594824) (lf 6510338081) (lf 6510338081)) (lf 3211591)) (node (node (lf 88521223348365) (lf 125355869159524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 9150666050922397696102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 972854491232124940) (lf 66527500738633) (lf 66527500738633)) (lf 3473791))) (node (node (node (lf 1335443) (lf 116557292929096) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 981890284097585206) (lf 12148056197) (lf 12148056197)) (node (lf 6107603027) (lf 1130496975293464602) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1044942872669372484) (lf 8121147447) (lf 8121147447))) (node (node (lf 1216014782356865030) (lf 1008911879848591384) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 20402012209) (lf 1035947773948379226) (lf 20402012209) (lf 20402012209)) (node (lf 52232909840411) (lf 1130531061630828592) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 10256632915856606773254) (lf 1117015863360159840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1144046255204073544) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7969687068957837836296) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 6375596059) (lf 1026920782679015478) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 1103473177297993736) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 909808493555925012) (lf 1957999) (lf 1957999)) (lf 1035911486239457304))) (node (node (node (lf 13221568645) (lf 1008922873824018516) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 1116992771199664182) (lf 15503646887) (lf 15503646887)) (node (lf 48933972254741) (lf 134700912394272) (lf 48933972254741) (lf 48933972254741)) (lf 206716307046488)) (node (node (lf 9731940489) (lf 9371900836136794882072) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 1144040762075234406) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853205) (lf 138002265882694) (lf 14832853205) (lf 14832853205)) (lf 3244321)) (node (node (lf 84122774184073) (lf 125356406571108) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575601) (lf 8412724220483030745172) (lf 12953575601) (lf 12953575601)) (node (lf 128108474179749) (lf 7453232278088559411208) (lf 128108474179749) (lf 128108474179749)) (lf 3506533)) (node (node (lf 158331889238040) (lf 119858847760456) (lf 158331889238040) (lf 158331889238040)) (node (lf 99740291233317385855918090) (lf 1130525561388253192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452495) (lf 972859988790263830) (lf 140203773452495) (lf 140203773452495)) (lf 123156846141536))) (node (node (node (lf 40133852209157) (lf 126450951569419) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815433) (lf 8855473083357955145782) (lf 15637815433) (lf 15637815433)) (node (lf 14967054547) (lf 1130525563267301412) (lf 14967054547) (lf 14967054547)) (lf 1148555360443547838)) (node (node (lf 14161191059) (lf 116560313417812) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1026937269984591944) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 1130534363252768862) (lf 140202833862875) (lf 140202833862875)) (lf 3211569)) (node (node (lf 1269787) (lf 136352328155256) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 1080983764853407834) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 8781532959386884407304) (lf 131407277777063) (lf 131407277777063)) (lf 3506547)) (node (node (lf 7084274890716363292816) (lf 1008922876843917396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 112713566560397) (lf 1103509461450686476) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186096) (lf 1044923081460072480) (lf 16175186096) (lf 16175186096)) (lf 125356405981195)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561118134283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 126455917658214) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302231113) (lf 1130507970141470742) (lf 5302231113) (lf 5302231113)) (node (lf 2056371) (lf 999895880608301104) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 918833290231250968) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 1080976073640771660) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 138000118366250) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 7822122132367603810436) (lf 136352328024184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2039989) (lf 125351439925320) (lf 2039989) (lf 2039989)) (node (lf 123710025212065) (lf 8781316786604770230280) (lf 123710025212065) (lf 123710025212065)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 1080990365949755494) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027628456416746422278) (lf 1144050653250650218) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803303) (lf 675621312663830548) (lf 136905372803303) (lf 136905372803303)) (lf 112159246352395))) (node (node (node (lf 1089541) (lf 123154362794056) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 105565330948150) (lf 125906229502117) (lf 125906229502117)) (node (lf 1745107) (lf 134700509741082) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 1044953867785797702) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 1144019868669952024) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1144034165005467738) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 138001460543550) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543)) (node (node (lf 12282224791) (lf 126454307045478) (lf 12282224791) (lf 12282224791)) (node (lf 1432213954964668446) (lf 954875278302806092) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 15504007331) (lf 7010483398720960593928) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 10805829787) (lf 112163072409676) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 1130500272620437512) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 693636810684973078) (lf 69826572574823) (lf 69826572574823)) (lf 1143997877296545816))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 8855392018564662329398) (lf 15637733541) (lf 15637733541)) (node (lf 1531270608053633044) (lf 1130525562998865952) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2056411)) (node (node (lf 11879456905) (lf 9150611964845915668504) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 1144046259633373296) (lf 12282405043) (lf 12282405043)) (node (lf 15101305037) (lf 138003608223814) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 10268893321) (lf 136351522848888) (lf 10268893321) (lf 10268893321)) (node (lf 106115624206496) (lf 9150611997831264501844) (lf 106115624206496) (lf 106115624206496)) (node (lf 1099004218327990436) (lf 792708305905909768) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391851)) (node (node (lf 88521357631641) (lf 12080463944) (lf 88521357631641) (lf 88521357631641)) (node (lf 981897982156300482) (lf 1130484879725854732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1080995317645164718) (lf 882790194058133530) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131952939196528))) (node (node (node (lf 1188989885655097350) (lf 1117024658043895920) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1342130965958639626) (lf 1144014369366818870) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16577667223) (lf 1130496976098770982) (lf 16577667223) (lf 16577667223)) (lf 3195139)) (node (node (lf 14161240211) (lf 126455918067814) (lf 14161240211) (lf 14161240211)) (node (lf 12282388631) (lf 1117009263874179144) (lf 12282388631) (lf 12282388631)) (node (lf 15101321375) (lf 5903588682303826657288) (lf 15101321375) (lf 15101321375)) (lf 3359031)) (node (node (lf 120407194837147) (lf 119858310889544) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 9150612004428334268512) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963174) (lf 1044909887320539144) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424633)) (node (node (lf 8265006124671624741008) (lf 1117009267901005908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 990904631520952460) (lf 1130494775867523092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 8560145024297365651492) (lf 974931) (lf 974931)) (lf 12080701546)))) (node (node (node (node (lf 1335429) (lf 126456723234918) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 131953475846250) (lf 12148056227) (lf 12148056227)) (node (lf 7583932489) (lf 1103500666028621846) (lf 7583932489) (lf 7583932489)) (node (lf 9224480056518695862450) (lf 8560172060188781084734) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 98966247915544) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1026937276158738516) (lf 12819226791) (lf 12819226791)) (node (lf 14564368537) (lf 1130531061228175402) (lf 14564368537) (lf 14564368537)) (lf 3260685)) (node (node (lf 7822230220957885309060) (lf 119857237147720) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2039961) (lf 126450951569480) (lf 2039961) (lf 2039961)) (node (lf 1013431976714764448) (lf 7231799291609604079624) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211601)) (node (node (lf 990879889489035404) (lf 139649520484458) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528773) (lf 1103463281693196296) (lf 4899528773) (lf 4899528773)) (node (lf 16712016101) (lf 720657308937617428) (lf 16712016101) (lf 16712016101)) (lf 819738704125280280))) (node (node (node (lf 4630585349) (lf 131950724382792) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 918834384642572342) (lf 1368103) (lf 1368103)) (node (lf 1794259) (lf 1130525562596212762) (lf 1794259) (lf 1794259)) (node (lf 17114783927) (lf 8781695125257353756746) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 1026904284635660312) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 1035953271506518116) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1103509464806129726) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 13745439023113) (lf 1144046257217454192) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 8412724216084984234060) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 7969714090555602108424) (lf 57731139018789) (lf 57731139018789)) (lf 3342687)) (node (node (lf 10671579287) (lf 125357211943012) (lf 10671579287) (lf 10671579287)) (node (lf 7047028745) (lf 1130511267736879112) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324303) (lf 738672806958759958) (lf 69826438324303) (lf 69826438324303)) (lf 123155772399712))) (node (node (node (lf 73735) (lf 1026943869403299936) (lf 73735) (lf 73735)) (node (lf 15637733513) (lf 9371927874227233570870) (lf 15637733513) (lf 15637733513)) (node (lf 121510599237781) (lf 1103473179177041956) (lf 121510599237781) (lf 121510599237781)) (lf 2089087)) (node (node (lf 1543675923) (lf 12081004700) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1026932871938015304) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 138004682096710) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 10268876937) (lf 100067101720630) (lf 10268876937) (lf 10268876937)) (node (lf 5570617411) (lf 1080980466318524500) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 8191210127429340741640) (lf 61029942616103) (lf 61029942616103)) (lf 3539307)) (node (node (lf 88521223381137) (lf 954875283268862028) (lf 88521223381137) (lf 88521223381137)) (node (lf 981896882577490058) (lf 1130494775330652172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 747685503771656224) (lf 1974385) (lf 1974385)) (lf 12080701512))) (node (node (node (lf 352267) (lf 85772108103704) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 119859653066824) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254427451542) (lf 134701315047462) (lf 135254427451542) (lf 135254427451542)) (lf 3293443)) (node (node (lf 1243039678052057092) (lf 139650057601150) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841239) (lf 1035947767908483144) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587355) (lf 5534689829625983565832) (lf 17114587355) (lf 17114587355)) (lf 3244351)) (node (node (lf 981871590655615114) (lf 131952938975304) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311491) (lf 9372063005305799114848) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 8560262102494514708488) (lf 62129454243941) (lf 62129454243941)) (lf 3539321)) (node (node (lf 2885984291) (lf 1117012566435889242) (lf 2885984291) (lf 2885984291)) (node (lf 647239) (lf 134700107087892) (lf 647239) (lf 647239)) (node (lf 1666396739890462770) (lf 855775193363628070) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136351522422795))))) (node (node (node (node (node (lf 548869) (lf 105565331218486) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1117015864970772576) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 972868784883286054) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 94568201125912) (lf 1663115) (lf 1663115)) (node (lf 96768634470564) (lf 131954281152584) (lf 96768634470564) (lf 96768634470564)) (node (lf 66526963769429) (lf 1103509463195516966) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 99516339658901) (lf 12886179912) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581239) (lf 1026943867054456904) (lf 1581239) (lf 1581239)) (node (lf 9371954918371161129118) (lf 7010429355525432049672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178821)) (node (node (lf 121506840682651) (lf 119858311020634) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182341) (lf 9372026978707803340900) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 747674508655378444) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 1204363) (lf 136352327884920) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 105565330669622) (lf 12148121765) (lf 12148121765)) (node (lf 1513271053890732108) (lf 1130491477735243802) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2023543) (lf 8781695118660283990078) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 819738699897421848) (lf 253963) (lf 253963)) (node (lf 2490417) (lf 1144030866470584404) (lf 2490417) (lf 2490417)) (node (lf 123709622493337) (lf 1130514568956166192) (lf 123709622493337) (lf 123709622493337)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 131951865233480) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 352283) (lf 136347495776328) (lf 352283) (lf 352283)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 6375612447) (lf 918834391621926966) (lf 6375612447) (lf 6375612447)) (node (lf 7047028807) (lf 1130491476527284232) (lf 7047028807) (lf 7047028807)) (node (lf 1630363545429098538) (lf 8560145015501272629268) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981868290710913048))) (node (node (node (lf 4630814725) (lf 1035940071326973963) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 1035927976699035702) (lf 12282290339) (lf 12282290339)) (node (lf 1744981) (lf 1130496975696117792) (lf 1744981) (lf 1744981)) (lf 1693419988264484952)) (node (node (lf 1695903) (lf 8265096191712208519192) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 126456722964582) (lf 12953460881) (lf 12953460881)) (node (lf 9224362949183415074970) (lf 1103509465208782916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 10330573011789929414664) (lf 112162267037772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287591070) (lf 9371972922318135263308) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108474425541) (lf 738665110377365512) (lf 128108474425541) (lf 128108474425541)) (lf 3391845)) (node (node (lf 14966841503) (lf 139650863104126) (lf 14966841503) (lf 14966841503)) (node (lf 58829979607107) (lf 1103500665089097736) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 882787995034877974) (lf 132507192058031) (lf 132507192058031)) (lf 12886311051))) (node (node (node (lf 1237127) (lf 1144037459715145824) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 1026920777712959542) (lf 15637717129) (lf 15637717129)) (node (lf 9002984002601856041108) (lf 134701180829732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140203773386943)) (node (node (lf 10134659219) (lf 12886376604) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1144026463994478664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913288357382577569822) (lf 1130531064315183192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195179)) (node (node (lf 14563942553) (lf 126456723505254) (lf 14563942553) (lf 14563942553)) (node (lf 14161633475) (lf 1035947768177016922) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7969876220142187741192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 123708011454621) (lf 112162266497100) (lf 123708011454621) (lf 123708011454621)) (node (lf 5167947789) (lf 137998105100300) (lf 5167947789) (lf 5167947789)) (node (lf 132507192074417) (lf 7969876233336327274528) (lf 132507192074417) (lf 132507192074417)) (lf 123157382692871)))) (node (node (node (node (lf 286739) (lf 12886007880) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1080989266974998628) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 1130494776001740822) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 882802288686039088) (lf 2023603) (lf 2023603))) (node (node (lf 1207006482449645572) (lf 1144008873553674264) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702699) (lf 981896881838440524) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 1130500274902138922) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 117110136348821) (lf 125357211746404) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581237) (lf 1117015860944044104) (lf 1581237) (lf 1581237)) (node (lf 6510288929) (lf 7969660047360073564168) (lf 6510288929) (lf 6510288929)) (lf 3227975)) (node (node (lf 121506840682645) (lf 1117018063457157220) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 9372026979807314968678) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 8560262104693537964044) (lf 66528037642313) (lf 66528037642313)) (lf 3506559))) (node (node (node (lf 1597587) (lf 116553870278667) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1008911881861857334) (lf 15369412773) (lf 15369412773)) (node (lf 5704933443) (lf 1130500273828397082) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 8560262135479863541828) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 1026926278358106136) (lf 1187979) (lf 1187979)) (node (lf 20402012209) (lf 119859653197914) (lf 20402012209) (lf 20402012209)) (node (lf 1558297154224275530) (lf 1130534360165761072) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157)) (node (node (lf 10268893331) (lf 1080989265364385892) (lf 10268893331) (lf 10268893331)) (node (lf 8523341879) (lf 1144050653250650184) (lf 8523341879) (lf 8523341879)) (node (lf 15369789635) (lf 8559982879317617229832) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 4228112407) (lf 1080963978207559734) (lf 4228112407) (lf 4228112407)) (node (lf 5973286981) (lf 1130494775062216712) (lf 5973286981) (lf 5973286981)) (node (lf 62129856929895) (lf 972858889278636052) (lf 62129856929895) (lf 62129856929895)) (lf 1035911484024225803))) (node (node (node (lf 10000375941) (lf 1035944469373550603) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1144014369366540342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522516036) (lf 137999447277600) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712016089)) (node (node (lf 10805715085) (lf 8412724187497681911832) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 131954281152618) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853197) (lf 134704670638150) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 10268893333) (lf 126455918198886) (lf 10268893333) (lf 10268893333)) (node (lf 12953575585) (lf 1008922871877861460) (lf 12953575585) (lf 12953575585)) (node (lf 1099005867797004484) (lf 7969741112153366380552) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424615)) (node (node (lf 1297089471455674392) (lf 123157382692936) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291233317385788735498) (lf 1103509461182251016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 1044917583901933590) (lf 140203773452463) (lf 140203773452463)) (lf 125355869429860))) (node (node (node (lf 1188963496369373188) (lf 1117019159478976523) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1908873) (lf 9371981917422762115126) (lf 1908873) (lf 1908873)) (node (lf 14564352151) (lf 1103509463061299236) (lf 14564352151) (lf 14564352151)) (lf 1148555359906676926)) (node (node (lf 10403111059) (lf 119858848301146) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1035944469373550664) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 1103512766159634536) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 6107160603) (lf 139650863038590) (lf 6107160603) (lf 6107160603)) (node (lf 46734412161093) (lf 1144034160576118874) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996386) (lf 909801896486158344) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 1026937275353432148) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124957360) (lf 747687702794911780) (lf 132507124957360) (lf 132507124957360)) (lf 125356406300772)))) (node (node (node (node (lf 1106053) (lf 116561118584916) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 1080990366486626406) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510207049) (lf 134700241305622) (lf 6510207049) (lf 6510207049)) (node (lf 1859795) (lf 8560262124484747264048) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 954862087250280472) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 1117004870659801164) (lf 11745452199) (lf 11745452199)) (node (lf 66526426767385) (lf 1130514568553513002) (lf 66526426767385) (lf 66526426767385)) (lf 3178765)) (node (node (lf 7822230220957885309074) (lf 139650862907518) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581209) (lf 1080989262411497544) (lf 1581209) (lf 1581209)) (node (lf 123710025179297) (lf 5903633718300100444168) (lf 123710025179297) (lf 123710025179297)) (lf 3260747)) (node (node (lf 990879889489084564) (lf 1144040760733057126) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 9372063014101892137072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 7969669061156398088212) (lf 16175145191) (lf 16175145191)) (lf 123154362793995))) (node (node (node (lf 872488965) (lf 125353654517832) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1080969475899916342) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 137999044624410) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 1071975465952673862) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 918817891968155672) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1026943873228505184) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287405265141786) (lf 1130514569895690302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 6715326495144419672198) (lf 1144040759659315302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117047) (lf 9150539935839179931724) (lf 140200686117047) (lf 140200686117047)) (node (lf 1035953273856082082) (lf 7231844327605877866504) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291)) (node (node (lf 10805829783) (lf 116561118920788) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 1103486371437723656) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 720658408449245206) (lf 69826572574799) (lf 69826572574799)) (lf 12080873483))) (node (node (node (lf 13221666949) (lf 1080983766396960858) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 9150539923744552026166) (lf 1450151) (lf 1450151)) (node (lf 1531272257522401300) (lf 1103509462792863776) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2056413)) (node (node (lf 11879587985) (lf 8855473066865280729112) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1144050657679884408) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 134705744511046) (lf 15101304989) (lf 15101304989)) (lf 3260709)) (node (node (lf 119307280507017) (lf 139650057732222) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 1035944469642133588) (lf 1597507) (lf 1597507)) (node (lf 1099005867796758692) (lf 7231979435594699227144) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3441003)) (node (node (lf 123705863954589) (lf 131953475846216) (lf 123705863954589) (lf 123705863954589)) (node (lf 8043708269824413548682) (lf 1130485979237498892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144046262788145326) (lf 7969876230037792391194) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 136350985707640))) (node (node (node (lf 684626317392527492) (lf 1144046255808168048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95669055742090) (lf 9372026953419035902006) (lf 95669055742090) (lf 95669055742090)) (node (lf 135254830153938) (lf 1130500274633703462) (lf 135254830153938) (lf 135254830153938)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 12080873578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 1144030862041055304) (lf 12819292327) (lf 12819292327)) (node (lf 140202833862863) (lf 7231754255613330292744) (lf 140202833862863) (lf 140202833862863)) (lf 3522871)) (node (node (lf 120407060603027) (lf 125355869110344) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150469) (lf 9371972933313251541088) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365787996326) (lf 1071931485487415304) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3449251)) (node (node (lf 8265006124671490523280) (lf 1144030865665278036) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120960037978252) (lf 1130496974890811412) (lf 120960037978252) (lf 120960037978252)) (node (lf 811091) (lf 8781505953182282924068) (lf 811091) (lf 811091)) (lf 12080734314)))) (node (node (node (node (lf 1597573) (lf 12885770251) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 136351522422890) (lf 15369281699) (lf 15369281699)) (node (lf 7584096333) (lf 1130525562327777302) (lf 7584096333) (lf 7584096333)) (node (lf 2040053) (lf 972881979022819390) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 1080962876816883736) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1035944475413495892) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 1130534359763107882) (lf 16711950553) (lf 16711950553)) (lf 3293453)) (node (node (lf 1237015) (lf 123155772080200) (lf 1237015) (lf 1237015)) (node (lf 1116998272919437464) (lf 1080990361923141704) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709958095008) (lf 675614715594063880) (lf 123709958095008) (lf 123709958095008)) (lf 3244369)) (node (node (lf 1302559) (lf 1117024660526923888) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081641) (lf 7969714097152671875092) (lf 16712081641) (lf 16712081641)) (lf 105563317919768))) (node (node (node (lf 1409392645) (lf 136348502523976) (lf 1409392645) (lf 1409392645)) (node (lf 1324087979878400006) (lf 954863182198407222) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1728707) (lf 1130531060154433562) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 8781695132953935151192) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 1035911484024619032) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 125357211336804) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 1130531062570352702) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 48929945346069) (lf 1144050655263965304) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 8486511192379956658252) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603338648727339076) (lf 8191075019440519381000) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3440993)) (node (node (lf 12819095707) (lf 126456723570790) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 134699301781512) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 747680006213517334) (lf 69826438291535) (lf 69826438291535)) (lf 126454307012619))) (node (node (node (lf 188423) (lf 1035951068658057312) (lf 188423) (lf 188423)) (node (lf 1450149) (lf 8412724203990356328502) (lf 1450149) (lf 1450149)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 12886311068) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 1035940071326974024) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 119307280490633) (lf 12886310984) (lf 119307280490633) (lf 119307280490633)) (node (lf 6644359235) (lf 1144030862041235540) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 8560145008904202862600) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 106113677893785) (lf 981896881033134156) (lf 106113677893785) (lf 106113677893785)) (node (lf 981897982089117834) (lf 1130496974353940492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 855771894828744736) (lf 62129856913457) (lf 62129856913457)) (lf 12080185355))) (node (node (node (lf 614411) (lf 954848893110747160) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 123158187999304) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254830153878) (lf 137999849930790) (lf 135254830153878) (lf 135254830153878)) (lf 3318163)) (node (node (lf 86321931657363) (lf 105565331357750) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 119853881704520) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 5903624711100845686792) (lf 14967070879) (lf 14967070879)) (lf 3277119)) (node (node (lf 981870491076804746) (lf 136350985551944) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 8855473108646722584676) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 8560289124092278980616) (lf 66527500755045) (lf 66527500755045)) (lf 3187075)) (node (node (lf 2886000675) (lf 1026943872423198816) (lf 2886000675) (lf 2886000675)) (node (lf 778319) (lf 137998641971220) (lf 778319) (lf 778319)) (node (lf 2023669) (lf 7969849215037097885734) (lf 2023669) (lf 2023669)) (lf 136351522578552))))))
set_option maxRecDepth 524288 in
private def p28953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x329c66f80a7881a3af2004cc2d1936325c03d80e1081a12b40044075814e2fbc04080751d8e0a7477382871e3b081c13d4ee79d8e3b0e329834d1d853b1e03a8c73191a07ec03080a70ca63b9c0cf8ec718b63bf4657828705320d2c78dc2e91e2d3c6673d82a69dcf32343298ee7195e0a4c78780a717de09fc64f807d00c2194c0e38ced1d6202b435286790dba3b041748f05869a0d0a773c075191a2fbc04080a7054a0a1c14c827b005a3bb4620807b1db60a645f7808104f6008c78283f91d62032c0e38cec9db7018475e407580ea067c5f780a70502327c03e8283195e071c6768eb10386309402f8ebc9daf19cc37582a69d870bdc1a14eab9db61b6203acec302722fbc03a8c5b1dd6310477382e904c62f4c02e80a70502327c76b86730d661b647608c8d05fe309475581a902493b5e761813904c62f4c02e807518b61a34037803902b6301a761cee705d22fbc053826317a6017403a8c5b0502327c78286531dae0d1c0f6829d031a32346038ec100721b64339868d00de04f47614ed780ea3b5a775c1851df53b9e03a8c5b0ca6238a03aceeb17de029c1408c9f1e220a7464680c1050632bc03e807517de029c1408c9f03fe0ba47738ec29e2f0a9c73d823e9e2b1dfc36c4f118ca63c361a58307068d2fbe5f780b91e292fbe5f780a71e163bf462d80791e1a0a2c78a81c7038606fc6768c2518823c5c0a08f109e2f017c7588ec71de53c560538f0b1e270a4c3298f0e9e2309845e94f0f869a0d1a786cbef014e3c2c77e8c5b1d8e0a4c03c86550ca609f413d8c73005a00c40208eed1882022c34b86730d823c341a380c7038e070c1ef8ced184a338c07084ad02e53c36053834d1e170a24146808505323c1a782c0a70ca602bc05980b5068e0b0478282891e130a34783c20104f53c1605380b30ca602d41a382c1195e02dc0578655012e033c06683db18b62f4c6718ec700ba01fc75c4f038efe1c2a780c3fd00c606b477fc0ad0d4a19e438783948e2f1e04351400982e61b0c36386770cf61a8c38b80ad00120f2277ec1b90ca60a4c1a883469df7195477cc08302f93bde339868d00dd3bd632981b9069e0d1a779c0e11de302b43528eef8cf21adc0934eed837e3aa2775c26317a501d603a8139028605046038c2501ce04da03acec700c2073436586cd0d9e19cc33c867b0d421a4437880ad00ea3ba620c82ae9dcf018411f86d90ce61a347638ee50282000c0374ee580c205040928ee3847e1ae43af86de9dc304940378edf8d663b6e3bf868c8d5f1e043574ed7869e316a768c7870ecd029e76580a7193d3b2e0428eca814f3b5c76880a700fa3b6c3298edd85f20d2a76dc29d0526323465780611d713b5e76880a70ca6309476d83470532327c76b8eab81b603847554edb984a017c0538edb05260a646578c9f00fa3ae276dced10ca63b62737c0871cdd3b66183834a9daf017c3298343068e0ba414e812d191a3b5635d81ff047e3b4e33f86e09da3184c3048ecf838e070c24047558f061d52766c6e1015a19fc3544ebf8caa3afa765c29904ed029e7638c5b014e31040d48c251d93194c17c88e3869e0d0a053cec718b6067c0538655010605f40c18185180e2fbc01f808b0d3219dc3768ec718b6067c32988e3068e0d441538cae9d8f067c32a81a1034631046128ec581063afa054c0a91d8307fc11f48e3833e02a432a86530176032414e82991d82323464f8ced03fe141c471834305d208fc36f867b0d723b14620818101b603bc0748c25180e068c0948c5b027e145c6744ec583523b0e17c8c2491c7067c32a8ec31882068462d81e702de238a761c65502fa06040f380ef18b6068c6124ec18caa06c40d68c2518823afe07781809d7b0a9c05686eb1d771dfc3504eb9854e1bac33986a1015a0ff466e4eb78cee3ad635180ac9d67013c0504eb188123372757c6530ec702cc05a834a8d0b1a143b14ead819a01da726c6290cc639343234eab98823aa632a8ea781060602728c6291ca10d163c4866286870d1406283429d4b194c15085db018e0d1a751c2c90be11bde2e2866a8d131a2437b4ea188a23a7e395864b0d0f1a1c3bd4e9d9d1e1a2e34587849d3702541fb4e998c56161c3234e978c521992345c68b0ee2192a74ac6290c953a4e10180329d231c9c2284e8f8c62199237ac7870de93a363118435093a136c08484648ed71dac2fe47278eee1c9a35fc6870d7d1cb63c3872c9d17079c2914e899d0a1872743c35505770b3415d80ca9d0b00b401785368e7f1dd43bb873e9d07006c017838a9d03052c07381129cff39d41d38d709cfb0aac73dc6d90efe1baa73cc6530cb539de05b80c703dd39d61dc83a51ae939c6738847c9ce71d7c35c4e71837618ec2834205817a030c01942038406081430e4e6f881e0f7a736c6370ca139ae3278167095139a606981b702a207b2733c5e90be20a54732c4130195398e26a83f29cc30fec213416581a601940b2807683ef13541fb41f183ee02cc0f84e5f88461836385877f0e3511fe23f860d08f139765e284ad1799396e312822f0aad396626e865a9caf1dcc3a3c7830e8d395626a865a9ca718a42ba85790af616b4728c6491c9f198c726c7711c971e1c3c24e498c5a192a723c439087600ca722c5b30159390e1038297049d2d0620e84211681) (q (ReplayFast.packedGroup 6 0x19cc33b86d90dda090c15585af0b6a26727c2cf811eba018403a840700fe16ec0948f0b1f0a0a1c1328c9d0bbe0ab40cf81a31e3e3bac6234f859e1602047c08f5d00ea101c03f8129053209ec77a802d1dda3b6c7c1c1a30352309a7c0cf5d00ea101c03f85bb025200247c08c11010a0a6413d8ef5005a302c7768c0903423b6a7c0c07f0ca609cc2d181ff184609941438f5f04ea26742da86e71e773cec1554c238c2218242f5857118463dfe2ef855d17113df63298a7514e216d45354f79807201ba7aec075001204a42dd8f5d18ea168c7bc8c45069e3df4132828712d13df630886090bd615c46448f7b8bbe3cd27bcc075001204a42dd8c0f00be101c03f8f718346317c64485df0559317e0d1826f04ca2ebc75d8c5e9ebb303c02f840700fe021414c827704f600b410d8eed18be30ac0d48ef5188a3aec5d782ad04de177c64445bb9eba16ea7a5cc830ac633322ddcf4b038632a403a812900123c9c7bb85bb1ea631fc2058f6b0b5e16e42f68f709ee71e0434c4f718caa194c5b8816f05593dae09480750bc201d4004865518fe102c7a9812905561bac3398f711ee516ee03a8009038632a47a58f771ed63c9c03a81ff025216ec13a86e50ce61bac154c5e1055116ee03a85bb0b5e16e409486550ca617b45b8816f1db53dde6158f758ac630da7b9c5ed16d93dc63508f6f82de02b27b6ce4b0e893b462fe8ed10e893dae7a58075001231d42b18c949ed301440504f5f80fa01840ff89a11eb709d436d87810dcd3d462d88b6a9e973d2c00481c3195204a47a88074932f194c4c989970b621b1a7a6c6a10efe1a5a7a5cf4b1eba2ec464a83a91ebd3d2e0e186531eb63d2a0a6c0670cae3d3403b8151029a065a7a6c6570092012c0cd4f4b80ea325420581c319523c9c0048f530c1218442bc8067025219542f685e116d22c7c7a683a5073a02d464c8c9302ae3d2a7b3c0370cfe01cc120868d002619cc38583969ecb101c2058ccc9e571c4c341c0ad0d061aaa33fc6d90dc219cc33f868d0e223caa7afc0091eba3d4c30486110af2070c65480751ebe04a27b1c6791ec31a940564f5f8bda3d627aec1c30ca63d6e14c8edc9eb319547938c2d192a2ec420585e116d205bc7abc0ad0d421a9433986790d1a1c3c795cf2b00e53d563b7870e9e9b070c654865306960ba415786eb0ce61a8436c80ad04863d327a8cf530c1218442bc85ed1ea13d4e030806318fd3d4603e8655080217845b482ab0dd619cc35086d9015a26847a6c16f18553d261208ec983f209ea75fcec918a926860ff824091c7158c1e5c35b073504a6094808100ea19ec0048c7700c20f2c062819f038606fc0dc8c2f00f602b435286790dba3d24656855d048207e40ff827b191d0f2e0948081001231dc03a8f511ea6323c78880c913420f2c47149a183fe01847a68ca9185e19ec03086dd0dc219e433f86a50e2202b475f81ad189226846554f538ca60a647864f5180f601f46178c8f1d520a647a7c02d04f5238e33d80610ca602b435286790dba3d1c17488e306960a6464781ff048215746568f4984ca09bc7a44f4780c208fc76081f9191e3c8614c827a91c7194c17488e28797020475f8f211dd63122094c0750cf6002463b80610caa194c7858be11d9601e4647812906863d3c7a380ad069602ec0648ebf18920f2c6098f2103623bec65581e70a0d0f2e0ff8061195230bc65281ad0ac632ac1e582409d7f06840d18c2f1d7e304a7a7c1ff00c21a9433c86dd1e9b09042b18ca49e97013403b4129801204a403a4f4780f2067c056467b88163292094cc771e163b2c64781ff00c20ba411f86df0cf61ae436e86790d4a2f8403c8401015a067c0948ca9185e06b40d08cab07963122654c0831d7d0f2e030807908021b7433c86a5015a067c370867f0e221b6c33b87151342103c6538ca50b460f941ad83ca9343100403086550ca6141c28b8ca9194a0e942b183988253067c1748c7700c2194c6098f2106160c1c0d181b11d520d1c6248cab01b603a405a8bf903ea04a428b813f19510026329829d0012067c78646c78ca626544d08998801301d4004829d1dea1b1a4d0c5b913411b1e03e829d0ca6094c17b82590696071c0e186c71e8e3d266248c63176a3aec6094f4780fa3ca2363c40d08163352004c0091e163b2c14e80750ca60bdc363834a9e8b036c0708eed18593d0e037800302493d062008f2e855b0ab40564f3f81160a9c79ec6991e771e04376400984a6002279ccf3301593cc679880ac9e6f1dbc35b4f358ca62b5456785b915913cce35b876f0d493cc63538e739ce60492797c0ad0bc20ab635482ad0de719fc3794f2d835206b460f4f2b800e0e5a794cebd00be018c60c4f2780f601f46164f2585ee0d2a791c5b9129d3c8661781a918253c7e61681a918213bce3bf86b29dcf017c7794ebb80be00ec0a08bef80de02b44c3cebb0d19002614e800900d2184430482f7049e096c2b746c7837e070c0e3819f191e30b46088c9b00f6017c20680ad0d4219cc375825b055e177c64e42498ebe1b1a004c02d1dda00c400e829d01023c7414380750caa194c12382491d5e0d2c05280c7033e071c0e183e107be096c2f5800917de302460d8c1f0b4612b44c34bef8ca6017c5f785a3133a26642da8992801300246084bef80fa) (ReplayFast.packedGroup 6 0x194c06483df196e0a8c14f8c791ebe07fc2ac82750ba21b9c2ee8f3a85473284648807d19820a8c20382ad0bbe096c65f4281995230540d1805f0caa3e0413d8281013e032414d8c6507b6330465b807f080e0ab475d85df17721bb61378cbe8dcb1f4c1258ca10caa06d40c08eeb005a03a45f18bfb00f200fc04586990d2e1e043bf86ed0dca208413d829b05561784660482197c601e4648827503fe07f463c825318c9207e13d8c90849732a43e986550c221824329824b12ba26641aa8319061e06d40c0817d1dd600b40f38289051a09ec12982650456032414d85710a0e17ac5108655065e29645398a6114ce29ac7be84e10afe3902125c7d30c2a1824180824b1e3a2632405c99b103e1804617880b185a3c9c53a8ed71855202e300899b1862207c4cc830f104230bc3298297053630ac620806114420cbc198880b1e81207e4108601133630c4174824b18560184183887305363104617865315a60cc440f8f4090e701846168f271e3d20864cd8c310c022e0c615882110e60d54183899c97071f4c78e8a75131b2634183896894eb30c44c6895d8ca62572439c6010fa608f4410830706320c5c43947d3810a020414487d2933b195432981b70376076c6048c3d05da29d452c84e114c121ce3008c2f10e63c647c448738c02266c6188653065e0bb44ce8873172a302409b802d04f630b41438f5f04ca08ac61f857f170520864cd8c2b0c0230bc618899905d220827c4c0611f1120860308821054e1bbc3b786dd1f133b0411f8ec91859266e3008f8b1e1a30ba4c6c253050d18064c68f711f1218024c6c98d0c0309ac3008c3e931b185430486531952095c180898d13320af44aec99d065e25724ccc653146a0cbc569498d84d632fc300c6110c02097c1358551131a095c3048969157e0afc567857d0aea2b1a4c6c2bd06320b244cc898d0b12266a7c6c1e706a93e2e7b88f89837e3c427c3ccb7080e33027c0c0831f013e0e0df834a9f0309e413b802d018a3aa2654c1bd19513de604186551ef13dfe0418655006e00e45f18bfb1ef303a40c4817e9ee30a84149812897ab050409e8bf31dd62f523c2c7870f0a3a5a7b5cc2d0b4630e272ece5d17493d7607085ba9eb7184430486530bb6175c2cb85749e8b017c64d8f45036204b2794c35b00293c36152865302520a8478880c71dbb176c2eb8ecb8b2e17c2759c40918fd39ce32981c31db933860748eec99b302cc05c8eb298bf019c0e18c5e98e30a940944c5f85f204da611c163069e034c0f64c0d9f0630240d08c0a8b7f39cc03086a70dbe02b42df824497131dbc36e499798222fdc5d888db827a0492363c6cd0cf31dbc348467780c23de2339c5a3190516ee02f86788253002403a86550ca604a42dd86770ce6320c607808700be31fc2058c0d18ea01f4363834305d2236c6228ef501920f7c0178eed185606a4070867891b701f4205805f1ee11b1e33980090cee320c03a81290b76303463a807d18fe102c607834f188a068c794467380ea04a400486110c1219cc13285eb0ae209943638997044e178450b46c78aba158c66c4673971219dc094800900ea184430486730bd615c43638c6b18e230342ae8287132d1b1e46d8c0d050e1b1c2d78996981b021c32a8653053209ec01883df018e3c3246dc1fb00c23d2c67082410bbe39f2339c26f00ea04a400486110c1215e43398c691756158c2f685e107522c7a339c0750b76303400486090c2215e47c08b890ce6158c2d785b9178217b432988db0282313c77a8299050e1b1a339c1fb00c2090436c86730dd601d41548128981b01846068ba3183207ec205856304820ea433f4b898cee16ec03a81290012308c7658b89181e30642b18f5e9713002409485bb0cee308c765807d0c12194c1a182e900ea1954308805f1eb6021c2bc8f5d1712317c77a80c907be00bc7b58eed18552e262f58b889ebb002409486770ca6308c1a182e90b763b2c02f807d1e3d3d6e03e8c831e3f07fc7ad8ec09d9701d43298ecb1e3e325c6418299068e067c0e381bf19be30e4206807b1db53c7e02f865306860ba403a86550c22182404385791eba032414c83df18ea3254017840b0ac63bb443682431e3e3b327aec6530c2618247ae83469d9719543298c1b1822021c14c827b068e00c406383de984719dc2dd86550ca6308c7658c1b1822021c7c34ecb984619dc2dd8129001201d432a86531d96021c7bf8c751f0f0a6413d803107be0c1c7c2c0c706953dfe32a808700be0c1c1a78f7f01920a641ef8c95188e00bc1ab840b0ac6068c776839b0e1e3c9c7b14f7f8ca6184c304834b1ebb071c2404ecb8ca6325c6418085053209ec77a802d18a23bb418381a318720d2c03d81c71db6103466f4c2380fa16ec094800900ea1844304834f18be17ac2b88b8918463dfc76581a31db6102c66c4b899912177c63f855b1711317e03e85bb00ea00247ae8c0f188a317c2058c7e9ebb04a403e8ed68cef01d433b85a31eba01fc76b81289e6b194c5638f350b6a2b4a76bc1ff04ea3b5c3724f818ca60c5c18583429d97184430485eb0ae23dfc62c467780ea04a42dd807f080e3d747c08f850ced19e605686a50cf21adc09646779d963b6c0d18f1f188e3b2c0df8ea901d22fdc0308653069e3bac1a18bdf05d200fc04586970d32))) (q (q (ReplayFast.packedGroup 6 0x6dc34e8355081a3e040cf807d064e30ac61781ff1e691a762068f81033e031c05c805d0caa1a741258c2b13323c9c7b580ad07be1a947bb8c3706ae0d843b78c330e1e3d7a4cccf81033e031405c805d04f609fc0fc8bd900f23dd47d6469d881a067c02e807b015a1a943b7870f064e0724353875f0e721a843bf86970002070c06289990cbe1a742568c9704fe3e545f4499980f60314648827f1f2a2f8a34ec19f09cd072606380c50172017432a83df00620d5c1b0827b192631d464a85631ebd000605380011f02067c02e8c09181e307c03d81c91e3e2664612869d1f5926660008f811812029c60f80c7018a303c78f81c900f6067c02e86530bb615647d646fd818e03143298a728d3f0fec05640a78002071460781c9018e031402e8653014e09042ac85db184a1a762b18c188393031405c81f903fe09ec60840a780ba00040e281c7182a3e046048c0f0376029c03d86150c120c040cf80c7018a194c37086d90e761dfc35486eb03923c741aa82af1332177472285d7184907260e280011f0230240e38c150dc21cec34f81c906523042341c5db1f5e175a0e4cf81038a302403d80c504fe3e545eb40a780f6067c06380c50172195476486e10e761aa40568329182209ec01883df07f6306a000c6150c12047c34e8f97014e0cb418086fd05da0004070832d023e3e040cf805d1f3e07243418ee103f63e92627c40b189d1a0e3418caa8dfb1a747cb80a705da000402e86fd1cfa3e7c79d8cec9f3f0bb47cf80009e7701ec79d8f9b8652326a79dc19f018e031405c865504f600c41ef8ebd080e337a73ec05d05da1bf4000807b033e3ae432f840d1e751bf606380c50ca6176c2eb85590bba090e73e824280033e040cf80c7018a02e43298f9b1f121b8436c86dd0e761dfc3b786a90d2a1bac37e83350cbe31042eb85dd00020abc6174001818e194c06285d71f02067c02e85e7187e0ffc1de80ad000201ca770c0c50ca60ca47838353145a28ec27088ff03ae28ba053cf811dc230c434e8c4b1f2e207c08f80c51f523e8c02e8fa7014e3eac6608fb11f3a3c727d8c0c70ca603142eb85db0c2218247d7c5e70ae93eae7c08c3100f6207c08f819f00ba103479a8f1d1f563eb676682409f5715741358cbe9e6b017405686a10d4a1dfc3b786eb0dba0abc12085dd0b5e156479a40a79f0230c403d881f033e01741a98f1d1f3a029c6604f9d818e031432985db0bae15642ee8e7d04813b86062869d1f2e3e0477a8c271f3a031c06280b900ba194c1a68c491f56316c2ed85d70ab2177415786ef0ede1b7412089a11dc13eae2d681289f5306ec0e38c4a8ed31e0c3b485fc9f4f207c070819f00ba3e967d2823e9f3b3e5c34e80c50ca63bd41a182e91f393e96370873b0d7604b27d1ccbb1f433bd462a468380f6031405c805d0652326c13d827f03f22fac11f803701161a0c3704f9f85da06ec7cec0e1033e017409686b90ebe1b7c7a14f9b987a06ec6134a2d8caa194c516832f15693e5e34e8c4503763e5a34ec69d038e3e5e08f8f689ddf01747cb469d833e3bbc7c9869c9ddf3bbc34ecc790d3a2f747c08c2b0282067c06281cd0d9e0ca43af8c750de209fc1538c768d3b3e04615807b0282067c0e686cf0ebe1a747ca4eef9f0205040cf805d05da30c40708eef03993e661fd8ebc903f031405c81f903fe207a777ceef0d993e5e01d806e9f2b00dc0454f938282003a7c8c5590bb53e3e64f827918e53e2e2ed8cae9f0307047becca91ed31824309848097df01745f74ef780ba3bda7afc3a3072d3d3606380c50ca615b42ed4ec9818a02e4760823f1d9230427a1c0c501723b0411f8ee19d92311a007c05d1e861cec370823f001e00147704f4380ba1a5435d8f429e8310347584c5998b2179c62d4f3b815a0cd435386ff8ebe1bfa77bcef70d413c7e2048c189e3b32841768c128d8b3cdc3624717802a02b438b86749e0f318c6478f05810a3c1a76bc2f90e49326664c847319353a8614a85da9c8339046204279840209e2720c329193d2f561ef8ca6970708041444a7581ce317a389c7030e2509fe040827f04ed29ce2f385d694d73d340564a67852a17a2530cc8f0652328213ec085040d09e6042827d04f1296636381cc933b1844304857493370384092498d8ca606fc1498346930f0a3c13d495d87fe02b237cc7830df121ce02e81a3039a0494405cf370d9905f6041865502fa195c75480e9033a02246548bd517e2050c60546838e761a7a141c08101a20a0c7b442978d061c82103c207052e09ea33ec73b0cf91f4e056898700e11dd6216848f1d411a1e343872a8e5f1cfc28847258ca63c12373c6290c911b963c1872e8c031ddc3ba45df8d5202b2151cc3119523052140c7830e49092e32a86530c02266c3e9880b1952092c6508c1500be1b9462581a30502031406381c119760a8c648827b006208041ef8c65196e01fc20282ad1d7617745dc85d704de33042ef8cbe8547194c03e82a31982175c2ee82ad081232d2151c40d0dcd0a06654824b182a1b9462581a300be32843e986570caa06040be802d005e03a40ce828119220a8c4398cc10dce0fe420383df196d1b9e03e80ad055a1a8c2ef8781197e1b9c12d827503fe31e2439c6090c26208420984809043194c76e42a39942324403e87d30caa) (ReplayFast.packedGroup 6 0x5c41918bd70dde021c7a081ad00f6195449e893501920a641ef8cb518f20d842b18c59196124d649e817106462f5c3778655010e09ec01883dd07c209dc30486110af23d040d6807b00ba02b4350877f0d2e1c6c49c8c9907da09fc04f893709c2109c2d885b512692f5e03a8cc0927b0c8c0b88f41035a01ec02e8c9117ae3d8c49e4bd7992a1bbc043865501922f5a49ec6b70002194c1a582e91e8a39cc60849378cae0fdc2f6809f0ca624da0e4c05d19ba07246644939806e023a49bc93d127216bc49b4c9997ba2f9c1d48a738ac616da377c4ad0dde29cc64b83291ee232da539c299064632da377c4ad02e2338c7a081ad00f6000402e8653195a325c05686a50ede1adc36e8c99065232dc1a5800905d20bfc77e8a730dde314264cc0010ca6320c1948cb706960ba464c4cad80ba0214103827b190607e47a58fac993301747604c89855e39ec7604c6d87f601741ad8c6c98e70174636c3a9072d2f5676086d90cfe1dfc2ac86eb17aa174a62dc71b084931661d185b6989f02b47d686a10ab21dfc2e886eb17a93056000865306960ba42f8856d19063bd40ff8ee518a12fa61ff882180ba0ea41cc417182de05c45f48821182a0a8462c8cba982b307c000865318b232ec1a582e904aa3e825eac5dd055d208660a807b0caa313c043841107be0d5c41082a117aa32d2410cc4f010e195420883db0cae0f7c1b083f7004a000406580d11041313e60a84ad17d205c4000865314e632dc150834b05d2095477a8c5097d305c40b78be918b2313c65d4c5980f60ca464d80850536312413d8cdf03f20804636803b00ba0fec05686a30f0219d47948cd497d330545f48c4f19692fa660a84ad18b2021c32a8be898b332dc627c2a11ce530562568329182a32546668c49810a0a6c13d80310caa10441ef4c15865205bc20484ad00f6195460a899980ba325c042829b133130560438be988222f5e1ef835700f62f561d48f00933309ec1d4820118d602b401d899895ab1aac0564a73983e12b460d499b815a2666350877f0d1a01ca439c3e107b520a609e8126814f01740a081268003029c12b80008cf7092c7b58c40879f168c1e741c9807a0e8c03940a78002029c06380c50ca620a433d81c9195d20a60538ca51f02000413e8f27014e067c02e80ad0d4a1dbc38780c7017219544148cad075a21cc1cb835706b62f52439c0c7018a194c2ac855b1f1520a612d8000814f000406380c50ca6029c0e4c1c90bad1bf61d685b780ba3d5a2d9cf2b0731029e05385b70b663e04000827d1e4e067c2dec05d1d7916de7c0800104fa3c9c0cf805d18b606ec6768eb11d7916ce627840d081606ec66a414585d216ea053c0a70002031c32980c50bae00240e58355028a09f47c08f27033e017475c8f81000209f4793819f00ba3af432985b30b6e2b4a12ac14110e50516000827d018e194c06280a70bae00240e583551f02067c02e8f270ca60ab456a8acf0b7a390466040a78396000413e80a70dfa00242f58355028a095414346ef8282266a348cf6519ba100c67141458bba3e04000827d1e4e067c02e86910282051441486ef19323042414ccbb038a3052348c5dd0d2220a2377c653065225a4156896f0b7a3102348c05d007601bc348876f0dde0aaa414c00104fa3e044148c6518520ca4630482984aa000237ec1c900011a7635080ac814f0004053840d1d6207267a685f0814f17740008f8104fa3c9c0cf805d055900067c0819f018e031402e8653014e07242eb85dd0d3a30ac6428eb300f602b4350877f0dd600041578c76800300040db869d188a3e04615807b033e01740538c851d6602b4350877f0e36031c32980c50392175c2ee86fd191214341de84288d3b03140e480a70172017434e8fb119563e740fc81ff04f6326a34ec0c7018a194c0e485db0ab23e040cf80b900ba195434e86d1103e09ec01881f907be3eb403f8c38903f3c9c61681ff1f591b462048c368d3b031c06286530392176c30886090d3a15ec2ba469d80f6031c32980c50392175c2ee819f00ba3ec436882ad0d391b4606280b9081232947ce81f903fe09ec64a469d9f02072440f807b000206dc2d680c70ca603142eb86d1033e017414b869c903f30bc37e8c3e8da33164624469d818e194c06281c90bae17747d88ca50a1a0ea421444e7857e09da0e4c001036e070c0538f81033e031c06280b900ba19540e48c8d1882316c6608ced1d6201ec05686a10d4a1dfc3b7868d0da21b742738c9f04f600c40fc820107be31cc671803b1dde12b47d6823f00e608540a2855905d214e42c08ce919e2193c51685a105920d52273cf81065231020e4c0010386029c7c081c9190a32ec61e8f9b1f0230f403d819f018e031405c805d0caa09ec01881f907be337c2038fad0ac633520e4c001036e070c0cf805d0caa194c206869d06aa2664414807b015a1a943b7870f0392139c63c8c830cbe29ca273c4e7038606dc1aa80c50172195432981f9103e09ec32f8c9714e712b455a44e7881a067c02e807b015a1a9c3af87390d421dfc37581c3036e0d547d68a73081a067c65b8ca1095a0aac2da84e694e7197c03d840d0caa194c55a8f35095a329a414c001038606dc1aa840d1f02067c06280b90ca630ac6188c2f185a197c13d882903f23cd24ccc0010386)) (q (ReplayFast.packedGroup 6 0x2f8a273c56d00ba004c4cc80c9017a004c32a86110c12194c66a8cdd0af2197c5b78b6b065216bc64a84e716e126660d583f900f6104466680ad0d421a8c3bf87810d2e1c5436183c9000e0ca4471cc9504fe023c5f346c387ca2f9c13f85b3865232522b6c07b00ba0ff41d4856d0d061b0c65d81ad0b651b0e2b6868307520ff403d805d035616ce05686a50ede1c3c1ccc39507320d5c1ad8ee11e96338a2b6c3a907fa01ec02e856d197631e40d686c317ae158c2d946c381920ff403d805d0ca6104465b8f2b18da15642af85d30bce32fa2b6c3fd00f601740d580ad0d4a1dbc38786a30f021b0c0d583a907fa004c03d805d072a00440b942ff80ba1a943b7870f072a05c60d5807b06b60ca44cc401382e22f6c0098c510ada0bfc00488e285ff004c5ed8653000205c4628856d17ae100403d829111c60d2c77e82e905fe3b0c7ae8c188adb0004329829f0bae176c65a856d068e0d342f84c51800231444718f13025131460098bdb0d0605c465a82438002017432982a10696175c2ed82e90bba1564652824318fd238e0b8801319691aae32988e287ab02b435086a50efe1dbc346870f19260e520b8cc510caa05c4329800117b6141c284801300f601741fe83a907aa3ac45eb80091942178421487210e061aac7b74eb1853e3b921eac3a907fa19540b8865300022f6c2838509002601ec02e8f0f17ae05bc0568eb107a93c3e1d483fd00ba3b94150829b192231e40ff8f01072a0d5c1ad8ee1196d3c06329870b0e221dfc39d871b0dc210a412085dd0ab21742761c16d0ca606846068c4b18b30bfc1a54c519d860a44000865502e2194c5ed85071d66004c03d83fd18b232dc77e834b18a20ba417f81a11eba306a62cc05d07520ff403d8c589dcb0ff432985d70bb61774306c5590c193b8632a8ec9810e0f7a761c05d17b605c432a86530002141c28480130d062f5c1d48ec307aa102c03d8f6e8c1b0e64306842887ab102c32a86a10d4a1dfc3b7871b0e1e108c1ca839907c20d5c1ea8f4a9d870ea40098bdb0d062f5c205807b00ba31661ad83950e1e1dbc3528f6e97b7004c0b8841317b632d409480010ca603240098bdb18b13ac6352876f0e1e39f25edc32702e2104c5ed801317ae103c1fc816f19e301ec02e8eb11e5e329a5efc05d00d6323c63a85631eb12f6e0098bdb04fa3b0c6484bdb80260fe4064807b0002194c0b78ec919e22f6c13f8f0f19212f6e009817108262f5c1fc8bdb17bd3b26009817108262f5c20783f917b6325a678c03706b60f94046869b0ede1c3c6784ebf80d20a4406540138652004a75cc6530802238c66e4cc587560e8c6624eb3810e19541ef8361004a0f6c14880cb01a207da341c6110c12194c34146ef835601ec3774e5f8826337264ec05d1927001c03948e3853e175c2ed856d0be1004e0d5817100f6004c4718c7b18920ff42008cdc98f70ff464a48e38caa103c04383df06c20d5c018805d11c6081c624827b051e02b435086a50efe1dbc346870f03923acc02e839507360e8c2b18c7a91c719543298001081e141c284808707be0d841ab83db07c232546498cf10746397a009cc9d080206ac03d805d015a1a943b7870f002609f464b8e7d1929004e64e81ab11c62f6c00981ab00f601740568eb38d421dfc37582a91949004e03d81ab00ba02b4352876f0dba1c3c7588c831e960904009839a9d6301ec02e8cc1815a1a943b7870f198131a605686a50ede1c3c7584bdd83f23eb25edc08500f60174056828f04f209fc13d81f917b61a843bf869700f631a45f3803b01152f6e03d805d015a1a843bf869717b600ec49b808b17b924de02e893697b71a843bf869700f63e545ed48e380f606ac02e80ad0d4a1dbc3878c9718ea325402e88e29d63158c1cd4c9d82e2327467183fb035601ec02e80ad0d4a1dbc3878cdd1cfb0d6c678c3a900ba0e52664c6a50ede1b74350877f0d1a327c0428207191a000402e8f8f051e07ec777827b047e04e4011802d05d20bb409b8c24993b06ac03d80010caa194c20985070a1233c413e829f0bae176c64a8e450bba15b46648c9d0e160eb43bf8e7b8e3610a2678ce4519e139ce176800e9c8b0ff41fd8ccc99e3104c0d5807b00ba194c05686a50ede1c3c36e8cc9192a33b6674829b1f2133a602e8c7f192a021414d8f48999301744cc8cc186b60ea41ca4beb8ca6104c30886090d070a5434146ef81c216de17685ba82e305c43778cd50b6e0ca465d8beb1e5a068475f4beb99da3324205807b00ba07fc49bc5631f5916de0b886ef19da24dc66a840b010e01ec64d8207190a158c5f58cbb035633042db8cd499830ea466a427f851e09fa49bc6ef19be24dc6608cba999332147618008998305c40948cb180023c4a656c2931e1d2fae03d800100ba194c04282070532321413d834b03f20ba411f86e10db21cec3bf86a90dd602b415381a119563bf462a49378dde3e6c377817119da101c03d81ab00ba02b449b8f2f195524de350877f0d2e1bbc03d828f04fe3e545f545c1926e17842e0808700ba19541d488210b5e10941f0839506ae0f7264cc3a307291bbe19386ee98b33c3c65a493d86c203441fb493780ba0ea4043865509c20e54211835707c20f72377c0010c12194c30983230dde09f4648829d126b0d2c17f84808ddf) (ReplayFast.packedGroup 6 0x183649b80070002195c32a860d108230dc0418efb03023afc0748b66908324dc341460d8ca60a5449b85d70bba176c2ac885b00fa001c02e865507fa0ea434188410ce602b430686a10d4a1dfc3b7871b0e1e2fa42128c3d19be0f8404183da926f001c209867308220fe405e885b00fa0a5402e80ad0d421a943bf876f0d1a1adc49b8b69800e000402e8655186e32a40c08c1901d22ffc539c039027a01ba49bc0070002017432a860d187232a40c08c1b01b603a44148c008b6f32a40c08c1b01b616da42dc295000e000432b8655126e09f4616885b01063bec0c080e914e63afc5b3c0d101ae0672539c007185a32a46088655010600040c080e917ee04f401c824b00ba1044439893514c30f1c038c3a914e601c24cccf030d19216600380010caa30c4648808310b124de3418295000e02f42088413126a21cc33983f9052a183249ac0070002195461b8859192921ce00380010caa30e464b88599e9e0602306c00704960f043064673835e06cc60f8ca91879183603f83a900ba194c2ca80ad0ab21a842e9877f0bba316a2cac05d00fe3cac63643d598f22f5c32a86110c1215e465a856316cd0f3e02e8c8883933124722417180ba2f6a009c6731919001e003801307f20ff42008cdd1d72090c20083fd07f6337465a8ccd18920ca463d4013800e07240948171079e0f5400381c90bda05c400985948b67195432985e10cbe2dc22cac6110c1233742bc832687ab001c0b88ca4839305c4000865303920a841a582f7000e3294121807b082631fc66a81ad1db507260b881c9079f09f42d98cb4839305c40e481ab196907260b88cb5065201ec02e8171039202b4352876f0dba0f3c64a865319d90f3e03d805d0ca6032420983cd015a1a943b786dd079e15642e985dd05590f3e63f805d134233a20e4c007194905c600380130caa18443048653039217b40b880091d8e15e4193893718ee158c7a88b6682e3001c0e485ed02e20ea4009800100ba195432983d504fa29841e781ab079a2f5c28385e1064e142430643cf83920f5413e8013000e17b45308171075201ec02e8655015a1a84351877f0f021c6c38a859517ae32442f083cf10b210944398cb68b2b07241ea827d00f6017405686a10efe1c6c00980070bda29840b883a900020ca432a8653193e17845b884290cbe14242838c9a87ab001c0e485ed02e2004c03d805d0c2218242bc8399015a06ac5eb832719410e66352876f0e1e0e62193c5e1126d07260b883a9000e004c32a86530b5a072419682a10bae176c2f885950af62c147288b028393001c0b886ab0002195432981c903560f3428382ff8a123c3a0e4c3a900f601741ea4171800e004c32a81c904fa05c400485ed14c20bfc0d583cd17ae324420785e1196e168c5b642ff8026001c0e4827d02e2002403d805d015a1a943b7870f064e17b432a86531922323c64f85e116e22db432f85b9193631b42078c9682e3072406480010ca6104c0b883cd18b23cb20b8c4130392032400086090ca6184c49a817083930ea400380130c2218244cc85ed0af207240d58bd7126e178417f8ca0926f19543298b7116da16e45b442ff80ba31dc17f85630cfd07260038999025226640e48273075224dc1948c78926f01ec0b68c510ac639045eb41c9800e032405e816d075226645ea827704f60804146803100f6017405686a10d4a1dfc3b7868d0e361c3c49b81c919e239f467141c9875219541ee83e107da10942f081c897ab182430885790bda2f7c64f493798ee3c1c65781fb126d266606483a9000e000402e8653082626640d683cd190a32ac1a582e917b62f5464d4bdb819202f413d81f91e2d26660b8800700f626625b7c07314e71a343bf870b0729266602e80ad0d4a1dbc36e8ebd05ff000432980c906960ba405e8f4718ed05c620880c90752001c03d805d0ca602b40b885590ba6177417f82ad1941216e1fc86550ca60ff41fd885b0a0e3acc66648418752000402e86550ca6141c2848eb089cf0f9442043cf86b60f3a1e6c1ab035a32ea003c257000d05c6352876f0e1e31b46398171196d001e0008653195a0f340038c7909ce004c00086550ca6266428386830a122f5c65a86550c22182432983a90732158c2bc870b16d62d9c3bf85b11cf52666009807b0826103c65a8bd7196e158c1ad8c6d13321c34471c7810e29001e00383cd87f20ff4200868319b9001e273800707991b0e042828f01950f3632a865300021a0c03d81ab00ba02b4352876f0e1e0e6435187810e2a1a843bf871b0d1a141c2848c7f19ba1bbc60c847319a20eec21183e1079a33342b6c08707b50f36009807b193a0f941e78be704fe32521ccc05d07520e62003c1ab09ce01ec02e840f015a1a943b7870f000e31fc73e8c82800f01ec0d5805d015a1a8c3c087150d421dfc34b840f002615b41d48e5f199a1b0c1e683c90b46001c471456d80f606ac02e80ad0d461e0438a86a10efe1a34209840f002615b466686c3193a0f222b6c32900f606ac02e80ad14e63322273c56d09ce32d242dc3ff19a9139e273856d0026000434186550c2218243298cd519ba15e432f8b6b16de216c2d7832916e232541478bda98a3017405686a10efe1a3403980051f592f6e0428277058b0b1406544e78ada139c65a4999879e0f2464883e504fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1a841fe80ac8027001c1258291072e09f449a8ca911b60a441cb827d126a19540418001030203a40388ca9002601742ca8c1b1802325c01c813d00fa3bdc05683f91d711656148839704fa24d432a8083000206040748ca900ba01fc34f8007049609f42ca805d0d421dfc34685b70b4629cc5fb45b78d421dfc346805d14e6301a1cbc013126e32a41cb81af18310e5e00989370caa020c000818101d232a44538071002624dc1fd807f0caa020c000818101d2036c654805d015a1a943b786b7072e01fc2de439780ba304c5fc884118ed004e14880070496004c13e89351952236c49a8655010600040c080e901b632a43488007049601741cb807f015a1a943b786b70b2a16dc2d18829180d16de02e882917ed16562df8c24872f017464b8c1b180201f409e8ef080270a44038839719521654009885a8b2b01c414883970caa020c000818101d2036c01686150c1232a418086530c2616dc37e85950a0d1bf614880711efa0e5a2dbc0c904f621ca1cbc6090c2215e434880070ca631046178c391856158c1cb85ed0bc20cc45c743978ac601fc003805d1f5a1bf40fd8c3f04ca30a2148c07105221aac1cb400f99520604074800e872f0a4432a8001072e24dc0418ca9030203a463f885b001f30640078bfe872f0a4403886ab052216dc654885b0caa020c000818101d23d6c14d8397114f320c60d8c01001f0bb409e800e90b7001c00086550c12194c30981af034a19cc60585070fa7145c23e439786b6100c03f8655010600040c080e901b632a402e80ad0d421a8c352877f0f021dbc34686750d6e1b741cb87d3181e20a45fa47d38caa020c000818101d2036c654805d03fe005401c8bf105da3b021cbc655010600040c080e919522fdc608839718e916de1488071000e30e4355835b080601c40038c2f0002195430a86090ca630ac7ad829b185a07fc2db85070fa630ec239851718120c041aa82ed0752289a3e9c6550ca60004283850900ba0eac306cf01072916de0038c2b1eb60a6c61681ff080601fc02e86530ce6313a1cbc13d0ced0a462098f7d000e104c33983f900ba30e461b807f198101c6003824b0002017432a8071052230c41518bd7010606047bf802f01d22fec09e839700fa168c65b83df196a0fe42078cbb075206c43e94397852221641478c90852301c400086570caa16dc1cb827d0522216c49a808707b60f7c49e8ebe872f16dc00380010caa0e5c306808707be30dc01781808c1b0e5c03885b7000e092c0008655126e020c654818110b6036c074828f114e2da46548c97182206bc30648a780ba309464f8c8d035e0bb476a89968c1b19540418001030203a406d8ca9000e092c02e807f080e168c63a8bf714c230421ccc6a701590e5e03885b7000e000402e8655072e021c1ef8031005e0d5c7548c4118563ddc205839b0e221cec3708987000e01744d08c2c872f16dc32a865300020e5c28380710c2a1824309839919520c042cac47d0942145c0be83a90ca6229c19788c487331a44003805d188230ac61c89350ac60d6c13c839b18521c440fd873b0dc209021cbc60900e218442bc85b7000e000402e86550ca619cc1cc808707be00bc1ab83611d5230cc6208c3d1eee0e8c205865f072e21c4795439980e21a4400386730b6e000402e86150c121654654885b06020a3c306807d073202b22cac691000e31046158c390ac6165242dc6570caa216a49ac0070cf520866088255188d183630486110af2326c410860c8b6f095c00385b7126a19cc5b34935819202f4003824b1cbe103c49a8b698b4633325b3c3f9019202f4000805d0caa24dc6548181005a036c074827b192a31fc60c8bff00fa2986176813d1e6121ce1fc800704960174439807d015a1a943b786b7132e168c6418c1b108230024cbc05d184a301c4208c8c90e70fe406480bd00ba01ac4398c75182201fc17680ad1e66265a49bc007186d16de03885b704ae004e06480bd0caa00040c0802d04f603a406d8ca9000e092c30a860906023df4207801311b706bc6128c1b0b7f168c608401387f2001c125805d0b7e208403e80ad0d4a1dbc35b801300ba158c6128c0710830bb446d45bf8c1218442bc83f9019202f402e86530b2a338c6418873183630040ff807d05da04f42df8a6e9043327c2b18c748c1b194c64f8c751822197c1768a6e8b6f001c2db827d064230b22dbc00718820ea41fc824b1856158c2db8f6b09cf103c27345b7800e017413f8f6717b1139e0038c411856158c30486110af20fe402e86530ce630f432f8871015a1a943b7870f104101c600380010cae195414a84e71862020c77d8181004203a44208007054630c432a8083000206040748bfb027a3dfc02e83f9082232dc65a835b00e1139e2db860d000e139c32982950bae24dc34144e78cae19540418081010e2f641f984e7187124de00082cb1d7d16de2db8007082619cc1fc80bd052a017449a807d015a1a843bf868d16d116de12b8007082619cc20883f9017a0a540008655126e320c4398c3900fa16da49bc007082619cc1fc835b00fe0ea402e8efe8c1b0a5400380010cae19543068c3101063bec0c0802101d2210400382a3186219540418001030203a45fd813d1efe092c02e83f9082232dc5308cb490b7020c77d8181004203a4420cb670195) (ReplayFast.packedGroup 6 0x30da0cfc007001e30c41aa8c2b185e309c61c807f034a018461e86d1015a1a843bf871b187a309c0008ba51872092c32b86550a3e143455483c11cc205be2f1826f187d003e003807b064632dc63c8ca1001e067c5eb8f870bda09b45eb86110c1215e40b7832684db00045dc826318ca07ec0308fad0aba1bb20cfcc7900022ee432a8653033e06ec20985070a2e32e4136826318c909b632a86530826141c28483fb00c207ec65a825586b60e94306419f98f201ec1e68cbb080a0184650800117720ab42f186ec801f0c8c0038cb706aa003c0cf800104de2ee20cfcbd71942184430485eb0ae23dec65f400f833e003a121c29b0bb5067e2098c4b034231e4030807b0ca60fec34f86a10d4a1dfc3b7871b0e1e067c12180c51db9090e0008bb90caa194c2838509085232d41d386ec833f0fec20986530bba17442ac83cb1969003e6258cbb095a0d5432b8655001d05f6030824082e302147848276829b1e04351869e801f147c00740ab80ca01da007c50d1551001e003819f001e30e4615807f00c2053433d8c4104f209fc2038c2901562f620a6cc2b00c230e403f819f018e031405c86530bb615641fd814d17ba09ea0a6cc3907f6031406386530bb61564615819f00c2207a009c2691745003e191800e800f001c000817c800f003c03d8013000e09fc13c81ab04d200045e2800117a6101c5d780610299004e000817d00f6004c003827f04f23d4c722826900022f140a6c00117562e6c055c04107ca023e535808e800f001c009867b035632dc6488bd70b4605bc1ea4013802630c45f5867280272fac1e640078002004c33d800706520032003c0130cf6001c0008bb1192231d4608806101c20bb409686b90ebe1b7c1308c6103f608fa009c0070c12184c5f58480800f001c009867a81530ae406540138152004a003c683000e035c14a80010c22182432980ab174a053413681708157104c00380d70002095405582431799095606b8001178a090e1a9814d829a39a2055cf5307f2001c0098f271d6e02aa0b8c2c90aea174a055c4ad08260fe405e80d70cae1c540558151065232d41ad83c907c20f945f18049014a059415e851b03e902ae00083291771001e0038682802700041348bb0800f3d4c20983f91e4e02b4003801302e202aa0bec269174905c61fc8f53015a1a943b786dd082600040b88bb918f232d413689a10abe32fa0b8c2e9000228b41348e5c81570fe47a980ad0d4a1dbc36e80bd052a02a47c48c2a81530ca40074013852a194c164826b133a174a007c001001b09a45dc40078d4e1d7c39c83f9192e30b464d8c47095a14342714001801a02ac00680010caa194c0548087000e060401783df0192103c1a58ef505d2004a003c0a9010e003c0068007000219543298c2b185e05f46168299069609ec174803102e20f7a0bec00f000e30bc61580a9001a04a400680010ca60a84208834b0bae0ba42ee83ce815302a4007800d02fa04a20e6c75f0d6105f60068001001e0cb432a865305420d2c77a82e90026104c28382ff0485004e32a80830002060406d8ca9002605f412a81b118a905f660581a7183d02a6007800d000e000402e8653185630bc0548085053209ec1a581f91e3502a60038c39002600340008653126a30b4150834b05d20f3c05485dd0dc2174c39d85590e2231b461b40138026003c00682910251004e006801301570004329829d1e4901c61a6898c8027003400086550026020c0c0802d1e42003c006812900e20fe432a8013010600040c080db001a32a400786530542176c2eb834b1dea0ba441082430806305460d4071801a004c7b88655010600040c080db005a32a4006805d0ca60d2c77a827b05d205f4410807d015a1a84352877f0ede1b2c35b81cd024a302a009c00f000e30bc61c8c2b07f6001c61c807f1db5003e658800d800e000402e865500e200346188ca10546020c0c0802f001e32dc1ef83dd196a03241fc8411081e0f8442c8bd7197601f40d885b30159003e003800d054630c432a8083000206040748bfb027a01c47bf824b00fe003c63c827d1922168c5eb801317de06c465d84130d55004e2018cb4801f01fc003800d054630c432a8083000206040748bfb027a3dfc33b868f0f021a6400781a318963bac5f183e50119003e0068007054630c432a8083000206040748bfb027a19dc346877f0d66036c02e8126801b01c4003805d0caa004c043800d04fa003c1cb80ab0ce6103c77083db10b60d5c1b083e1195211cc6178c37188233141ca84250e150e5e32a8087000e00043048613072e139c61b43978caa021c00086090c2616541cb840a8b671a84212c77f0e360ea42f084248817001c02e840a8b2b001c02e8ca908173c9c620840b015a1a8435286a90efe1dbc39d871b0e1e1d842ca8ee106ae0d8464c8c328b2b001c620840b185e103c2f68c3d0b8216ca007c4110d550036009800700ba00340558673081e3b8442d835706c232a42398c33186e331401e8b6e801b19540098087000e00040068c37001e31fa006c0130caa021c00086090c260034273cca9072f060401783df081e1202006c291000e01746208c2b1eee102c2738ee106c230cc1d18c510cfe00341204291800e000402e841118923b8401783611d5230cc61b8f27007a0e8c039868d0efe)) (q (ReplayFast.packedGroup 6 0x71409b414b829607b2381c1c70e051c261ac80628e0b1b041c7470385423992363c6c7039d1c06018838c8dfb187c32d46f79016049a362c1270d8a05ca356c6f70d591b7e36f83408df7199c1a546f79de6049a376c6250c3e0c7a375c667068d1b861a183410c761b7e15084ac8dbb18ec25646d98386039c09b46d58352038409346d38cce0a841a446d18a9a0e3a367c72d095d19e633c806e8d973b7c03746c186ca0d8c30e46b9837207d435bc34106860a84359c63b09e612b2358c1190d57136c0cc46a980821a82353c36f089d022e02081fb047e1b6c7b9808a8d4b190c18046a381c204b2350c0791e7d023e03c808e8d3f01847d6469d809602aa34cc1a31d751a5e30f8e6c8d2315ec73f40a78346029a341c1a31f251a0603c89388cff000472e4395877639d2039c05d00e501be02e806e847f018411f427580fa09d20b9c07b02e5022e03c808a80c7018c1ca439b80c60e6a096c05f0259049e02f81268257017c095412580be04921e4c07f0791023603c808c833f054c0cf467d8eee1daa33dc7770e9d19d63bb87488ce71e0c38c46718ede1b52337c77f0d3915463bf85508cdb1c1437d466b8e861d02334c7430e6919463a1872a8c1b1d943ac45fd8eca1d422f1c7650e9515563c385548b831e1c3a945bf8e061cf22dec7030e4116de39d87608b671d7c36745538f02154a2d1c7810e1116563c086d28aaf1db42fe45558ece17f200ac6810029154e33a80148aa319c400a415180ba05422a7c05d0342050c01c815089cf06e461144c99ee23c42263c6530ded0f5e04383d6814b020405244c58c421542173c62505cd0f6604383d887bb021c1ee424f80d2093a13dc08504f509de04282768987194c33744c18ca619aa256c6530cd111ae329866c88d3187c32844658c461192233c6550985118e32a84c48853195426344258caa130209bc067026d028e04080a281430204050440b8c42153a1f2c6210aad0f7e310855287b718842aa43d58c4611aa1e7c62308cd0f2e3118462878f188c234417b810605ea0bcc08302f105fe041817e878b1954264400d877e00321e1c14f14e905960268164872f01a4721433180022f4a194c00117990c9e0008bc8864300045e242ff80022f02157c00117790a8e0008bb4852300045d8427980022eba136c001175509560008ba6849700045d1424180022e7a103c001174907e60008bb8830300045e8414d80ce06dc0a6415194b201ba0a6c153026d036e03381b702a204da056c04900ca3ab203bc5190cb501c60dd851703dd004e283843d098d003e39d8700801b001c03880070e4a09a4174800d000e0a4c329834d068e071c00086551cba2aba006c00d000e0a4c329834d068e071c77e8ed7181a01fc007827904fe09a40008ba51cba2eac5cd80e10082022c0b986970efe1b02007c0070526194c1a6834701723bf476b8c0d04d200045d78bb10b46003c5e9400d800e3b5c0008012800f001c006807700022f1412c8c8304c631ac0fd8cb71952306c02f82ed047e1b643bf86eb054e329a03bc0830caa0534032825904de098c05681b501a6058c0c0801b00ed02b6654816f00fe05b432980ad054631e46258cbf18ca068c0fd80db1d52031406381c119760ffc7d685590aba176c5eb40db83f601fc0b6824b01b603a45fd804503f23eb412083c3048907e62af8cb4815b0d54654816f0c2a1824180807f02da092c51683c5078e0f040fc81af040e02b462282ed1d9a3d0a056c1af195205bc12a8f790159095675e8be118c601040474207995205bc0fc80830caa060406d80e9040e31146218bf305da07ec022823f048b005433e86e0840f1954041818101d206bc654816f015b3af40b78c7717f2318c78e81fb1dc602b20fccca91816304c0d28ebc829b01fc0b6824b1952020c00086150c122ee45da8ba3029a017c0d7835503f2081c1808ebd078a28b20a6c07f036a3bec0c18eeb195200045d18b9b173e017c0d7803f0116053434c41f980020c845d840ad81ba04ec092400d84ae001c65480010c2a182418080ad001a06d4775816d049632a40fc41ff805e006c1c741f986a609a451680010cae2ebc5e28ba305da0f041f98a28815b0004006800719521854304830104d202b20b7c05f00c2303a056c16d049632a404180010caa194c5d78bc5174e2e8c030807f034a0bb40078bd3080e168c5d8827904fe0a3c13d8bab173600b4020808f1d520f040e08a5d0cbe2f32007c07f00c2000414a83fb015a1a943b786dd001e09140fc81ff04f62ec2007c2950002194c2ac85d30bce2f442af8bc0800f0004003800f04b22e92007c0070002003c194816e833f01a40db82fb026d05be003827d000209645d8400f84b22ee2003c007001e30c461c8c2f00fe067c0b783fb04aa31042f685e1188230ac0308001174a1844304865304c609bc6148571187e07ec2ae8b8f06623eb212acc2b0caa194c0dd84130a0e145c61d850907f600045d2806104c630a40fd8255186d05be0078c3900fe001c6158c310ce630bc0308c3d12ba1a843bf86eb00022e940b782ae833f003c6158061187201fc0038c31185e309c0d2819f04da31042038ebc84db30c4615826d080630da136c1a500c201fc05686a50ede1c3c13681a500c20ab2136c4130ca617742e885590796) (ReplayFast.packedGroup 6 0x1f0252dca4b066e2a1a52aca55066e2a8a411c6b30b5a13cc52d8823185e2f9c5384c5989aa0d0406581eb0a3d31560cc876501d23a9a628c41106d20f62627c4f30e6d312e46d8c3095931834399482394b61c3c35982a10b5a208c5648825146e173419f80cb159e16941e083bf152a25ac26a809707e5296e35985ad0e1e296c19b8ab10e9e312c5674a5b8d6616b452d874f14e2312e1df85a4988f1dcc3a3853e988b1714621c639095930fe3158646987b10d4321861c98770dcc619c5290a7d30c626b851e985f18f419b846a985310f42404c2786e2163429f4c2583722dba611c6290c8d307e242858b18370dcc25a4c198332065c02780a48fa3131420580590fa130563218476872314a41c885a498270b6408282e6982316bc29585a4981f027c1444c0d854a1792605c081010a08d4145473b8e7601ca263c639098d118e043808309a2118a604c4d517e1155e2ab8c078ca2113a600c4dd07e52ffe2d6866297d7132c5f54bfb97be0c3c3e24bf9810202141444bf784560a125fac081010a0b0c1444be98102020c5f445c389a6126442d45b78b8616dc2ef4bf3865e39425f8c08701020fca5f7c5290a812fae043808309da118a5f4c4d703ce06625f3c3c10b49114621684508d630204013801901061ac40ca4be38102021414547bb8172009c09b83170f752f7e042808117bd2f860438083087a13f41e24bdf857a0a225eec22705151df60f48bd48d130bcc344877c97ab13cc28e47bb97aa1eea5edc08701062f6621e842897ab009c05c8bd5026d2f5e040808309ae07840cc4bd58102020c0a9814f03292f4e02980a497a304c45e6c43508f90826104820b0c39154603081fb0aa1101e203835b0ac60e6a5e4c3d91d92133c4304bc580fe10143374bc183663d82285c50b09c918be3178662977b035c0dc80ca9773035c0dd80ca976b06e4149835106812ec61a9834f1c192ebe2c68589163d2eae2c185870afe2c5a3c2c7850ee12e9e2c48545174b395c3244ba380ce11fa5cfc4d709321e1e21a8786973718b43234b8f903e169a5b8c5e50d0a1de234dc055023119e633c869a96df021414c80ca81e703cc75384fd06852db61a7834096d300e40374b6780be3bc2557c5330c82187253ac2c1012e0a22095c1a31e7204aa539c1bf05320d02535c32f1d39298626e809f03392976149834a930f392c330487183d2134c291486f8a4e15023c7c5110cd61e3a436c4d30cb521a626983ca90c310f4233411d81d205e208bc11d0036045a42ac5b10cc5213e32a881b89a2196a259c4b310de0c6440d43918a7e19d43ab43898712007c1c8484787da0e4241cc6110cb520a602983ed0fa30d841c547af8c320f6a336c4e10a2119a6266843708c912ce2598773130d12ce25988690eaa20a225ac2810e8e14fc2fb844e89671ebc4c387730dca12cc430866d0cd2211c25a85fb8c42196a25ac07b00fe195425a8855070217ea3dfc437078d19a64c387730dca12cc430866d0ce618843d7807f00f20fa41b584b50cb517e611a82e6896b01ec03f86130caa0f1c33444b3930e1dcc37287af0966213c25a85f9108e0dbc41c45f9896a0dac03f89870ee61b9403d87af0966213c3c08855099e1f443df85a9813e0fda25ac07f130e1dcc37287af0966213c2438755050201f4436844e896716a4438807b00fe12d42598855099a0f1c1c085f894b30e041e34987907216a44388629130e2184248864a945b190c2404997886a0f3a4c3c5a910e218a441c864b0f5e120c245884f09a6216e21a84648fe70e041ed47af8f7e1fcc42d885501f2043c083884f0f5e123c4cb485b930e2184265865510b52686312865a933b120c28d4987930e213c3df810f0fe5266629880328967138425944b580f601fc21584370969265e03d807f0f0210b47488730930f03e424385a910e218a44c3807f00fa0a043aa845110db17dc2d5886c930f1dcc325495d821a0f1a49ec5310a5e00ca49cc487089e0dac1fb4873886e10922d4c8730b52218426b87be858b0ad416244b5896a215249bc5cb0b92236c28f49358b96032a46dc1e503ae032a453c10f05cd216608484648ebb0a842ea475b86d60fc239bc4990a3519b603d807f0996134c334c8550bf71e0442745a98ca6216c31d807b00fe01f42d4875d0eb619b4334873710aa12cc25a84df0bf611ac196832a8e6f133c2fcc859108d16a6436863b00f601fc03e85a90b5616b42fc84ad0982137c19688a710aa12cc39b866d0655229e26887be90e7194c42dc65b0c4a1fca42cc41b1071210616185ec905321b4410c07f00fa202a40fc6010ead202e29485aa8f0f043c232478385a60cbc1954781885a12d23bfc2991f051dde04080cf01951dbe26784288edb014c05141f78ada3b241b081f68ed7266403947678ece346c0d98d228ecf06bc0d88d5c8ecb135c0ce47618092028a27dc4fb087a10923afc1bd01de05e23acc0f302f11d4e0a781368ea306bc17681248e9f10f426584e908490916122817c8e9714dc30e474989b21d0e311865a8e83136c32d473d89aa0fc239dceab02f91ce6360838a8323064432d473589e6146a395c4350795052e0c6814a8e4b19f439884ae8e431724256471983f63bbc755823e8e2b1a341ff866e8e23019c0e180ca8e1f18ec279846a8e17))) (q (q (ReplayFast.packedGroup 6 0x1dc432387b28ae718fc5e6442f8aee182c2b9434989b2216a0c7c0bf01623242079c025002e1b42053c50f07660eec217883500ce029c09c834901e631cc6498dc702823792079cc79106a02fc05881ef031e17ec3a180f288e338643778dd48693029c09c850f077610bc41a806708da105c238813d06923732238c42f0a1e029c03383bb08da105c09c88351b5e0d261a484a888db050c0a08d94882f019c6db813d1b390d263118c79017e02c43a081ee81e7009400b84a9071e38a2053c50f07660eec217841700ce009400b83490b6e0c44079838f014d0c46061806700ca127421a8c6d02d619a473840f381e60ecc1dd8067014f38a438b8dc702ce00e406e80a71bc903ce1de83bb00ce03cc6e78e351b66059c01c80dd014e37b2079c53918f201a4033854d10a2059c0798dbf1bba368c01c80dd014f1b2c05340f38a9a151c29c8067001636543ca8dbc80171884079800b0d1a3bbc5b48da08017016c7798127001619ba079c167017e008401181af0352068c6ef8ddb1ba237ac238846d0e32187417480f306220b7a428c0691c0e36bc6fc8795807207ec777868f0b2a08522dbc3b3077a0eec21784170836108441a87b30f4619343b987710ef61d1c725866b0a221e543d5885110ae12a42db8e2890af10d426c8a5890a338d4716838109511ed62c8863f14e11e563d88c750f5a1e542d685c50f6a212e31486608f2b01a431f85790a4a14fa1a4c50f07660ef41dd842f082e108441a83490f661ec432687730ee21dec1408e4b0cd614443c880f900d2019c02d84570f4a1e5422f8e2b1b8e38b470188491c323a5c64787b490930bb4095479580d2019c6e68e07191a2f343da86270c86320c3324349804a005c0b0815b1c6a38a46f485b706920e3a2dbc0671b9a15346fc8eef0d1a3bcc053800b0d310d260348e0700ce373406080bf191a2f343218c83062e0d2470f450f885e106c41a80650b6e120c24884850926143c42588530f6634e426c815b10b516de63c841b085e01946b98795082e35c42db813902c2059c6858d3900ca019c68f81a30f3303745b3479580ca2efc03f807b0f2a35bc69584bf191116de217806500d2352c0338d1f082e02fc05885b71a7207bc0fa834f1ab206bc17686ef1a5606140c18cf91a1601e406e85ba8b6f019421780671a3e068c41a8d710952105c2db8d0b01ba04ec62c45b780ca35c45df8c7918c110be20b8421106a0e941d383a9073a16dc43a864d0ee61dc43bd82811c9619ac424885108ae113c28885f5086210bc21688570f3204ec64c47998f3201a4033806500b6348c68c84fd10ee199433081a518d132663cc8c9583462d9a424c4210b6e106c64a8848992f0d3c0fa4c9589b231963118c948d8b168413285591a8a07ec34f45b7873a0ea41d383a5082e106c63c8835018602fc0348065004a005c2db8c65179e35f463d8d511ad6325c1c584a902721b1428385e91912199c69786ef1abd325e03283a7074a0ea46be839d1ad6116c5e78c9598f2196a362c3a70752019441a83a51afa0e746b58c931a2631ec5e78c6518f202fc05886c518ee059c0f787410951324e0b0845f09511b160d184ab01ba1b140938d2f0d6a12fc4718c951af132460b381f498b71cbc32645b7873a0ea420b841b084220d406180bf00ca008462d8d691922325c2838c930cba01940338d1d00d2352402d807b03521bbc6ab86671ada158c2db4c9780ca2eec63c8c84992301941ce8067075234741d28d67095239ac09c81611a6e1c5c0d180dd024e1ad44718c9109561b1469484bf1aca32561ad83c8992301940338d1d034602fc0108c9119273a9c6944c9180f63b9a644c0bf004239640bd4c5b804a005c62d859b071d316e1d28c7918b631b46468c88991f199c13585ec991b18ec5e64c898c4631e406180bf0a0e3216266865a9907016c1768793025531e606180bf00ca194c32a85070651316e22d874298b32d9c24e8790906b20d43278319106a316424d880f017e02c409c81f50042005c63c8c7718f604ec62d8c7f80ca344c1d38d0a98f7019c0328d25074e347a63cc067077a0ea46e781411bd931de0328d41074e34e262cc31d18b131d6293853e98d7133c4d047178e2e0ea41d98da88e2f0194091cd0b073a3422090c12302421c5a632c06518ca38e41de8d7298cb0ea41d38d7e906b0c7441a8c6b06323192636c0651af60ea47194c65817e02c40fa8065004a005c31b84690b3e16746368c731ae20e746b38c65071d31ce03383a91b9a05046f44c6d8f5210843d84c6b8632203a41ac31d0c6e20d2632c6371799318e0348065074a0eec6a5483598c62f3441a4c638f521e845e684850f492f360338bcc906b318c24684891069318e42684931059318622e865a98b70c5408c4c5986321e7a5f3c65b09b613741c54a7180d214b42ba4a5b83f605f252ac4db0795294633385da92070fb41b083d6904718f426044bd897a3a9a351c1a90d45203621f83690c391f060c4811c89f7133c1e984fa8d8b06a4070813b0d891a9e387862d0d4e135c481833712251a9e3e084f30d661c3c329862b0c5a1a9c40689a1138520361508c2f067629b440685cd18b11a9e387862d0d4e294419b8a948d4f18b43878c4f14aa18ac2fa85f310461d5c3938a5b09161a9a3e0c82517d2) (ReplayFast.packedGroup 6 0x48401b414980ce01940d381b11a2d00de005803708121bfc03283a9074e344c0a4838109ca14242868e6b19fd139603285bd0a9a34040338cfd03620f8402d84e5052f0a5c21345bd80f201fc67983ed1a19139603280691a0607ec0338cfd0362016c56a85bf09ca1a7c32e85dd0186030403285590b6a176468a41498dfe009400b838f08b601941208742806f144c37f800b00ca0bfc0a48d0b077a36cc01b85090a1a36741aec3111cd500de0328d0b077a36cc32780671b2a06c41ff80691b46016c0128017006e21447b08ad50ce22e242de835d071a0f8421385dd0b421564132817d03f636821aec5390a9a368401d821783f6085a01bc0651a160ef46d983ff00ce3654012801710c636740a08037071a0d742a687970d32368201bc0671b2a019468581410362137c02d83e1099e00dc6c183ed1b5a10945e284370d1a03cc7778da0806f019c6ca80651a1606c41ff805b006e023a431c4ab00ce36540d883ff00b6218c56a85bf09c521d60fd823e90c702c400b807900fe01ec6c18dad1b3206141f680a290a3030c03c807f1b06240c6d6414980ca0bfc37f8025002e0522343c6870c99212603386170c161202090c16102411ec6289865a8dff002c26f8ba2800719bc5b3868d000601ba341c065178e0c9c32d456580ca1a0a1c9c0c3018200947708ef5000d00461d98cc2801715941d4800b00220e4c2b283bb0002333c1d986ff1c511a063218bd08cf301a46f78d87007619e434046d1835e39ca2b2c3930022002c03285650f6235c41d78d6300ca1b445df865a8f6301942b283a5178e0e746b386ff8da2196a369c7850dcd1b46012801708c21b2e26a838a8d8b18d4234456580ce184c304847c8a27009400b86230c420e3a090c45f02410e4e1c9800b00ca009400b86c50a260ca41ce81610aca35a2289c00b00220e4c3628513073a05840618025002e1b4c22f838b02423b8436880071e1a1b2a369c6d300ca0abc32d46d38042005c312862302311b46061806900ca0094770800d801a0c82365c06505462ecc32d46c5872601940088d730a261afe5df868385fe196a1c9c3b30016058400580110726144c24c80010042005c4d081188aef0ea46f2439380020ea41c9456588be04841c54393804a005c715814988be0e2c0b08120828f188472c401180220ea4365883510ca1a0c42f85870aca120c31586470ef61afc008800b192605843d4814702920e740d1883510ca217c2c3862b0c8e1dc472583930f2e019402d85771ad2158c6b683990dfe1b1433088668d8b068c32e86671aae0bb419a46838aca20d40058c930d96002c00885650d0615ec1d48483106a21943cb806700ca05843d486d10aee34741fe85970c9a1dec35f81490346164c36246d1873a0042341c3a9106a21940328c930da615ce1ce8d6a8acb00441d486830d9620d443280650aca15cc42f85870f6235f22b2c68300221b2c03480650af61ec46a785650ae6217a2b2c83510ca15942b18647191a1dc44c388668d070044365883510ca0194426848b0da21a0c3dac39d1acd1a0e365883510ca213424580650da20dac34886828da31b2c41a8865109a122c00883a3075a2134341c6d10c990046365883510ca002c03280110d06213424587b5108710646b847b5906a0584254468380161a0c22e8c648bc3019443286d31aea120c2cd88630c9a1de42fe826504d6164c1ed8d5510be14942f0862b0acd1b4e2c3858d0b1e217c42e87b510c51a0e03286830f6235c2341c0110f6210661d98e2882b7136439540118d9620d44328797001602fc03380650022106422f83810e3221742c687b11c6a35c47198dcd04ca1bec1358e1302b637a463981a30d061a643d48e7305d2100418b8e1f0da638da0adc0bf0162056c0f7818d0d52363220cc83510ca00443cb8c7900ce01940128017109a0e3c2458c931ae2373417782650df6166c43184190d3237a40ad81208f631b2c41a88650016125c3d481090f790046012801710860e343d88025002e0e2c22f838d108601946b8801105dd1ec6032801107291c660348c631c0d1bee1dd8df885df0eec1de8e348023107437d400b85de00440328d0b077a36cc1dd8daf0c9e1c5c5fe8241001612a4188c45b0cb5002e365801100ca342c1dd82ef062204e40328d0b077a36cc1dd8daf0e2e019c6ca80691b460904012801701e60e3c2a3800b08321bee2cd886285df00440328d0b077636bc5fe8db104820bba368c77306bf0a0422b435d80ca342c1de8db3077636bc38b8025002e0e2c1c684a70f4610742cd87b085d71364095c435078d00461d48065002220d424f86d0802331fc36580651a220bac1ae88650f2e04e40348d0300ce33f406080bf00b615ec1fe83a50622343c7358cff0346212409580111a0e0ba437d8d1486bb019c0328719094205aa175c3a500ca2e741208d0f05d60bbe289865a85d7019402d879718fe0ff417585df0de609ac1538d0485d7019c0328cfd017e02c40d781a31a0e325c67f40118ac63d847aa839b00220d7c1ae85bb05de0bac32387958aaa1dc238cc5170da30e9468746cb8a12029a2dbc52d098915de03480651a9e324c6a445618c2e182c23e41218042005c08c811501cb189472c40e380b63ad42ef869f0aa63b4c2b2856101c6039411f85550242)) (q (ReplayFast.packedGroup 6 0x294203cc1fb048900fe09380fb004a005c01f849d071500fe09383ed01f604940b38065007e01e467a807109421e5a01fc12707da0fac1f080fb024a059c007800101f202fc0328021030e33d41fe803f036206a469f8d27097e06740bd403f807e016c0474187827200040b9c0dd001e0ff464a41618c0a17fc240412b84ca34c2093c12501f6059c35c81a30272000403881cf0346037437b40fb81f604961d4800e81f7003c1d2812501f6019400080f900ce05ac69e800f073a01c46b387a90292148a07dc065001e0e746b380fb001e000406e812500ca0ff409380bf016207cc0958b67017e019400080dd024a003c1fe8127016207cc5e38327035234b40c3865a825701e403d8cfb030a34b2093c06900ca353c02d834f1ab60bb40d78f310f220c243c9412580ca003c3da8065000204ec69e8139178e0c9c05f80b1004a005c07d8be703dd03ee0a4868281bf0fac32d40778292196a037c025002e0fbc0b0403981ba049a007c06f025600040078039004a005c03b813d01ba0bbc38c86770d1e1abc2ca82650df607ec14b838f0a72085203bc06707763732037c12b0a26000400780fb03a6019417f806702ce0904132806f027a37046de81251b861aa46c2807702e6061406f8db482e7019c03282ff0a26059c02d8077030a05cc6da86c9049201ec0d586f31dd20e6203bc0bf016201dc0f7417380ce030c02d81851b6a01ec0d581730956240c7cc8dca824b019417f8513069e085a037c00f000203ec0e9812b0482193c0b384830072019c037868d1de60cd41548dc101ba1d445d88e0d031e103428b82e91c2a06c409243358482099401c806900ce36fc06e806700d236fc0b3879100b601bc3468ef3066a37f40d7866f082a0fec3d1867907da381219ac06700d236fc1a7840d031e0ba428b812503623822154c7b30af600e433b868d0d1e1a5477985950de6099419a82e90c5a191c3bc85fd081a106478a81fb02fa0aa42b38527042910660338dbd1be203743a8440d818202fc5b643358f3a0c1c3cf424182ce090409e8791066a0d3c0c78517077a04f4034805b1c1638e433b81b10e290cd61208069077a382c3688e208483019c1de8dce8257003c20b80fb001e000407c80bf016209040b383351cd607bc26d812a866b003c07d824100220cd20e9c40d04d6074a20bc3b3077a38b2206c26b05de0d4c0c783358a321592120c3bb0831085e03b818e83a7144c66b83b7198503ee00081d3001e019c6db80dd01f2105c0348ddd0cee1a3c2ca86af007203ec22380691bba009400b83b3077a15dc6f680f3071e376c29c821683a70004007806900ce050c12081a31b7e01c433b86930b66074a120c00f0002050c01c807104810a5e22380fa80e314240384151834605420b0c45b0715029e03887bc801f0194000800f1a72029c284806500ce347c0d180dd027604b60938f370d9a073a053c06500ce347c000800f1a72068c06e813b024e3cdc36681cf00e31434053400f80ca05846b880671a3e037414b818f00ca019c68f834f1ab206bc0348d4b05da04b435d800f066a1974038840d0b761bbc03c8d2b030a33e2206c065177e0bfc06180bf07fe0fec6b98d6f0a0e12e432d429780ca05846b8807109ae0a5a038c16700d201946a580671a3e02fc058802100e207b46b9834f1ab20ffc37781791a55058603280bf0162009400b8161088e1214226848b1ac60e2c2068459052e13540f981ef06362192206c161088e009400b8065089a358c1c584dd052f019435f416180ca019c68f813f01f20a5c0b08cf9177e0bfc0588017081a028c32d806507de0ebc6b1445980ca019c68f813f090603e40b5879a881b01940338d1f027e058467c848301f210340b587a509b6216a206c065177e0bfc0c8416180ca019c68f80dd081a34ac0d486ad02c1103605f80211d4d0a5e24180670cd211fc2748835109a12444294161807e03ea0a4c025002e134c36540378816002e30b83c6800300dc00086990e2e11c437f800b09be019c032805b02c2193c27284a90292116435c84810c7e18ec36387671aee358c206850d0f2e217c43385e10b6a21741b882968ecf00dc00087170d321bfc0b0864f0016137c033847109521164240863f0c761b1c27286b900d201941ce850d1a9235b42b1885e8d8f030c06085da8d73019434fcd37073a34e234cc0650bb2358c1d88d748bb30e9c2b944e58016137c033800100ca00dc38b86ff02c202fc23880b103ea0d3c3b381ef031a0d4c13284e508121a642ec839d19ed1a661ce8d528bb301e402d8ebc89cb01946aa8cf90d52351a238c001006e1bfc00585d908e2139432d45d98042005c26984d70e2e058408a45bd80ce01941ce8d1c89cb137c0338f6888e3019401080170c4a188c5ce8161023100061d9800084831b1c03740018752000401b86ff001636a466183bd08e2090403b8de489c70d3c35c424187fe36a40b080671b8e0504120447187fe05840338dc708e215dc28681410f5111c60348e0300ce371c05f80b103ea07bc1a7818308e1114e2bd85870b1a1eb43d5852d081510c63bc864c848306c42418509093e12643d987a50c9a1dcc1408453086210b40d3c12709c616fc35e4037802e009401b86ff00ca0e2c22f82410243116c3d840378016137c0338f690dfe) (ReplayFast.packedGroup 6 0xd842ec485f86ea12d22b7c5ff0c0615ba42ec4d50a35214e1f284c5070a2662428ca670be121362cd85f0907f3a842f8469789461a5a41ac43d18291eae29686410f5520b616485ec81530b2c054480f8b1a30ea3e6cf2312ad1f2e31a84ac8f7b16b42f641e983d214723dac59b0bd11ece2bd8bff0bd119c633882108f630e2c1ed47ad80a2028a3d5c24d0ae91ea615f87948f4f16344d947a588ee120409884a8897b12d425e47a386d214da3cfc12505191e761b483610b36102a3cdc52d0b2213123ccc2bf0be11e5e20885da8f2b08ac14347938ca618ec30e47918c7e15e23c6c5890b1a275a3c5c5890b1a249a39fc5110e7e191a3bec12d13651d9e26c838312b91d863ab867518651d4e000883e8ea300044074719818e04da38bc02d005e09ec0648ec88e2b079c20346c9818a031c364465f837e0d1a198c3290662197c0fc46ff805e007c08c46fb885a027c36bc4870dae193237bc43f00651bbe15f828c8daf13743b9828112711b361b580c08d9718fc23b400f8a5618ac00746c984f600c476441f38c5607cc608450b8a161e2a363c48709162c2a35fc583187d1aee243848b16191ae630b860b08ed1abe2c786468d5b16d42c18e4c8d33280c21089d48d2b1dcc32446938ee6193222dc2bd08b51a465ae85b516ad1a2e2d885b9163d1a0e2d885b916b11a062d885b9142d19e6220861c8293120423b812f095104b609681488cef0cb43694663888204cc51645e1896a1dca2ecc059071d099e13385f08ba710442f645d19d3e115a2dec2c1051916ee06281f48b0b16bc5ad45658f0a192a2b1c2bd051905ce0b98b248aa3164c26245138b623932287c60d0f1a198a286c23707b5142e30086e689cb0e141fb44bf8b36131225ec773184512e62428487163111c63b9864688b708ac1464459800220b2229c63508d511362d88bf2883318a431689b0882b00043ee440d890a121c4ec440789ae31521f5c63114d50e662088bc8802f15fc00b4395804617ea1c9c06117810d761ff850a86931274340408d80820232177c62318790a4e2bf8bae828b0a4c5de40c389421df2060c4dd0b51009603d807f187230dc03e8c2d04fa30ac6248c410c22182417740238046030413d8021017e3aa4793806700ca092c10380e105fe009432a80c31d920c8420186530352001c0a2834a81eb070407a43358ada0f6421b8361078d0c46209829b01950bbe2b1857909650aa61968f8c852f0af41aa424983ce30c2122c2bd1f19090619b8822842f18ec260421586920e320f9c81f0c95074e30c8574839f104c0e386670a0d073631d843d09fa11da0d5c4fd10c1069e43f887d091622020c7c58b0b0a163c5c041878752105a0c2c173164616bc59441738b6a16c458e414b9186160c45f412d825a1a420a4c12d072a35f2096c3a905dd04ae2be858b0b122c82093cb1917562c4a07ac0f5097904960668760824310dc23340fb83820472079c5350065029e0db80cf029501de0778c5e80e3135c32d406f81ce0bd43a9403f8ba203242e940178c56149c6238648801f1e543244001801e00fc00083a900ce01941d28d208003019c032803f0496003c03b800107522e8468b807106ba31ea000c00f0752072c03b803f001e000407c8025002e01bc07980710716029c22d819c81e7000403781cb00ee03e405380e389ba0672037c065007e019c5d0800f00e201bc125865a80ef019c01f80650496003c038851300ed01c61d485bc807f003c1d4803e808b13641e3403f8002003c07d803f008a038c09d80f300ce1ae428b81610002003c07d803f008a038c09d80f30d721464038865a81fb061405140f381f202fc05880f3095210d41e384db03de1ae2071c045007e03ec007800101c603f407984a881fb03e421a83c709b61e6a079c0650c9e1762071c03f01f6038c24f87b281c700fc022845301f6120c00080dd001e03e42e187a50c9a1dcc140839d07fa01e428480650f4e13a46b481b1034d037e310808f89aa39e203cc42d089d01c6032839304a901a6304865a80b71a2c3304045807e0004022813b0f2205ca022c00f075200fc07d800101ba03e4032807100f2023c63b8cf50c9e12a422380df07c20fb442b8d3b00fe0d6c095800f075201940348d3301f631dc32783a707fa00fc241800101ba01140fd855100b6038c38d85dd0362143c21340df80ca01a46998025002e0e3429c854d1a6201140fd82150dae073407e408f8a2602fc0588025002e0e4c0f7808f06220e2a047c3930a26396203cc07902920e4c3d840798a26052403282550cb5016e03280691a66016c2d0855904ca01e46984071801e00fc07d800101f201c406f85c308b6144c04783930cb5023e22d83a9011e02241f940df804a030c77080fb001e00fc0908070811f005c012838d011231dc2a6826b051a1f3420d87ca80e3144c1d48025018602240388ee1002e037c1c54071804a005c1c580bf016201c473184dd095207bc3278c7680e3009400b83f3071500fe007800101f6049401f83fd00d201940388d4d00fe019403481671a66068c09c879880e3003c00080fb024a049c01f81670272037424e808f034601c4096408f87fa037406180c100ca016c69d8c7700fe0d6c0798d31008a07ec00a8b670e2606c40d78407073634fc69a8d430ab2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc0b381b50a62087c12382db041906d6165859b0efa2f4c12884db036a0e1c1bf8621103a040c1028d2700e2008c77e8006903b166c164877d036a094426d862100e2195449c898c8efb097c1f241b582ce0b2c16482510b360e1c0da810908be02ac3be481184ae0c020dac38705960b2426d830b0369059e12f81668fa320742c38810836b0294615819d036a07d20b3c2cb059209442cd83e5098a2f4c30b831f0212059a128c84d04a2166c164840b0c2218840388cdc84a3166c12885f08a97079c3b2425194ae166c3108d350a96098412887d1001a01c269aca570b361884262861100e120e6310883909891906320857494af166c7518cdc91a3234452b4bff870e2ffa699c4db174a04245d54d318a62088c26245bb816a16ea697c1b51d4d1a6e0ce819901d21a6a696c05702311ec629887b0825f04bc07b4c418c86310267dccfb0bd90ad6145828d056a09ea695c4e910c134a678682a29a430dfc21c83c68cf318fc33c4d05837234140fa4b9d815e02e45ce4999810e34823ddc10703ba06720a4c6170c1614c43d284810f7605223cec79d13323b22668c17719a109de14782769a4f1e741ec4d25865a3942691c1bd01de04da687c1bf1d4d1e8668787a08047008c0cc819d010634540748ce100ae001c690c3610065346e1ee852f06c20f6a3d8c01d00621ec2687cd1b1b3e343c0a08d969a3b0b0c1464d1b9a3634840a18db89a3704ec09e8d3c8a9f379c6b38dab0a9e375a68cc2c3050e0d5468bc29904f53456018802d0caa3a9c77680c71a273b8400343d786ce0f5a468c8d10922341a688cc3708ed343615085da9093120c23f41498c16185c0a48205109200ca685cc37085105d60ba84669a13174c2b64d07947e290c2438a4c8d1318a43448e949a0b02d405983469a07190c33c4d01898a1864297853105ce04040194cff85ae0b640194bff86fe2ffa67bc2db19ed33f617a861c99f702d405b85da99bf10f466f4cf989ea147a3d2c6430f4933de16e803299eb17ac62ccea5000d22ee45d88b9092a2baa45dc48f090e22ea325c6290c95016e314805a80070184001444f8bea113a5ffc10f17cd2d461978a3891972ffc4658c5916a126360038efd131a065a5f3cc1305ce0b5c0194b538c86110416e861c965f136c723803302061192588cb2f16222d4a352c1cf0a0e07143524b63813e300252bcbe714ad12165298a89154a121455d4a5394a6122c2438a7e965f2cbc5b1848516f92c462458487162133ce0f0852099e304d451640eb81d603b430e4ced816e031c0fa416789b611940b3819c99d306e41a34ce389ba0fd266fc4d1084906560fa819499bb26ec4d9841b1369335646d80cb0126101a668c44508cd333627a81350901332619789a2998b27a420d89d6998308ac145450b8a16212a1e8c3d11cc532fe1f983d183ee0f447374ca5892e272a443cca50916123c4434ca592e6125c4444027804e329265dc63f0ae132e668e83a91b8d1c2e23e870b08ed32de2948c2694ef18a43168a76996b09cc1df85aa992332445114cb18a521692657c58117191ece53786468f1318a43b987890f66191a656c62d120532ae2d88b711845327e1ba8c9e994f13cc6224ca5803204645d24ca183c2138a64fc37315c9326e1ba8c9a993b13dc2614c9b86e62b6a49bc4d7126e12b264cc4db08c91c666238718992f12544494c918b162762647c63f0c3a03ce29980f286f70dec1e34c8d8b5a12b22b2c6290ac910c62188540991308741168032990717142f444318bc610c263fc50309591d863b08c6898f331e43264c7b8c8e31e672b8bee8d9f1b3c3a2409b8136038a63bc16d032d31ce24d885a8f1f1e3c3324c63805a318a636c20f05cd150e1b585428a1f143c634c5290b4d2b2656485a498cb03e422b487d86ea21f2631c1970332013c08c464b9c9e192a62cc49315e931561df8c108f9716b426f87ca8e671cc439986010c1a19242f985a698930a6c10b4c47881e15b2620c43f0c391d6e1df875a987f042c11c82e6987b014c0cd4c3b8782304261cc41d161519862d886310cc130de20783d887bf14b41ef4c2d86de01e2615c1970336033c0524c15803a00c41c542318b3608c41f24bff97fe232a603c4870916123c45d4b8f971e1922272c4dd013613925ffc489091a2c3a5a9cb5309222bda5f3ca63090a29325e8c5b11ca1294e5298a9a881b10344ec8a07090a27d2206cbd1081a12444e54bd1939e122c4f64a53892229ea468ca530916290a465c8d1118612144654a6f8c5218b43158a6e979b14c410f83da979312444494bc5883e10844e44bc18a5616bc2d34b2389b62c8a424c0bf0a0e21225dec25f06a92ec60dc819693a7163c4e94baf943a163c4ea4bab815e02e40fa86b0974b020c040819a974714c41064b9d83ea066238cc56d0e3212025c0c1970336033c0fa4b6d8b3a1b125b4c36107b12d9e2d8884a96bb107c20d8b2496b72dc43734b23886a126c1e54b0d86c20f7256ac137090129c63208a6b8a6a187201bc109006d1cae241872a8e5f1cbc3254a679cae191a52cc531043e1312528c52d0b22102a4d8c63f0c39266620885ee930f016402a83c692bb165c2f749398f3a0f72481cba5186521fe2d686b290fb30cc43bcc070e99219e26e8e9a90cb0dd41b98ae090c7) (ReplayFast.packedGroup 6 0x15ce1d48572847708ec3588bfb0af6320c3e4423b84760c4c3e386b10d2e191400987b911b91f263e886968f8f1a5c3e3858d0f9e1f223eac10f0fa91f3e6a186b08f8f1fbc5ee87ce8d631f1c3588cc10d2e163c3e447d589b62e923e3c7c70d2e16342c7886a8f8f1a5c41e8589106d1ee615f8bf68d631fec60587d484771f1c11d86b10f721f1e5ee830f0f8d2f76040808517b93506117879a8d57020404186aa904b13641c080208477209411d8d409a8b135c73c4d418d2e1fec2c787e08477209405c80af047607d45fa87c484772fec412823b1a822b245f187c6959300640148ac8847735044128019005235145fc823a9a8b2fec0408085050a1f1a6a0cbfb017202bc0f684d70c4239e431080b9015e07b426b80bd017600ac1a38d130cb520965fd88251a861f1a412cbfb1a821a5c40c8589104935065fd8c0b0f8d2b2615f823a8fff0f0456484ae8d2f1a5c18a8d410d2f1a5c3ff4d43857e2fe234bc57b0d2e1ee4358857b063202e4057845903e9105e2bd83ad082d1eae2bd87aa998302040428cc097ef02040428bf6880702ec05c8bfb0681074e30781d2873710d424c847c86b70d6c201839a9a830c3c41345f7887a0f1216fc031005e0b7a2a1c42b0bee150c5dc4d3f849a0afc2cb8271061634f6056828c801713641c0800b0fe529ae329863914d5299e5338c328663163461b429b813e0b0c6078e5902e23c2c06280c90536141c3b7826f066129860ef810914c114361c3850c9a770a2c06880a29a73089c14346dd89fa1b7269bc375186534d62468bce9a570efc6584ca58752319a4fac5790b4112361d48cd682a7054c4fa848d0c4a122c247889293eb054c30f86230c4a225c65289f4811731bc5f6808b190d14760f3851c9a4f3b4429f41539a4e120c2ff860502a611f2693c4830cb2187c31186250a461032692c265179d1c1e781870680c70ff40314d038a061c8267cc0c71ccd123630f8625114212344ec4ce3857217a25c7c52b0b5e160c5c74c1187c6304266ec8ad061e22623a0c2a50a8112ee311874086cf0d9c25d8ec881f703ec2124cd1896a11c2380c01d0e01324e11584c4990b13641c083ca81df03bc0194c6b8b8a16442f442b988260ae225ec63b0a0a11aa1ebc36f0b1a12f20d6c43d07ad06a60d481a1035a36ea425c6230caa3212066c4e11095012602480cc989f344c1b080068d9f10b429483750a7e0f043674c37901e122c5334c2b8b86134c24c8c0d80ae0f2a2d3c5b10b4d2f4e20985d684231b6c2ca82109773136c1e34b9d959a0cbc5194b81853609ea5adc27708d51bc61b8853e8baf0a842eb45b38b661bc25a7c62310d9297e0bc8989803600bc1c641b7970206dc0cb4983809604624c0c0d303e9222e1b08c368aa314b42a845338a6615d2444c9811116121c444488d93062624244888c93031254247898094b316d42c18bf294af0cbc52f477d8366178e1ff8ebc8a8314a42f1860d0efa1502528c5b11a4a0d541528b5a93370b0c1aa498d8caa31aa49cce6f08ed24d602c899890b313f466f485180ba266a01cc1b1007120fe201835b00c520760db815303dd048626681208f43136c42c472f890e1cba3cec43d09fa12023cbc68518191e163a3875510de1df6634820f04e60a1a3b7c2c30bd51d4e051828c8d8f002c1ed45cf841209ea22cc63708b109462cb82508b8f027c67145bd8ca617ea234c4cb1a550b062688cd085670b0415980ca83af132c0eb446380ae3a0c08a4459893e11a220ac6390b9e13021fac4f90a3d0e560f58276870b172449a42b9852a2ee213bc33b0672032a118c1eb06a9075e276851e832b134c6274167907e17a20a4c6c715e212445a741478f0a308a05fc4e11d1d02c604985bc80cf02d405b85d680cb031406385d6802718842cd80131cb608bc2628313060a185c30886190c1601c41738c9302021c2a01bc08301022e72009c16709ba166c01b8395002500de42885e914a21e5c1f840138b36059c26e8013181217c41658851041a087c52c837d0066019401b84f10cc60c7a032c59b0be20b2c250851b0a46075c733403791b633e4065401382ce087c26e859b14b2004c1c081b50816185c1e381030042105401940218102021c1fa40138026059c106821f095200dc010806500ce02c405f811903ea11643a98001180e1e8201bc01302ce083410f84dd0b36296401b840b0a5e05242548bdb0ac2051c019414982ce137401b859b043e102c29781491cde0fc2097c13308f900de2cd8a5902ce087c106801306fa00dc254812f028f04cc18f412f88820c7c321847c81df33dc6814037806634b40418081015e02e40ca401382ce13742cd8013070200da009c41502ce087c26e859b14b2051c20586170c22186429780ef04ee00cc1028083010e02e4009846281df166c0a3840b0a5e186430b8a5902ce087c26e83f7010200cc07f812f0b36102c26e80ef0a5e182c30b823107e109de07f8177025d08c67378480828f059c1188611028d08c60b384dd17e208c2128c2b90b8e17ba118c167043e166c52c837d006603fc26e8231088a05dc3b78829033508c60b3859b098a08343108231061613741a180070cb508c62cd825f0f39087e1c28230841b166c75141678b361e640b340cd819a02920dac52f06fe102a0b3c59b0be2)) (q (ReplayFast.packedGroup 6 0x134c73c4c91821e2ee23dfc4cd0f7d13c62c184f09913186c1e34c7789d230a2636c227114d13c631585af09e1312604f828c9883134c28d457d8a4e15f429f4c3d80ae30f22e7c5b51c4d15ce14c85ce830f061c2b98d74985b136c1ea4c2b8b5e2ce25d7c33f09792e5e67e8277042d2e4e13e8286801300240034b8f9c5e0e7471a40ef8c8611f42b086130c3603ba5c6ce47078d03be62080ee8887195430e8445088600ca506c617141906a608f81a3035206c46e9407580ea001a5b8c52b0b5e1ffa5b7c62b171d0c46042831096730f8c2d2481f8afe18ac53346bf8d7e207c5e049b1838604da15cc4c1057211aa2dac5b5136129c630d8439087632244534a218c1e18642b84a1f8b02149c3784a1d88220f6250ac33d082921360468f3d05551f1e15f884c8b6713d43e340f7826603da153c21b045200ca0e8c2a70b66074248bc917065e23fa434c43510d124ee498858b1275283607b80f28f1b1e3464847598eb23a240bc41ab887a13f40d5863b0ebe11ea11fc1fb008208fa501cc2913e311cc3af88608fa31f4456245cf8c1e181c30a861b0b9d279e2c4858f1241275630c860f0c2a186c104827d170215c20bfc17f085120fe210841d1671039e073883e87330da41cc4573874e15ca4a8c7d51a6501d63298074911b0ff4446469d82be1a721bdc4d906f514ce1618286827f18fc2994039827e00e2439c4cd10e5227631d8d0290e310d461541bd837a3b12352c4130d49129e253887083cb0794650484786723122421c64319990b6e16d8a708edb033c3b640fd819e03f23fbc0551d25177e26a8522835f017c0d785de87db014c1b083ed07191cf60df8b6e8e431c841d288468e43210c1d783bb1ac5129626984a50a351ab663685448bd30dd42438cd08bc31784326405b80b62702037c49b00dd016e02d85e88d330cbc356450184022e0218dc5010e410a6e32984ba80b7016c50189d5063627c414d841b13cd0c6e18d8319143d0c6e18d8699141a163460d86928d330c6c4a886990ee63a645cb46998c8a22744f387f70e7a1a64510489d80b6106c50147f786360a6c4f88c1b141a188439e8a210ca6396447b473d8cba004c47b429b80b6254431184d9109639e447b829b14410c6e02d8a030922124c18d8a1e8d3315ec2c38c8314290c6e18d889c8bd3287434c805b91ee1cf426b805b1726287a02dc5e900b62e32278cb710c91016e02d8baf09e11fd626b8e8a89e317a426f87f50fee1b4c19689c111ee079c1aa895109e213d415944f189e217a2613c42d08a212c407c8c76972b0e745ca4b979176285228ec4d70a392e462458c2c8e6f134c39b45e98bd2279c26a851f11ee1cf60f389c08bd3016c50e841d13a911a60df8ef880b7270447b805b04910d9e26a851e80b7275402d8483172e287c2458ce313e1016e02d85e90af617b45cb8a1f0fea1fdc5c887730e8e166c15f8597141a275450a8527184e279c29f84d506d60dcc39e83f713e2103c1b38623078e32fc0548cd90c1201c202dcb97143e137c2d68d4708d2120c279805a9a8f135c47b405b80b62882234c5ad172e287c26f87f50fee148c234857b09e6142c5104ce38fee1fd4269852308d215ec3118b97143e13cc278843514420f2c3738a1f09be1dc47258e97065a313c32d4cbf89a613a421a85c3093230ac65f8523031a3a0423e4b978b3e11625cac5270b02159a1ebc48b07ad2e4e24f85229723308c5c6c4f314411e5615e879497170e241c780531cc516d62da8b8d0b722e4a2dac5b10b6a2e2a4d8cb91172e16bc5ca404183f60104108453589fe05d20d6c61f0c6e06b430e44798a6a09ea234cce30be10d9621b849909d211a43af847883eb14b44d840d781ae07d20e2c47d01ce1c2a0a7c29d049d01be21a885b0796015c1c6802f06ca0d8423b847d038a053c62f813700de001c1774d4385a61da2375c2a10cce071c76c82a1038e1baa0a8c14102a133f613b84bd0709173631c84f70b9a12b25fbc40f17ed05fe0bc817f0382109237fc0570dfe0e3a660c01d005a0452657c02d00623054429838e991727241ba89ca97b3042c08080f28e0b015c3824b858cc23db461946df8dbe11aa41fc14f078612f409b476b865e2a2a37bc76b107d03b607686f681f703ec5ec4b7f927a08d41ed4b4d846a2f9a3d7c04f0145063e11a8b4d0f5e0b9a093c127031e2e142c6858716fd2e160c78c8b170913be2778174991714e40c78cae8ddf08a43774c85858617c2603ccff05cd0e0e1ba853e808b0e0c0224bf786c23b225e9c3370e1d2e96017801f022501d65e9807496a310d46424b4d86fe0e1c2308be695930b6408085f89197194c7b8834680d317fc03448c78466044417348bb8456154239dc3ff036619ba149c3ed161904ae452832f1169049e093829302562caa23ac6671a1901ce1d4807288df07ec01d873a85db056409b846f08ea33f211fc2ed047d119e76483d9099e119a446c39d0e1121ae1de83ff10a106960d2866e8fa71f4c2404847873a0ea46b3483d919620de45d8c07092e124446347fb891e12545a647ef857e34e23e8c32f14611f3e5a88ad68f93222444647c7826a190c23d417589a205d23dcc4f70e411ac602986210c46211a08dc05702351a5e564828a8ab7156c2ae855f19b5156e645855b18f9) (ReplayFast.packedGroup 6 0x196c30285ff09fa05d43d286de818700e40078653018601c21bbc0010c7a24da061c00117d613b42ff8936807300e418c80c2864b00040638c4a81870c9401cc65300720e4401c800f018626344eb430384e60a9460740c3807206c400780c3060613f400084cf06ee120c41e81ab0c762f8427d8b5b012a1eec2064377985e194c1bb84070c5a26344d244078b12191c4c688e9128a1dcc36684b48187003c01c84cf060613b40614303801e00e44c689b280730c0c5798ad909620c0c57a8af303622b642b4800f09da16946178483147e18b42c486470ee61d54418891b15e200e42948a6718562bba181c40706060c8e5728b2b083e2c3a181c4070ad206c40078323002a16242bf89c912320c0c51e862d15c2191c3b987550dba21642d68d2a880f15a420383228b4b132c6a443838be618b41c18a3c880f003c27685690362101c1248928880f132c20384ed0afe092448c457f8b12353a2b4ca7b036215a453c8a89090a005c28e8a7e8ad32a1c00781b117d613b453c8017120e0dd45428c330e8a170401c8a8318aa1d3a2b3c4ed0996030e61780c31a0514761ba85e90be617d443b853e89731de43cb8354840313f4617409790be11c2047c48f1a9d005618b883c801f0054470800f002a194c0728944802b003c047801500022fd444e8b97016a29d404b827b04023472257c6531cb217fc15f84559892303c100829984f62e0414c84c0880f120c39a408f811e0c64047861f001e194c72c8906811f003c329808f06ef272c072891a811f003c329808f07220ddc3c680e50f15023e0078653011e0e464ec80e51251023e00780150722194c04789cd01ca2472047c00f0ca610b404787e1128a23a404f8e590bfe101c36b89ce880f0004203408f860618942168653086618b43298e59011e249448f8529090e350c23844339cb22402203c1e7080e02cc06384f916b50e46007865306ef27440728920802b0054007436d813e0a2a031c6850e82179200bca870b122a2200ac65313660394483400f801e0c6453c8a7b001e2a0453e851d1509003e00b801515b62b6453c800f0b8a21044b8400f86da10b456e8ae515be149c2bf862b15c2018c2d68241001e28f21b6c2d3147a0c0c4e440638cfa15543ab874518d22fbc139820f0a6625c200ac0170ca212e400a85c50482018c5748b03148218b41b6857b0ede25d21b6c5e9194e2be2031c5c500c617141b68b270c0215ec313436d885a311426f85c504820db42bd876f06ee0f0429484af0e62256c169862d0cf90dde3b7897a86db0004263833b0b8a090431c84551076292431685e91616173415d895c802b12e400a8ae916062bf42bf862b0bd22be427982491239005625c85a515ea2bbc2bf862b002a018e4208972802b2bc429483c1105620bc2d6839119620db41bb87570cea19ec43785670ad207ec2df8433002a1c4c03145bf8b7e1ffa2d2c42d0b4a2c9c59086010af618342d686278ede25fa306c52907821ffc65884df0eae30bc52682d30c6619f2300c529085a0dd461984550e8a189c31e855505a629322d2c5a50af615fc58e86010b5a1dbc4bc460187820dd465887570e4e0c5c03c848f117d1696216860d06ea2c74293862b1a4e17a41698b0b17a6292225ccafb15da2c642168b150782169458985c5188a090425c84df148a12bc3988601173615ec3b789768b4b10b458c852b0c5616942d68241097229146a1877312ee191c2bd876e8b4b0f043ff85a509be1d5c617867d05a62912328ca7d002e2a0453d8651188a137c54286cf0d2b15ec641465186ea2a245428a83103e15fc242887f07230f041c844b989721acc583460d8c7611522dfc67d09be0b4c6178a3e8a3b0f041ba842d0a3a15ec362848300f21ca4391860d0e5a32c43e584ae802f353400b451d86ea0f0436787cb0721005e00b8adb15ca2b8c5708ad915ba10b4294858914f227241818a3d0c5a350c34a400f85a6003a00bc01715e6272c312891b1a8a12c620f8aea802f005c1918a8688ab0f041ba845486470c3c4eb40178712005c0d8832310662c0c2c48a7d139a24741818a410c5a17a457c835d89e600e2191c389002e06c4191835d061e1e321aec3750c720d741e084558d9e32341c8435d964e016c49286250606292431685e91a8a2c2a191c375150a2a241e0858907221b3c2d684df188506c6540830f13a100e600086391886173423582a11895005e09385a106ba0dd400b8b01164a2cac58f83c1103e0e4443f86ba802f0dd401c8b03002e2bf201cc375036210b401c8b1d16421b3c43e848709be120c584851d124500e621683750cba15f41918dd9007206f46e441b1950629f454283c103610d7657d8b1516322c5c589842d078207cc5b884830972123c26f8b07117a33cc49041b18b5e0e4201cc74d0ca21d14396842d00f212c422a81b100721af42df835c9a9f217c3494d4d86320c9618a89b28647149c63a8745064a0c8c2aa8e1d0c5618cc19b8a4c9a97137c1244c9f95ea327c58c4d4989da146a6a3c4ed095934ce1ba8a7a9a0718ec4308d23185133f627e847a99c734bc0ce4cd9805a34ba3eec35906f11d4611a828c80031d44000830f0fb9334626f851c991b137c6464c8999120b9a666c10f114e186c5dc4cbf821e229c30d84648f1f18c4197878e9943))) (q (q (ReplayFast.packedGroup 6 0x273c179c4db0f0d02fe1a88e950ee2392c179832f07220fac05f8383109627321c1c32f1d2a1dc472580bf05a61bd431482f1047a192c3b9884b0b5a1d1c3148aff0a5216e46a1838315f90fae1698e950ee21bd4314832f05e208f432585ad0ee61d1c58585290b72350c58489cf070710ac26d810f0a860f1c107836b114e299c2bd8a2085e7212c5218e950ee2392c52080cd0b5a21044ad4015834e0b4400a801705a2069c1c18351062e0bca1c8c32f1d2a1dc47258b07017e2bec32a84d107210bce197864b0b5a0b4c344811f07d6137c74a87711c961dcc254843305e6134421d42f389520cbc32585ad05a61a2408f83eb09be3a543b88e4b0ee60bcc21dc43b065e02fc4208974887718b458585290b72350c584842b0c7e11ea219c32f160e02fc2198afa8707069c1688017001e293c1c1832d12b6266c0e581df1a0e3a543bd866b0c52290c51f872f0cda137c520843389a20bce17988608707003c5278d071486159426f84e114821344430831705e5069e16881a706a2079c26b83830906148a1c1cd4b07d50d46007830f13b5069e0d382d086571f5433e42d185a2257c4d9843b0c2a31b2168ca2705a20cac4d9848514fe0fac26f84e114fa1344430831305e50cae00b800f06861c9c51382d11502135c169862d14f626cc4d08655000e2a1453e83bf0a5210b43928d4309be26743c442f38952348c23f42d1801e2a2a13ac09f09ba066200bc01703d32a240b6c30f13b1005e00b88e9002e051e1878906802f0b4400b800f028e26cc4a289db13a2275c197878d03d2120c1c1816d139e042464b41e9865e07a20b6c3d5013e0d420a3c01709b60b44316810f05e610cc0a38483197e30b41ea8351041e0dac04f8ba712f9051e0a3830f150d051e19782d30faa043c2c48c23028e144c3b9877109be1d1c37c8e4b089611bc21b812110e62ee40b6836106d60cac2a286ad03fa09d425886e9006a19c2237c30f14f9112e05f8b9f061e29fa219c10f09b62c5c197885b0906192c2d88b1485e7003c1878a8a85a3289c0d3c30f1349005e00b89d9002e003c4d988e913b627444eb89a50f1a0cbc0d381e98a26016a0d3c4830706103200bc0171252005c237800f002e24ac480890705a2246c49382f30906121c247891f034e132c27481e885e70cbc289892480c716c40314017802e0c3c544401785e60c3c00b42f385a2003c21984830e460bcc225832f07060c4c41e42f38906121429d82f28e47120c54587f5162110ce391872d086628fc579832f0a262bc2219c6290caa189404b84330e5239645714729865e308c3b984b50caa18942898e5910c910ce32a84330e511cb658b8a45065e144c58a4723801e2c6c5968af70afe2634573453b83c213a4290446f93ce249a228c4d51341112e24187f511a10e0e66886d285a30c3c483801705a20c4c179ca7b1152123c54442d192be003c393834305e6389418984a909ae089c6fa8a8114f62a2432684510ee603e43a384b505ce14ec22582d105b21da4366809f07050bce007872706860bcc23744518c9a1dcc140845114f90bce2d0831304d6096c13284a9001e1c9c4af8a8118921c8c53d8a890c9a1dcc3b882810dca1bd4394862d05e603e43ba8c9b09690bce31684d70c7e0b9c30d82d10c320bcc08f84811ca61f4c26f8af7184e2c12394ca3f149615fc51e4017802e2a02393c76b144d11be2d0825b04de09942ac8dff1ab611bc6f947239172230445e88c30afe22da21dc4bb120d003e00788e9061e10ea381c4350c1910ee007890684670f1c644843b087208cc11080328cd3140c065435189b619a4232843b0d990ae61a882b8866f0cdc20182768dfb13e423546cd99c6066a007c6530976003a1eac4db0cd211941ea843b08720e34366805319c51b5e68783548d9f0ce420346cd987a0e320dbcd23036d1b0e05c8325818a0c9235ec1bf176108c615083250dbd05e627c817904620e12166ccc105cd05e61668179070a3272000c00117190c46000831081df000407744438002110a35dc00114191a1600087f68cfb000453842b980020ae2153c001054d19ee000873c81530004054467580022d320c7c001031d19460008c068c6b00045bf4627800232ba076c00101d903ce00080f28c1b0004647460180022f622f9c0011d0d179600089348b8b000449e45c1800233e2159c001056509de0008276872b00041ca438580020e122dfc0011a01169600089988ad3000459744b1800233fa251c00117fd119e0008be6888b000467b4407800233521e2c00110a50e660008c2486370004361414580020512162c00105890bf600087768577000446d41ad80021c0a0bcc001057505d60008e66819700040654033800200ca061c0011c8d00e63668c32801f05d401c800f018618d418d861f0ca6101c267843d09fa1b742298c4502f20f141cc83d9035a0734240802f09460bf44d8440782ea06ac0074179837e05e4222875882eb030c00784d10ca61bf2061c00f0186133c32989a102ea23a20d5c4fd0355030e01c800f0ca6030c0ba843d0c7613f444e86dd08d6311419d81ab0cb21d641e2846718a200bc0e682ed090105d6061800f087a18ec27e8c2f058205d461481cd02b204da1c8c9a113a1030e0618906835718ec50181aa8187003c06184d10ca6) (ReplayFast.packedGroup 6 0x14e43ab40158c8a00541ae883d002a0c1411388bb04622adc45d8645002e18e42108ac084630d7411883051176051c32280170d26051c3a38c1b154232dc01c8a8c86bb08c400a8305044e22ec0a3864512a231b408784db199a216c1b5811d002e120c32687730e8e18e41ae844d956e0fae20d8a9086bb051c6198a93083a2b3a118c015044e241c48684210c72244a00ac305044e22ec32286390eba1d4c26b8231090600540a38aa1154628ac39a844d154d0056245801484631d4c3ae82270c720c1445d823114622064560862d1c921dc4725835d07d508c60a383050e6e22ec31f875704611cde3b98647184618b4403835d147508c60a38aa115461cdc40b82308eaf19143ab42318e1e1acc27982308ea71d744858753091e21ea3a9c90b1176243c18281470c8a19343a987728ebb0c143acc63f0b8610d424c81c48eaf306c00a47539836005a251c7d5094516de2c985b68e6f2a9c1978a2a8e23191c3b98747183632dc54646398b2e18e2377c09d00ae0fda353ce211abe0e8c70e46718c7e18642bc4613813a0f6614683d9051510ee1b68c4907b30ac413d411d8c360b8c21d40fb81f60f64063811d0c2518e615f860d9a7a0d2a2fbc0c70bed03ce31c865301e516262458497119903ce07985888be719545ed843d0c1910ee1bd82d70876011425845038922125c66e432f865e144a1f5c7d107d5085e10b850304ed08e620f89e28187043c6668bb90472030a2e5c1c714b9161e387875d0d65160e0e1846a88f70264377435f857e1fbc1cb82270b950d2e5c9827085e3007410d8752859b18ec06587110a0a11ea160c4bd070a085a0bcc66702f108f63fd8670821714d421e82c115a903b6189823b05ce042c07681c48477186c16c870a844b02d405980b703c60d2c2f9414b85ae0b320a3c645047615ec112823d028e049c1af86a70c5a160c6988c931cb60c4c30c852f06d6052c2fc80f908760bc424785d08b0708940a3835f12f2160c4be435f844a051c3228127047a11bc11d857b0b1e161c53687371a62324c72d83130c3214bc1b588d70bf2125c72480f908761dcc1af8b588e6f051c112858f0b0e26520a3c1470e6e08f42378645047615ec3b78014828f08f40a38737844a08f43ab823b0af61cdc3ac876f845e1dae2df84c50c3230fa3acc58d044a161c11e898b0eaf11bc2bd87418fde089c15f8397051a09c418980ac8e6f08f4396c30f11bd1c9626d83de847b089411e872c8dfb1bf4143423d8e4a08f44a246a788de291c2c18a4a87bf16f400942f195de160c579423d844a161c4a74225844a22ec353422585e208f4237864502da08943a0822f07bd08963ab87368187089406143df847615ec25183de8eaf0c3c3a0c2f112891cde17889068d4f0bc43ab46958d4e29da178c2f111761cdc34a87588e6f0c3c2c7869512a50bc634a858f0b1a2b0434a858f0b1a0bc234ac6950e4b15ec3cc44f589ea1cda381c6230e051ab60568270882f105c1d383b11ac51a5634a879b045e1a5463586450e491a563b7830f0e8108f611e88bb0d2a1ab44af46958d5a1a543acc58f12d51d16032834a8d5b0c3c35645b7845e16da37ac4df19e51ab64a286950b1e254a34ac23d11761a520bfc4cb02fd1a5611e879b0c8a31ac009822f11b90bc61878a0e847b08f4007858f0b1a1a54507830f158108f6356823d08de19143b5816d06261d1211ec6ad0eb215ec3ba823d044e1dac58d858f0f0e2e1a11ec46f0c8a05b43b586ad0eb218fc237858f0f1229a41138e490ee21bd42378a690c5208ec2bd82d3065e192c17885ad047a28842b882e7061e180448947898eea1ab43ac857b044e1e1e15f87ef051a02b43bbc27d04e11dd618986ad8eb211bc322876b0d5a05b42c78a0e8d5b1ab44de47598eb20c3c2378645002e1dbe2c689648ed711bc3afc6450b1a05b23acc46f0c8a1d040b6475788de1d3632280168e8b125c24588c88e8316344a6473d81e615c22b4c37f0ad1052e0a588c08b971e7c138446f8b9611ba398c30b09511c8e220812e8b971c8c11d857b175e227405485f0867b0cf42e5882288170e04205472f89e6147a391c72308df11bc18287ab0e5b1cb42c189d28e5b285c2c389d68e5314bc298843a8ceb10ec33a45b3886a12642d9472388de1f1c391472580262372391c46f0c8a004c18288dc8a0f071c283412f8c8604ba37ec7ad05111ba61c385c4878b0f941be83c48d5b15ec64246a5893a2d42075ce8501d50cfe31e833f0df91a267428b528ce3233c24388c88cdb132c32d40a58036029230ec4350901184e090840f01f514d621e85348bef1efc52f812081f710dc26680fa8b13030c30e456599be1d7c2fb44658c46187432b84648a87188c32a84370c3913fe027828c8877044421d43cf8be203441e84215842a0f3a275cc0d08c911be183830508dd13464388499071a21a223fc4f509fe1a92237c7a71379112e274883488770414019443389d60922215c10300650006081800087d72afc42a8ac487ab31245b1886301810e4621f860c870736040568d9086a3079c52842d186ea240a0b6c01702da069e5448017802a005c18788e882130dac05fc49910d1005e483801585a2005c0d38015017e120c1a8838302121e841ea86130e910e0e26d84950906216c087889286a3)) (q (ReplayFast.packedGroup 6 0x241c20d890c846b0bcc3168015028e3a341998235020e0b9c30c864707b61dcc1b584f1050212c403c8a8f1552106c53e44f1846a041c17386150c42206a258ca9b151a106c53d43338c5a051c323877105e6005419982d307d626e421685550a5622ec4df43eb8c42213a199ce8d136d0bce0da8147066618b432387730e8e0bcc3b583ea86670054746862d028e0cca21fc60f170215cc26043cf83c2177a1aec4d70c8a0f7a110c2210ca1063e0c78c0b046a16dc2fc8d21070e12c2199c6470ee61d1c4838741121d05d61e7817485e71d4c54e41b586260052084c4371a16048200ac1091162005424b8a850213042445280150212125c513410982120ccc4424109802a0d7419984f10c4a0bcc31680150906051c21f84d3021208d42e381b51cf216dc13586490ea21dc43b68e4b0a4204ac26f86651169042621f83330c5a051c084443f866610fc00a44f191220cce00a8497120e0bce00a848306660bcc1ae44bf912e121c44c445797922262199c3331121042608488ae887f22b424888a88667005424789b7002a125424b86450c5a051c311833314fe351439286490c5a1dc47258a870e4e21545454333802a0b0624b874c82130424481423b89521c2a118c10d0206171207cc0c10b4a2d8a076c52b1a85030e4f6809713c1005607c8a3501f223fc11d87290186005407c8147059a1ecc3b88e4b1006201451b811d1475030e07c89590476030c07c8729002a051c322822701da28dc519862b0d7e08c4139836c847703e44ac80c301f21ca400a81470c8a089c34982bf0582312453787b30ee628c4388867c846328bc5158a310bd228a2061c0f9028e1ca400a84f106d6030c14d8a3114de299a08eccab0a261df45b340f981f2244407c8969023a03e4567862d0c8a08c400a8ac704762afc31a869915a508ee00a8ac7028e191c3b987470afa0dac2788aa1012e0304549423181f2016a08ec0f9023a25a20f9cb57166a287c57840eb81d6045208ec0f9122203e408e80151381047607c864504622afc15f81470c5a191c3b98747158e149c394822718922a4c42f853f0c4e2a8207cc0f903e6237a07cc4bf023a1ca40a3862d0666191c3b9875503e608ec07c8015028e0b34489826b0d8e10fa11dc6470ee60a04322823a81f3324c72d861906d617e407c85d1121508ee117862f095208ec1ed86170c32182c0e285f884770dac22b80f90bf2183c11d44bf823a1ca45ee822f0b6e06d41c3837f08ce117c230826f064e268221fcbc1097d0cce0f98729023a005434988de83e7051c316843f0c8e1dcc08e8729002a030c19981f312d6259c52c896e83e718b44b5896112ce14ac0f983bf10b2258c2168d428667030c117862d0c8e1dc472587730eaa0a0432286750c6a03b4199826b1592030c3a88d39013209cc2e0836b105201e43a78ab117822ab2199caa71546204c40a8cab0a262d9c19985e281db030c254822f0cea09ac137875101da0c9c30785fb032617e231ac22f0cea030c310863b1a8a12a413580ed95922f74061822f0ea2312404c85c1182a03b2317ca9b1546108453d44bf959a2e74289443f823a166c3178e490ee60a0421f822f1cb612fc1b5861918ca0b9a317c11d0b3610fc11780c3097e205c31a443f8c8a04744a182318b3608ac33a831e823b08c408e8964859b1c3c2798587018e1b820f2c70f09e6079461842c1889a22743298227057e0a345ee862508f601c404981930ca212a4160843f0bda0a841664231823a26f44878015157a051c31686470ee2392c1188ac50b721f443174231802a2af411386250ca608c456082bf00e231241f5cab707d62a02118c1f306060efc548885904611dbe198874c8ed7025c3abc33114f10fc6198800e823b047431681470c8e1dcc3a3880f0e99047608e8961023a0fc4485444d8ca626821f8c729023a051c113862d153a14a432387730e8e1d54619836b0ead0476394811d11be051c316811d0c8e1dcc3a384f106d630cc4b2411d8c5a0fc44878819044e229c5cf8a81023a11321f8c1470c8e1dcc3a38c3306d602fc2788755121a241c65b890909b2108448987ef04e6202c1df83f08ebb04a40034757802e1d4e5468cb714f51d0665b88ea8e6f108459e46698a0a19a2394c645063d1b1e1398d388d27166c3a0467d948e003c52287850b72293a33acc0b0ed518d630c86348c7331ec2948a670c6f083c1b580168c6b30fc2df462786d613c61958c908857136c1ed86c7179a14bc086842a818708bc061430396de0c0c27845c78fe62094394800a8b6f304c2e083db0c32231a0dacc0b036a34c41f283870ce916be2d78b948a3b121c28e44a38c0e2752014c0290b8d030e25187d5018510e605b85b68047195c011437b88720dea037c63700dd171e00e8626891b0ef4246418f9816063a2e0cc0b0c6916de05e85c084630f04555401786da32d42e340158626191400a80170462120c46f82f30f9108c6182801512b218b400a80170462051c4b4863912c2257c61b85b712c918e61828951021e19f44ac8bb90c5a0dac5338965045e128a00bc015002e08c45cf888686bb0d74247848b11510d76455849714f508c600a88de802f00540a38969002e083c1178c7912c9005e00a88df173e25840a3830512b218b43238773002e15444b24017860a) (ReplayFast.packedGroup 6 0x2ac05780670c0232ea08ac30f062a0c4c072826f04c6096401c81150f9e0d0c54482e705b22884032806703da04dc440893b1b4e371409d8de2822b0c4c072826f04b2012c0558067085d03960728115173e1894072812b061e0c5401c87cf068607e472a838882570c3c18a80390686069c3e784fa822b0c3c18a81431512039408a812b036e170c22f812c836f039405f8115822a04ac396822705ce0d2c12b81d2822b0c3c18a83130256050c5448343122e04541d04143861e00e2095c12b0286170c072412b861e0c54132825b0256050c01c82e70c32069c48b8343090615ec3c884490b5a245c498890b11fe12d449f86310689050e09580e5061e0c541898499022a0d0c0d3891709f504ae12d826504d60c3c09582e705ae237c1438b810ce104ae0728313062a0c3c3ac81150686069c48b839e81cb0c54072830f076103961898315061e04ac137826904c609640a180e503a6229a072c1a7015a03941738a21036e00e421f41b781c601944c040e5895220f40d38343015a012c05580b703de039421f81b71bf6385c3548d8e82870c3c189812b04d2098c056828d11bd04ae18a830f0c4a04ac1a1814309b600e43e781f90cb506de2c7858d1581050e1878315075604ac18a830f076904ae0db8315061e0c4c312883d095213a41938e59107a12a40d3812b068607c448b85c11ab6378408a81431b4906de2ac8315061e0c4c132825b036e0ed441e84a9064e03941a189171bfe37cc6ad81fb007608440be43b589b20d0c4d085b703f106de18a8313036e12a41c4872102d906de132857b062a0c3c18983b5021e3334453836b0c1e069c01c84db036e187426f853e876b0c5418783ab834e00e45a0891287430e8435343a384c217c21d0c3a11aae0eb470c43a1876e0e846ac4115822a0f3a1cfc3ab073e0e8a1d8c03f00720d0c1d843ab9c32355c1d58e1a873f0ed41cf8d5887631f3c2be4335961a222c2fb833482570d0c09584451c4908661d886830d21084e113843a800b084c0028218810f007c0188087088615b21d8cb610b0a2d7a1d7c3b107720ebc1d28e2c87632e3c1d883a71c51173e69d82868b8f0fbc1ec457d8b42049c2e7436f8afa2d541b78373168915f61b88373166d0c8e5a08322888b15f422245c19c36356c1db8e248b6f00e43e7458b8caa19b22bec58f0b1a234a1d1cd5b0746387a2b9c60f0c363b3a2aac6d905e6141c240453f96820c0c5318b7b16f22df45c28b748a77263c2c5899e83df195c32a8007189e07ba295c6531f1a0a8c1b28c70834306840d182071952092a27ac719005e0f7220bc4f50772105a27dc4fb08930ecc22444fb9aae0ea470c4123830a13ec34f813b024513a61c484e8872319e41c8803289f704f427d852a8a6b0ecc1d48e0e8a57366c1d18d9c89f7050c0a08d930746365227ac417075e0eec6b544f18c2e186430581c505cd13a620b84848963071c36144858e9a0c8a20bc41707620ecc6be4449873a35620c2ccb907660612222c8d90b1623520c2c39d1a3d05ce0c28172887f2d045a5841b16f510a66b4839d1ae5105e71783bd1acd0f3e02b838e879707ac1c2437787121c820f7c3f70ad90456017801f0229031605a80c503dd0d9615087448663354c1ce8d54830b06141984187882e061a199c2af073a0bfa020c1fb008205f2198c68b16590c0e20d8b4a85e703247c24295852a17520b9c17316510b462798376853f171422282ee846b18f46a341e18e8e1d54619875b1961042621b810906c210a20dac00f13b505ae15f824d0b2e1ab4146415b853e130201cc1b50072268a083c9a9135614744d340df887a18ec67e4039802a0c4c02d8015062600e2024c2d7087d00e64a188e7002a012401c8107028e056c25080df0c5a05ac324415b8092137401c815b0caa17ea0adc147002a0124083803902b622ec11a415b8d4a2a8c18188bb153d00e60248015028e00e4316890f12060dac0f0849d02b505ae4e184f1138d00e600a8049028e18b40b58038858b14a4481863717dd08d64e18303155a1bec55c416b8c5a19243b9875505a626f429489030c7211243b440398c921dcc3a38e8d00722a72083c9430f8e05ac0a380150092041c316890f03c323b4198890682d7051c00a8049020e127421a84d907960dac0f0816b05e62fdc42e416b8c5a05aa0f0c4d9086a0f2c1b5862d06ca05ae486890f120e124453341078c5a3a340b581070c921dcc0f08ab715561bec54e41e18eaa1914242863882d712841e741078a6a021427d82c51892083c31686490ee61d1c5f789bc8093005411a82d10666237c25081e109ae041c3b28197009205ac0de84a10a750cce16884b111b9021604280810d2e0a22168c1b509d20ccc47582d1121e241c3e3841d13850b46476862d028e0b42274c015062612c611a84d7066618b400a81470c8a12c41ef86490942135c0f08bd50ee60a043aa84e909ea13c454c8aa7156a2e4454544f595462a1c54a8b91156113c63b88e4b0dea1982274c4e9087a1b2c3a789c318aa26fa258c3330c5a12c45488757151912c6199862d028e26f448183711a650cce11a80bf06d600547468147195a243c1bf836507ba0bce5a784f50d6e001a11ac2f3046a2434248890685e708d400a8e8d14a508d600a831312860054189823511d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd1a03cc0ed0c8a00ac1238013009200140a380af107a12a432687730502250c1f58bab138626cc03c836b07b60b5c30b812e8177191420640af86160122015c24709ae16f4024824705b203b40578be308560dfc1c384350c8616cc24c8d11025e00aa057c049048e0ac416c8e8d01da190c05f85b30b8621c424c844b161a040c01580af01760d1c05582cf0736001c17a82ef0a8e0bec138402b86fe00ac14f42d98092091c26b80ed000a250c16c83db0c2217ea16cc3eb1a36135c60a8e8305b234b4366809907160d8c421802b0bf50b66310813109422f5c1ec809901dd0b5e1ed85310b8a02641ec42d39822286a166c4d70bf50ac61ae8246853303b4116417f809e05fa128c643099631dc4f8844a848f03b40d342318c2e08c45dc423b870e0dfc14f422789b6006c08686cc8427343c052c0a50e2908460f384d7183107c60f8805a83db001c25d41d381f61efa0a4c2471745049621a885b09d604bc08940ed860e0122044ce8d08ad012609280050c8a012404480390e4a08ec0f6872503a502260248005042607b409280390c8a1ec411d85330422004a024c125000a051c31086450c5a08ec01c82270092136c3928e790c921dcc33988bb0f2a158c5fd8273011210ac1b580ed00b62dbc0a489e481db016c512868117e5012611380390476084c3168005028e22ec3ca820d0ac609cc04482b1108e19243b9875501da01241ed852500b62dbc2d385ab04a20f045b540499176051c1b58773050219cc14c804881db051c31686490ee622ec00280ed00b50ac613d8c1517990a665b7825107d20f0420f8b6484a312cc3b88e4b108a2d2459f8b33090e04720a4c3e90782107457e4049829209440248b3484a317745ae8c388477084c01c8005041a08ea127c0050477254c117c94b083e251a116c0051285087628685688427084c09284d70c4208746a282270072346c32d800706ca0af4094422787d6049210ec1250072079c10e84d70e5d08860028952843b049401c81e7028e084c002895300b629444ab421386ba0492108c84704f503b64f989fb142e10b407641f193e629444fb41ed935626bc20f89a681ab035414641e583b60f2a07dcba501f504960d381c30ac6049415e88bb0f2a0e5c138859b000a23e400281c31176069c3ca827300b62dbc47a41d3857a22ec310886d0b16328468d803f0eb9070e00288dc836f047402d4079883a20fc21080791661069e00288e6831f0564240417f8b9e1ebc05a827a82b7162457b848f1189052e24580788223123c04b410b8d82080c3a540f38ca6082414c40e58672105205cc0c506a9012603c8b3a800b0c541828313000a194c024863f01ca0c3c31280b90296056c17180f3034e22ec48a87050182042a079c005009203943128435020a04440878a6b0f8603ca0adc30f0092001405c814b01ca069c11388bb05ce0b5c0f682130215052e62284c70a0a09441a040b9800a194c187870f032a1adc05980b905ca056c0a58d17034e11443d7828a82b712c438740b9800a1c3c18786b7038602e40df8653009218940ad821d045a0b8435d839082b70014387830f0d6e15cc173405380a60f62024c3150091053e29a83308093053c02481ed09ba069c113821317ba312400e8031044209ac2df83cf0b51053e072804903da1f54087832b008a0dec233822703a504de32f8ce9033104560c3800e821710fc00740eb883a1cda073c335131205fa06fc36f193d012618280050c760c4c02484fd021601240db8305000a0c4c18a830f022a037c07582cd095101260728315036e089c182800500920c4c18781f10cea0794413815b05b20b8c09b814f05b20b5c11380050c76136c3668093015a039c30e82b10cd1056e187831303e20c540728305000a01240db81e5044e19d4453814e81cf039c138414f958622cc51c8acb152e2a945598abb06ea149c31982d3085a12242ab40eb80920c141af40e7849e053c0ad4049860a001402481b701ce0994135844d03260a32073c1b7009209ac1328305000a194c18986250c76039c0c7859b09fe03aa0c7c3150b4201240db80e704d60994182800506260c543a88463009e028c1ed80b709e2161c25440e7860a00141718625086a1e4c22680e708ba1582024c265060a00140c781b70fde012417341f98e021b0429b418f84ca0c140028313062a0c3c0db82e7031e0b3416c860f0c3608ea0c7c315031e16820f8c31503db0394187891483a70c3c4b641a7861e069a0dbc30f062a069e072896c826f04dc62f84bc82870284068c0d119f500ae4658006804300ac1c780208257128439a40df89fa18ec06f85830dbd045626681aa8203287c3a640e5861e0c1401c40738b1e1d32002c30f062a00e44b68073000a35043494073800a0c3c18a803912da1fbc13e8273057e2fe41138ad10f9e2b0c51c8ad70c62143c48a85ad0b7211ec56586710b2e18fc17381010e79012e34f83b30aed00161878343009608bc18a80390f9e04ac2da803f1bee045429c80e50cea001413785951ac21a3c01d80731c4504ae025830f062a00e445d896c822b0c3c18a80391229039601c896c80cf13bc065404b862a0c3c1d88313062a0c3c2ac80e504de02b4134826304b2045401c804b05ce0d0c0d387cf09460a1429d8e011bea01046c4404b8096) (ReplayFast.packedGroup 6 0x77c02d88890186255c4a9832f1281030e039806303be2224033807300c6016c26e80c314de191c3b9814f1059023e047805b12a603341968bd112ad033603980bb011e254c02d864d097216c44ab408f80c6019c039808f0187137432283170b2e02ec2548ce719ca196a047c2c906aa0bcc686882c80e7019c0398063049213b427b84f902463e3419b80950e29022618b869b0ac501ce031853900e6079c20c805b0ede07c2039c06300ce079c1b382c9105a1bac7c6406780ce0224031831709061fd429c80728113019c031829b00ce197429c8063011e19343b98089020e18b406180fb083e277460f81b48113135c0f3872e80cf02244f5808f00ce0224504841f1449022604480cd0a7210843a640cd811e27a404485390199022607780670222018c07a813901110446033808f0dce1dc47258a050fce1fa40db40ef811e019c18b862901de044424a84be822303ec31480ef0dce1dcc29c841f0292277207ac53905822262077c11113c1019e0338063015f12643fa406780c6019c15e8f8d062e02ba03bc3c300ee065a057c32d00c6092426f86d301dd019e03180670976212c1248c47000e071c75780ae80cf018c5f4824909be061416382b7042204bc07a80670149061603183171f1a19dc077412f83820c92052c211014a3a9a047c12f00c60a6c047412f811e04bc18b86450a72003c41e81070c5a191c3b9874700b6087460d89dc825f018c04782c91f1a135c16786b2811f023c03182c9030a212c25d8d09000e0bcc7b88129025e176a0c2c957059225045f985ad12ba2fcc3e6805a82f3165c0c0408f82f2018c18b8645095214e41c4808f08f602143a6822501561c820bcc08f00c60b0c7c683170a72021411282f302f205fe1328c8482f30b0c7c681e709ae14cc68b867b18c5023e18b82c902f2023c29c874d0c8a20f437389410ee62fcc2d6895d0e8e306c4a785b903e505e6031831705922fa47c6817f044a0bcc10881bf01960a8414e81790b2e10ba0bcca6f02f105fe03182c91f1a0cb46a586d282f314e414c815b08e105365328491149d018e00288e700c604062c685390e99018e0028101029a136431180631cf223f20a7c5ad03c1053647b853911ca23b431683f100c623f20a4cc1b0e99018e002814903861b9c3bc806311f20b0c1234149800a23da080c539000a040209bc3730295040608088ea825f165c6424101828e2394316804b041e19243b987470a8a0dc43a640e782fe0f62025c00511ce0124025809680e7140c007404b862e0014025807311e2125443c4073828e01cc0028049001e193447b87730a521d1c37888ea812f0014479407380e6001402488f280e701cc0028097092223a204bc005009623c2039c14700e6001447e4073800a23ac0398c230ee6001409b407398461dc47258073000a012c16480e7012e2782073c0050096012418388f1019b106c3a6409790960332039c31700e5023e50489f70a3a27aa039c307028e001420c80050096012403989ff13c6106c4e84073800a025a025c307000a039c0258049011e01cc50740e7811e01243af408f811e129c047875901cd023e18b808e812f0524476809711d5023e002804911e600144758879011e23b2077c8a313ee023c4f540e7820203bc0a686490ee61d540248005062e039c02d812f1416278c61d89f8825f03bc002805b0202012c0a686490ee60654294812f120505360ca8a6e81df03bc18b8005029321e424788ec8203001402580490d2a19243b98101125d03be002804911e6012c02480ef000a19343b98101032a0014537864d0ee2392c3bc85fd0ee61d543a3805b12062084537874d04fe16bc3f8811c825f1d54475814905a504063a38a17020227a2077c005009223cc002864d0ee623b414080ef11d5048e16382b717f6032a025c1470592012c2cb81c31a3a0c5c056834a80970b24002812f0a1201240e18bf50a66347418b80ad029a194c0ca800f022e0e2442081e502f234641aa85210a3e00b4105833b08d219641768123030a053c02581a903a1053618b82c9108216b41278483029a0d54291832d09a639440ad414d83b607ac18880a300360532127c8410b5a29bc323824f065a0b62127c7730e8e3944127893285b30b244cd81eb05af0bc45c0414d829a2122167c5c90cce100c1ca851e825f0c5c265812f09da340a084c4cd02110ac6282847e825f001447e8049109600144798005025d0a663a3827f93d6286c50f81b4849f001450d800513d6287c4ed41d383a60662109c63b18fd074e0ce80e91a1d03ee10989e880cf2fa4219806681cf134c21b80fb01ce074a123c8410b5a150210eccb71a6e272a066c9df0f7a0332088c9ed0222226209bc74700b630cc2948755196e04dc4eb4213940a14744f941498eaa23e409bc5b1167104be02488eb11da0f5c3a640ef86ea113c04b40af8426084203cc2df1019012601588bb053100ae12380790ca612ec12382990056012432280af07b6185c5f182d70e6204ba057c247053201e401580490c42191460a8be307b2026439886530c7a1ce460a82f501dd01e612380ed00921914009807909b600fc12784bb07d62f8c0578d1b0c221854003842b08be08740948f71026e09fc0a4424f8c8a091c0158013049d02be26d84bb07d6346c0038f710d7a)) (q (ReplayFast.packedGroup 6 0x10c71d403d801e049c0b9803f0b4238ec71883fd0e120d643868f550b461c7c211850903ea111c1bc8043007a0e0a0fac4a9107a38fa0f5c005063d0156172805480870e7402141e58caa08420edc0351445063e0c784a883af00ac1ea41c18e5620f205cc22b017201220dcc46f0dcd05d62cd8c8481db26ec4a581b9140e070403389ff02ea08ac0764175837226ec50381c100ce05d44ff41c1860e26ea0dcc319137505d605c894a82cf0824145414f83ae2fac0a7863d02ce07041284167829e08d4208874e829f1c3c0dc85670d660a841a041438fe60122089c0050143224c05081670226227a050c1431142053c44d80a110f1059e0ba8167113505d63e3888282cf053c0a188a0829f053c0338890829f0c1c448414386322242089c41d11290286015888280a330bc47340138b3611640028113002630c447d8051009208ac0508621028e060403881c28143166c009805102260e8c26283e50a5e01340a7838a8027050c27980130f8e070a028c59b022601440eb84d507ea0d9c604817480a3050c00980510f36059c06880b9043e02820b3c05102260d9c3cd84d507e6103c2cd816680a3044c1b384d50c42162c32d83d101fe0a0c02885f08227166c2f8825f03b5015602a811283b700142cd87b51072146428a81e48287166422c40e58c4207d2028c54d0b220fdc0288142819707ac0ed80e50b9a032a0f7c40b070220941184059815a01620a6c02b029900d60f78035009208ac4a941ef91f200d4015895283bb0c1c0394035941e00d418389c2806b00d44e140e9809e03a40c4811283ab00144f641c1857613b46a382a108d506d62098474813700140894043911a010c1f3809a814f013c0c680a7061e3a020c2cc051806196a0a6c22b009105266248501181d02e631080ff045602e41f28d310b8e196a05cc02b01fe05240a6818501710536015814d0b3a24520a6c1490a62167411580ff005606143a48be3029a02e401c87310e4502e629882bd0f2a345c13d83170171052611580ff0c420f6c0a4865b07de0a320d0c0ff0309052615e802b034d03fe32986110caa22ec3e3822b192600fc1ed80c3000e0a4c07cc26b0519030e1358128805b068412a402b8c42027c0158e590c22008c11583da805700ac0ea81dd005a08ac26e809f033630041b68c4906360f4c66c83d8805b00ac060837d09ba2fc407f81b5189209ac0a4402b805600c4017801f01f100ae002822b005600b421d402b813e300401584e509ba07041e980c1070208140618cd903350706310884f03ed00ae31081c1005633b404f86211cb234140f742118d923aa2087c4db021e08ca105c2fd1a3907ce0028a1883e3129428d84d50a42135c22984e716da0ddc00741e583e2146c26b885d03ca012c0f98c4104160e242a6812c8417217428d84d703ca012c0f98265082d07c628d84d711d107960f281f10b3e097c2f841f384c2099a0f8c51b09ae23ea0f2c1e50b361ae426241e583e2179c22c885d03e2179c620838903c907c642e8c410be2167c4ec838904de1c820f2c3af13b1057e0af845f1a590786322846f00ce0c7a052c0a511b9074631081c18ca6396208cc2bd045604620dfc171181d06de2e6833f142a032a0dac237044600ca0d4c60b0c32204202cc19d033203a44c1405380b2014a0c2c6211ca905e60a3864882a30e041f2402b857a08ac624400b801600aa0a7c4d30a3d05362e285490c2505266988033046e0f12097c42907520ecc7154123854e0a1208ccc490091023e16e808e82231ba411841078a8e08c2080c5a507e503ee5d2837a81ef20341ee40f586e62772077c2fd0511038e1918b7b06062caa066c2090b9d025604a83d081371c1c3ee408f888203da044c47904fa1902010c099044d006600c802080e7019c01c4001843608a400082a680d3121c4dd4067800a00d6080806300ce00d4311806914c2027c04d807303ce21b404780230111026e04f817f1a3901ce031806709ba00d43118e7901de1dcc039836b0e8e0332039c06300ce0304034c06300e6079c03480ef0ee61d1c04d836b019b30cc02d409b80ce00d4175807300c6063403384dd07ed01ce01a8063015e01ca044c0710112026c135852a813701c40c0808990ce02aa039c069006a019c031807301123a3404786ab044a1d240558178811301a40778089065a255c728805b0b62254a039c06901360dac0398e5701dd026e0348063006a019c746808f0d56026c112874901560b246948354813700d403180670a721d34746808f00d219142d0809b00d229bc031806709ba00d439580890c8d026e3b180ab030d023e086809a8113016c4ab89530b6212e2039cc751866264a034c063053600d60318067011e00d426e806917be115415c8088806b01cc031803503be22240e5808f019a18ec23584df01c618b44a040e38e7e252a066c34f006b0c5c0398645107a018c033808f019a100c26e806900e601dc329865b006a0254326877301c616b40f0805a81c7085c256403589ba1914071819901d2260c08c8035095220dc5e38c1d02a2314a066c0730a720d54135831704d219143a684a90259023e031806700e6023c04f8563041e03bc066877281df1b9c32686490c5a0532066c74717de016a044c09f09ba0222061cd2d07ed023e047807300c6) (ReplayFast.packedGroup 6 0x7b200ec4bb1d1a00940008435003a126422f86550c12155400380c109e9007630481c4801b136c00e818903060034591802300790036746800103d602bc746800103d600740c4845b057a00340818083004a00846078123050a094c1318265027e049c017845f025a1212017c03f00610086746800103d6007415e8183004a1dfc1aa400d857e0074081800d031200041448a7309760794003401d808600740178021001b212c161800c804310d45dc801d06fe0dec02184db18e6170c000848501c6019c0758b7308362d0a00ec4351772136c63985c3006600741c683df04560124071401d8002010c01982bd086a2ee464c848309b631cc2e18025003a02644c38387009a00840ce82b5050a05b40e5827b0192085c5b4857b084a137c07180730c9a1dec33580450da6144452b403380860af421a8767013e020c0128001181e007c3bf803302ee1d2438b8006808b2d1c20d8b768087000426d8c731d1a07aa012c6530002009401e84db09361b1431d8005063a03c201ec7490bf601ba012c653004a1d2414d804b04560004012829b00e6025a012c29b000a23ea00fcb830519003669786d68017019c4794001860e00dc00f800d00160c3410f8643086a188c132800104be00f408580250046049c1f68cf4807b0034186800b003e0014132803d0086009201ec03709b6087c186800b001a0c2c13280bf0382098c10782ef0a4a061c0d880471511000600f800d00160c3410f8643086a188c000810b004a097c0224001806e136c00f830b001a002c186821f0c8610d431180bf177225442dd8ced031a000412f803d06d206fc043403d84c604540c385db042200f2023c46f0861010e23781f3142216045444037860e0c2c31184350c86087c005800d003e0c3401b810b05de14943448055132e120c107825f04ca01140218914808b17c4093403784ca00942378914804b098c0c0401f801a08a400f8749086a087c311801f155e190c006830b00160c34268838d004a0f1c0e080450d0a026c1838036808b002c10f801f05de1494006820f061a0414081830711f611bc021c431121d009618584db004a026c082821c804b10d410f8623003e2abc32184cd09b60034101802501021eb401980b31df2023a012c00d086a087c311801f155e0934321820304be2fe414480430065007e00686110c86094c1328574801b0d2421a8025001a0c345dc821f05ce0bac098400d803e00942e1830d001a136426d804b02d6038a006c0450c1a002c3118047015a0fb432d800d05ee001a023c045003e0a2c1478088808b007c012800b086a011432b83c701f20ba4023865307da001c46580c31a7e0192023c2bd050e0a3413e80ad04f209b41518f1910e90116022826b050d01165f1801f043e0bbc2b584350c460b6c021870304d6087c01285c3061a190c1468099013a02440258d17060220741aa89148087190c0998d170601007e10f802500160c3432184350c46010c2d082bf050e0a3402280f3003d011632b83c7060e0fb40038c590185007e32184350c460bbc1048537003e1b041bd8bb901a2028a021c0470e92009421a8047008a002c18680f70085011e10f802505ce0c3421a8047004a002c186821f0e02013c021805301ed013e321862303f20bba023cbb90261010e21a865703020f1c02680d4807b049c2d0800f007a05cc01f8e3d07c638c2018c18702e6010c6c84025809e015c3218025086a188c630847c804b015c06a80a705d209b4157824b008e017c066803106ae0f647bc8025040e1a8c07086b50aa607ec0fe827904fa0a42066c655019a39bc00381c709910336321861c814f190c21a845f08f9015e5f1800b043e190c21a86230266029c22f8057019a1b041c6803304120db408b40cd8caa03a41b08938814f002c18680a701ae033432b80e5003a1bbc07340e58c2203540c082fb0c8203da066c0d70266190c21a8623019a044404d40cd819a039a06bc0a7026610d452a810d08e6039406b80e9097503de111812681d3317c00340d781aa02fc005821f0c86188c06b809f01ee0ccc13682af024a060206bc4db026a0a340de819906a6035a072c10d09b604d4099800b043e190c21a86230caa150c2f9842502421e8c3e08166814f09ac072810d086a295423980d505f6043c14680a701d212ec01282ff06523d4c151802d08123af2072c0e5009f007402783d88263012c47d411189b21bba072c1330135002e10f80ff05de14bc1158be3026204cc14f823b07ca002c02780f88017087c07f82ef04562f8c0988133022210d4072830d00160c1c48a4131843e03fc177822b0a6210d4072830d0ac212641128857001604c468b87a901c504c610f80ff05de04c41158227070e03542a381a90695089e10f843501fe03941158225001617e45f1830d085623ea112c21f01fe0bbc2b0845d0bf504c6098849d0ac1033600e80cc84470afc06a834a843f0c1c16a88e709b618543a140d5815a0354055421d860e239a092c53d0361045e1858005022e117c2308124843713f42b2879c840b019c11e40f1840a10d438580f108f90856030866e81e303c4220802f003608544cb4205840a045a10ac4650a8e085210bc77705090846132825f0bdd081621a81c483ef167c3cc41f580b6051c5f7410f8faa043a021c4471c62))) (q (q (ReplayFast.packedGroup 6 0xf8402e85dd0c4a0efc1fd8e6117161c7c38e871b06ae3cdc471807d079232cc25581ad038e02540bd8473023630d460b846d0da9008603d8bbf00422eec1ce800e8043054c03d8bc700ae2e840ac8bcb07fe00442ee86590c42187c31184a9071207fc284851f07c2317c213819f176e1c6c5d681b3004101ee00885dd0c4217fc30f86230c0a01740b0808d001e0ea41d98069071207fc1f0847719a612a462f83ff0a1232cc03d8426811b05842ff860502b211da03dc07b0e3501a666183a91775015e08f816080830eec0074011801e01a401d86210c3e00445d68057177602341388ba90b4207ec2ac817d00821b8c5cc87130d622efc1ad8bc2811b00445df83a71a49015e008839d177d004603483a918fa0044132848c802301a401d86210c3e09c42d08ca50ab20ea41dd8a5b0db62e2478a8f730d1a3bbc00881390c42188c312838903fe1bfc1f0808d17fa2f94667813d0d62305c665847318be0fec6698057196501a6034825b012501be1d4800e80d301a41de800e80d3003c1d38bbe80cb21345d4404d8076328c3548be48053003c32c86210c462f3c1ce8cc7071207fc014804d020100ee01d86030bfe09ac12b85748077188430f803b0b4200ec310861f024e09a404940478842003a01dc26904ae17fc303861f00d20b241358097008e07cc089809b0dda01945e7803b00de031c09a8c21060205040a28c5680df2f3c30280a907f210e46758a2d05f232f40d98d3500dd0196164806904ae187c1358097008e07cc04d86ed00ca2eb401d86070c0a31f42ad83ad0dee320420880a9056233c2032c2c900d2095c30f826b012e011c0f9809b0dda157c04e813505f202a421c8bbf007632cc66981b300c9027630f809703e615742af825700d20b2416580470dda17fc303830119b606b40b0409b8136097c62e855f18cd026e12f8c6e812f0b2403486ed08de09ac049cd35001d01a6164830b0c3e189401c89c4808f0afc30f87d6801f011c18c800e808f00144d9400f800a003c02388e8801f01a429c800f000a276a023c06903d201cc01987730e8e051c0428c330c521d540028945058a00340234085800a016a034c00511d207a40028945029a06c2027c04f01d900f607f82cc8027024c042814d002601cc03c8027800a26f2009c013029a0212009c085002601e4002803d136e270c0348026807b02140098079000a12bc07689bd08de26dc28e89b4804f11bc4db89bd0afe17841b580c11369004e04980270ca6135c2fd8013001d009e04984d700f2191409581ea8027025c0498005010a194c26b85fb029e004c0ff83891a5a027c36640138026194c04984d7010a17ec3228005004e053c19f803d036e16842798735030e198c056869d0d99025e26b812a804f135c5eb8026810b01e411640138126024404b833d067e18ec3dc8013029e00140428406812f00143e282d1012701e40d34091807201e604880b90122001403c81d111b901e60498079000a025c05b80c70149025e04880930026161c048852d012e024c024863b0b26070c12982490cce15c204bc0910126004c5fd80490c760014260809701962ef204bc2951f1a237202fc0dd00bd024e048820d000a08bc01a409181220cec25e4091860e019c0488097060e026c0028093028e028c0e581df013a18ec23584df18b603b2051c2970127024c1838bb50136078c19c80a3073203ba051c09b060e025c0498005176a078c03380bd014e084c0a480a2813b00341024093812e0c1c033809b000a2f7c04980b7013a027c05180a7870a2102051c0ed047200d204ec2bd06720a24782828c8127026c15982770126036413180b0812f026c03c8be903ce025c04e824909ee0acc3678354813b0cec1224097860e025a04dc005060e002a03cc4fd029e191403c863b087a063c0e64079804a01e4617809780ce0246002894c80f3080436e809100f2133c0e881aa812318ec10d40798c761884002865300f22872047c7490091022616b86fc810f10840ea405180b60d4446e4033806601440ca846f0dce0014000895680a300cc0008051000a252a028c46f0c9a12440198001000a2512019c46f0c9a00cc00280ba8067021c279800508de1934241803300a1021e237864d0dce0c2c0ad40838c0618844fa402180420852040c021023901fe01081ae80fb00840d2407b80421cea037c02110a10196010886a80bf008464a40038042000a02bc0210725015601082ac80a7008475e404f978a3312023cc8b06e203d2022c49f09e607c2021c00513f900fe00289b8807b02d405b84068067135c39a4031813e152a017c22b11b9008601e8021005e00cc03388090c5a00c40bc403d800a00f43fc820d005d00f60108031007a19242c780050fbd00f6010803d005e01ec03f807d0bea18b4314804308de00143f28801048230bc2d684df007e016a021c0050fb100fe39984b6807b0084017803d00ce00143f686210172213c46e403d800a00c401081b91002080401740318ee61b94017802100f601fc0198067007e001401887b705360fac01e403f8ee61be4002807b00fa1f643c18800807b1f8c3c087e480670c1c0174031800a1fb2010c021005f00143ed4021863200143fe401d800a26da006c00d09b600740cd8093013e3a3421a8bb9032e00040848b0d09c6) (ReplayFast.packedGroup 6 0x76a005c01d0052002c004400383ee000a003c59f00070014000c029004e00040058002800300040ba8317022612a441e800300360084009801f0712001c00a8193031602b42a74007858638440078d1d1b16098c6b3806d0d41000e187801c8003005c01b801710960c3c5fa82c300022d3c18b80031d5e04a41a781ad06ce0222001c0071a12174c07d8d1280030c5c011817f1a3a02b4642857b0b2e0b0c2f685ad04e605d400080850ec20dac00180250485000e4258003058617b40e78019002e0c3c00785c9025e03b4270800c804705fc2994003802e266c0018317018a266c18b817f1cee082a001c99b03b2044c0dd80b30396005c4258019001e0b0c01580030046194c26187490111008e249800d09c21e3a000c001004500ae000892c805300044e240278002255200fc00101bd007600088fa801b000449f4003920a0006001800d000a0004479400d8172000c0e14009808e03b2001c003062e0c1c0044003800a00044de814d12850006001801f001a000200bc01b0975000603180030002007a001c073000a11bc01987730e8e000c1078bef060e2702001c30700661dcc140800f0006006409b801c8007005c001804a802f0774002807300661dcc3a381f5041e1d5402d801f0a5211bc619836b002e239a00fc1dd0459006e00586530caa195c00c801f057a3124143801b03be0c241aa82f30efe141c2b6819702ba19fa00dc01f057a0a3404c80d5003e0af4143827d051a026462482a304f2018400d802d06aa31c40e48052803719541a780fd000e081c2b68c47079a006a00fc31704c608ac0138007001e007c1f68332803f0af40038655003e0a240b8871701921794060856c804f195c32a834f03a60d341298077005a027c151816f18e21bac19480270bba342402a84050641009e0b786530bae006e1fc8052801700f4006831709ae079c18c8307000a006c005838900b2037c15780128047001450840038006213a010c0031cb1005600181908027000c32d400980420014322800f0012163c0ed4009801600241158021000a008c00a800f0c8a076c009842101da01444ab40238016008c0048005005d008e005814d1d1a008c0078005028e024401c802700b6028424b8957004200146558513054a0aa4027402780420882011c00b03de0994004c00b0092009c004814302a22094083400980160124013802b004200140078009129610844a94009800600e4048814700e2079c2c586090c2200641ed836b004600a41498249000e01d41b285cb043200242bc402989161a1c0a540278016009c0a18611011d009e0058021004e0124002800f006a23740d08086804f002c0078021000a19140ed85510072012446e81a10f2a09cc02d848b0d7e108450040218016083401c400b80e6002c013401b8006079c0188e59013e09d468a8ce1177a0f62005c06700f20c3c00787eb135a284c316800b141e163c00d86af0ee2392c040805a8037125c248848b014203b425389ee80170c3c033894d001e0c3c03382c9135a002c00d800d03ae278a00dc003062e213c0508019092e39243b98281001a2e444f74019807e0c6401f8005003227e40ee80428033010c00c8119000a252200cc00511dd000e00c803b0bda003c00186210c3e00842b78127074a335a001c019000600ec02e800304de006c00c800300d6188430f804d02ae02b42b7812719ae098c014404d8032000c31086030bfe187c026401b8032000c31086030bfe187c02b805f00360136672804d024d017e00c803b0bd9017613785ea80af006c00c856f007617ac00186590c42187c3118625001e049c6778c2119ae10041ce8cc703fe05940af8c57030a04ec02f402180320082026c2590ae1008600185ff0c3e0974041401b84de000a00cc003003205a40aa85ff0c0a11f200cc01b0032000c32c861f0c46189402c88fa80370064001803b0c3e18940b18263015a0a344aa4019800600ec3118625002600640b18263003602b41468956803716b4010864b00060064131816301a602ac056801b04de096402680db028e2fb46378c87047e3082026c2e908de022a010c483004217fc3028476804316b426f8021028e142a010c03b0006006413180d303760c4414381630c460084009888f091e2612010c03b0006006413180d303760c4414381630c46004c3108625004209bc4c881e119c9008600c8517004100660a381530032137c31180130b5a000c285804d02d209bc672404d80061964311862500b223f200cc0190bfe181423b80218006187c31181690951006632c851e80230e9400740038006003c1dd8003001e0e945df400380062efc0078011073a2eea008c003178e0084008847317410046001803b0022006402686b10bda2f0c1fd803b1766008400885dd055606d4379807f176d01360018b990c42188c1c483e100762ecc00885dd0cb20fcc1b085d900c9006601d8ecb0021000e00780030766003c3108623071201a2001c00f00060ecc034800e800701bc667803b0c46188432c80190042004430f85f10bda015c25484730272305c02683f319960fec12d8c7d0da2000c65981a3035a033c626404d8c46003c310804c80af188c310800f00ae332c026c3610d6217640268ca480af008428b8c4d0a12004401d85ed0c42188c0ff86590032)) (q (ReplayFast.packedGroup 2 0x52003c003000e005a001c00b0006001400d8008802f011c00b40098012005a008c01d008200446ac400f801e005200ecd5b00de387a000c0450001002e005894280371164000401980160d0a00bc00b1385005600589c68027193c000400f80163322006c30d0001002e18c8001800a009c002800b0002) (ReplayFast.packedGroup 0 0x500021974006800f0006004c00c826f0021000600380ed0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28953 : (runProg 6 (evenMask 217) (s28953,get4 s28953 0) p28953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h29 h30 h40 h64 h84 h92 h93 h99 h100 h104 h107 h117 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u26 := (R u62 (R u30 (R u29 Z1507 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have good : Claims4 f s28953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4311 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5398 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6148,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2950 121),Z7603,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4749 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5592 u32 32) u100 100),Z1108,Z1108⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6426,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3327⟩,⟨⟨Z472,(R (R Z4954 u14 14) u100 100),Z472,Z472⟩,⟨Z1393,(R Z5684 u100 100),Z1393,Z1393⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,Z3611⟩,⟨⟨(R Z651 u93 93),(R Z5270 u22 22),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨Z2669,Z6883,Z2669,Z2669⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4456 u32 32) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,(R (R Z5414 u26 26) u117 117),Z895,Z895⟩,⟨(R u40 Z2047 40),Z6226,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7780 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R Z4797 u26 26),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5613 u32 32) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2275 107),Z6500,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3382⟩,⟨⟨Z496,(R (R Z4996 u14 14) u100 100),Z496,Z496⟩,⟨(R u30 (R u29 Z1449 29) 30),(R Z5700 u100 100),(R u30 (R u29 Z1449 29) 30),(R u30 (R u29 Z1449 29) 30)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6760,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R Z5311 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z5962,Z1821,Z1821⟩,⟨(R Z2713 u100 100),(R Z7088 u99 99),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5446 u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6292,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3059 121),Z7852,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4846 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5640 u32 32),Z1222,Z1222⟩,⟨Z2342,Z6600,Z2342,Z2342⟩,Z3441⟩,⟨⟨Z551,(R (R Z5193 u22 22) u26 26),Z551,Z551⟩,⟨(R Z1600 u93 93),Z5736,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6791,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5348 u26 26) u32 32) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6004 u99 99),Z1879,Z1879⟩,⟨(R Z2849 u23 23),(R Z7241 u99 99),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4112 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4655,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5490 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2180,Z6356,Z2180,Z2180⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1316 92),(R (R Z5659 u100 100) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2404,Z6668,Z2404,Z2404⟩,Z3505⟩,⟨⟨(R u92 Z588 92),(R (R Z5237 u22 22) u32 32),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1692 65),Z5787,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z6855,Z2629,Z2629⟩,Z3824⟩,⟨⟨Z797,(R Z5366 u26 26),Z797,Z797⟩,⟨Z1924,Z6060,Z1924,Z1924⟩,⟨(R u40 Z2888 40),Z7457,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R Z4268 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4347,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z5402 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6172,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z7615 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R Z4774 u22 22),Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5596 u32 32) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2255,Z6444,Z2255,Z2255⟩,Z3339⟩,⟨⟨Z479,(R (R Z4980 u14 14) u32 32),Z479,Z479⟩,⟨(R u92 Z1426 92),(R Z5688 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,Z3633⟩,⟨⟨Z683,(R Z5296 u22 22),Z683,Z683⟩,⟨(R Z1759 u100 100),(R Z5863 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,Z7007,Z2677,Z2677⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4467 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z5432 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z6240,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u57 Z3019 57),(R Z7799 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4826 u32 32) u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32),(R Z5625 u32 32),(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R Z2294 u100 100),Z6520,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3388⟩,⟨⟨(R Z517 u43 43),(R (R Z5000 u14 14) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u29 Z1461 29),(R (R Z5704 u100 100) u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2512 57),Z6771,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨(R u7 Z716 7),(R Z5317 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1825 40),Z5974,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7145 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R Z5450 u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2138,Z6308,Z2138,Z2138⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1226 84),(R Z5644 u32 32),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2347,Z6628,Z2347,Z2347⟩,Z3447⟩,⟨⟨(R Z572 u28 28),(R (R Z5200 u22 22) u26 26),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1604,Z5746,Z1604,Z1604⟩,⟨Z2590,Z6810,Z2590,Z2590⟩,Z3778⟩,⟨⟨Z754,(R (R Z5352 u26 26) u100 100),Z754,Z754⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨Z2859,Z7270,Z2859,Z2859⟩,(R (R Z4208 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5496,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2187,(R Z6376 u99 99),Z2187,Z2187⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4940 u14 14) u26 26) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5664 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2428 107),Z6700,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3521⟩,⟨⟨(R u92 Z592 92),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u65 Z1704 65),Z5829,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6860,Z2635,Z2635⟩,Z3835⟩,⟨⟨Z803,(R Z5370 u26 26),Z803,Z803⟩,⟨(R (R Z1949 u46 46) u54 54),Z6080,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R Z7470 u99 99),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,(R Z4287 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4424 u32 32) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5406 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2019 71),Z6188,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z7708,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z285,(R (R Z4786 u26 26) u32 32),Z285,Z285⟩,⟨(R u71 Z1161 71),(R Z5602 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,Z6460,Z2259,Z2259⟩,Z3353⟩,⟨⟨Z486,(R (R (R Z4987 u14 14) u32 32) u117 117),Z486,Z486⟩,⟨(R u92 Z1432 92),(R Z5692 u100 100),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6745,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨Z693,(R Z5302 u22 22),Z693,Z693⟩,⟨(R Z1764 u100 100),Z5868,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2693,Z7036,Z2693,Z2693⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4476 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z5437 u32 32),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2093 57),Z6260,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),Z7817,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4834 u32 32) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),(R Z5629 u32 32),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6572,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R u107 Z529 107),(R Z5045 u14 14),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u29 Z1569 29),Z5710,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R Z5326 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1830 40),Z5984,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2827,(R Z7155 u99 99),Z2827,Z2827⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5461,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6328,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5648 u32 32) u117 117),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z6640 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3488⟩,⟨⟨Z577,(R (R (R Z5204 u22 22) u26 26) u117 117),Z577,Z577⟩,⟨Z1640,Z5772,Z1640,Z1640⟩,⟨(R Z2608 u118 118),Z6816,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R (R Z5357 u26 26) u100 100),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1898,Z6024,Z1898,Z1898⟩,⟨(R Z2872 u117 117),(R Z7300 u99 99),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4707,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1019 84),(R Z5503 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z2221 107),Z6396,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3317⟩,⟨⟨(R u65 Z427 65),(R (R Z4945 u14 14) u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5668 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2432 107),Z6712,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3548⟩,⟨⟨(R u29 Z618 29),(R (R Z5247 u22 22) u100 100),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1724,Z5836,Z1724,Z1724⟩,⟨Z2661,(R Z6865 u99 99),Z2661,Z2661⟩,Z3858⟩,⟨⟨Z807,(R (R Z5378 u26 26) u117 117),Z807,Z807⟩,⟨(R (R Z1971 u104 104) u118 118),Z6104,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z7532 u99 99),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,(R Z4293 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4448 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5410 u26 26),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z2036 40),(R Z6208 u99 99),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2962 121),(R Z7769 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4792 u26 26),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5607 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2269 107),Z6480,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3373⟩,⟨⟨Z490,(R (R Z4991 u14 14) u100 100),Z490,Z490⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5696 u100 100),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2493,Z6751,Z2493,Z2493⟩,Z3672⟩,⟨⟨(R Z702 u94 94),(R (R Z5307 u22 22) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1790 u43 43),Z5954,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2703,(R Z7061 u99 99),Z2703,Z2703⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4495 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5441 u32 32),Z910,Z910⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7830 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4839 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),(R Z5633 u32 32),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2323,Z6588,Z2323,Z2323⟩,Z3427⟩,⟨⟨Z546,(R (R Z5053 u14 14) u117 117),Z546,Z546⟩,⟨Z1588,Z5725,Z1588,Z1588⟩,⟨Z2560,(R Z6786 u99 99),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u71 Z739 71),(R (R Z5344 u26 26) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u40 Z1835 40),Z5996,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2836,Z7198,Z2836,Z2836⟩,(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4640,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5484 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2166,Z6344,Z2166,Z2166⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z386 u104 104),Z4901,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1271 121),(R Z5653 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R Z6648 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R u92 Z582 92),(R (R Z5209 u22 22) u32 32),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u1 Z1663 1),Z5780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6849 u99 99),Z2613,Z2613⟩,Z3806⟩,⟨⟨Z790,(R (R Z5361 u26 26) u100 100),Z790,Z790⟩,⟨(R Z1920 u117 117),Z6040,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2876,Z7375,Z2876,Z2876⟩,(R Z4255 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4735 u14 14) u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5587 u32 32) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6416,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3322⟩,⟨⟨Z440,(R (R Z4949 u14 14) u26 26),Z440,Z440⟩,⟨(R u92 Z1373 92),(R Z5680 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2437,(R Z6724 u99 99),Z2437,Z2437⟩,Z3591⟩,⟨⟨(R Z646 u93 93),(R (R Z5253 u22 22) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1734,(R Z5848 u117 117),Z1734,Z1734⟩,⟨(R Z2665 u99 99),Z6872,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3862⟩,⟨⟨Z811,(R Z5391 u26 26),Z811,Z811⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7548 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4303 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4317 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5399 u26 26) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6162,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z7605 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4768 u22 22) u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5593 u32 32) u100 100),Z1114,Z1114⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,Z3328⟩,⟨⟨Z473,(R Z4963 u14 14),Z473,Z473⟩,⟨(R u92 Z1421 92),(R Z5685 u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u107 Z2444 107),Z6735,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3613⟩,⟨⟨Z679,(R Z5275 u22 22),Z679,Z679⟩,⟨Z1756,(R Z5859 u117 117),Z1756,Z1756⟩,⟨Z2671,(R Z6894 u99 99),Z2671,Z2671⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4458 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z5415 u26 26),Z897,Z897⟩,⟨(R u40 (R Z2052 u8 8) 40),Z6228,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7781 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,(R Z4798 u26 26),Z295,Z295⟩,⟨Z1177,(R Z5614 u32 32),Z1177,Z1177⟩,⟨(R u107 Z2278 107),(R Z6506 u99 99),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3384⟩,⟨⟨Z499,(R (R Z4997 u14 14) u100 100),Z499,Z499⟩,⟨(R u30 (R u29 Z1450 29) 30),(R Z5701 u100 100),(R u30 (R u29 Z1450 29) 30),(R u30 (R u29 Z1450 29) 30)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6761,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R Z5314 u26 26) u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨Z2735,(R Z7100 u99 99),Z2735,Z2735⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4526,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5447 u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),Z6296,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z329 71),(R Z4847 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5641 u32 32),Z1223,Z1223⟩,⟨Z2344,(R Z6602 u99 99),Z2344,Z2344⟩,Z3443⟩,⟨⟨Z557,(R (R (R Z5195 u22 22) u26 26) u32 32),Z557,Z557⟩,⟨(R Z1601 u93 93),Z5740,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6792,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R Z5349 u26 26) u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1883,Z6006,Z1883,Z1883⟩,⟨(R Z2850 u23 23),(R Z7258 u99 99),(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4662,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5492,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2183,Z6360,Z2183,Z2183⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z401 1),(R (R Z4929 u14 14) u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 Z1317 92),(R Z5660 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2423 u43 43),Z6672,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3506⟩,⟨⟨(R u92 Z589 92),(R (R Z5239 u22 22) u32 32),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u65 Z1694 65),Z5788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6856 u99 99),Z2632,Z2632⟩,Z3829⟩,⟨⟨Z798,(R Z5367 u26 26),Z798,Z798⟩,⟨(R u40 Z1925 40),Z6068,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2897 40),Z7459,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4275 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4355 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5403 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6176,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7616 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4777 u22 22),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5597 u32 32) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2256,Z6446,Z2256,Z2256⟩,Z3341⟩,⟨⟨Z483,(R (R Z4981 u14 14) u32 32),Z483,Z483⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5689 u100 100) u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u40 Z2459 40),(R Z6741 u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3642⟩,⟨⟨Z687,(R Z5298 u22 22),Z687,Z687⟩,⟨(R Z1760 u100 100),(R Z5864 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2678,Z7012,Z2678,Z2678⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4473 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z5433 u32 32),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7800 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4828 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),(R Z5626 u32 32),(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2295,Z6524,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R Z518 u43 43),(R (R Z5001 u14 14) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5705 u100 100),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6772 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R u7 Z719 7),(R Z5320 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z7148,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z5451 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2145,Z6316,Z2145,Z2145⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1227 84),(R Z5645 u32 32),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2377 126),(R Z6630 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨Z573,(R (R Z5201 u22 22) u26 26),Z573,Z573⟩,⟨(R Z1605 u93 93),Z5750,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,(R Z6811 u99 99),Z2596,Z2596⟩,Z3780⟩,⟨⟨Z758,(R (R Z5353 u26 26) u100 100),Z758,Z758⟩,⟨Z1894,Z6018,Z1894,Z1894⟩,⟨Z2860,(R Z7272 u99 99),Z2860,Z2860⟩,(R Z4210 u22 22)⟩⟩,⟨⟨⟨Z141,Z4684,Z141,Z141⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5499 u117 117),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2188,Z6380,Z2188,Z2188⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4941 u14 14) u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5665 u100 100),Z1355,Z1355⟩,⟨Z2429,Z6702,Z2429,Z2429⟩,Z3545⟩,⟨⟨Z594,(R (R Z5244 u22 22) u32 32),Z594,Z594⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨Z2643,Z6861,Z2643,Z2643⟩,Z3837⟩,⟨⟨Z804,(R Z5372 u26 26),Z804,Z804⟩,⟨Z1955,Z6092,Z1955,Z1955⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7471 u99 99),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4289 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4429 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5407 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z7714 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R (R Z4787 u26 26) u100 100),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5604 u32 32) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2260,Z6464,Z2260,Z2260⟩,Z3355⟩,⟨⟨Z487,(R (R Z4988 u14 14) u32 32),Z487,Z487⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5693 u100 100),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2481,Z6746,Z2481,Z2481⟩,Z3651⟩,⟨⟨Z696,(R (R Z5303 u22 22) u117 117),Z696,Z696⟩,⟨Z1771,(R Z5869 u117 117),Z1771,Z1771⟩,⟨(R u84 Z2696 84),Z7045,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4484 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z5438 u32 32),Z907,Z907⟩,⟨(R u57 Z2102 57),Z6264,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z7827 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4836 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5630 u32 32),Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6574 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u107 Z535 107),(R Z5046 u14 14),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1572,Z5712,Z1572,Z1572⟩,⟨(R u121 Z2547 121),Z6780,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5340 u26 26) u32 32) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1831 40),Z5986,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2828,(R Z7156 u99 99),Z2828,Z2828⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5466,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z2160 u58 58),Z6334,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z365 71),Z4891,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5649 u32 32) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 Z2386 126),(R Z6642 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3489⟩,⟨⟨(R u92 Z578 92),(R (R Z5205 u22 22) u26 26),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1649 92),Z5773,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2610,Z6831,Z2610,Z2610⟩,Z3801⟩,⟨⟨(R (R (R Z784 u8 8) u14 14) u32 32),(R (R Z5358 u26 26) u100 100),(R (R (R Z784 u8 8) u14 14) u32 32),(R (R (R Z784 u8 8) u14 14) u32 32)⟩,⟨Z1899,Z6028,Z1899,Z1899⟩,⟨(R Z2873 u117 117),Z7304,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4718 u117 117),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1023,(R Z5504 u117 117),Z1023,Z1023⟩,⟨(R u107 Z2222 107),Z6400,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3318⟩,⟨⟨(R u65 Z430 65),(R (R Z4946 u14 14) u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5669 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2433 107),Z6713,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3550⟩,⟨⟨(R Z621 u14 14),(R (R Z5248 u22 22) u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1726,Z5840,Z1726,Z1726⟩,⟨(R Z2662 u99 99),(R Z6866 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3859⟩,⟨⟨Z808,(R Z5379 u26 26),Z808,Z808⟩,⟨(R (R Z1974 u104 104) u118 118),Z6112,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z7535,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4295 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4451 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R Z5411 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u40 Z2041 40),Z6212,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2963 121),Z7772,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R Z4793 u26 26),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z5610 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2271 107),Z6484,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3375⟩,⟨⟨Z491,(R (R Z4992 u14 14) u100 100),Z491,Z491⟩,⟨(R u92 Z1439 92),(R Z5697 u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6755,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3689⟩,⟨⟨(R Z703 u94 94),(R (R Z5308 u22 22) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1791 u43 43),Z5956,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2705 84),Z7074,(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4500 u100 100) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z5442 u32 32),Z915,Z915⟩,⟨(R u121 Z2119 121),Z6280,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7832 u99 99),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4842 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,(R Z5636 u32 32),Z1217,Z1217⟩,⟨Z2332,Z6592,Z2332,Z2332⟩,Z3428⟩,⟨⟨Z547,(R Z5054 u14 14),Z547,Z547⟩,⟨Z1589,(R Z5728 u117 117),Z1589,Z1589⟩,⟨Z2570,Z6787,Z2570,Z2570⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R Z5345 u26 26) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u40 Z1836 40),Z5998,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2837,Z7199,Z2837,Z2837⟩,(R (R Z4072 u14 14) u32 32)⟩⟩,⟨⟨⟨Z88,Z4646,Z88,Z88⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5485,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2173,Z6348,Z2173,Z2173⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z387,Z4902,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5655 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R Z6650 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u92 Z584 92),(R (R Z5210 u22 22) u100 100),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u1 Z1672 1),Z5782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6852,Z2619,Z2619⟩,Z3808⟩,⟨⟨Z794,(R (R Z5362 u26 26) u100 100),Z794,Z794⟩,⟨(R Z1921 u117 117),Z6048,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2877 u117 117),(R Z7404 u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4263 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4738 u14 14) u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5588 u32 32) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2238 107),Z6420,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩,⟨⟨(R Z462 u14 14),(R (R Z4950 u14 14) u26 26),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u92 Z1375 92),(R Z5681 u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2438 107),Z6727,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3596⟩,⟨⟨Z647,(R (R (R Z5254 u22 22) u100 100) u117 117),Z647,Z647⟩,⟨Z1743,Z5850,Z1743,Z1743⟩,⟨Z2666,Z6878,Z2666,Z2666⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5394 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6136,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2947 57),Z7562,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4304 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4319 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5400 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6164,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7612 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4771 u22 22) u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5594 u32 32) u100 100) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2253,Z6440,Z2253,Z2253⟩,Z3335⟩,⟨⟨Z476,(R Z4964 u14 14),Z476,Z476⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5686 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u107 Z2446 107),Z6737,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3620⟩,⟨⟨Z680,(R Z5276 u22 22),Z680,Z680⟩,⟨Z1757,Z5860,Z1757,Z1757⟩,⟨Z2672,(R Z6910 u99 99),Z2672,Z2672⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4460 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R Z5416 u26 26),Z899,Z899⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6232,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7792,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z296,(R Z4800 u32 32),Z296,Z296⟩,⟨Z1182,(R Z5615 u32 32),Z1182,Z1182⟩,⟨Z2280,(R Z6508 u99 99),Z2280,Z2280⟩,Z3385⟩,⟨⟨Z514,(R (R (R Z4998 u14 14) u100 100) u117 117),Z514,Z514⟩,⟨(R u30 (R u29 Z1453 29) 30),(R (R Z5702 u100 100) u117 117),(R u30 (R u29 Z1453 29) 30),(R u30 (R u29 Z1453 29) 30)⟩,⟨Z2507,Z6762,Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u7 Z713 7),(R (R Z5315 u26 26) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 Z1823 40),Z5968,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7141,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4533,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u23 23),(R Z5448 u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2128 121),Z6300,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨(R u71 Z330 71),(R Z4848 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5642 u32 32),Z1224,Z1224⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,Z3445⟩,⟨⟨Z564,(R (R (R Z5196 u22 22) u26 26) u100 100),Z564,Z564⟩,⟨(R Z1602 u93 93),Z5741,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6798,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R (R Z5350 u26 26) u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨Z2856,Z7263,Z2856,Z2856⟩,(R (R Z4192 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5493,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2185,Z6368,Z2185,Z2185⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z4937 u14 14) u26 26),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1328 92),(R Z5661 u100 100),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2426 u43 43),Z6694,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3517⟩,⟨⟨Z590,(R (R Z5241 u22 22) u32 32),Z590,Z590⟩,⟨(R u65 Z1695 65),Z5818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6857,Z2633,Z2633⟩,Z3830⟩,⟨⟨Z799,(R Z5368 u26 26),Z799,Z799⟩,⟨(R u40 Z1928 40),(R Z6074 u99 99),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7461 u99 99),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4283 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4358,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5404 u26 26) u117 117),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6180,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7698 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4782 u22 22),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5598 u32 32),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2257,Z6448,Z2257,Z2257⟩,Z3351⟩,⟨⟨Z484,(R (R Z4984 u14 14) u32 32),Z484,Z484⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5690 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u40 Z2463 40),Z6742,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3644⟩,⟨⟨Z689,(R (R Z5299 u22 22) u117 117),Z689,Z689⟩,⟨(R Z1761 u100 100),Z5866,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2680,(R Z7018 u99 99),Z2680,Z2680⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4474 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5435 u32 32),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2089 57),Z6248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z7801 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4831 u32 32),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32),(R Z5627 u32 32),(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32)⟩,⟨Z2310,Z6528,Z2310,Z2310⟩,Z3412⟩,⟨⟨(R Z519 u43 43),(R Z5040 u14 14),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5706 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6775,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R Z5321 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨Z2825,(R Z7152 u99 99),Z2825,Z2825⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4562,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5452 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2151,(R Z6322 u99 99),Z2151,Z2151⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4867,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z5646 u32 32),Z1228,Z1228⟩,⟨(R u126 Z2380 126),(R Z6632 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩,⟨⟨Z574,(R (R Z5202 u22 22) u26 26),Z574,Z574⟩,⟨(R u92 Z1637 92),Z5768,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2602,Z6812,Z2602,Z2602⟩,Z3782⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),(R (R Z5355 u26 26) u100 100),(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨Z1895,Z6020,Z1895,Z1895⟩,⟨Z2868,(R Z7274 u99 99),Z2868,Z2868⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨Z156,(R Z4695 u117 117),Z156,Z156⟩,⟨(R u84 Z1015 84),Z5500,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2216 107),Z6392,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4942 u14 14) u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5666 u100 100),Z1358,Z1358⟩,⟨Z2430,Z6708,Z2430,Z2430⟩,Z3546⟩,⟨⟨Z599,(R (R Z5245 u22 22) u32 32),Z599,Z599⟩,⟨Z1718,(R Z5832 u117 117),Z1718,Z1718⟩,⟨Z2646,Z6862,Z2646,Z2646⟩,Z3840⟩,⟨⟨Z805,(R Z5375 u26 26),Z805,Z805⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7472 u99 99),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4291 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4431 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5408 u26 26) u117 117),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2031 40),Z6200,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2960 121),(R Z7715 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R Z4788 u26 26),Z288,Z288⟩,⟨(R u71 Z1165 71),(R Z5605 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,(R Z6468 u99 99),Z2261,Z2261⟩,Z3357⟩,⟨⟨Z488,(R (R Z4989 u14 14) u32 32),Z488,Z488⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5694 u100 100) u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2484,Z6747,Z2484,Z2484⟩,Z3663⟩,⟨⟨(R Z699 u94 94),(R Z5304 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1787 u43 43),(R Z5871 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2697,(R Z7046 u99 99),Z2697,Z2697⟩,Z3931⟩⟩,⟨⟨⟨Z35,(R Z4486 u100 100),Z35,Z35⟩,⟨Z908,(R (R Z5439 u32 32) u117 117),Z908,Z908⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6266 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3045 121),(R Z7828 u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4837 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5631 u32 32),Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6576 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u107 Z538 107),(R (R Z5047 u14 14) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5713 u117 117),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u121 Z2548 121),Z6784,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R (R Z5341 u26 26) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨Z2830,(R Z7181 u99 99),Z2830,Z2830⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),Z5470,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6340,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4892,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z5651 u32 32),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2388 126),(R Z6644 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3491⟩,⟨⟨(R u92 Z580 92),(R (R Z5206 u22 22) u26 26),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5777,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2611 u118 118),(R Z6832 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3803⟩,⟨⟨Z785,(R (R (R Z5359 u26 26) u100 100) u117 117),Z785,Z785⟩,⟨(R Z1918 u117 117),Z6032,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2874 u117 117),(R Z7370 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4244 u22 22)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4722,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z5505 u117 117),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u107 Z2225 107),Z6404,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R (R Z4947 u14 14) u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1370 92),(R Z5670 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u107 Z2434 107),Z6716,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3572⟩,⟨⟨Z629,(R (R Z5250 u22 22) u100 100),Z629,Z629⟩,⟨Z1729,Z5841,Z1729,Z1729⟩,⟨(R Z2663 u99 99),(R Z6867 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3860⟩,⟨⟨Z809,(R Z5380 u26 26),Z809,Z809⟩,⟨(R Z1975 u118 118),Z6120,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),Z7537,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4298 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4452 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R (R Z5412 u26 26) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z2042 40),Z6218,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2964 121),Z7774,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R Z4795 u26 26) u117 117),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5611 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2272 107),Z6488,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3376⟩,⟨⟨Z492,(R (R Z4994 u14 14) u100 100),Z492,Z492⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5698 u100 100) u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2503 u128 128),Z6756,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3690⟩,⟨⟨(R Z704 u94 94),(R (R Z5309 u22 22) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u40 Z1819 40),Z5958,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u84 Z2707 84),(R Z7075 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4504 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5443 u100 100),Z917,Z917⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6284,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3057 121),Z7842,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4843 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),(R Z5638 u32 32),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,Z6594,Z2334,Z2334⟩,Z3430⟩,⟨⟨Z548,(R Z5055 u14 14),Z548,Z548⟩,⟨Z1597,Z5732,Z1597,Z1597⟩,⟨Z2576,Z6789,Z2576,Z2576⟩,Z3757⟩,⟨⟨(R u71 Z742 71),(R (R Z5346 u26 26) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1837 40),Z6000,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2839,(R Z7208 u99 99),Z2839,Z2839⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4650,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1006 84),Z5487,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2175,Z6350,Z2175,Z2175⟩,Z3211⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5657 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),(R Z6652 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u92 Z586 92),(R (R Z5218 u22 22) u117 117),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u1 Z1674 1),(R Z5783 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6853,Z2620,Z2620⟩,Z3809⟩,⟨⟨Z795,(R Z5363 u26 26),Z795,Z795⟩,⟨(R Z1922 u117 117),Z6052,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2878,(R Z7416 u99 99),Z2878,Z2878⟩,(R (R Z4266 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4739 u14 14) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5590 u32 32) u100 100),Z1103,Z1103⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6422 u99 99),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3325⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4951 u14 14) u26 26),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1379,(R Z5682 u100 100),Z1379,Z1379⟩,⟨(R u107 Z2439 107),Z6731,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3609⟩,⟨⟨(R Z649 u93 93),(R (R Z5255 u22 22) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1744,Z5852,Z1744,Z1744⟩,⟨Z2667,Z6879,Z2667,Z2667⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R Z5395 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6142 u99 99),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7598 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4307 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4320 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5401 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z7614 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4772 u22 22) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5595 u32 32) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2254,Z6442,Z2254,Z2254⟩,Z3337⟩,⟨⟨Z478,(R (R (R Z4979 u14 14) u32 32) u100 100),Z478,Z478⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5687 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2451,Z6739,Z2451,Z2451⟩,Z3632⟩,⟨⟨Z682,(R (R Z5288 u22 22) u117 117),Z682,Z682⟩,⟨Z1758,Z5861,Z1758,Z1758⟩,⟨Z2674,(R Z6964 u99 99),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4464 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R (R Z5431 u32 32) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6236,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z3018,Z7796,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R Z4801 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32),(R Z5616 u32 32),(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32),(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2281,Z6512,Z2281,Z2281⟩,Z3386⟩,⟨⟨(R Z515 u43 43),(R (R Z4999 u14 14) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u30 (R u29 Z1455 29) 30),(R (R Z5703 u100 100) u117 117),(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨(R u57 Z2509 57),Z6764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u7 Z714 7),(R Z5316 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z1824 40),Z5972,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7143,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4535,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R Z5449 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),(R (R Z5643 u32 32) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2346,Z6622,Z2346,Z2346⟩,Z3446⟩,⟨⟨(R Z570 u28 28),(R (R Z5197 u22 22) u26 26),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1603 u93 93),Z5742,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2589,(R Z6799 u99 99),Z2589,Z2589⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R (R Z5351 u26 26) u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1888,Z6014,Z1888,Z1888⟩,⟨Z2858,(R Z7265 u99 99),Z2858,Z2858⟩,(R (R Z4204 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5495 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2186,(R Z6374 u99 99),Z2186,Z2186⟩,Z3257⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4939 u14 14) u26 26) u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5662 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2427 u43 43),Z6696,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3519⟩,⟨⟨(R u92 Z591 92),(R (R Z5242 u22 22) u32 32),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u65 Z1703 65),(R Z5828 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6859,Z2634,Z2634⟩,Z3833⟩,⟨⟨Z800,(R (R Z5369 u26 26) u117 117),Z800,Z800⟩,⟨(R u40 Z1937 40),(R Z6076 u99 99),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2911,Z7464,Z2911,Z2911⟩,(R Z4285 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4422 u32 32) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5405 u26 26),Z864,Z864⟩,⟨(R u71 Z2018 71),Z6184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7705 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4783 u22 22),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u71 Z1158 71),(R Z5600 u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z6452,Z2258,Z2258⟩,Z3352⟩,⟨⟨Z485,(R (R Z4985 u14 14) u32 32),Z485,Z485⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5691 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u40 Z2472 40),Z6744,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3645⟩,⟨⟨Z691,(R Z5301 u22 22),Z691,Z691⟩,⟨(R Z1762 u100 100),Z5867,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2683,Z7032,Z2683,Z2683⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4475 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5436 u32 32),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u57 Z2091 57),Z6252,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3029 57),Z7813,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4832 u32 32),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R Z5628 u32 32) u117 117),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u107 Z523 107),(R Z5044 u14 14),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u29 Z1566 29),(R Z5707 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2541 121),Z6777,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R Z5324 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 Z1829 40),Z5980,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2826,(R Z7154 u99 99),Z2826,Z2826⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4571,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5453 u100 100),Z969,Z969⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6324 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u92 Z3117 92)⟩,⟨⟨(R u71 Z362 71),Z4883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R (R Z5647 u32 32) u117 117),Z1232,Z1232⟩,⟨(R u126 Z2382 126),(R Z6638 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩,⟨⟨(R u92 Z575 92),(R (R Z5203 u22 22) u26 26),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1638 92),(R Z5770 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2607 u118 118),Z6814,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3787⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R (R Z5356 u26 26) u100 100),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1897,Z6022,Z1897,Z1897⟩,⟨Z2869,(R Z7276 u99 99),Z2869,Z2869⟩,(R Z4232 u22 22)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4703,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5502,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u107 Z2219 107),Z6394,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4944 u14 14) u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5667 u100 100),Z1361,Z1361⟩,⟨Z2431,Z6710,Z2431,Z2431⟩,Z3547⟩,⟨⟨(R u29 Z615 29),(R (R Z5246 u22 22) u32 32),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1723,(R Z5834 u117 117),Z1723,Z1723⟩,⟨(R Z2660 u99 99),(R Z6863 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3854⟩,⟨⟨Z806,(R Z5376 u26 26),Z806,Z806⟩,⟨Z1968,Z6100,Z1968,Z1968⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7494 u99 99),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4292 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5409 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z2035 40),(R Z6206 u99 99),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2961 121),Z7728,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R Z4789 u26 26),Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5606 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2262,Z6472,Z2262,Z2262⟩,Z3372⟩,⟨⟨Z489,(R (R Z4990 u14 14) u32 32),Z489,Z489⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5695 u100 100),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2487,Z6749,Z2487,Z2487⟩,Z3666⟩,⟨⟨(R Z701 u94 94),(R Z5306 u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1788,Z5872,Z1788,Z1788⟩,⟨(R u84 Z2699 84),Z7049,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4492 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5440 u32 32),Z909,Z909⟩,⟨(R u121 Z2115 121),(R Z6268 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7829 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4838 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5632 u32 32),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2321 u61 61),Z6580,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨Z540,(R Z5050 u14 14),Z540,Z540⟩,⟨Z1586,Z5715,Z1586,Z1586⟩,⟨(R Z2556 u117 117),Z6785,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩,⟨⟨(R u71 Z736 71),(R (R Z5342 u26 26) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨Z2833,(R Z7195 u99 99),Z2833,Z2833⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4638,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5471,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6342,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z368 71),Z4895,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5652 u32 32),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),(R Z6646 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3493⟩,⟨⟨Z581,(R (R Z5207 u22 22) u26 26),Z581,Z581⟩,⟨Z1659,(R Z5779 u117 117),Z1659,Z1659⟩,⟨(R Z2612 u118 118),Z6848,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3805⟩,⟨⟨Z788,(R (R Z5360 u26 26) u100 100),Z788,Z788⟩,⟨Z1919,Z6036,Z1919,Z1919⟩,⟨(R Z2875 u117 117),Z7373,(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4726,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5507,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6408,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3320⟩,⟨⟨Z436,(R (R (R Z4948 u14 14) u26 26) u117 117),Z436,Z436⟩,⟨(R u92 Z1372 92),(R Z5671 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2435,Z6723,Z2435,Z2435⟩,Z3579⟩,⟨⟨Z632,(R (R Z5252 u22 22) u100 100),Z632,Z632⟩,⟨Z1731,Z5842,Z1731,Z1731⟩,⟨(R Z2664 u99 99),(R Z6868 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3861⟩,⟨⟨Z810,(R Z5381 u26 26),Z810,Z810⟩,⟨(R (R Z1976 u104 104) u118 118),Z6124,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),Z7538,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4300 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4455 u32 32) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z5413 u26 26) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z2044 40),Z6224,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7778 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R Z4796 u26 26),Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5612 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2274 107),Z6492,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3378⟩,⟨⟨Z493,(R (R Z4995 u14 14) u100 100),Z493,Z493⟩,⟨(R u92 Z1443 92),(R Z5699 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6757 u99 99),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3691⟩,⟨⟨Z705,(R Z5310 u22 22),Z705,Z705⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u84 Z2710 84),Z7078,(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z3998 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4506 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5444 u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6288,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7851,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4844 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),(R (R Z5639 u32 32) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z6596,Z2336,Z2336⟩,Z3437⟩,⟨⟨Z550,(R Z5056 u14 14),Z550,Z550⟩,⟨Z1598,Z5733,Z1598,Z1598⟩,⟨(R (R Z2581 u54 54) u58 58),Z6790,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R u71 Z745 71),(R (R Z5347 u26 26) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z6002 u99 99),Z1871,Z1871⟩,⟨Z2842,(R Z7220 u99 99),Z2842,Z2842⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5488,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,Z3231⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5658 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,Z3503⟩,⟨⟨Z587,(R (R (R Z5235 u22 22) u32 32) u100 100),Z587,Z587⟩,⟨(R u1 Z1675 1),(R Z5785 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,Z6854,Z2623,Z2623⟩,Z3823⟩,⟨⟨Z796,(R Z5365 u26 26),Z796,Z796⟩,⟨(R Z1923 u117 117),Z6056,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2885,(R Z7454 u99 99),Z2885,Z2885⟩,(R (R Z4267 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4741 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5591 u32 32) u100 100),Z1105,Z1105⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6424 u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3326⟩,⟨⟨Z467,(R (R Z4953 u14 14) u32 32),Z467,Z467⟩,⟨Z1384,(R (R Z5683 u100 100) u117 117),Z1384,Z1384⟩,⟨(R u107 Z2440 107),Z6733,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3610⟩,⟨⟨(R Z650 u93 93),(R (R Z5256 u22 22) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,Z5854,Z1746,Z1746⟩,⟨Z2668,Z6881,Z2668,Z2668⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5397 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6144 u99 99),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2949 121),Z7601,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4308 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28953 ok28953)
