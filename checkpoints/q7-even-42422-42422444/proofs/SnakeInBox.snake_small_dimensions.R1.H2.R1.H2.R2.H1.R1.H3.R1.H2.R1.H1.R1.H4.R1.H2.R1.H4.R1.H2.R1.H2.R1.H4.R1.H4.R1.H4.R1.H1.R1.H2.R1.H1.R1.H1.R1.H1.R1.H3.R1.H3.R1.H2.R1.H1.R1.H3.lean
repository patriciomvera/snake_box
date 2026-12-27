import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s41819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 123156577386536) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 7453277316283856453644) (lf 15772475619) (lf 15772475619))) (node (node (lf 11342585993) (lf 1116987274916986924) (lf 11342585993) (lf 11342585993)) (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 9150639019429028773972) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621465768) (lf 7969786155846221561878) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11879456909) (lf 1053962168632688730) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 126455917625396) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1103496267310956556) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 8560289137286418513952) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563844233) (lf 918820092602056732) (lf 14563844233) (lf 14563844233)) (node (lf 171528109326376) (lf 8633995066380284166208) (lf 171528109326376) (lf 171528109326376)) (node (lf 999920078253867210) (lf 5534689831825006821388) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8486457129393218813992) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 954875277900152908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65427989127239) (lf 8781587004781436207116) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000834017446539126980612) (lf 105559827677195) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 7896161321232462676012) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 8634112172065223917654) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207851638955) (lf 7969930271034297679894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 1117021359509012586) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 1103472079396962336) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 8560226089090658467876) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 8634058096983858167836) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575583) (lf 9150548936441364922432) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 5682272791614206427148) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8781650087062056714310) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 8634085125178692206632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1035940071327170636) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 8191102047635353419796) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 1044931881915957412) (lf 8855419034664868462636) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1080978823360118928) (lf 9150621008329054142554) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856929839) (lf 7969876230037792391194) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751733905) (lf 9150566944242804670516) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798001593970114710) (lf 1103509466953613406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 7969786166841337839658) (lf 2040055) (lf 2040055))) (node (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 9150620994035402981440) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 7674539165976971395084) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293473) (lf 8781695136252470034526) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1105927) (lf 774711497837576203) (lf 1105927) (lf 1105927)) (node (lf 810740302977712260) (lf 8486313016404165951532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 981901273710936148) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642343) (lf 8560289130689348747284) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 963886877550231636) (lf 1695879) (lf 1695879)) (node (lf 1053936882281627786) (lf 7527136372163099492404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430134467) (lf 1117024657037197412) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8560081971703559094304) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 7822284264148849655836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16376045732) (lf 112163071557696) (lf 16376045732) (lf 16376045732)) (node (lf 16711950553) (lf 7453277314084833198088) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 7674755358550294872112) (lf 2007261) (lf 2007261))) (node (node (lf 10805829787) (lf 8486313014205142695976) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 126458065109076) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212065) (lf 7674584201973245181964) (lf 123710025212065) (lf 123710025212065)) (lf 3326251)))) (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (node (lf 15100813471) (lf 131952670539816) (lf 15100813471) (lf 15100813471)) (node (lf 127008023044291) (lf 131956428636256) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 8781442889593360089100) (lf 15772442787) (lf 15772442787))) (node (node (lf 221195) (lf 954862086109429812) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 11543543852) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 8634058128869695373398) (lf 14027448523) (lf 14027448523)) (node (lf 136355549880488) (lf 7453367393773962166294) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 14026940553) (lf 1053965467167572064) (lf 14026940553) (lf 14026940553)) (node (lf 1062944631225090188) (lf 7822338320538517733428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1103464382010146836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 8191102056431446442020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118757994446996) (lf 7896161312436369653788) (lf 118757994446996) (lf 118757994446996)) (node (lf 1405189058732654632) (lf 8265096213702441074752) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 8560289157077627813956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 8265105207707556298792) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8043744298613848326220) (lf 120410282221763) (lf 120410282221763)) (node (lf 4353927054535982596166) (lf 8560289126291302236172) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 112711552868493) (lf 1053947873035026443) (lf 112711552868493) (lf 112711552868493)) (node (lf 3837138962656239321096) (lf 8634031084182186917932) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 12396716465226540220432) (lf 9150639020528540401750) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1062978719843958954) (lf 8560262110191096102934) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 945840594210685075) (lf 92369446043676) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 62126769446953) (lf 8043744285419708792884) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 1103500666699710496) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 8560289139485441769508) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 8634058116775067467840) (lf 4362592289) (lf 4362592289)) (node (lf 53332690001951) (lf 7231799293808627335180) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 8560262138778398425162) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 1053934678895788072) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 8855473095452583051340) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 7010555462912068419604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 15436144742) (lf 647179) (lf 647179)) (node (lf 1044931881915941000) (lf 8634085127377715462188) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5839167571) (lf 1035951066443448416) (lf 5839167571) (lf 5839167571)) (node (lf 61030076833839) (lf 8781541976481743814682) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295474325) (lf 9150359765465805717532) (lf 14295474325) (lf 14295474325)) (node (lf 864788446778294416) (lf 8855446060660679245876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 66526963769431) (lf 6272523563778688778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 8560262121186212380714) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 774711501595705384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 116561923440716) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 8781343810401557757964) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309861))) (node (node (node (lf 581639) (lf 11274616843) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 105564659515436) (lf 56628003282983) (lf 56628003282983)) (node (lf 8117504253868195217548) (lf 1008922871475208276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454227497) (lf 7305631311597431685142) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1140957193) (lf 1053958868151468039) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1103458883646619656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 7969876233336327274528) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429708439) (lf 8486367050803601473564) (lf 14429708439) (lf 14429708439)) (node (lf 16577454247) (lf 123158187999296) (lf 16577454247) (lf 16577454247)) (node (lf 51683154083914) (lf 7453367386077380771848) (lf 51683154083914) (lf 51683154083914)) (node (lf 7919747166) (lf 8191327243009885143088) (lf 7919747166) (lf 7919747166))) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 119861129461846) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709622460577) (lf 6272640659568023879692) (lf 123709622460577) (lf 123709622460577)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 8265060171711282511912) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575395639430) (lf 16107044964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57181383442500) (lf 7969885229540465754124) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1269899) (lf 98962757812235) (lf 1269899) (lf 1269899)) (node (lf 7046766631) (lf 136350985551916) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 8486511197877514797142) (lf 13893198023) (lf 13893198023)) (node (lf 60480320978986) (lf 8781532967083465801750) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7674638256168252833928) (lf 128649974808587) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 1103486372243030036) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 7453277329477995986980) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 8634031075386093895708) (lf 1269787) (lf 1269787)) (node (lf 12752076954) (lf 8855392024062220468288) (lf 12752076954) (lf 12752076954)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8781560015069509140550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8855401018067335692328) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 9150548943038434689100) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108608643271) (lf 8191075026037589147668) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 14227767303) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 8265105209906579554348) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 8634085152666482901082) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906726061) (lf 6272631660065350516762) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465157) (lf 8264898035527627112476) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494649641645491159056) (lf 8634040095779488186420) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 1103496269055787046) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 8560081975002093977638) (lf 991351) (lf 991351))) (node (node (lf 17594132414484) (lf 1080949679992897564) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691323553) (lf 8486511185782886891584) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 8559964867118130970636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 8560262142076933308496) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 98965106622475) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063587) (lf 9150638995239772962856) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 8781695141208057757862) (lf 8781442893991406600212) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 16107044871) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 1080958476085919788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 8855473106447699329120) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090831) (lf 7453232291282698944544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670533) (lf 7822230220953321111580) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564830864) (lf 1080962874132430900) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 136903762043093) (lf 6272586614173472079880) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528373178456) (lf 7305793455477668479024) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 4228128799) (lf 7084360464600666636328) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 13691027532) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 7453205258689818394636) (lf 53332690018337) (lf 53332690018337)) (lf 3260711))) (node (node (node (lf 1630343) (lf 1116985074618007559) (lf 1630343) (lf 1630343)) (node (lf 10847144907794660253702) (lf 8043645201829859950636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898083468) (lf 1035944469373681748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282196222757368004648) (lf 7674584207470803320854) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 26391299260428) (lf 8855301945472603127860) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216547396) (lf 1103509461182251016) (lf 48384216547396) (lf 48384216547396)) (node (lf 62129386946608) (lf 7969885240535582031904) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805764245) (lf 116558702215196) (lf 10805764245) (lf 10805764245)) (node (lf 16510337190) (lf 131954281152576) (lf 16510337190) (lf 16510337190)) (node (lf 122610379350171) (lf 7969930263337716285448) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 8781695110963702595632) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 8043645199630836695080) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 128657222615126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976446263456) (lf 7453250294686092181516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211577)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 7896161319033439420456) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 136354877866086) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 8781559983183671934988) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 12885426187) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128485) (lf 8486421102795223040044) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 1035945568885309526) (lf 16040714439) (lf 16040714439)) (node (lf 130307900137643) (lf 8191246163922941165590) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1812127763) (lf 136348770959460) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 7896161325630509187124) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 1103503964429336596) (lf 52232641470535) (lf 52232641470535)) (node (lf 64877763379250) (lf 8191237164420267802660) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 120407194837147) (lf 963856088875843612) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 963875880085143616) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 7969660049559096819724) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 8191327255104513048646) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 8634058103580927934504) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 9150566957436944203852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407277777063) (lf 7674584206371291693076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980976582794) (lf 14362402902) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128104984289445) (lf 9150548925446248644652) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178579089) (lf 1080983764853358682) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080994218401956012) (lf 7305676349792728727578) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10182981059645553156100) (lf 6641602571436743295004) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 132503030833321) (lf 981883681524891700) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191327264458147414166) (lf 1103500669920936016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 8560289140584953397286) (lf 974935) (lf 974935))) (node (node (lf 88521223397525) (lf 8855491083462813499420) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 1053947873035321408) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025162959) (lf 6272586616372495335436) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 8781695128555888640080) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 128651921014795) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 7822230229749414133804) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871749) (lf 8634040113371674230868) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 7674755343157132083220) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 8855491092258906521644) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 9150666047623862812768) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913796814) (lf 7010555469509138186272) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1252017190627065862) (lf 8633886960198017777692) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187621) (lf 9150620987438333214772) (lf 3557187621) (lf 3557187621)) (node (lf 16711885015) (lf 7969741112153366380552) (lf 16711885015) (lf 16711885015)) (node (lf 136905708437720) (lf 7674737344151785357360) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375596059) (lf 7896017203845363302440) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 136353133035596) (lf 15235375299) (lf 15235375299)) (node (lf 53332622901280) (lf 8781370831999322030092) (lf 53332622901280) (lf 53332622901280)) (lf 3195179))) (node (node (node (lf 9740061023700435124228) (lf 954857684640038923) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15503532199) (lf 8633941012189639344172) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 8634112170965712289876) (lf 6376005711) (lf 6376005711)) (node (lf 132506789404841) (lf 7010555464011580047382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1103472078054785036) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507192074417) (lf 8560226086891635212320) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942551) (lf 126454307012636) (lf 14563942551) (lf 14563942551)) (node (lf 4362510377) (lf 8043699256020504772672) (lf 4362510377) (lf 4362510377)) (node (lf 122610245066955) (lf 8560262102494514708488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 8560289153779092930622) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 9150449844055423057960) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 14630551642) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 8560054939110678544396) (lf 7181475939) (lf 7181475939)) (lf 3326265))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 11275108392) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504854511622) (lf 15033204832) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 7674638245168773726220) (lf 15504007363) (lf 15504007363))) (node (node (lf 756683911430455428) (lf 12080701492) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 9150666041026793046100) (lf 6375989319) (lf 6375989319)) (node (lf 131957033582760) (lf 8560081966206000955414) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 14026940557) (lf 1053962166686400523) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 128654940913716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1103503963892465676) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587536) (lf 8781650066171335786528) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563942537) (lf 8486421093999130017820) (lf 14563942537) (lf 14563942537)) (node (lf 171531867521076) (lf 9150503900445091135552) (lf 171531867521076) (lf 171531867521076)) (node (lf 999920078253867162) (lf 5682263784414951669772) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8634031081983163662376) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 8486457149184428113996) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273252903) (lf 8191327223218675843084) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321394720901) (lf 105562445217856) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046832169) (lf 8265096202707324796972) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192781) (lf 8855473100950141190230) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986469458690250) (lf 8191291199919214952470) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403111059) (lf 6346436651858344083484) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8634031088580233429044) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 1103478676466827296) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 8191327236412815376420) (lf 2023635) (lf 2023635))) (node (node (lf 14698143899) (lf 9150566931048665137180) (lf 14698143899) (lf 14698143899)) (node (lf 1564831) (lf 8265123235300205346880) (lf 1564831) (lf 1564831)) (node (lf 53332690034775) (lf 5903633720499123699724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 8781695123058330501190) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 8855446054063609479208) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 1053954470105088076) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 6494019607249497178132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 9150566939844758159404) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1080987069898670224) (lf 8855491117547673960538) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211047) (lf 8781532969282489057306) (lf 7584211047) (lf 7584211047))) (node (node (lf 117110136283283) (lf 774704904525938716) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 1008905279289163828) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 1103512766159634536) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8781541985277836836906) (lf 16577781975) (lf 16577781975))) (node (node (lf 990879889489084564) (lf 7822194198753371848744) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 8855491103254022799424) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 7969687071156861091852) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326241))) (node (node (node (lf 73735) (lf 864783491727163403) (lf 73735) (lf 73735)) (node (lf 810742502000967812) (lf 8633886968994110799916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 8486484175180238897236) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243881) (lf 8781695095570539806740) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 7822284277342989189172) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9150639029324633423974) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8781442900588476366880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237139) (lf 8043645193033766928412) (lf 1237139) (lf 1237139)) (node (lf 16376045716) (lf 116561118134336) (lf 16376045716) (lf 16376045716)) (node (lf 1117015867454570708) (lf 7969786148149640167432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1941725) (lf 7969903263730184568880) (lf 1941725) (lf 1941725))) (node (node (lf 10805829783) (lf 8633886966795087544360) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 128657088397396) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 8191093036038052151308) (lf 123710025179345) (lf 123710025179345)) (lf 3178801)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 136350717116456) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 1053968771877191842) (lf 7453340366678639755276) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 352267) (lf 1008905281637974068) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 126455380754476) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 8855419057754612645974) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 7674728322658879438870) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 1053965465221333003) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8043699249423435006004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1103469879568367636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 7231889378995314442276) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118757323341960) (lf 8265096193911231774748) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819194011) (lf 954868680830386240) (lf 12819194011) (lf 12819194011)) (node (lf 15101305051) (lf 6272559594774731063308) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 963862685945610280) (lf 3422871587) (lf 3422871587)) (node (lf 129206375243971) (lf 8265105227498765598796) (lf 129206375243971) (lf 129206375243971)) (node (lf 4353927054535982596134) (lf 8781325800401094754324) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 95118293049477) (lf 1080969471201902599) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824421) (lf 8855392013067104190508) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 9150666042126304673878) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1071985919098699946) (lf 8781623039076013375510) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1220629) (lf 7527028272577902870556) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8265105214304626065460) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 1103503965234642976) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 8781695104366632828964) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 8855419045659984740416) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338079) (lf 7305586270103599759372) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 8781623067663315697738) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1080956277062664232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 43985633099844) (lf 9150621000632472748108) (lf 43985633099844) (lf 43985633099844)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385031) (lf 15435874315) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1053965465221365856) (lf 6107603027) (lf 6107603027)) (node (lf 7449960495) (lf 8781559990880253329434) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147925125) (lf 7084360458003596869660) (lf 12147925125) (lf 12147925125)) (node (lf 1080969475564863656) (lf 9150593965840568942644) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769429) (lf 7231754255613330292744) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147497) (lf 8781623050071129653290) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302559) (lf 8486276985408123666472) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 6272613637970259607564) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162407))) (node (node (node (lf 1122439) (lf 92365687947275) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 7527136367765052981292) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8707800064226900869260) (lf 8634085149367948017748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738601) (lf 7674566193072293806102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 1053958870097805396) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309604) (lf 864790091213045812) (lf 26391299309604) (lf 26391299309604)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 62129789796432) (lf 8191237162221244547104) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1761431) (lf 8633941003393546321948) (lf 1761431) (lf 1761431)) (node (lf 16577454231) (lf 12885721152) (lf 16577454231) (lf 16577454231)) (node (lf 51683154083866) (lf 7674728314962298044424) (lf 51683154083866) (lf 51683154083866)) (node (lf 7919747134) (lf 8560262124484747264048) (lf 7919747134) (lf 7919747134))) (node (node (lf 12819095707) (lf 7527136365566029725736) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 123159664394326) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764496) (lf 7453232280287582666764) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 8633995053186144632872) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575865442438) (lf 16643981412) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57181383442468) (lf 8781541968785162420236) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1400971) (lf 1053941277911760948) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 7896125292435443646508) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 8634085150467459645526) (lf 14966972619) (lf 14966972619)) (node (lf 60480320782378) (lf 7453376400973216923670) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1204243) (lf 131950455947364) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 8633995059783214399540) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1103489670777962516) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 8560081973902582349860) (lf 811091) (lf 811091))) (node (node (lf 10404098780955983101962) (lf 8855392004271011168284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1392794) (lf 9150539929242110165056) (lf 1392794) (lf 1392794)) (node (lf 15101305045) (lf 7305577262904345001996) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 7969930297422576746566) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 9150548923247225389096) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 8486484170782192386124) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608643239) (lf 8560009907512451268628) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104984289447) (lf 963864884968865836) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353743) (lf 9150593986731289870426) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 7453223280784909303834) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190509573) (lf 756690506016423964) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494649641645356941328) (lf 8855401024664405458996) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609976533143) (lf 1103496269726875696) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 7453340380972290916390) (lf 8121147495) (lf 8121147495))) (node (node (lf 17594132414476) (lf 1116978477548732444) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115624206496) (lf 8634085138372831739968) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195735) (lf 8781325796003048243212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 8781623070961850581072) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 1105931) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 9150666016837537234984) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301387) (lf 8043744303011894837332) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076843046387410583718) (lf 8191237155624174780436) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 16107233392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 1116987273641754668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 9150621011627589025888) (lf 5839151171) (lf 5839151171)) (node (lf 132507192058063) (lf 6494019613846566944800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 8043591149838238384156) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 1116991671688265780) (lf 3557187619) (lf 3557187619)) (node (lf 14564384981) (lf 7453223270889304653832) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 7969876242132420296752) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375612447) (lf 98967321215016) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7969714092754625363980) (lf 53332689952801) (lf 53332689952801)) (lf 3309863))) (node (node (node (lf 1122313) (lf 1116985074618007563) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 8265006130714777223212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1053958868151599188) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044840) (lf 8560027923010472411158) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288473609) (lf 981902375571374166) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 48384216547348) (lf 1103463281961631756) (lf 48384216547348) (lf 48384216547348)) (node (lf 132507192107241) (lf 8781541979780278698016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659209) (lf 117658213859356) (lf 10134659209) (lf 10134659209)) (node (lf 16510337174) (lf 136352327729216) (lf 16510337174) (lf 16510337174)) (node (lf 121510733439179) (lf 8560226073697495678984) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 7674737351848366751806) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 8265006128515753967656) (lf 14966841503) (lf 14966841503)) (node (lf 112163408068740) (lf 131955757547606) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013430876934635680) (lf 7674611223571009454092) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227961)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 8043735271623384268840) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 131957099724906) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273482311) (lf 7969930265536739541004) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42334217805837) (lf 954868683447631936) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751766537) (lf 8633995055385167888428) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 1053959967663226966) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962059) (lf 8781541974282720559126) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3025491222364862709779) (lf 1053968765702455398) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 1103512760522489876) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023669) (lf 8781532974780047196196) (lf 2023669) (lf 2023669))) (node (node (lf 10537361555) (lf 8634040082585348653084) (lf 10537361555) (lf 10537361555)) (node (lf 1432179870104141854) (lf 8486466149786613104704) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832803997) (lf 8191020978444014092300) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8560262136579375169606) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 1017906985415508131) (lf 9150566937645734903848) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8634058124478226456714) (lf 8486511192379956658252) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135805324288199) (lf 8191093040436098662420) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980775231620) (lf 14362435670) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 128104447385737) (lf 981879283478380588) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353681) (lf 1117012562409193562) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 7084324429206577840156) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 8486484157588052852788) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571222) (lf 1103509466014089296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 8781695105466144456742) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 9150638988642703196188) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953452704) (lf 1080969471202197568) (lf 12953452704) (lf 12953452704)) (node (lf 123710025162911) (lf 6493947545257412608012) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 8560289168072744091736) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 1008892087498440732) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243941) (lf 8191291198819703324692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 1080990361923141732) (lf 14295916739) (lf 14295916739)) (node (lf 131957436268750) (lf 7231916398394055458848) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10256777031044682629126) (lf 9150395794262824747036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187605) (lf 8855491096656953032756) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930389) (lf 8560036922513145774088) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521933528) (lf 7969885249331675054128) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228112407) (lf 8043591156435308150824) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 117661971955796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332622835744) (lf 6272631652368769122316) (lf 53332622835744) (lf 53332622835744)) (lf 3244331))) (node (node (node (lf 1188972292462395396) (lf 1008900880973791243) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15503515811) (lf 8855301941074556616748) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 8855473099850629562452) (lf 7449747535) (lf 7449747535)) (node (lf 136904835915945) (lf 7231916392896497319958) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436219409) (lf 1053959969609433174) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125925) (lf 119858847760436) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 1103478675124649996) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 8781587015776552484896) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563860617) (lf 128653330300956) (lf 14563860617) (lf 14563860617)) (node (lf 8120705077) (lf 8265060184905422045248) (lf 8120705077) (lf 8120705077)) (node (lf 122610245066907) (lf 8781623031379431981064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 8781541999571487998020) (lf 3293443) (lf 3293443))) (node (node (lf 10625612834976808796176) (lf 112161460944936) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 126458467762266) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778806339) (lf 8781415867995595816972) (lf 6778806339) (lf 6778806339)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 126455112319016) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 126458870415456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 7969786150348663422988) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 12080021515) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 119858310889516) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 981902373222563926) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093864) (lf 8781442895090918227990) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 131953475846196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1103509461450686476) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 8781695102167609573408) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87970997764232) (lf 8633995046589074866204) (lf 87970997764232) (lf 87970997764232)) (node (lf 171531867422760) (lf 7896161332227578953792) (lf 171531867422760) (lf 171531867422760)) (node (lf 999920078253801626) (lf 5903624713299868942348) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8855392010868080934952) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 8634031101774372962380) (lf 120410416455883) (lf 120410416455883)) (node (lf 65428391780423) (lf 8560262104693537964044) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112709673787525) (lf 1053947873035026439) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727649128457) (lf 954857685714108460) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192721) (lf 9150621006130030886998) (lf 62128917192721) (lf 62128917192721)) (node (lf 1071986469458690218) (lf 8560226081394077073430) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161207443) (lf 6641584557038233780252) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 8855392017465150701620) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 1103489671583268896) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 8560262117887677497380) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1008892085149630492) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 981890278594658368) (lf 1581121) (lf 1581121)) (node (lf 6510338139) (lf 6272568601973985820684) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 8191291228506517274698) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 9150593959243499175976) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1117004865827799116) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 7453250299084138692628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 1106020) (lf 253963) (lf 253963)) (node (lf 1044928033423917192) (lf 1008900881242652716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898653840) (lf 9150639022727563657306) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584210991) (lf 7453376403172240179226) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312389) (lf 8486276978811053899804) (lf 10537312389) (lf 10537312389)) (node (lf 132503030800529) (lf 8486511179185817124916) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 7674755355251759988778) (lf 2023655) (lf 2023655))) (node (node (lf 990879889489084556) (lf 7895981175048344272936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 9150639008433912496192) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708973726) (lf 8191048000041778364428) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195173))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (node (lf 810742502202318980) (lf 8855247897879028072492) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323533) (lf 8634058127770183745620) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500754985) (lf 6493974572352735019030) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927828394321723526) (lf 116557293060180) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 26941055131685) (lf 7896071253637961613364) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 7305793446681575456800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 8265006121918684200988) (lf 14429642899) (lf 14429642899)) (node (lf 134152566636692) (lf 117660629778496) (lf 134152566636692) (lf 134152566636692)) (node (lf 1794139) (lf 8191147077034557440008) (lf 1794139) (lf 1794139)) (node (lf 16376496348) (lf 7969930285327948841008) (lf 16376496348) (lf 16376496348))) (node (node (lf 12819112095) (lf 8855247895680004816936) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 131955623329876) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 8560027917512914272268) (lf 123710025179297) (lf 123710025179297)) (lf 3211569)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 7896125290236420390952) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 15435874404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139264581) (lf 7453376395475658784780) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 614411) (lf 98962757812231) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 128654404042796) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 9150566962934502342742) (lf 14966989007) (lf 14966989007)) (node (lf 61030076604459) (lf 8191237156723686408214) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1103473178103300116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947))) (node (node (lf 118757994446984) (lf 954848889621086236) (lf 118757994446984) (lf 118757994446984)) (node (lf 1556650) (lf 8486457142587358347328) (lf 1556650) (lf 1556650)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7674755370644922777670) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 8486466136592473571368) (lf 6644097059) (lf 6644097059)) (node (lf 129207314784459) (lf 963882477154910284) (lf 129207314784459) (lf 129207314784459)) (node (lf 4353900032388126785574) (lf 7231844334202947633172) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 112710479093893) (lf 13690830855) (lf 112710479093893) (lf 112710479093893)) (node (lf 92919941079177) (lf 9150539918246993887276) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078771728) (lf 1008926170010091610) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177963) (lf 8781695096670051434518) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190509587) (lf 7822176177757792567324) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 963869283015376948) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631495) (lf 1103509462792863776) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 7453277330577507614758) (lf 2007221) (lf 2007221))) (node (node (lf 15944730714125) (lf 1035913683048103964) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 9150566950839874437184) (lf 4362477601) (lf 4362477601)) (node (lf 6376087639) (lf 7453160222693544607756) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 8781695125257353756746) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1116985074618499112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43985633099788) (lf 8855491109851092566092) (lf 43985633099788) (lf 43985633099788)) (node (lf 9076870068535266394310) (lf 7969786154746709934100) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 15704342539) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 1035922479141126188) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933443) (lf 1080987063388242016) (lf 5704933443) (lf 5704933443)) (node (lf 110620845065368920025317422) (lf 7969930273233320935450) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 98966515908636) (lf 14295408773) (lf 14295408773)) (node (lf 1080961228892078224) (lf 1035926877187637300) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1549304248956297302) (lf 7453115184498247565320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147481) (lf 7674701315354766327856) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214846491) (lf 8633850937998068514856) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 119860458373196) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 6493974566855176880140) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 1237127) (lf 1080956277062172679) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 8855446078252865290324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642281) (lf 7969714098252183502870) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 1053958868151468043) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309580) (lf 8486367063997741006900) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734814781461) (lf 1103469878763061256) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129789796400) (lf 8781532972581023940640) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14429642899) (lf 9150449837458353291292) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 126456722931776) (lf 16577257623) (lf 16577257623)) (node (lf 51683154018330) (lf 7674755336560062316552) (lf 51683154018330) (lf 51683154018330)) (node (lf 7919616062) (lf 8781623053369664536624) (lf 7919616062) (lf 7919616062))) (node (node (lf 14966579355) (lf 7822284270745919422504) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 14362116182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764448) (lf 6494019602851450667020) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326257)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 8855355982071061905448) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489704943750) (lf 128658296356966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 55531914428452) (lf 8191264172823892541452) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1663115) (lf 1053941275965161483) (lf 1663115) (lf 1663115)) (node (lf 3288670245) (lf 8265060173910305767468) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 8855446079352376918102) (lf 16040714443) (lf 16040714443)) (node (lf 58830449360938) (lf 7674737329858134196246) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1543675923) (lf 131948912345099) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 8855355988668131672116) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1103490770289606676) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7305793448880598712356) (lf 811059) (lf 811059))) (node (node (lf 10404368998033136959498) (lf 9150539909450900865052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752076954) (lf 8043744292016778559552) (lf 12752076954) (lf 12752076954)) (node (lf 15101305037) (lf 7453151215494289850380) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 8191291226307494019142) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 981877084455125032) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 8634058123372137234508) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726957799) (lf 7231862348601457147924) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7526974222789667537028) (lf 14227767307) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447402121) (lf 8486466138791496826924) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353741) (lf 1035947767908565082) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 7453232287984164061210) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 8633832917002489233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 9150548929844295155764) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068439) (lf 1103509463866605616) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 8191327237512327004198) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944663597068) (lf 8634112140179386712092) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953567408) (lf 9150593972437638709312) (lf 12953567408) (lf 12953567408)) (node (lf 123710025195727) (lf 6051225687487578062860) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 8560289163674697580624) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 7084360466799689891884) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 8265105231896812109908) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 7674737328758622568468) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 16107044875) (lf 1187979) (lf 1187979)) (node (lf 10994736874783114616842) (lf 8634112148975479734316) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839151123) (lf 8855491120846208843872) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 7453250305681208459296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957683957892) (lf 810733701544968220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 8634112153373526245428) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930391) (lf 6494001586253917896712) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 8560172052492199690288) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080595991) (lf 7527082322370501181480) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 128656551526476) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 8191075021639542636556) (lf 53332287299617) (lf 53332287299617)) (lf 3326247))) (node (node (node (lf 9740061023700435124228) (lf 864785690750451723) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766243) (lf 864785693166534700) (lf 11342766243) (lf 11342766243)) (node (lf 5436465227) (lf 1080980466318475348) (lf 5436465227) (lf 5436465227)) (node (lf 13282196226605860028456) (lf 6494019608349008805910) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734747664404) (lf 1103466580496564236) (lf 46734747664404) (lf 46734747664404)) (node (lf 132507192107185) (lf 7969930276531855818784) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 16510140566) (lf 7822338327135587500096) (lf 16510140566) (lf 16510140566)) (node (lf 121510733439131) (lf 8781587002582412951560) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 7969885257028256448574) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 864783494143279144) (lf 1318945) (lf 1318945)) (node (lf 116561454579844) (lf 136353804124246) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859683) (lf 7969759128750899150860) (lf 1859683) (lf 1859683)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 8265096200508301541416) (lf 123708011454609) (lf 123708011454609)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 8191291194421656813580) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232839) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766629) (lf 8855355984270085161004) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 1080981565830103126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411962027) (lf 7674755344256643710998) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 1117019160485757030) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1103496267982045206) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 7969903257133114802212) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 9150548916650155622428) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581247) (lf 8634040102376557953088) (lf 1581247) (lf 1581247)) (node (lf 14832738461) (lf 8559955859918876213260) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 8781623065464292442182) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1008898682219397160) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 8634085144969901506636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135805324288167) (lf 8560027921910960783380) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 139275) (lf 15033171975) (lf 139275) (lf 139275)) (node (lf 128104984289417) (lf 8486484153190006341676) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898670284) (lf 8634112174264247173210) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856929895) (lf 7305703371390492999706) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925139) (lf 94568469331996) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607917) (lf 8634058110177997701172) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 1103503968992739416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 7010555475006696325162) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682651) (lf 9150666010240467468316) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 1116998268758032448) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 7305604284502109274124) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 8781650096957661364312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 85770967482396) (lf 13221798021) (lf 13221798021)) (node (lf 810742502202319010) (lf 8264952087519248678956) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849485) (lf 9150548947436481200212) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500755045) (lf 8560226080294565445652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 15772000427) (lf 9150666019036560490540) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 1117019159478976612) (lf 14295916691) (lf 14295916691)) (node (lf 131957436235982) (lf 7305703374689027883040) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1252047976952643590) (lf 105563585773596) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3557072917) (lf 9150639001836842729524) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 7453250292487068925960) (lf 15101272277) (lf 15101272277)) (node (lf 136905574121688) (lf 8191246178216592326704) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6375596055) (lf 8264952085320225423400) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 53332220182560) (lf 7010501415318493364236) (lf 53332220182560) (lf 53332220182560)) (lf 3260715))) (node (node (node (lf 1188972292932182022) (lf 94564711235595) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1035920284480454790) (lf 9150449846254446313516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214727) (lf 9150621005030519259220) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803241) (lf 7305703369191469744150) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731940489) (lf 1117010364392734806) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 1103486371706159116) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507057856689) (lf 8560262115688654241824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805747849) (lf 131951865233436) (lf 10805747849) (lf 10805747849)) (node (lf 8120606761) (lf 918839883811356736) (lf 8120606761) (lf 8120606761)) (node (lf 122610245001371) (lf 8560289124092278980616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7969930296323065118788) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 116559507521576) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512300269574) (lf 128657491050586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778806307) (lf 7010555458514021908492) (lf 6778806307) (lf 6778806307)) (lf 3244351))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 128654135607336) (lf 12953329823) (lf 12953329823)) (node (lf 127007486173379) (lf 128657893703776) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442819) (lf 8560081960708442816524) (lf 15772442819) (lf 15772442819))) (node (node (lf 106507) (lf 12080734260) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 8486484176279750525014) (lf 7449862223) (lf 7449862223)) (node (lf 1117024664621465768) (lf 7305793441184017317910) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11879456905) (lf 123152013983755) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 136351522422836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 1103512759985618956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 7453232293481722200100) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972865490509791368) (lf 9150503880653881835548) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 171531867521064) (lf 8043735284817523802176) (lf 171531867521064) (lf 171531867521064)) (node (lf 990912328639266970) (lf 6051198665889813790732) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 8781623064364780814404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 9150539916047970631720) (lf 3422855203) (lf 3422855203)) (node (lf 129206509478091) (lf 9150539935839179931724) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029808136231) (lf 8781623033578455236620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 1053947874981527616) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766601) (lf 8486457131592242069548) (lf 7046766601) (lf 7046766601)) (node (lf 12396644407632502292496) (lf 8855491115348650704982) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071986469458493610) (lf 8781587010278994346006) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161240211) (lf 7084306414808068325404) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 9150539922645040398388) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 1103496268653133856) (lf 122610110881943) (lf 122610110881943)) (node (lf 135256306630866) (lf 8781623046772594769956) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 8043492070650799079562) (lf 8634085118581622439964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592305) (lf 8486484164185122619456) (lf 4362592305) (lf 4362592305)) (node (lf 6510338135) (lf 6493929530858903093260) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 8191327257303536304202) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 1035920280117870632) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8634112166567665778764) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 8781415872393642328084) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 819211) (lf 385035) (lf 385035)) (node (lf 1044931881915957384) (lf 8486511174787770613804) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1728595) (lf 9150666044325327929434) (lf 1728595) (lf 1728595)) (node (lf 7449960551) (lf 7674737332057157451802) (lf 7449960551) (lf 7449960551))) (node (node (lf 12147990677) (lf 8633850931400998748188) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 8634085131775761973300) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882133) (lf 5682227753418909384712) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 8191264189316566958122) (lf 2023639) (lf 2023639))) (node (node (lf 990878240020267148) (lf 8264916056523206393896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 9150666030031676768320) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708908190) (lf 8559982881516640485388) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227941))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 9150566961834990714964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 7231844335302459260950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 116554944118795) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 8043645206227906461748) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 9150666053121420951658) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 7674728328156437577760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302679) (lf 864776897073512476) (lf 1302679) (lf 1302679)) (node (lf 12819161239) (lf 119859653066816) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 8560081958509419560968) (lf 52232909840411) (lf 52232909840411)) (node (lf 7449862207) (lf 8560226095687728234544) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966595743) (lf 9150395800859894513704) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 136353669906516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890961617) (lf 8781388846397831544844) (lf 123709890961617) (lf 123709890961617)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 8043699242826365239336) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 15704342628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139018789) (lf 7674737324360576057356) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155211) (lf 98965107015732) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 131952938975276) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 1008923970986836054) (lf 16040730831) (lf 16040730831)) (node (lf 60480320979018) (lf 8560172038198548529174) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14027202705) (lf 1117015860944044043) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 918833286741590068) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1103478675661520916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931))) (node (node (lf 118757994430600) (lf 8486457122796149047324) (lf 118757994430600) (lf 118757994430600)) (node (lf 1556634) (lf 8634031095177303195712) (lf 1556634) (lf 1556634)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 8191264204709729747014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8634040089182418419752) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 8634040108973627719756) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407277777123) (lf 7674566191972782178324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552835717) (lf 13690830859) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402149) (lf 8043744281021662281772) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573325) (lf 8486511200076538052698) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906726093) (lf 7305631313796454940698) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801122323) (lf 7895963154052764991516) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 8486466143189543338036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 118211661586583) (lf 1103509463061299236) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 1053928081826021404) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 1008911876358930496) (lf 35738289045536) (lf 35738289045536)) (node (lf 6376087583) (lf 7674521151578461880332) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 8191327260602071187536) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 85770966892555) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 8855473075661373751336) (lf 95119098552483) (lf 95119098552483)) (node (lf 42336164282380) (lf 9150639015030982262860) (lf 42336164282380) (lf 42336164282380)) (node (lf 9076870068535266394278) (lf 8560081965106489327636) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 15704612970) (lf 647199) (lf 647199)) (node (lf 58826892337187) (lf 1053936877919043628) (lf 58826892337187) (lf 58826892337187)) (node (lf 5704933395) (lf 1117015860944076896) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090855) (lf 8560027928508030550048) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295670933) (lf 7527082315773431414812) (lf 14295670933) (lf 14295670933)) (node (lf 1080969475564863632) (lf 1053941275965554740) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 7674476113383164837896) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121032793) (lf 7969849220534656024624) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214846487) (lf 9150359772062875484200) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 123158993305676) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7305631306099873546252) (lf 53332690018385) (lf 53332690018385)) (lf 3227943))) (node (node (node (lf 1368199) (lf 1080956277062172683) (lf 1368199) (lf 1368199)) (node (lf 10847144904496058220550) (lf 7896071249239915102252) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040680) (lf 8781370837496880168982) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 24741830492172) (lf 8633941016587685855284) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933972254741) (lf 1103496267042521096) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129789599792) (lf 7674737335355692335136) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14429708439) (lf 112160655638556) (lf 14429708439) (lf 14429708439)) (node (lf 12752044182) (lf 128655746220096) (lf 12752044182) (lf 12752044182)) (node (lf 50033282596890) (lf 8781559980984648679432) (lf 50033282596890) (lf 50033282596890)) (node (lf 7382745150) (lf 8560289146082511536176) (lf 7382745150) (lf 7382745150))) (node (node (lf 12819095703) (lf 7896071247040891846696) (lf 12819095703) (lf 12819095703)) (node (lf 116561924366530) (lf 126458199326806) (lf 116561924366530) (lf 116561924366530)) (node (lf 1013431976714698912) (lf 7305676342096147333132) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178809)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 9150503887250951602216) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (node (lf 57181383196708) (lf 8560199054298754662412) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 918828888695078956) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 9150593984532266614870) (lf 14966972615) (lf 14966972615)) (node (lf 131407546245291) (lf 7969885235038023893014) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812111379) (lf 136348502524004) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1103496267847827476) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7674728330355460833316) (lf 679987) (lf 679987))) (node (node (lf 10671595675) (lf 8265105201110486532124) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 7674512144379207122956) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 8781587036667273412678) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 8486484150990983086120) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8855419052257054507084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777095) (lf 7305649324896429572116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318121808009) (lf 8634040091381441675308) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 1053962166686482522) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906480301) (lf 6494019610548032061466) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931262867980292) (lf 9150341751067296202780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318390276241) (lf 8265123228703135580212) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571270) (lf 1103509464806129726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 8560262118987189125158) (lf 974951) (lf 974951))) (node (node (lf 17594132365324) (lf 9150620974244193681436) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953567392) (lf 1035933474257403968) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195679) (lf 6125012663782550487052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 8781650092559614853200) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 9060515851) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 98967589650476) (lf 95119098552453) (lf 95119098552453)) (node (lf 121509793849541) (lf 963886875201421396) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 8781541973183208931348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (node (lf 10994736874783047434250) (lf 9150620983040286703660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430150867) (lf 9150639026026098540640) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268774) (lf 8781415878990712094752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1237015) (lf 8486313007608072929308) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 7453232278088559411208) (lf 15101272279) (lf 15101272279)) (node (lf 136905708437736) (lf 7453376415266868084784) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 4228112411) (lf 7822230227550390878248) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901328) (lf 8560009903114404757516) (lf 53332622901328) (lf 53332622901328)) (lf 3162411))) (node (node (node (lf 1188959098322862084) (lf 11543085067) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127004935774371) (lf 8486367059599694495788) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465223) (lf 1117009263874310228) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803303) (lf 8781415873493153955862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 117656804687958) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 48384216432660) (lf 1103469879031496716) (lf 48384216432660) (lf 48384216432660)) (node (lf 132507192074449) (lf 8191291205416773091360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805764233) (lf 10469802012) (lf 10805764233) (lf 10805764233)) (node (lf 135252682260630) (lf 7896125303430559924288) (lf 135252682260630) (lf 135252682260630)) (node (lf 121510733373595) (lf 8191327221019652587528) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 8781623061066245931070) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 8633941009990616088616) (lf 53330676293663) (lf 53330676293663)) (node (lf 116561924366468) (lf 123159932829786) (lf 116561924366468) (lf 116561924366468)) (node (lf 6913040483) (lf 8191120057635816423436) (lf 6913040483) (lf 6913040483)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 954855486690852904) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 8560226075896518934540) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 105562176782400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 9150503889449974857772) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1117010363385938006) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 8781559988681230073878) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 1080992562489983082) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 954862083760619572) (lf 7449600047) (lf 7449600047)) (node (lf 4353854988144777773078) (lf 1103509462121775126) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 2007251) (lf 8560199067492894195748) (lf 2007251) (lf 2007251))) (node (node (lf 14698127515) (lf 981870487385358364) (lf 14698127515) (lf 14698127515)) (node (lf 12953575583) (lf 8855401031261475225664) (lf 12953575583) (lf 12953575583)) (node (lf 8265136760400524181660) (lf 8781316788803793485836) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293455) (lf 8560289158177139441734) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8486511172588747358248) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058124478159274122) (lf 9150593979034708475980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608413863) (lf 7453232284685629177876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 8634058105779951190060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1008921229322190992) (lf 8855473103149164445786) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211051) (lf 7969786158045244817434) (lf 7584211051) (lf 7584211051))) (node (node (lf 14295408787) (lf 7527046286976412385308) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 8855419039062914973748) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 1103509466550960216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 7305703380186586021930) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 7084324435803647606824) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8634112159970596012096) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 7453178237092054122508) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 8781695132953935151192) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 1053928083772227612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 774711505958748292) (lf 810742497637990444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121510062301381) (lf 8265123246295321624660) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498665) (lf 8781587009179482718228) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302663) (lf 112156897542155) (lf 1302663) (lf 1302663)) (node (lf 15771984035) (lf 105565196386356) (lf 15771984035) (lf 15771984035)) (node (lf 14698602707) (lf 1117021358502264932) (lf 14698602707) (lf 14698602707)) (node (lf 131407344877774) (lf 7969786161343779700768) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1252047977422446598) (lf 7527136358968959959068) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 29140413874196) (lf 9150666023434607001652) (lf 29140413874196) (lf 29140413874196)) (node (lf 16711885013) (lf 7674611221371986198536) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 8781541988576371720240) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 810740298614734888) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 14227898452) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212121) (lf 7453223273088327909388) (lf 123710025212121) (lf 123710025212121)) (lf 3309867))) (node (node (node (lf 11342520453) (lf 1035922479140667399) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 8855491114249139077204) (lf 6375989323) (lf 6375989323)) (node (lf 136355549880550) (lf 7674638250666331865110) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10805715085) (lf 119855827943514) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577765) (lf 12080414772) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 1103489670241091596) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057660081) (lf 8781623044573571514400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942549) (lf 136349911810076) (lf 14563942549) (lf 14563942549)) (node (lf 8120705065) (lf 8486421113790339317824) (lf 8120705065) (lf 8120705065)) (node (lf 120410684874907) (lf 8781695088973470040072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 117659019165736) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181492323) (lf 7305703363693911605260) (lf 7181492323) (lf 7181492323)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p41819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445a89fc22f04bd44f6380810705620edc1a8513b891e1b6a3cec6790105034e3ce80d2a273041c012801f225944de087908ea26b13447ed5133821e44c624680e4a25f1474614477f8efe0282896c2bd010544ae3808682a11b018c84680d2a21b1b9c254508d80c6423287ec80b0f0143563d8880ca03f018c80f43c5878a1c62407d0d503fd1e6e1e190fc8f2f034c3cd8849101e1e5c4258781221901f6031878100f9422684480d2a2530c5483351278ba607fa892c10f224520664268818a247024c072443b812a10ea890c28f223f018c03cc0d30f2e212c3c08079000a099288ec33f01c901de0318076a237034c3cb879b109621243c0880f00ef01dc00383fc887f025421f51199fe212b288bc06f01c9424603e909103fd44560eb8089221d444e2e684a6a203018c88051118b9a12b2887c11902c1443688083fea21700e4050501f85160cc480f9066a15711d403190aaa213018c1ff510781a61e5c42588210951441604a80e4a20703fc0725101800e01da3d0c7a101a543fe031815aa1fb1a3421050fb8ba63fba87cc78510491de60318778a1ef1e5c06950f580c601f2879c7e321e30eb4198426584ca09b2877c0f30fa543b63808350a1d7018c142803d00e94186830807ca1d303c4145830f0fa5439e30c86dea1cb018c03b50e380c600fc03b50e187560cc2839c5d309591f4e03190a310661f4c1358011000a41ca851c0630f121eb48515089a11209c23ffc8430ffd437e380834ca0f3005c06990790ee91f7e41987de9013212440448159006205286ec6f906a11dfe3bf80d28f331e640694fef81a612b47f78796a1b742440fd50d98f0a1e4286bc11902b1168e26885a30ad50b4604582d0a1ab42543de47dd90861f72869c5430bd91e4e3ef88330f2542ee047810105fa42ea3bec77d10551dee3ef801710661dea868c6bb0cad433e35d864ea03b42543ed479f8f3e034a3ebc7d7203a0caa866c27906e1432e39c90c98b4e1db2863c20d0391417e07f905ea18b123c07250c390961f5a860c8490f9d42463de878590921e120b0c06501a642440b050bf8fc60cc2850c3cb08e11f663ec90a106591e3e426878ea17b418c19650bb80aa02ca856c08b00ce08a485682d30f9a42e642687d8a11f122c0725089a11e1f3a3e5c06721591dfe3cb884b0f191df6069877f0f411dce3e587d30ee61df43c08813211142de3cd80d28ef3034c3cb879b0ee61de43c0880f2113422403c50b5877e42ce06983ff0f3642c6424880ea15f1f4c4198812a15b08a413650ab87860ffa854c3c30a3a1012853c065212d429603280f305421ea606987970f361dcc3bc87810f52428e03a800302b13fd60278ff4a117422c06950a1909a1f9284fc119212d427604a909b8912039284cd09101a5425e84680d2a12b21243d4509381ee0eb483250918f52423e424879aa11b1e7431d8158a1171e7c19787eb8efa1faa844c00707fd417e04781c120bd421e032835d070205643f787a590961e92842c065007a03c4841c07520c3034c8308780a10308341dd506fa0de1f2a83fc1d502b141f61d6832aa0f7212c3e547b1909a1ec2405c84b101541e64268798a0ef07ec83ac0d320c21ee23d5c7ab10861f42839c15900ea41c63d2906f90961e023d1c84d0f45403e04a900ea0db01940ac506b86ba011412550698efa1f4a132c7d301a61df43cf425d84ba007c1325067845209aa832c32b20c7034c3f1906190961e5a82fc05301654176037822f04f9416e398876a9fcf01447f35059892e172a82bc21b0775415611b87268423167410850538abe1d62828c72b0ec9413e040818ca09b05ac1ba504b8e621db2824c14706c71cb41b150478cfa0d22822c7410eb11d563948754a087404c01a504180aa097a81fc147207b1ca41b1503b841605240e150398e56135c2a9859b0292142281bc49f0e0540d6395814f06c540ce39f85590eb31ca43ac503189721c1a817c7290cee1cf43ab47558cee1d52816c10b06910d1e1a380e4a05700bc018860aa053167405382130389084610880a70389201638e8fdc87cf0f9c00b880510961dc2262c6af0b1e10b423344bd897a036c262502784620e4a812c3932047024c11882e08a7f0f4429f5021812a12441e8843e86c31cb41b0501f8f96407642587e28ff7212c3fd501b80e2103c3a1840ca033204431dc8430f5518c620786310c761c9a80bc0930725405606e80e10069404e1198726a02301c4248840ca01f124c21f500d8e06402e24d80e4a013048427450078b2a11b2802c7210e4a14ea801c73d0eb540061e683cf0e4d3ffe2d285da9063212c4184ffd8b2a11c27fdc6b70ec91d76394875c9ff312342614ff780d6041c15b80829feb01ac15d80829fe7042c1a74ff190163fbe42588209fdb04f412980348a7f025424884368a7314fc39185389fc702541e58fe29fd7122c2e2c0710792103a2e0c5c501c617027f4c48b09853f9e035810901053f9624685c69fc7114424484369fc3122c2064fdf8d6e1c7c7eec59d0ec93f6e20c85689fb31c7c7ebc6b71fab16543b24fd38e463f4613c83749f9f1c8c0f481eb06e53f36391871f0ac21d627e5c127034d32567e58c6d0a8e32527e5c5490a96316a7e4c4db09ba00d27e3c5a309a215a27e2cb650a922da27e1c32705d5) (q (ReplayFast.packedGroup 6 0x164492852538e8e05ac2a9853aa4a3067c2c1456d8b4a15b2927c3430775493612a8360a4970544286524989b21602923c71b0ec9434e0fa90d2a48b1c7c3b25243897617ba109c213040a0392920c1490a1148fe19382eca47b04d40da523b867a0eea91cc2dd0d4948de16e838ca46b0cf4383522f811a021c9175233811a022c9135231866a0ed2917c4a3089948b60fa83b8a45707e40d95229891a12ec07252278bf21a52912c6b10ec9488e265856ea443019c40990b120d242dc006826ca207023c881521f8b1e161a04ec1fb232e027290ec43b087e0f2c7fe521b8f1e2032701c0f501d203cc70152198786485e1ff9215a1fa01d26fec313063e37f22bdc49703c214b48f8857b0426170a909c1e7021a44c2908c0650a3a42a480c815aa41b010403280eb241a0564907c7a50f1948360d7809ca4170c441d5839aa41300fc07982a500e9481e30086a2a40b0c441d592038f3e4806400839aa3ff03b42238043014147f62cb81c8a3f700fc1ff91f9a1fa4392706ce190c4e38328fbc04b016947d62de84df0b0147ce35b846ea3e315ec7e551ef8dc6187436650df8572437a8f6c349069e1be416251eb813a465c0fe51cd820e01448e650db8756074486d51e983b641b28f3c4df0b1616cc2c051e581de010c22480a0a3c71d3c33947d985ca08943ec51e18f0201d28c4d189225144de18a8229226d477e37e82c4a2a314540ad4fa58c1245427c7cf8f08f2120c7c64f8f9f4a11dc7c751dd8b3241428edc59b0ec947661ea83d30e4d475e2ca8466a3ab435c3d5826aa3a70a3c89451d18f0201ea8e7c48b081d473615e8082a26f44dc16b51cb8752436a837c22321d641bc13551c98932103a765c10f21d93b1676586271d89471e23c883ea38b01b40f780e4a3870a3c87a51c18072112487290d9013d46fe3c5882b095946f635786a8a377006c04151b98df20d328a1c06d22851bfe37f8764a36f0bfc3b251b581d200e487251b38b321d928d8c3010ec946be35a8308a35b0e7c07251ab83e644ca8d4c1f32015469e30086a8a34b175425351a3877e0ff28d0c6d101c9467e3598764a33b200c3ea519b83de01b4862519983fa027c8cbc78f0f7504de0278082808b01141ae8136a32b40041fa519384da00541ff519189361b728c7c3c9081946361b58726a3170c3c30f86e50d99460e24b9182a31342bc20151878f5609c28c2c6ad0d5143e687c84a6a30714cc209516fa2de44a28c0c6e10d0545fe224809ea2fb00cc1f95013a026097a8bdc7290ec945e628e815aa2ef1aa43048262a2eb1e4c04e5173a026098a89bd1370fb545c61df83fea2df1f448b6c7f5070145ae24c80e48fb30c343ec82d2a2d344a43d5907ea2cf03f404151658f0a43d28b1c3c907e545860818463016d457e1e483f4a2bb1ac418347d781160b9411287d6a2b701d4838907ea2b31e1403a47c784961f1c3ed5157a0d21e2403a5155821a12fa89bd0c12251064e834878921e9045e08b8192a25b05dc1b7511584e2442e85783fea2131d3c1c350ff8ffe0e6a848c06321211f5e18687d68eff021c3bf426580ce0992844c067211118c60388630a03f0c3c80f477380d21dca842c1cf21093fb60a58fec83270c5c0c9507388f241ca870c31121c11e6e046879aa1ef0c6c88a50a988fe42a280bc091202d43a67e28b7282b3073c0ac479d80d61e72856c0712259213603891369097073c87f4849839e43a2423c47722112116043910a90870c54856407580c601d203dc06300f509ae033826a8143021c05042d381160b4a0cac08903291006034840087ff01a41ff409d810e027220fc08d083d0ff603483fc880b01a4202440380d2100a137c06704dd09ce033827284db019c136427180ce09c20adc06502b50576032815c82bf01940af441d811a107204fc087013d0b5e04582d68843023421042d581160b5200bc849002d20e642488388fe721243f947c790921f1a41fc84b21ed1dc64258770907b212c41f48179096205a401c803108d20ee401883c906b200c41a482f900620ba415c803105520ce4198844905b20cc41d47f790661fda3e4c8330f91201e421882c8feb210c3fa47bf90861efa3bac84d0ee91f1642688068eef21343e240178eee005a3bac775002d1dc63b88016a1b703c403190daa253019c894507f8232019483f503b8b3640ea801c72920053f860388fe09fd304247f44437812a10da05dc08f017502de04780b68873025421c443d812a10f213ec06f04f90b8604982e08a131cac284440f80e2103a05ac08f016902ce04780b28173023c05c450f8e56143a285c72b0a15141e39585068a1b1cac28643658e5a0d923abc7290ead1d6e394875a9f9702447e541a78122069a208c0710821104e0388412881b01c420647558e7a1d52808c3d12021454e0848ff48faf1f5c16950dba1b601d2848c5d52121454630380348f6b1abc3b241938116075c3da8192a29f1adc23350d783ae019c86b441580e21052877c28b21dd1ed63da82d6a0cf171c2e487dd89be161a3dac7dd0f69200641988008f9f0c6c03381d70736419c3e788490ff945362d38aae903f200c40f4159822a05628a5c09103da44ca8a4c309069d421e08a9086810701ac0415147823e00d27fbc04f1fed45161bd8a70a287078c07251418936) (ReplayFast.packedGroup 6 0x3f2aa06c0f100e90fa6024860f07d1502e249857d0b8d5026357860708561a8a491c923281224e41228942a813090412189549247248c49982471249501e1a486b506a1501601d940381e601d28e5c1d12395500604a806d06da415439383d900694ffe16e8304a7fb1c8438e872505664fee82a827c9fdf0c4407d86e91fdd4fe602b80b291eb008420648e191ea238c2a488e091eb152c2a388f4a733189c9cc53f78b3a07229fac5990a194fce0dd80b4a7e3132c2785199808246629e8c22327a11166013801908b20fca9f7c57d034d4fb6038806d0e3e1cac38d85410ac54fae2f38764a7d30b443ef92f6813b03ac04e53e7a03210126f5c087011a37aa9f2c1dd22f14f8e2288fe324ea0fc29f0c58f08d94f7e0d780eb013d4f763a38376a33306bc8cc53db804600642ae815489571df425553d981e60a2c187883f02c21e040018074a7af08a413247cb862a1f2a837c28520dd4bfe3a392fea7ab004c20253d38d6a1d929e8c28127414f3e0e781fe9a9f35b42238d4e845b067c1c7422b845a08ac38c53cd902242c431d90b70016056a9e5c7250e4214f29e4c72d1fb94f1e18d87d28cab19543908650a78b166493453c3839e36029e0c7310ed14efe21686a2a77b0c6c84c53bb8d6e02c423853b581c2009c9da53b987861072887c1d5221d4ede1238616a76b1acc3568438a42f00540029216a75f41142af93aea76717dc30853afa08a4ebc45f812b116615649d8d29511714ebe822854300da01ac45f818503ea17629d6c7390ed947ee1df91faa75701c403684d70a794ea613987ab02b53e7e9d48f9f0c3e3e829d4c6230c4e3f029d3c7410ead4e96037806d06e901de3c3881100ed482e0e8920aa7470e9c1448330a7430c3c132539f8ee609b29cec72504754e6e1119399863a09b29cbc4a722b345644125395a02a103a9c9c63f25e94e4636a86010c994e3e11a82f705c21ab41a6538d81b61b7a9c5c3cb086d41de0e883a920ed4e261d382a306614e1e2b38194a70b075408c815aa70701940ee879ea70303fc0dd80b2a6ff076c08a906ca6fb13849bdc3d90e4d4de606b80d50796016c01a53778afa14fa9bac31504e54dce11a82e0a6e3163c21291f4843b087425b85eea6df155c2f5536da20648729b5c3d908714da616584170d55084e25b821326b94d9e037827d005603929b2c4d726c71d1c393536189b60fca9afc5f90c214d762cb85eea6b707948915359a6961c4c34753578e621d42276c71309da18529aac763038a070c02980b6a6a710b423753518e8e14da9a7c6bf269b17e4347534b8b4a15a29a4c6b701620c1a9a3c55d24e9469e04a8093234d00e601c877ea68b0d940be83baa6870f8c30b4e8b8bee1c626d7ce8b1b5e110c6d44e8b888a111c74553418e7a1d5a99fc4a30bad4cf62b087588aab155493b533b8686415a99cc21b076d4cb604a808f005a006c357932ca66f0f8c3085335847a185a999c3e309e14cc62ce846ca65f1aec3b5532d87ea11ba995c08f01260cf498f53298256071a993c5930a9e49a2992c5f90c254c8e04a80910b1a13642c35321807201d2317c62f0e4d4c7e35a8306a63b090c949521988fa486298dc4cb0b4a3f6a98ccff707754c5e2d2856aa62b025404887dca1b300e487290d910894c4e10683b6a623023c048930f8b2e4c3610781c4a617132c2795309846a09f2983c29f0c1e280a982d07120d94c0e11782ab04f94c0602b80b6a5ff05ac26b85070a7614f424b85c4a5fb1b1c97052fb84721c9a97cc72704720e4a97bc08b061a1e7a97ac22f055e09f2979c5e50b911dc603382230ee14bc624083c30c4e1012977c62708054bb621c843f0b1e4a22975c08d08fe20fa974c31b03be42da125c2850446092a973c14b06c94b9697285cf0baa3baa972cf830ba63ba2971c10105ea02da970c7370ed54b7e08592dd83ca039296dc4590ec94b6608592d783ce0392798c4990825359e380848b0981356e6ad8d67051e3cc26adc2a305120a846ad52d58cce305a969c6610cba30421eac4e10a620f5439352d189be4942967c5f90c294b3689180e501220e4a965c445088636428fcd1f907f94b2608680ff1b2d485623b921508051f6634687d88fc3200c3f052c78d5e1a92962c1150232360a961c05d00694b0611282e705a14afe30192bd8e8a1c9a95dc0db0db54ae60548306a56f0c3411282e505a54ad6242861d07fd4ace06d92b184fa4abe00f8082a55b1b9c19852ab8a4a4aa624b8412a4fb124493e5099839e42640af52a78d224a961cb82cb07194a8e3868768a5430c0408080b6a53f0e741c6529d8b3a02c40e4529ba5364a744f3866916a54a76336866713bd4a6e5af89e50cd62d4294cc18d009a020a94bc6c30dd94a56264854509e54a4e2fb8612a52315842cb85eca483166c920528f8cd61d42946c5930ec94a2e2c98506a513137c2c152878d7e1daa942c39721954a0e2da8438a5031364283527f8d5a1d9293ec3d1081d49ee391875887ef016c1f943ef87de00841fb5279820602da93bc73f0eb149d62c684d90a1149ce26c850ca4e305ac937c7470a8149b61a18704a4d7135c285526989ae1422933c39d24cb1d1c931c16b06e549863968764a4bf0b741c9525d8b42160a92dc5430bd5496635f8692a4af163c2168580a4ab))) (q (ReplayFast.packedGroup 6 0x22bc2208763017a003c00680010192021c04580c510d621d44638489092a12446fd8def10f6376c46f8d4900ea1e04405907b07fe4ad49cc86191bf24bd46f4487b810e022c6f980891b7237dc1ae8d8b0372372c2f785d310f6091c48348c78076022c0438763110a22bc22080850d3221e4062886b113310e40198021118d21ae044808726e621ac24a849105c200cc11c843d033e160c6db8dc91b7a1c8c488486b887610e41eb9250818b2214457808d010e0314435888500761a64042887910ea021c0458df7115e11046f988cd004210e42488def11323524027804d1bb60d746c548cd8076021c0458df3110a1a64042887910ea02246dc8df7115e11043b188cd01c612542488def1132352446f8ddb06ba362c08f8181034e05542bf842f07e6141a46fc25d05760adc3844899817a000444c8074919b021c0458885087200cc463c2631bb621de463824710ed21d6043808b04fe21d412e8dda913302f400780c9010e022c3c0878b101620ac1fe90730a3a144c6e58da502f237d2062c8850d3221e4457808d010e2184062886b893e1132062c8850d3221e446680c526e622bc22082e1006610e424a849110d6023404586fd0caa355a435c08d01161c243ce8d56818b031434c887905c103164428699010a21e49b9803b115e11040448087006608c421c8495018a379c6f18db507161d9c6ee40c5910a21d443591df057d028e313939e8077221434c8085115e110444c88790d720314081876301fe17bc07e8101119a21e44578441011a022c46f80a300763d1c7a28ed50ba648cc483403b919a4dcc1708033046200ea46fc0bd0002023404580bb003e01541708f471e1a35747a28ed510ea456483940c590f222bc22080b700aa012c05c81a9017a00040628089011a021c0458eb11e8e3aec7868d5d037621d476a80750f0e1efc0fe85d3089922860cf85849133221434c88cd115e110444c80db087610e401088df05862214457844110fa02ea44cc8af088221e405c80b7003e008421e82e110fb067c1c94875848a090443e46518042014c939843c8587036c0dfc2e1006610e2042c8cd110a1a64043808b1aa202140df823d05de22620dfc08b011a3c340438df1115e237c22081bf0176014c16141bf811a022c0448ebb010e37c40df82c386ba3912042cd51110a1a6447888df011a021c9b9808505c2007c019823100760d1437e81011c2e37ac6ef828710d500ee06d8089011a021c01d8deb1b7e377c700838b050221d44358105058619e437988cb081e383201dc0db115e1104044808d01fa02ec01d8eb51d66354c43582c30cf21bcc465840f1d8900ee0df838b00750216442869911be4dcc6a888f11d6e194481180848ca30224043808d1b7e07b49b98deb0dfa1bd470b8e1905c2187c01282391196448c24b8650810b021c0468ddf011236fc0f68deb010a3804140886b1d720b0c035900b0e1212348914875811a021c7058e011ba20ee41d588a110e93ae6043808d0cf21bcc46586c71c313ade4578eb1888238fe05b8861803e0b8201dc1a9011a021c04581bb0076354c71f886110d60bba71fc08d01160b0c33c8d57922a232a435c86b048e21826a9cd571aa60a2c7884d5785020a146b0403b9e0e3ccc71f8f2d1da2355c14b803a9aa3221434c88af11be110405e800f00020324044808d010e022c2498439087600cc01083d10afa098c1708db91d623ae405b92a101fa3adc6a8829700ea1e0440583ff122b17fc34a49118c4e195c46548f1915e237c22086b891bf1ad49198914913321dc43cc6b511a91a664788885115e21e4043808d089e237c0468087115e113424f844f07ba48bc46086b10ec60224045855d0be6143c94581e720be1364a078dbf0d3236e243cc88510f22262478d46111992266457808d010e519c22688c10ec6127c2f5855d115e0234043844f122251ac4788898a8d70f8c46348f186f623c2a34c55d0bd5519e91788ae9143091c4504879910a22bc43c922f118121e6442876310f2086c2f64879a8c2157443c88c7115e0234043946587c6113a43cc087011623b4358887928be239aa31c21526b950760cf941c9223156c46fc8c707c622d2457c8af11be1acc357891512225186046808b24b122bea3088770d6e22baa30c0870116517e12382eea8bb19ec9a0545b8cb21d5a98ec65f26395166017801d04c1446e88d8001001e47e2a2bd21704dd5156079939ea8a70efc01f828f00f61e04405907b07fe034413850dba0e2439201dc03b21b551461df8400a89f040c05c544d892a1a7c36c539fa42e4e7aa25c223050609aaa24c49b288f07cc2e3537584524dd2a22c05902a9510e1f192cea883164c284543f821e042c2f8543d8e8e1d142084c158d861afc60a46638cc619843368a048cc7282c3318c18a877041c1a8543987260bcc812543795fe2f7c09a8976a86b1d1c2998374a867304c3368a02a8630f8c4fd542f98fa0f8c625542d8cb6199c60c52d398264b4c60650598a5a4162a15c0d1019e09aca14c7ab02bd509e311826f0fa21f5431d881502be033c201542584460c6c13551f781fa47daa11c93f12860f8c4a0542185720bcca0fc23104bd507626c8582a8371c9c80094198c0a00d2a0bc3c91fc150562a58750a8270f04221841ca82318dc8e4540f8372) (q (ReplayFast.packedGroup 6 0x3f7c2c15209a12231da8f8c6bf278134269138d090d2500e601c9150a3df305460d51eb881a195a8efc49f0e0d475609a9294a383055c28f51998a861d628bfcb5b169e459e3338750a2a3163c877d2450b05244e489837b21c3489c92c8ce0a1bf199c9ab50ada44e496463a50a9a44e496464e50998a8a2fc2848c37b171541f609a84f2a03f0dec4b54f45a196327a68dc97d1a1e432c68bc37b1739343e8658ca89a131afc5a84ceba1962cc201cc0610071247e7a28b8e9237150c27b84f1026a13242ab899a90bf0dec490485d937a04d46414061a03e163c21284290596025420b876500c21b6c42e82d9034a163c687485d80322394680885e80c3163c3b282d9034a407c2128429012a12d42f5806101ae02a47bf803480c30e2c1658095082e3474030806b00da01bc03893db11ca217409a8d191a2234246868d1519d6345c0ef831b0906147407a911a90bf01bc38e871b00e2195c42f885d123e246c09a86c31a3541ce36192e0a03f163c21284290596025420b81a505b2224c687cd1d006a12dc05485ef08e2042c6874f7f89720cfc75bc4711a1f01741854cf1a44e4964666499386f6333a4beccd711c70dec5d9488b9686489c5a3485ba44e333c0d0c37b175d00e64c9858f0596105c3b2803918d2489c63540398e520b641c581a5132606842128429012a1104171803908a2216c68e803501ce043c0868109097200dc18586db00b2095c3448cf11a1e25f494d485b83220064030806b00de01c4445885b11c6340409a8eb680731c7438d872905b20e2c0d289930342163c2128429012a105c22082e308e23dfc68e803526f20174028830b067e0cdc19d86db0d12407c839803926121934931840c9353019484c4039807204d44d2934f135100e66798d0d00ce00e2839ca4106f22eca80fcb43168e4d3c5a44f7f83220064030806b00de222c42d88e31a0204d401c4f4786f631da7a2c37b19013cce9138a1f06fa31da796c54b18253c466858d389e1b27d41be8bbc9e0f2f14773c37d13ed3b562a58c1c9227489c92c8bba90bf489c92c891290bb2174913885e9da32c7c9138b229d8b04d475dc1f903613ae612286169a87227c91388a69a832f8c9138bde9a77020c0c34d3783f23c0a692c54516c9348e2a28af89a430cf41da4d0b83f21772680c11f02a933ee2a5854517e933b60f0821e932706842c784250852025420b844105c606941c582d90eca1ca475c8d1d006a039c01b8d01021e0434228810909720c2c36d805904ae1a24678929b1a1e25f467d80a10f221e1467681af132533b66928d23241233b267dccfd19d2340c6838cfb1bfa077c03182a51a1525f63948135125225f4336897e9a1f34646888ceb1a36343c0ef8063054a0c7c685c4870dca42f2678cd2d1a6e35046828d3519e2350c0e9831100c6121c3bf4d01806e039c39482cb08820b8c238805b00ba0144185810b067e0cdc3448d3b253633dc05087910f0a34046858d21132724b44ca866d132534860d78ced1a420a7c03d4d0b8e521a2469d813512f6489c39494331361340668c8d170ba6342a67bcd011a06174c67b4d3b9a5a35042e98d3a9d731c6c036806f06ed3ade68c8d111a26343468a8ceb03be010c18d848301d21dfa449c88f244e224a01ccd191a2e34446868ceb08f203bc0ef831b007106862c784250852025c22d8455015e02a40d080950322238c68ec1a301c9238e445885b247a238a0d0c1a11a3938be4ca8d2b86f62582694cd290b9e17546954d1d8596025420b81a505b200d4472c8eb244e23920d0c2f51a3a008c0d091229a3b055468e4d3986f626ca699c37b137534c61bd89169a3b1d947178d1c9a4f0dec5dc4d1d812a34e2677cd1d1a62349c699884919dd38be1c583b49a731ca416c81a3006a087c9f68e2f1a5234e2717c5431c5e173c2ea92e509de38c2717ce2f1efe17447734d3d8a96151459a4d299a52174c69e4eb586fe278a72dcaf31cb619ac4e84eb38a962c1a72dd35715e538be2778e5b0ba238ba758c0f5272d391607591ea9c7f03d48484e1981d6466203bc0f500ed385e18893a28fa70a3c3e94e0d86224e22705c0fb2559380603392e89bf303d490a4df78aa64bfa6fac0f720f937ce0ee92109be312148f74def863647526f5c30f21dd37a6079901e9bcf1ac49ff4de38d7e4d626efc1d9270d37762c793529bb71cac9b24dd183ba45426e5c20f2521092e01e824a9b7f12149774db98cba4b526dbc0ef22fd359e0878d669b6b079c9794da5821e437a6aec0ef2381355e18b82d09aa703e48394d5181ee43823cdc47d0f35352603490a89143164445049118b1a5072483c05d284123c623a941291bf07b4a0548d583da4fba466c04127bd231e2ce93ba915f165499648998cb64a4a442c59125a10566032815890f7041c856484581d2211243cc63327f921de025916690eb07b48f84651816a015c328486b80ba0fca34cc6b50d5a1acc062869901b602e405b887d004210f234cc6b50d5a1acc062843b087221f401080ba818b0b0c71f403b80761ab434c88d4810b0154131403b8d32235401d8085010e022c0468df10d6a221406290231bbd031635a8876810b221434c88af088221e435c88850d3221e401d88af0882021c045808501b60b0c44c4085910a1a6404288790076) (ReplayFast.packedGroup 6 0x165409a947b099613cc91185430a8e06442f585ed0a6e23ec1c784b7095e4d6aa3dd47b0a86151c29b8c88a8db33144dd84cb026a13cc2b485430b5a14dc65449b9998626e467384cb09e6150c2a38537194d459e66a8fd91a12459a8bfc5430a6d459e5ae8b230e6245fc678c5430a8e14dc5984cd5a8da33548568cf122ce51fc6f19227133d51fe09a90e10d2a152ca3ec71309e5459e91393871971335666a8c7f18d632046328c730cce4d5c2a1854926963164263935099ab459c66b8ccb19aa199c9ab85430a8e324ca3bc16b0a71459ea3b947d1376459c4d7547d826a51e42a5930b28f7437c65b5479a70e3312a3bd387198551b6a3b946d28f249645a45479a8f2489c6f18b38a8f34e1c59f547796ba2d3c5ad8b471646459e398854b22cd51d69138d3912cd26c691389b0a8d734cc4b54b51a44e2d42781c191071d23a60fc81b68eff17dc32d8610894b0b2ca35821f05c6518463f8c6b18ca26445c788e90b4a07e477b8f031dd6375425286c50dce010c3bf8399075d5186a308c06a8e700e419f9466a8e32d1c5919387167951be39b86c30ed1519e165841728d6519aa36cb1b164a378c58e546ba4b2489c6085467882e1ca43b28595180e2f8ca30d38717f950861228a06a83b0e8c1b954138e7a1932a07c43f07b20f5c9b2c7290e821c9a4dcc9b9026a31fa9acc6bf0d8e305a98bc31b0fa5334635f86c719a13d162d285a718a534de35f86c716ad0cfe01c82cb082e498c19f84b1084612544c987610b2a11743838703067234dc7868f44a42b15245ed4f0da42a3c34913837b25df0de45264f0da44e3c3290acf3317662e3c9c38ba89e8b0ce490a8ed12536489c9c38b389c634e1c5744d378672038c06d821f092a0b6416584170cee182c8198f071e8a38c4165922712ef300c5f68c0d12ee169c3638d369c634cb4718874120121c9a7a2cb6f06f2281a783d41316053ad601a8e5b89c61c9a4c9c495084612c407180db01c2498c165841722f61c1c19082f5067211c44c985eb0bde1d94381854303ea19640bf855707ea00740d3838f072e396c1d78f07265a3ad49ab896c9d6b04d49138d19174a16b45cc4e5b9cb6504c75a49938e0e45ec93190210596105c10f940f262e507497792271e8e264c9ac838f072e49bc7a2535983224d92977d32d25de4d641c752ef872e49bc977535983224d62a0ec33922f63ccc783531785963b449ed926f262d503e17a847105b2408404a8035034e016c0288339281d504e9138afea81f45ec3b287030e361c74342838f0cae502e1b38184992316b464853ffa19632329feceb327db4d5c58353df8d8e4f02937c4e302da49ba9a7c37b19894bbe977885a9e8b0dec7a252efa44e432c5cc479d80ba0fd219fc0390f3a0cfc9a74e31a5de489c4b38ba526b204d42d28e310356366a9edcb3d27774e1c5a3433f887e009c04a8339067e00c4010815501060e3c9ad91c503094d3e16c8039087e00843ce93bb05f209849ed93df087e0f2c013847109724d3a9edc2f9087e008416c826127b64fb29f7c37b18254f7e22993dea7db025421f802727454f7e383870b0cf21b7a9edc4b902220aec38553bb807210fc013879d0616025405493a381ca0e8c1c753978b4a4e260fc85d8a70f132c9a553798bde4d3e9ad838e9cb7396c57552e981f6441a799c37906f629423cec039087e00c493182cb082e06440d380d903d207843ce82f505e60ce496a8d3b1d8b4ba4165934f1e664d3c1659359244e3b1451e837d199d3b167628d38a6cb3b14911899ea69f00c40108155269e247a9a9c37b171d4d3e9a78d331d8a25f29a7c96b17662ee45d489f70b4a04d41228e3aa5d30f641eb902125d134ee21f8031004205541ec83d70e5245ec39384530e7a1b7c38187531a754cb69b28b8ea5df489c5d7479d807210fc01881a703c207a40c8926305b21e74788c30b265a4d3c96a843f006200840aa82cb082e09849a99379244e4bbc24f8f4718063cb478853798596105c9ac9365a44e2e2a9acd22724462e929a9c67d22f6114c385534fa65a0c2c21f8031034e07840f4926305b24b5421f80310042055413092ef093e114c8bd8be316de25f476a8d0b1a654bbe977870aa65b4b5421f8031034e07a40c883d907ae408416592e9882e4ba499687270e8e4c5a996c71b0a824c5e9138b3916863f1c59652ff963a3f1c58c52f386fe2772977c2bb03094ba620b8b2324462cf296ac4b524391e7601c843f0062069c0f081e901b200841eb92632042105c22a845d254217bc3ce92d49a53489c6778d2918d248ac4c64d29a47a34e2677cbaf0ada2e923cec5ef05961c1c38587650dbe1ca438d879d0c72150467785631a52216a96ac0210e0e1c2c3b286df0e521c6c3ce86390a8233bc2b18d29180d4b469688ed1244e2ce49568b42a5a32c8c59e8b47255b132c98b52a185961c1c38585ef0eca1ca438d85410dbe158c3ce863919de34a4445529ba44e2d0a931c095067a494421f802700620f5c1ec83cb24c64a6c948876108a61c1c38587270c6a1b7a948c47109724a4294dc33d24a20254054929181ca0e7c1c752638716069c0f083b8a4a312c4922c4950e0d00e67ef80388427084c8914a4986f22922917c54b09ed48565778eb59d6a2d72908cb8f06f2288a7efc58f033e)))) (q (q (ReplayFast.packedGroup 6 0x12960448903244623b20c3c0bd00c2408401c8417030e12947ea871f0ea5129605e8061293e16544c99379015248720c3c0bd00c2408416c8039082e524c0c384a50ea716548bd82cb1faa1c6c3a989b1244e22423a9c8fb1129129605e8061293e16542f7899303c24db2030c06122a1061e1eb8127202a10fa05ec0390112021c05e845308aa061c67a8764830f213c05e84530ea6122421f8031034e078442b802108aa114c2288039010e498c44582f306721bfc380808319fe33e4682930719d102f642784a510b202f406d940e817b1294427885921521ca40c38851204200e404480870eca117405e8dc11b921b8c3738dc71b760d4433d8c14894b061c427902100721b8405e8993094a10fc05490a0817b02f400780c90112021c220845d1b7a37046e284a9104a42c43c283fd0a2614746e18da1017a0004044808702f643946a344a5830e213ca4f809513264e8a0c3c851109e00e406484170882215c0c3885921521d4c22e8457281e038c2524859909e4084165841719a91d4e81082cb082e1d943948cd4830f213ca498d0110a252d401c80890596105c42c876111ca00c40938123087e125438387030672061c78692d0830f19dc81580830e4e1d4c0c348e590b21174428884f296a524ca4f82d90072022404a81a7006a038c0f4888b05e60ce469d82cb082e3b12445c1e901c60b6401c80891e212166427949310a252d4a4f90210072022404382cb012a105c4c9917b087e03941eb83cb03d211c417a92a11a52242c481938711d9215e06c94b290a3213c20b82cb24c64084a338cd4909f45441c581a50b1e109421482d90072021c1658095082e213c22a87651a0633f442880351a3a3dfc36d88558ece341a427d151034a163c212842905b200e41658095082e213c42880351a3a02bc238805d0616042c3b280870e5233dc485885b1115214642b922710b1213e8a881a50b1e109421482d900720b2c04a841722f6532c42780351a3a02bc19d8eb6909f2164428885511ca51fc42754cba2a20e2c69054c98b321144244850709b6136421f54c78e86195aa62c70706721a12a61c4890bd553063338b04a97f1ce4a5ec5ad0ed952ee21f848908e152e67998bc4a28f025428385090796451aa5bcba91f8e2e72a5ac1e1043e52ce0d380db006210faa57c5a71909524e00e8021034e038c21f524b8cce30726a1c3cb112534c62cc83ed2495224e2af850690bf224c6a1885f244e34c2a44d47919ad4fb65e3837914a543861bf89d6a15b0dec1be89f0999b0dec9c38bb29473008413043b986f228e219fc20d077100e619f803911d6240666690ad12023424165841724b2105c1bd90e0a61b489c94dc37b1749333648082cb082e333416592590596489c63a4ccd8162527c9f684172926489c92c9387199943869138bbaa15b2404165859d22f6105c87049019a1242b448093531a1242b448080b10b3a527c04a8417261a4e1c471820f038a4a6c9ae530da15a3424a44890197c64c34480549f804e527a986c0b10b3a105c106949d038924060588901196e330c9f687310cce505465850ad8b3a52bc856917b190142b6058859d082e4e1c98684cb01621674810841719ae488c2b481910b5a071c649812b0e7e13d427983dd0a86231c29b8489215952c62708034a95f16748bd8cc4a95b13dc278835d09d923ae01c833f1a120b2c20b88eb252223fca51949b212252ae1659226a9374a4420b9387244e0dec2ce949b175d528e2ce917b082e528c9138c76a947105c913859d22f6105c9c3949b199d23fe16588ff2955523625a85eb0e06150ca4148ff8596105c91388ff29194a46a51833d25224944013843ea95716748bd8417291f489c65d48eb80720cfca51859d22f634241658417291e242464088eb25220dec9964909a94616742658909096a231c2f594a787ba150c27849098b3a45ec20b938712124a444be5499899616748bd84172696335aa3bc5430a8a51dc654548f8b3a45ec6848901291d4a6e24484b729313426165841725363424058859d082e2cf45919471261b4c34a4ec19124454fb62ce8095042a08740e2935d032e426a101c20301c94a6e1658417293a528c94d9227163d4a6e2ce917b253612d438185eb0cb2150c9f6529b882e529c9c3929aa9534e1c5a554a7882e489c59c54a584f21952a51c0b10b3a025424a843f004e0f2c46384b901ca065c0e281e5071d5276a4e8b22a943082c0e2549f81c210faa4ec59d082e4f6ca4dc4b5041e17ba948c0b10b3a025419e923524a2114425c92912933065c07254978b2a45eaa4ac7430a6d524e91392591971524639f8536a91b0deca468ba48c570a0c315548f998a0dec5d4948d867a0ed41dd821724a24d6aa45c74506e152261bd8ba8a90f150c2a3837b28ee2e72a42c54b1811520e32c9356a9031b0c82d547d86e651ee0f48123034d51ce38b84f2a2cf043426150ad89c210fa19fd473067e00e481084172159244e92c891296a3199c376491392262d42856c2cb19aa16547ec87650e36459c47d89b1a4b226c24dcd47d0d2926c616590e1215a0b2c4dc89b0a8db0e741c749b9826a489c4dc930b197142a624a86da9373150c2a38537215123ee2ca82cb11f631fc6408c730cce4d5c2a1837b0bda086c99648fb9fb226e4a36897b1fb2) (q (ReplayFast.packedGroup 6 0x1c740c881a3071a0e5c8158753826a48f404b81b1060e1d4c0fa922ea057242420b902b0e621dac35d86c713c2150c2a3935115f127869ab837f0cb21c14326833913c148be2f7848922392dee0c388fb10be02f45bd51d586f61172681c18711f6217c68180bd867a36f418283070872015401980b5020648d438580bd0dbd45462bf8392a03f07e41c9838d03220e5c91583af012e0c841834b7b90be061c20b8d0316f6335c5d98b4786f62d1a788c71709e92dee5bd8ccf1e2230fa5bdd01f175e3c445bd501f86f6407a877c1912479407e5a18f111619340e0c3890911f6340c80f8cdf16ba313c4dd813507c651dc27b501fa1de407c4ac50efa1422bbc5dc8b81026a0f8c91750a186f62c0a681c85f030e23ec20b8d03214242a64d98f11130d42868508bbd1e222e0a850c1f9205604d475d81b70322025c1c8830721330e5c7ef502b96a62c5c788c3e3089e3c449674d0390be061c48488fb1a0624941bd896712be17e41f186110cb219ac8158926924b25544a785f907c6184432c866b124a40ae19c8305060e1c2c12b81030169340e2a584171a062b7c09a8f7f269a4d5c35d837d0cb21c14917833907c627aa7bfc54b09e64a5426392711731340e1bd81f90a96105c7bf81f90bba4d5c1bf849f0cb2340c4ef4fdf86420eba7bfd34d0bba4d5c35d8f47893e19643814f11847a025c1844f0d8b4e412a2a0c74502d61502783c65d26ad3b9e363934c923f247c5914ec586f63b9a75bc2c923ee0c2a50bc379142d371e0c892889b8b0dec4af4dc386fa27aa4eac37f13a937062c587649b7b12249224dbb89ce06942c14da18596351e20b92269a8345ec69ec57728d9346e2a185471a36266a42fc85f1a770cf469cc39d076934ce24484389a37137ca4a4d09812e0c2a588d02f162133fe225844f093e025c385830b0cb24cd2674cb4f122a2d3242fc2cb030e242420b8ce910be4cb467f922717c5217e42f84df19d20b2c0c3890911f6105c6848d1b0a6e34a69138d2907c613dc09a946a9a53313c68ec37b1701342642f84df19d20b2c0c3890911f6105c6848d1b8a864d42684c53719ea1a5438984f3026a51d2683c37b16f9217e165841710be350267fcc73122a31c434a86930bea1aec7a389138cee504a42fcce90596061c47d841710be45ec2c585771226150c3aa8d05244e341c1f18cff134e15144cd4cff826a33fc84c8c929a0f30bc2a28c3c9a0b266448a8c9b0a8a332a4ccccc90a8a3262489c2cb1332489c682813512262e7494a8bb29a0b266c4d889849227489c09a89031225340e19c870a922730bc4898c3c933326645dc8c9b1996244c4d74999859633bc4d289991a03169c39c876d072e0e3a677c1351371217e67482cb030e23ec20b885f244e33bc67c89bb189e32a409a83e319ff132427a4cf98a8e2fc2677d22719de2e7467e896a99df489c699813506f6313c481c3e309ed217e67482cb11f6025420b8cef0b16240c67c85430bda17ac086848910be347267cccf91732259c67ec4c920f933e667c81351a7133e61bd8c9f19ef13242794cef99de33d65dc837b19bd33be1659475026a33bc5cc9295175d33be1658cef28e9240e481838e99df0dec66791d5193d33a616584171e0d14de39f85590a6d254e4a98b4712b22bbc59881f90a8a242a4a9d22715d62d0c596854512a5264ea41899299ab253c4aa8ba387c64d7a4d8c4c92665264e3498695244e1aec2fa85ff169a1d0c326497795d6489c5774963969e19ac4f14953a44e25545a18b2d122707e4485c5a70bb124261e884910871240e1c590ee9203152c2a38c93244e323a47fcb53244e2d7247dc59111db067c87748e5892a1b7a22ec3791489018601c818700c211741838309067251641c6885701c607ac21f90271471215e0d3839280c300e40c38855293e025420b917b10ae12d42f785eb03ea23942a18393071a06441cb8061092a1c1c38183210cb223b41d79357172523b61d7922316cd215e01c888b10ad23960f081e5072122462a3899691170e8c1c648578072215c1c948598e621cdc66e4857a2f600e40c388552042105c0c89493034e52d41c6839724de215c448885918be31bc4458c5490b323941bd8c6710b23172472cb87172616948254891a5fe2c6a42bc031087e1254258802f0072215c448897d11da239419c82610612025c1bd923d135523b65d194bf172d224620b8039006210fc258849510ae00bc68d889111ca0ce41308309012e48ac1bd88e786f224da472c3050e1208f4a2c86590cf24c944bb489191220ce41308309012e48f4911896291230c14384823d0cb24c94677485790ae2d2c59b8b2b11171cc4a5e4857805e34f442b833904c20c2404b888b11221cc49158953112b16943b6489192b64e5c5a0488b95ce2b9442cc5a52759215e384865927f9215619e9251087e00c4428c393109f0e340f581a6830f025401c84250b1e0e4c0d181868ea70064012830706120ce41304455848a4c920c3c7650e364e9403040bd8cf20982030d11d2572039201cc039017a24040304039817a018401c82cb082e34240c388ff2946526ca5588e6830f240c48488ec817b3f7c030c0390596025420b80bd0b2a45ec030949f030e122422a84b5096e03948548753122612923a9c0871faa0e7c681885519f9) (ReplayFast.packedGroup 6 0x26b44c0c43907ae4afa4a1c909082e261c4c0895f269a1f1c21c86bb13060f6448942cf882e24fc4a19423059d308643e8c21253e33b66e2899319d30dec4b34c2190fa0dec94f893a929f25644a7841707be25525d9c94f12aa264e1f19227089e0b9ca21412d817a06fc0968b031212105c4c981351212105c5a38bb3013651946074bb3989e1ca494f874112be10e45bdc3d726f52d1e54d8acf15b60f8c27b84f50a86131c2649491156d264e3a481871326026c22783e3253e33d24c9d29f1a39061e09a8a9b159e0f8c27b84f50a86151c2639351156d04b609681bf017a061a4afc0db12bd061e0c38992937319f43ab4993937204d44c98909082e1f1c54a8247269a4c941af86bb0cb21c5c38184f30912150c21c875d07b2312c54bc7450c992a56622902f188126e620b89b907be2b4c3e3902f159926e64848417152e2a7c9a687c70d762a6433b897792261c0c480c3d91a65061e0c3841712024a7c4bb49938726026c8774977826a259420b8d07013648f422681b70322127c0fa8583251217bc26384f312d7151c2a58c8e92cb091c992835f0e2e254e3a784f292034a7c47d837b07be29d247dc37b14d5223654a81f914d51f1e2ff86c70d1d04b60df818702590f7e1f182cf8bf24d3435d844b1e8e1842096c12d017a105c8bd8b53162e246c53342cd8cee1d5a099c659265e1c0a096c1bf017a105c47d839303220e341cb87c701162c3c52f888d0e620b34167809b0eda06cc0da844f089a1dac0e980f9026604b41ef847b20f11f1e57a83e30bf24d3418c844f2886184404d8099044a4b0433587c691f7489c3498b0f14be1aec04d82ed089a0c848ef42c3818a4dcc0cf81c50b06071c391817106e906fe05e80c5037e0b0c57b88fb132216440cf81c522f63204106935291f70b2c20b88fb244e2632161c1bf017a0b2c4a9890126e60b2c48484170585254e20b82cb037e3b42480caa9184a259463942c3a44e3084552809b122a1a4c63886bb0caa0bbc33c824113f906fe0df88fb058602f49b982cb1212105c4808959128e26144d7824707c6185c32c82eb08960c8424f870a92030b2c20b8d3d0eca1c7c38d871d0b06067c91389150d2643444d642c3837e02f44928861018a0b2c48481a902aa0b0c48089531a8225da4a9c2cb082e04d491386950d2617d438985ff0d7613cc2a189530b16304c48992771331254e8bd876515a6311404d8cf29203105c48f8909082e1d4e3498695244e1aec2fa8ce912262d4a161d3730596242420b82c3026a03149b989091a7a0e943b2871f1a2a343468c8cf30b0601a4241808703220e2c0d88d1103a603ac18d92028ae7091ca2142c3923e1a4c34a92270d7617d467494c70caa2cb432c854726ad06fe05e80c526e60b2c4848417037e0b0c3a985731376313c66f8591033e071c1f185830256131c27a4573a44e1a5434989b30bea17fc35d8591033e15cc66e4753858602f406293730596242420b875312a62e044b58bb90b22067c0e383e3120204ac27b4953a44e1a5434989670bea17fc35d8591033e15cc5db4753858602f4062937305960dec48484170ea625642c8819f038e160c480812b098e13ca3a9c6930d2a489c35d85f512aa33a42c8819f0ae7195c3918582858702f40df82cb082e1d4c1618bc5244e2ef2161c0bd0ea606fc4928861035205541658909082e254c2b98976837f0b0c4af81be92ef2b6c627896519bd257e24484951b7a411c38145738596242420b92270ae6257c2c5885b0d2a1a4c48a85f50d76244c664495f826a0b2c20b917b244e333c4bb90d3137115ce20b82cb244e04d40fc895f0ec215cc4bb86950e8217d4393497795a6311404d81b692bf07e42e684170596489c09a81a9018a0b0c9b9895f19da45ec6c28ad3013631124afc417244e24242c192890e461c941eb8cef1a0a10e424a865692a723fc48f92270d261a5467486bb0bea244a3a9c0bd0596254c20b89090ea625dc4af8a7917022ee44b2c24712c7026c177495f826a1d2420b922710b629d45be858b013626e4877890092a702f41bd89529203150c20b858325120f5c48094c30871254e20b890905961d4c9b9891f244e2d0c2c592270d261a5467486bb0bea491c32b4927a9061c0a3a9c7490352152c3a98977026a34a47bf4925805e0b823a9c37b0ea6247e5318b4f1626246e1f1885f8136113a3a9c37b0a96264c2e6837b12a5115602a80b4817b217c05e917b030f15dc1c940bd8ea6061c47d885f017a247c0c388fb0ea6217c05e84551c5e254222ac18711f61d4c42f80bd1212105c57b891b1726407c6378dc10e361c7463b934d0d761b1c63e86570c9a09e432c8455144d246e1bd8b62914f3c441af475390be061c6818753124a061c47d885f017a025420b8aef114e2e045d9858b0726068c5dc83e319fe447448d94c2924b45444848417124a370438d892706f6337c62783e319fe0ce47994927969e2d745898cf107c64d5c67f833912c524965a38cd68ea7340c0c388fb10be02f448484170ea624944b6895f12ca370438d871d12ce17e41f186110cb219ac32e892712d209e43294925924a0dec8544925924a256a3a9c18711f6217c05e809520562dec2c583930322068c3a98ade93e70df44f9502b830e217c8a8809516f6162c6e083930e36))) (q (ReplayFast.packedGroup 6 0x4c941658659072625941af81910e2e1c440d884f3071a07d42a183970eba17b43b685d1187d0b366dd84170f8e2a5462090911a0d0926165929e801340ac166877b0012105c04cc3e3269a489c3659443089e112c12492c101de45d2004c2cd0ef60f8c05e86b50d6621f481584cf0c3200ec3708417026a113c04c83e30bf24d3491384cd0d96002416894430c2213dc3ed82451072478a266c3e3269a489c18c84cc8ef70b3405e86b50d6621f481584cf276a1d8c3af893f026a36ec20b922705960e4c0c881b1212207d444688fb0bda158454f42cd817a1ad4359887d2056133c3b193b50ebe36ec84887450ef60b34569477b86f629d2267c03b0d6a105c85490cd127a0f8c35a8417026a113c04c83e3269a489c36586c710fe1336a2184f5047e4b0426684cf0ef5434694f839d0e8233fa866c6b30d6a3b9c54c50a98d6a1f1c566502b817a105c8158aff13261acc57a50918e8a0254a36929f0afe218497d92bf006941e61d19122a05740ac05e50318b4e1da243ec763058621f2815c6b514ad407e35989090d6a195480f9373253d407e3a286b312121ad4326865507b209e421c80db09120d243844d01932a25841be8fdf1259223e1658694825b4d0436f40bd825a163c8bd80bc8e3f2a947738aa6817b02f4096888f1a021c7c5408be30b1e109404a8417205631dc4778b93048e407a815c37d2056489c165929f16c540ae5c58a1f1fbf0e747bfc34307691c7e20b812d111e163c6808425012a22245918b1f15c61d9438f934d0b061aec0d1834720620392680caf706f62f9a4c1c6bb0bba4d5c2ec849f0cb21d9c7ef870892ef1d141ba49458afe1c9a447c88f025a163c05e8977128a23b44c18d011efe091c81584b51b8f105c6e35047848e371a81bc6bb0cee1c0a815d17b1375407e3b2871f269a4c942c186bb0cb2068c1a387049eff45ec4a44d01a2f6256a4c1c8ed22f626ca4a2c977111e04b42c7894512f6067c442917b1952340466b494592ee223c096858f017a105c4c18945295621f24abcb4b21962cd24a2c41712ae3dfc4a24fd18bf219643094f7f848e4c9432c93a712fd25164a4934d0d8e40bc4a2495792b64d34363902f12ad260e4c1819f110a45ec64f8d01199d3d1e1cb876c92ef223c09689770b1e23b44bd49779e8e223c096858f017a23b42c78977082e489c165929f12b925de476897712cd3d1e1bd888f025a163c476894c9e234a7c1ce8cfe9b8f17e430986590e061aec3474d19a59a290605394a0911f04b405e888f1a323c442c78a4122f625dc5e24a418b1e290425a85eb0ac23072520c1351b8e1d044dc83790eb229042a1855903f217642d38a2e9b8f335c0fc92950362371c6544f3386f22732524ccdf13722922788c58f06f625dc5b74ed1a8e60d7a717c74702d614ea69ec3430e0d346605e812d111e346469e4dc5a2f62a426a0c4b50bdd34f609a84171a7a489c165929f1a8229a4123932506be196438b84f30a861d745b94d41a69a1aec09a858f1a82091c992835f0cb21c5c38184f3096a150c3ae8c0b1d76371c67d4d41952226e41bc89c09a7b04d42c78425012a105c69e8d4128da0e748bd81910346245c0d88347245935065de87410f8e0b345db4d3d8b1e04d42128095082e0de43e38d41122e293466e8d3d0cf209e43a284b50e160dc496f85ee9a831d044dc87570cee291a69ecccf252a3aec6e38c9e9a670d1c1dd4d19882e02f4096888f026a346491382cb253e346a68cc417017a04b4447858f12ee04d42c78d19096a17bc2f581f50a8613dc0db83dd012e11c268ec4b524b5346e4b2837b14d1346609a837b175e0df44fa92950f8e2e640df8bb69a2b05ac7e8488f911e2c0a4dcc741137134468bd8d029a1b12d42f54d05a54a1daa681c6c716b133d625a870293bf0d14072488f8b1e223c4ef841719e933fe9b9837099eb489c165929f15bd277e5758977a53e0e743b2937312a31c6c1b8488f8b1e109420b888f12a24d344bb8745059a2c1a4bbc6c7160125462c7934d0d762404a468afc9203152c0fc93571e8e1772447c4170f8e2d343a2888f059a2d4a447c4170f8e2d343a2888f012a1d2448084b50bd617bc2a193570cb20dfc38589df25be4332480cb531686152c0fc85d906fe169c3e389df165a2d340dfc16b04f21d1c1ba412d837e21f405e812d120225444a0898d082e26443e3898f121217e4123934d0c261aec32c8cf512ee265267ac6590cd624b49368d2a920304b45f1812d037e02f44804cf1a8b6184a610c0550175240620b8c2119e24a7c4804981a05e31c2480c4170f8e24044c08247269a4c9435d865919ea026c167c44d05e2127c1674cf59212308c613891312be4daa4c0cc7718e21ca44af89809203242420b8aa5155a2a9c9a6873d0cee1aec38189010c9933c652c8b09163e2c9c04d934d0d761b1c590844d0cee40da610caf718424a7c4a7ccef0136113424f9091048e4d3499282f10d76253a677c37b16e930861bd929f14d9253e32c82cf86421c22096c1bf10fa242405e812d129e0b3c4c28947135e250e12383e3128626ec30a87130bee13c44da85430ea9250e30b865d0c2a26d43898d1b09e10b3e05e81bf10fa04b44a7841718420b3c94f8942930726cc3e3902f1359250e20b8943132626cc3e3872912be) (q (ReplayFast.packedGroup 6 0x2b0c4468247269a4c9448d86bb0d8e1964a528cc0835b06b49c38b430d9717e434a845d85961b2a0d6cb39166e2d042a59357269a196432e866b0d762ceca5289da8077002401d833d1b7a10ec04cc06100724d2201dc0bd001200ec04c81ad127e26ac5da890f11d64d2419c845c927f002420b806100724d2419c938712372eb41bc8a3a835b06b4030803926920ce41bd89f2835b002420b806100724d249c383392159026617184170876122424a81ad1236333c04c8c3e92370b8c48d9387123f026461c491b99764c6c62241ad835a12961bd8b68835b4e1c94d85f906f62de41f186110cb219ac384833913e100ee0048417007606b4004841700c200e49a48339094a4e1c9798e30894b2b9c1bf89da8077408420b843b087a122424a83d707b200ec0d6d4a9168100ee57e803b0a964d5c32c866b270e1c2419c89da807700ec58740bd835a02f400484a521a2246c09a81a9082e247c10e843d124b00cc34c491f899e5224349c693048e0d7c38a871712a6184a48dc1a9082e2cf448f821d2775218625a843a894b06a405e8417001212940d68b0310c2257c21f843b006600c4010826302aa246c25a94609237257c21f83cb077a1d2409a902112362a341238e391c6e38d471d847900d20f941af871706aa0d4c27987750a2620348d1491b94922ee2480c95f292e10ea430c135082e216c56d8cdf198a246c2659479189e335c27985951a39216e1bd8b6e8d272afc9c38ac8835b00240d48061087a10ec2448495246a02f41ec83d7082e06b43498dbd06724d94a5c4693882e002405e81a900c210ec2448495246a06b421e803101c6215c16590210e92349ca438d28899f32dc9c38cca835b2cf45898b4f09960f8c27a9223035a113a05ec0bd03520024267806110b60874349949f012a105c4308901244e4d3412382cb0d764c9432c87030e0a0e34244839f068d240620b90d1111923ee0c8839090c3105c544934d0d8e1aec6e284530ea71c1c38183430cb24c9412289cf0cee272a349c1a90d2608762ca84b5043a17bc071925107620e3c1c68925034d1a4e09a84170ea6259443086bb04921a4a430d49f012a218432c87030e0a12241a3843f073e00cc170838c8ea70bb43a9485b90b606a42678061017a04d4004841711f6165425a85eb0a86525c4809047152124069858cba91f704d420b88fb269a1aec3638901048e4c941af86590e2e13cc2a1875d18164e1c6004901a0422a444af843f07b2244c54548fba042105c446895f087e0f643e388fb0d761a3c38984f30a8649dc3aa899891f7244c606488d999e4e1c65d487f848e4c9242dc009082e216c35d8495087e00c40d4888d0d25216e00480bd026a133c0d480611a3606a420b887f091212d421f803110b62236165885090ff1c0c32c88610b2a17ac43ec54326ad21869ab854b1805216e3a4885b270e4c323a9cabb270e2b12267c009087610f40198031099e0b8407181a910ad133e004843d07b200c421d84950912038c05e81a92042105c91a88570596489c2678dbd06721c7c489891518191c7e91392ef1779133e20b81a90876122424a9235087a00c407188570596489c6de833906fa0dec4fa421d887e00842ca92d5043a02ca05ec0092042133c38f80bd082e4d3435d87530e06114c3b28d110e361c7432647538d8e1d4a05ec009099e02f438f4753960219dc583471f835210f4018843b01c6408420b885705961d4a267c009082e1c7c267477b8b2a343238fd22705962bec365d49d0725133e00484cf0d9602f620b80bc8d9710ec21e8489092a00cc91a869985c24a7a267c009082e2bfc267934d0d762b7c4808afd0b2a5232267c1a9059f105c21d843d01c600c491382cb10ad061e3e38b3b270e2d1205ecb3909964e1c2b48b430b5a165425a936f165900ee59c8aeb09963f6c3e385ad169a2cb43a1917f13c1002600480bd0d661ad43b1841710fa00ec0c38c2513222aa404d8c73048e0bbc178844d05960c8424f8393032206cc0fa85ef18d648ac1dd8b8e830f00ec05e86b50d6621f40048187131a1ad44a08247082e0b3c4ca85f9269a33c4363873d131d0b3e3a48d2b074a3402166c51d1b35061e0c3803b017a002420b82cd099e091c16782470d66309c2fc934d19e21b1c39e8c22899f1ad420b8aad205e1c7a166cc770f8e26020c3c03b001202f43b18dbb0d664ed435a875f082e061c1668247099e0b3e04d934d264a1aec32c82ce899f36ec0c38cef082e0bb6a55929e859b1ad45404187882e2a943e3894f212231c201dcaf7001302f435989090d6a105c43e8009007626bc4ac89471286261201dc6b30d6a1d8c01d891f026a061c123891b06be1c5438b861309e619642a1874f0eba313a0c3c135030e2d1a01dcc43169e2b3c04d8135247a0644944844d036e326c24f81f5252a17bc6654009882e00241668993017a1ad4359887d007640ac00493b50ec61d7c20b87c7135a0bb481789b285db105c3e389ad1b764244676403b859a40ac00480bd0d6a1acc43e869900761d8c17644cd905a204a176c09b026a36ec20b923d032211340db85830726073407c83d705964dcc4308439122a0bb4177815508e64f446c442cd817a1ad4359887d059a1acc4b742cda056002405e86b50d664ed43b1875f082e0b341238135244e) (ReplayFast.packedGroup 6 0x105c0fc8ebb025614242a18aff13064d322a0c191082e009c349871f03f248ac75d854102564d34284854313051c7e570867714a9009e34c84390066009c010855d228d1a6624494688d27297458686778136113c0da865187ba04ac2864541961e026c52f45378d6a0024267c58d20a1114e0fc8ebb02561424286854307ba17642d383df06ba4b3a1efc553193d01862c684d90e561d1495f87270872181406d90150ca20c2401dc58d09b2017402c850c80734d4c591400980762f8c03085410d6600e401d800907be1a4c8bd8453099e19dc29b8702899f1acc8bd8453082e2394267469380c2150401c80090d66257ca0744cf899e1c0a030c5410d6600e439480610ec90f7e2a086b3007200ec20b8b1f22f6114c1ef90372699150601c803b0012408421d843d092a0f6448984170f8e2f82267c6590f8e31c443f8aa687bf1f1c59040398072133c1ef4537892a249421f44cf80121acc267929f28da0e741709373005e00cc21f80e3034e25447ee44cf8d66133c9318854899f1acc94843df807200241adc43b087a122424a80330d32087635a9234807300ec5b183df0012133c430803b043a14dc1ad86b30076105c01c904715590d6e20b843b092a4d343638c7d06b6407c381453786f6087201cc6b30071133e01d821d0012105c1ef85f9099e2e4c3e38b8d0d1e1aec01d800920420df44f686792949133e810841706f6319c63787c718fa3f1c9a58c5d098e150222ec33906150f7e01d920904390d6e32c8679264a09144fe421d80762bda109ccd719523f1c66241ad8996061e2648c8c8133091c12289be8077002401d86b50d6610ec21e803305c212243b180990bde038c018820f10ad026601d86b500121acc21d843d00660b84010826307960ef424a84892042105c04c8b03099e061c1f18a8d048e3c6c78a8f171e16185c18c92b51be220cc4094187987a4e1c61a4099801200ec359843d07b210ec24a90210132244c35a841707be061c4c98a850f8e4e1c5634187979a1f1c9c38c3a817b1f1c5804099801200ec35a8417030e002401d86b50d6610f401982e10ebe4a7c1eb92bf035900ee004821d013200ec86889008077002410e886101321ca401d80bd0eca01842cb843b12b212546de870306721964109421d801200ec04c8729017a105c22e835b1fba08721adc9a7270e268210ec43b087a257c6de803300420f2c1a1826317fa2c0c607821d06b616b42d2903319251176004803b01321ca4810876500c210ec21e8dbd006600841eb83cb067209845fe8b03181e08741ad85ad0b4a14dc649435ba8423c6210ec3e317a9026605e803b01320024430879d12f5084e4d78985126a0f8c75c40998076002404c8417030f061c9c38c06830f2afc59e8cb7198a32c412387310a961a4c0c3835b295a13b43068718830f3314658873128290266004803b0426026419e8186842710ec2448495246a08720c3c009082e00ec05e818728e2084c6669498843b105c9ed8213270e25f2109d34f1751061ea358958825b349c5a7403b807602f40049021082e087409688611202084ca31843b087a12546de83d90e06244c1a1865912464c943e389ac825b1ca40c38fdd025a114c8bd412d882e117438f8703092a04b238fc67d12463f4222ec9a5270e267a0c3d021082e10ec21e8489092a0f6448987030cb2061c1ef85f910fe4cdc3e38a9887bf1f1c606421d80761ca405e80092042105c3b28061087610f4071849500620f64489821d0b2e215c1659227122a26b2030c59d00c108768108417087610f424a83d9122608741ef845d270e3b9c61d445d9dce30ca10ecbf9270e1f1c664421390c2518c10e403b801200ec43080bd08ba084c38f486189122182109c91f0b2a17bc10984950e061964493820f129221fc4d949278cb20dec107821d127621fc4b3491f882e10ec21e80e3092a36f4019803105c20c843818659123e24e4a3189269273249c9ae81f5071a0e5c1d78bbd10fe29f2493c9871292264c4d9491f8cb24d5c2a185eb111b165c42b471f88ba00ec05e8009082e1c7c2ca84b50bde17ac2a1821301b612546de8703124e256c5a98215069219e4681934c8427527c04a843f243a008407f938101660e4c10282128e3f117401d80bd0012105c21d84890e3e1e76107935c8e3f2ecc49c445d807602f4004888d0f3a105c21d843d01c6122424a8dbd00620ce43818659246a0b8c4a1891f08ba1c7a48fc91f1975250e9ab85430bd6165c42b82cb244e33a2446c03b017a00243ce84170876122424a87030cb233542cb85eb0a864d5c5a983df162d1e7625a80398072018446380b107961e7418441ad882e06b444693870f8e334a446c7c7198106b620b8187035a1f1c1bd8bb0835b4e1c1bd81ac900b1c641ad84f28d971b1c39b8768835b1f1c5d3403b817a00248108417007606b43658943111a251c56189a3048e264c9a6932518721aec3638659100a167466087650e3619324a1c41705da250c4a3d223032251b24a1c37d0f8e28d465a893f873a23ae13c948a8d97105c57d938715f906b601d80092042105c0d688eb0d9624fc9c38bb4927f132c398893f0bf2346c4a0c35b0e3124fe9c38bae8d970dec365888c91d723ac5388bad174a091c39885f91a36243e1ad84ed0e3123ae810841706f6))))) (q (q (q (ReplayFast.packedGroup 6 0x54c1b1499f8b4e1694594499b962a2cfc5ad8999883215b24c8c10106990e4604880930721263e01a8987833621524c2cac30b462ae24c1c091011e071a2b7c5a30ade2ddc20c8b9c930352ec237497b8832378a030c59b00c125be032909e92cf40e4646495f89462ffa4acc5ff0d8e4a9c97049538e1e0e5c348856b11f70b2c47d49518b4e4f024a7d46d253e06449b985a306e21d1c3a28ca0928f052486349438b4e2e5249cc72309f61d6a49ac39d06e1249e3a0855f0eb5249624784c29247106492c82cb071a0e5c347491f873a4c4a48ac4d70aa2141a489c6c30cc21baa484c6530c9e23fe24c840c8d2b07cc1c74651872e19da2b6c5a50ada4d2c0c887130e1e1a543b682cb0ca1238e35f87390ed501862af80608d1f1afc347870d0ed521861ce929f10b71d1c67f40c58b22071c0e180c5084a440a3a9c0950922242452080e48e3f0d7c1778097265119ee33d90028d270e8c966467d8cb21d6a226c4a30136113233bc7410a81114e1ce83b6887705fc1db43f7848e18521efc72320a50f6639b86c32061087660d8667181d084e3918f10834306e40d340278012009c22980a11606009c1ef843d07b20f5c81080a10012105c10e83f7034210f41ec84171bb6084a1fbd36519ad087601383df0876125424483f7043a0284471802708761254244843d07b202840048417043a0dec6ed94b6834306845fe8fc717e10fde1ef802707ed01860a4850e804f0024395858d00c213642c1919f004d0186004806111fe0184004858d08971acc8bd40618012163426c858303222444050872b082e0f7c03087650d6a112c4ac8b130cee298a225c58d09b2160c39587650d6a064448884170cfa112c62789bb0cee2b6a225c58d09b21cac3b293b50d6a24246dd8911089626bc34985430a924d444cd46939e0e42444da444b8b1a13642c18909032236ec20b86930a86152493a850702560f7438f81b10baa112a38fd351185d1a4e395858d0eca4ed435a84d9082e1a4c1be86771fbe2732349c72b18864d5c32e9091188d01860508b03014200241ef86930d6a3074484858d09b2160c6dd891112fa01842a1854926a2345a030c37b17724d5c32e866b177e27dc030874504f20e2c1b8469380120284488858d09b2160c0c883df082e19f438f8c4f13762f143498ada8e3f028442d467d987a269c33b8ac8817b15245f840a18012028405e85930ab617ac24494c910c210e426c83cb251502f605080090e3e4084176843b087a036c2448495006600841eb83d91226068448a87630b361c0c05a867d04c2105c48f80bd082e248c24484950e06196443f8749082e257c3e38752924752ac184491f980624043e38cb5188244d464c49158e3e002405082ed087a0f5c6a149018b4a52ba38fc00901421c7c47fc55f02611c7e004858d0e3d1d7e1238245138d06862a894908143002405081a108a7164c43094688343002422981a10a6f1ad439591da834302841ef843b087a00c407181a1082e215c1659227291e3114667875f0b4a14da3cec71506bd114e05083df0012114c21e83d707961c5a229c0a107be114a2a0ccff07190d6e3a286050e4d0b3e2d685a5192d068605083df06b602841ef843b0012150405083df087a0f2c1eb800903421c5c16741a181420f7c21e83cb07ae002438b80a10342408420b879c87ef10f41e583d7006200cc21d800905c21c5c1fb47938e4a1c8c3c9488f90a2047c1c9485585c20e4a3cecb3912aa2bac5a185a526963f1c0fc84c7165a1d1c8bf85d88343028400481a105da10f41e583d70e2e0bb421d843d0062038c0d3946c834302841ef843d07960f5c0d08009082e1c5c395837b0f8e4afc4b447178b36052428641b38e2e06ca3c9c27b0cad06860508417035206842fc83df087610f407180310ebf223c42b471f8d66414234cc1910ca30e5c1c841a1814200241ef843b087a06842a0c5930d3106860d480e30062215c165841703420dec5d28b7d0b4a1a5429bc7131fb5114e21e803308760b8401883f781c6215a1efc00905db1cac35991b285cf16b464741b386be194430a40a1814200240d9872b0b1a1d9435a93b51b76105c48882ed0e56105c3e39091135906ce05080090e5616343b293b50d6a13642c181911b76105c848872b0eca1f1c35986b505da310433b8acc8263163426c83f681430024488853709b216342c1854103660b9c1ef897f16e6105c2c684d90b061c7c220819118164d34913831924563aec09581310a1214342a183dd1a164b3c077824725821e4c05043df801224442a0897f0a822dcc00484d90b1a24442c180270a6e15040d98c0b09b216342c1819108a50b9e00489110a6e13642c685830a822b4c173871f177a24444d984d90b1a160c0c88ccf03f23aec095850907be150c48542e7977a26cc0c88027188a1a4c66741b38322105c533875f0e3e256c5a98af3169623fc0fc81b1036604ac173850d07ba4b3a3afc95b15e606440138b1716961a4e04d922a8a8314dc004854106f62dac2c684d90d26141c1ee92cf048e29a2349c72b0a863c1c534824710fe4b3c32c866b07ba27a45b6850d030205343a2827922e60b121fbc50724ea0f2c1fb4541801224444a68537001213642c685830a822b7c2c6869315fa1c7e25a94688d2713642c685830322) (q (ReplayFast.packedGroup 6 0x226c4c98b7481db03b42b7899911462cc4653895f13720b2c5178ab7113f091c19182ea8adf16944518a930e82227c365856f28b621fa451d0cb0d33228c2d1456f9622266a076c56f14d216940d4899915de22a45ce88a5048e1ce486587691f8e1a6418f848105960bac17780ed088a41dc7ff456f8b4a2ddc39c84d10eda15bc451c3971e0519f6819867c91371cfc2cd85511a56245233ed03f0282045c67d867d1136351c6f18aae9137226c45186511911228e4a988a30b36018469383dd1a5224e24a9d443048e2ca42a28cca91471944629489b961630dc4dc8379141d19f65ca89431bc50ee6095823d06c9050608b8cfb207e050433e89530772226c45182471f860b2c4afc5a5071a0e4c1cb81910eda1c3c2b548a38b4a51bc1938b130946175c37885430cb2228a4a9c5a512a60ee46f18ab692a7169419383b928de227c25185d70de2150c32c88a3048e0bac16586992006328234cc5a30d32432a451d00316a9227e3288c2e8cfb33ec08b8bfd0dc2257a0a0c89f16ce05042d2873f0dc20ee45c08aef1882091c2eb8543207219f49a18b8e913f250c66a83b916dd0506535897b14f1045e67d859d0896267c08b8141197240e44a98c3b18e9050608b859d133e1cfc67d855920720504451889f159e2a9435f88fa913f156439f889f150a31ca451cabb196e227e35f83270cfa1bb20a0c8a30e7e1ca45dc8ba5113e169435f88fb171651bc26b8551122a49a40a0815128362eda47dc5a5254623ea08bc59d0896267c67d8117167e40fc81c8ad1150a31fa568d0390ab21cfc5428b2515a22aaa59fc73f1582330c81f8b3f161b1564568489ba0722a145544117822e169481f899f28de0ee481c889b150b4ab4538c19112a71cfc586489b8e7e31e4591904d04f248421dcc5a50bf21afc3b789530ed1045e67d8a85207e045c2ce899f0e7e33ec44d8b3d048e226465e904d04f20ee244dc6bf269a1bbc1238afa822f267c39f8cfb207e156453885a5275e29a42d290390ab240fc39f859d0352226c5cf8aef048e4ab40c8867d0c261c3438a85fd0eda0d7c08b871e973f17e435f88fa9137226c5cf4a7194e22ea45688ae691f716943b792ad0d220e5c47d4b9f96de1cfc2ce872916c6135c2a8891524d205040a8941b15be2db432d887e8ddf105c19382f1012e3f0c967868d07ba33c43774ad18cfa21fa4cfcad1032216742258cfb133e2e7c65c85a319392e7e4cf8cfb15a206445cf89010b4638c464d4b9f920232dc6e28c84933f2b440c8859d089633ec5cf899f1a86322c2d192ad0ad6316c2638d269917350c6458de38e72378a55fc3dd0c29267e4cf8d47157e168c7188ab6957f351c5578dc5157d267e2ce899f0b4a168c956856b098e1c3c69387690d7e31624cfd03f0b3a267c3288c891c631afc71846518ca2432a4cfc3270b4e267c64482470d7e0bc4967934d0dde025c1ee841719e12e7e71a8b9f0b462eaa71ac94319aa168c2b592ad098e349c5c24e318ca21dba6f1cf470ced350e2d285a7191533565ca8dc517512eee19383af254a33547e14ad19a8633ec2ce844b12022eec5678ad11b8a2aca5ddccfb1a8616742258bbb12021ca43a08677072632641cb82cb0292071c04b876d247e1ce464e4bbb92022ee45cc8bbb1b8b1ce45a34d4399f6167422587291a861d041c9902519324dcc0a480610abe40ec1a7837503860f743ad81770cb20afc9db8a6926be3cca6ddc6bf1a35351e2d2914c9a8740fc39487410cee32641cb80610abe33ac695c3dd0eb634a632c935e8e3f091c38f4d278292157c28449438b4a250a68dc5f90d2133ee394819f19f6346c68ec591033e340439188550726007c9b98a5f05861a542e480db016e0dd40b881c499f7067c3948cfb1a371cfc26f8d11a5f2215267dc591033e33ec391839326e649ec1ba817902ea070a686c591033e342e6a385849a0f432c5f642c38b22067c16185849a0316440cf92550b0e1a544f04cffa196315a67dc19f243e495421286950b9133c624f846899df12545bd843e99db01c48b54ce995f2091c541499396de2d8420c899314d1335611e8360999b40041f94ccb96722ca44d88b0a999331c45a74b7d96fa29ac43f8ae0993321541c9802f193132d68ec8414993300cc27492fa98e30f8c9f84c6b8b4240122e3c53b0a7a125c2e34c47a4f2484c0e24c4381b61722620cbc309462e0260dc19f183530fe07184be987b13843934c3b83224ab2613c4cb0a962efa612c3a90ed92efe5df84f292bf2f345428b6717fe257c5ea4c1ba04a0d825eac6bf0ddf0c9c3774bbf82560d8a5d9c99916052ec62518b70974f128c5f24b7994be015c0e34b53a3b2194a5a6c73717dd286e1bc8a1a968f1afc3b44b3b892610e259bc4df1211276e4ac837f1676276c3a2827906e241341cb899f20952c5682583a90bb12c3e3a38b0d87264dcc8264ac792b22e9a54ac20d249d2a26265856a94bf070c0e380ff016d29560b593dc94930c941754a358816531a4fbcafd1d662bda4f6c37b06fa27b24f0c4930b912736035806d031926d64da8cfb242a2f9a4e5cfb11dfa174c7dd49bf804a03924dacbdd1816151c5f549af881a19524d6c06d00d6062a4d3c091005621521efc59b0292157c1ef8508934b128c57a49a3960e26862a48af882a7) (ReplayFast.packedGroup 6 0x327c4ac84d7137e3372108c6e92179002642d903900121a4442d84a51926084465889358b5a284a348c85b0b361294004929f26e624d43a2872305960e743488149041a14340e483b300ae4b8a348c5f905da33443484a3599a6226466c44a5894a28d2535c72509b62422520c7430e4e28de3019418946b03b40048c0a942713444f8d4bf072e3c0c2b5485b923e216a4edc2470c25216e44084a590b6002425242118422267a4dfcd31257e25961ad8034929f1cac26c819f133e1d1c688485ba092002457e441b87d614320d9c05d07e600cc12f4009836600244b2841b0a92152c42d85a5129e2adc81c8aa8929f1cc4123876d072e0e3c0c8856b0e261d3c309485b8366106c4b280090e62084c4a785a50eda0e5c42d838c929f1524541456d8256284a20dc965001206cc20d856d0b4a1a66825839724c915b62b685a526ae412c32e8397129d15b62d2837b20961a645ce441b92ca00240d9837b0b4a47c40d4856d1332412c2ec841b03a2175c07c81fb09521f0e41587c293470dec53749938d7e264a4c2c4d10ad5259ea60935692cb247c4b2904901da259c81c89a292cf259482480ed13ed259600481b32092169458a8ade84271d3c43f400980122184109471f862203ec8324213801206cc824871f0b36267c57d89650a860524109850892cb0e7494f9373126a1d14398837d0ea219743338a371efe32fa38fc009036641244ab896515f64a7c9b989350e361d1438f8f0719791c7e4b287310e3e351c9ef8abc8e3f091c3a8865d0cce318c65f9443113e30ca004c009036641242de89850e8e0dec1be8ba9158e34544f845bd833e137c442859110aa161c2df85bd004a00cc68c84388013259c004899f03660dec5b3400983661cc44b380090e3e45124b2c5490a96314a38fc37b170e2ea45ca89650bf213244a04009836641240cf8d01071e21541c987230e4a0e5c1d1802505964dcc004871e8ea715242a58aa08e3f0dec8658a6e8013091c2c8819f0e621c7c3b687150b42169c309876b0b0a197433386bb00121d4c32b8ca292cf06cc8248967130b2b9c4ed8b3c92cf06cc824819f07260b2c1c783970b22412c2d08d0b19d506ce440903903651c462d085d88367259c2b288810b3603b482489bf0b4a257c1658711032226142b58247098e1c4c0d94711871e0e5ca5f876d15721c4438f4a1387ba143a4dfc8a3166908464d3819f042221524b3c8810e5603b44df851109ae1d1c688819f12cd26fe07689bf033e30024dfc88101da0e3c4cf839727fd267e26c8d0086ef4dcc1bb498184a2096401a48fb872e1502440c88101da333c63b8cdf1232256466e899f1976266447d895f255a311445186bb0d7e4dcc0c8859d193e33841c788550e8a0e8c359801f006608e432b840b22be26fc0538980933f245c0cf8591071e0e4c42a83970066432c64f888509be1a542de85872246290421c488181da22046054211833e00cc1c7839f0b22221426f85bd0b0e26fc108843892af067ca364881933e03b4509895715b62204561899911f6228c54f86bb0d8e2ae42ce92ad15ae1d0c0c8838f072621541d193730472290432b840b137d255e076899f1426255c66292ad03220e3c58783971a1d255e076899f2092284c4ac8a3512ae30e458b8c4b11f64ab44af887f0e8a1aec0c893730cb2193c11c885492af03b44cf8a1312ae06449568c0092af03b48248a13134e0e4c42a937312ad28d64cc9443048e2d024abc5f907260b2c34886bb071e0e5c865823912b2167452083a3137e28d42d2876d0e5e1c4438f895714d6340a51accc1146a3232535c40b0cad284e076819f0b220e3c1c98a13072e0b2c56d9227082e161c86584df1571284e076819f071e0e4c1cb93731426432c6548a598e8e4132509c19f0726215411c801f26e60b2c1c7839701da267c824859114260b0c52f85a10256346c86586bb0d8e29641f1876d0e1e13d252ccb171862312c43f87470cb2193a509c0ed134e067c1c783930596215401283970b2229041d189bf084a4dc490f88a10b4246a424b8d1b0f261b1c9d68ca4941f138495f499f81da31bc8248b27141e319c4cf88a318ba1d1c4af816b26e60e2c1bb4a0f81da4124593819f133f2ab4640887f0cb20e4c42a895905964dcc11c8c7d1a361d14867499b86f62c7a4c9c667130d0ee61f19443077213da4c3d3250dda0b9468d497b94b20dec5364953861a4fa249cc0fb0dce0c4c85e49159b8e119a454c2471571229616582ea913f1acc7ee489b87c62f5a2b7c3e3179d03b60768c0301da301c819856e8eab1bbc9a6456f8ade03b433b839717ee52fc5f5473f805e261a33ec5ad168d194605693f68adf40cc2c8819f01da340468e844b134e0e4c42a82cb148215bc4df84251142126c24b879319a2346a2b7c19f07260b2c2c886951a1503b686880ec8aa306440e141418d863c9a08bc545136103b68198cfb022e03b40a089010aa226643288c9a8aa3378c6164141990a24046f140ed822e33ec0a0903f0cfa03b42b7875513322ecc54685a50e7e226c5f1859b0aa224543ad83dd0cb24eda44dca7115111d563aa8c4d16262a6c4dc895f14260b2c44f47558b4a1b2c44d8a9d153215643aa489b8e7e2c3457a456f99f6045c0a0903f0cfa03b42b78999132640e45c7456f9702))) (q (ReplayFast.packedGroup 6 0x118e4cc81bb0e360284004859708c619f656d8b5d19ce0524287924b07ba4eda231c0a11222269c4cc871b0012165c0a4820f2882143c0e181c911b2136c1f68463032e263c2f885a10b96416424d879317ea4d6433e40a78b2e246405349118012067c4888855072640a448a85b5004a448a4dfcb5f1682248c58b49998e3641124c3c55d0011261639b8ca492bf165c48892830b0d253ea5c8b5c91db091c12289ce91131a243264861841e17ca053c597014e06e42f648059e1e3c743468f268e3700242ae80a08d272a7c1238b1685870f242084239896612ec96641bb82a60282099c66b0cce2822053c50f08c217aa050c91f037608e4050813320920b0c053869306f62cf46648b128d272e046388ba8814f08e405381ba82672e3c8248860814306ec0998239014241243498c7106f6029c57a4693826606ec11c82c32092112e1bd8afa826706ec11c80a120920b0c5b38c71014e2df432e866b126a2dfc4f581bf16ed029e004889f0d6612d438d8541072e1cc40998750814308e482482c316c606ec22580a106f62c243988419251e1f1c49a89d7164206fc58c40a183760dec00480a1014e227c38d84b50d6606ec4448f0726ae2c8432c87030a821b4c34942c391da0b0a225c37b163508e60dd90490472253c225837b12cd112e5788b9108962f0c26587310bf220124a7d0df037522161bd8a648ae70dec5314239a09206ec0cf8855072615cc11c82cb26e6025c86f888506f62d6c68d93570d7634dc32c88fb8e8a193a442caf128be29ea430c37b16451d561bd8b248b7b26041b0444ba1be2eaa1dcc3e317b106ee00481bb0b7a112c37787550772313c6388cc4877306ec2de844b0eaa002437783b918e22f621dccac31872510c12383b916811d560dd844b17cd1bbe2d988848b7b06ec2258861183a2a442de8be70dde002425a86b3279230042cb84cb11f62c1a377ca9117ce00242cb8b730dde132c60f86bf0ea91bbe2de8c008ae74c3c00444a581e211f48fd444b8aaa00221cfcca91362313a0ddc1bb073e112c16184a518e224d461842c38012165c0cf8855003e297c1c99373006600944d382c3041e16d462385f3087205d42c385618e460dd2225cc5d089624d4633444b990223bc4d380090b2e067c42a8393003e0b2c9b98a5f1a361b1c63e82c3041e311c2f9817512ed0e7e004859722f61ae42258215073e065c0cf85971b961584268c5cb096617ca1cfc009042a165c8bd89a7071e21549aa839f004a036c699444b889606440cf84d10ae61bbc4a78c71185d253e26585ad0ad515ce61a8c8913623192268c44b033e00242cb917b0d7240fc2688573129e31c45e5494f970a2c644dc8379143115ce22581910b5a2612268c4d118a62abc614857316511346004859722f61ae44a784c909a213c24a7cb87163626e450d444b801221541c982391f9a4d920ddc44b037524560cb8694910332a449a8cc4837706ec4408905926a2fd2440c881180119f639c8768837706ec6548935198a067c1c783a30e2106ee4d380090cfa1acc9e488ed01421acc9e484b5014e06ec0968597120a2cd462e8ab911f7091c47d4905926a06ee04b8597158624145a08247122a065c0dd85ef1fa2403248ac24707260b2c17748fb8d6613c41ee891491db1acc004819f11da009442a467d8012165c33e8677128604b447d8935195523ee35f88fb15721d545d04943991a331c39c86bf0ed60e5c1c689178596346a3aac75509e2183c4c3467d98ba320c39c86770cfa319a050c6b3096a401c0508493243923b62cb819f11da0e4c81485b50b6e448a33bc009033e0e4c16587110b6e3432225c0090cee15942258215122e065c2cb8dcb0ac224662e584af0be5245e00482150b2e45ec0e284650ac217ca225c677089624d45f846ef926a3162225c0090b2e112c33b86ef126a2fca377c6ef0e7a1afc47d8a8301da2fba377c9170aca1ca400485971932064435f922311f62d9454186ef130e183c9f849178012165c2258917126a316a48bc6bf17b623ee39c85ad0ed1238e06d85ca9103067c1c7839f0e2119de004859708961d0433b839707461c445fe8881155e238c560488197fe1d5c32c86bf130d1c464d38009033e2154814802501ca10942da88a089a30f8c5e644a5991a26c461c412d8996134462e40ed8cb61af44c340c5896e12bc0724009801203140768ccf025a323c8248b4306f621845d7412d801203140968935195904b600480ed018a333c0cf8c1b16860deca368bae818b002406284a5025a40e464d412d8012031409644a581da00240628cdf18e612943a385bd196e309c5a7837b0a820e745dc44a58012031464d812d8b4e04b45098cb6825b031400480ed19be067c60d946d0259031648f80c486ef08c482040c5818a40e406284a5001216f482487470e2222042a58c610e6216940b5876d12be0e5c1bb488186f62ce42d28b148e232e9439885a511f61db2062c0c5129e129400489170e2222042a48b2c922f054c062c4a50012216c062904911021c461bd8b99174a250c50940c5833e2154012838f07460e5c68084c70726164400484a510b633fc279812b038603140fa8711114122065758b2d0b4e2c5242dc96b0d23152462b44a5801203b4440872b122e246439f894f197616944cc8a13188a) (q (ReplayFast.packedGroup 6 0x81c1d083b2973f10d42c04b238bf22c8c3094b9d80da0e3c0918034972b0c3ca2a4b9181f644325c7c06321052e1e31f85c49703110c1f44b7d8906468a5bbc4770a2e468a5bac10900d607cc8984b5d88fa0f0c1fe4b5b824623525aac1d502b52d3e466920f02b12cfe08485e30ea92cf634f86da923b0ce4131445988b24e92479c60111dd116622c88f3112e220e1bd888291fb12141118ace91e723cc441845906fa1d14470839726ae1964037806b1192219ca4082c70686234a479c8bf08b21d1c2a488b891c301bc036836e91271a2c36c4459917e11644498747169e038406f85c911fa2384038806f11e63cd47cc872f0ed2189c3a2891c91e7116444987470ac5224e3a393af117e169c45c44598e8e1c8c45f80e101be172459e8763167e2d3c2d385a511e6160422c8892969f169c47e4b3fa75e236259ec8d9117e4ebc2d385a511e616348bd4b398e8e4e9259bc6bb20b52cce037806d16631c841ba4771807a1dc48f04b298a3a01da591cd1b047a0b2c1824b1f8d6a0cf4382490d8e8a4e92477c6b12471238628888e111de15144864b1b8c9209f2589c36304c12c461898e0a931f16844c74a138d5a284a349c5910d252c3e2cd8d26961b1abc6ee4b0b8b1a4a02584c74126792bc628b942695d7019c9de4ae183a24812235c065279911a6235876308d12b46188879f0fd63832567c62722164e62563c7d10f0e01d4002826c80ef01dc31d884b0026000c8fc4ac18112443a1f8c05b07e12abe08690c495531574a204aa5864e0eba550c0e30db52a7604880950b0d2a6e0b6853d128614ea549c16306e9059601a813b0336138c0b24a8d8e8a09e448440fd81fa02da544c1830391054e2c88152950b1c841b94a7b84ea08ea0c3c591030d25ee398897a94f3191c393415382a6161c8fa81ed01c9260e3a2865288cb166c0a48982859f0b3c2328cb2830f4c540c3803482cb05940944a718e8e30f2491ca7106fe248a538cadf06fa27a250bca17162d29966e18ae094c708bc52c4a1b96c6151c5b24a138d9e1a924f9d38d0e11268e04a89a293df3c8c71182e91ed127b624685c893d71c8c59b49e189be4d8a4d7c141135d275e06c8c3e937f036c1a449a7808636da4d1c3cb006926660ad800b107d264e19e830a931f11fc7c749878d1a0b4a4c2c3d7086d238e06c88e292f71ce44c2496784fa29624afc9e10b0d250e24b840e926b1474887419d8a8614e44da41878b22139c0ce81871676161a0c3c59102a6160c21c819d202904b6096818718cd06660cc8582897f1c2c25f870492470dec4e9492187924e5248aca3306f22e82482c37d13dd22164f690e115c522061ba81250e4d21863a38e5a900b015c8b0479383e2063225fc48f097d1d5624684be8e37019c9ec44658b4e32320a8cf4508c902860a880a08e23348c57b46ff9ede3de41d58f008ddf27dc1bd85728cfb05ac717853909c2103a33bc0b1266115ce5b98b630a962da2232cc550b5a317a231c069223510f65138379164d084e6ad82a705460a446aa420382421c9a0cbc20b0405054e2c8858082a347544f98bb481432d2c4ee837f15d100e648f80a10a8600242cb8039096a218201cc03902a2065c0a98212832f02842a18151007200242cb8153208a19f20a8c03902a2054c0cb842394d20dec52b4197832e264c102c37b1609065e377887f15bd054600480a10a8600e439589a70b2e10f499384d70e8e34449d581970372257a01cc0a100721d1c0a8820514f2108c82485728847150c3ac8ada840b05441029049042742845b742058142150c0a880390e8e08143ac8ce6840b0024050854300721d1c0a89049040a269c2cb8327042624845ae82471f860b2c445838d072e0ebc0fa895e8427466405042058a861d645e24151807202840a88205209229a444287470e6215041cb9286840b41241024151807202840a88a910e8e46620a8c0a100721d1c2a1919916e6307c3a380090b2e0c9c0a88541072e0ebc0fa85f282a3127c5ea40398142150c0a890490426108c44080390a8e345c23142138142412421e821312f6151c4d18a5a842711942a3821313262cca232c46513261d52232c5f915c62e4412386670c2510f6211843c82a300240cf815120520e4c42a838f095e009483c443d8cee24144a14151833e054438844238142150c8224215a00e4874211900e840b264c1098b04837733e45f1415180121a5410285f082831d0c32740a7a0460e32050c0090b2e028439581410eca029c35c871b001208542cb85f30dfe0eea053c9870012165c3958765042a17cc2f6846108ca245428381c509b2135c05341418e36028439580090282227c3c9843d0e56002444f8597264e135c3a38151199a141a0a0c14126ae05040dd873f86f61bba0ddc1410376259a377c66716e11a4e0cf85868283028481c80a10e5600240a0889f0f261c6c21ec20f0879118e59e8935166110f600485970bda17cc48a84b30b95050638d81bb01421cac00485971332269c39f8463264e135c37787471bb605442838d1127564004a0d860b032e06e48b986d725f6257c21e869315b62d746738ce3048e0502349c805137e1a4c1238ac312462b724afc0c50be5118e23180a10d721cac48849198e46141a488c0090b2e1d923c9c00909b2067c42a803312bd) (ReplayFast.packedGroup 6 0x11d488f4deb892e079c038901701ca04146a286491b124044299886b9bd63602420c1f5039e07346c08d8327ee2d6a401ccf30ec9075e23b81d7108220f4858882107fe2e441de8015077e11044018d9083af0c4c37380fb08ee1b34345886b07fe42c441284ad0b9a237c6c181d703aa31e66c78b3b86ce3602435ccf3077a0efc59d900f1b22163c96d480386261b9c23b8c79167615f43458d8310d6075c0ea8d871b1e36041b38d890c4e0a04366919d04d9113e00783130dce03ec23b8069220e0f0c1df844e83ef43540fb82a3162107de151861d06261b9c07d847700d207dc1ff8813216220b441988250cde19cc6f884ad2466200c85b41f78dce0c4c07d861d08ee01a400781f70806204c858882d104a42dc33984ad10070e642d5904a83ef003c373831301f611dc03481f7104a42dc25685a90e720e643b641f7877e364400a8007001e1b9c18980fb21aa0cb4171861d08ee01a43c290c1107201d413686731a8a362402890d91b0e0b946c593730d1637c4401883d0f42208425681f70b5215242ec50d9855a44fa86ac61d06261b9c07d84770fce1f8c3f690b1107a20ac95a84031be22e4425683bd0786169c34584411b2a2cec6cd46259b1a0c4c373847704fe03ec3128d9d21aa437c3f5832d05c6436286fc8130f124ad40038074a1b3028c6c4822f0c3a47ec6c8836317fd43566c6862500e60b22312c31301f609fc0518d890dce11dc1578d87007a01d43c087890f1620f43f5882b065a0cc425682e305ca0e9c6c58d8f07164dcc6c1868b01121b345c786250b561db2869c331075a3612868cff7219f0a0c6c350cd8ece366a863c7671b1d30d66c38f0f1869415680b86e30dca365c4268d8ca03b189c1df8485080918d623d80f505421b9c8df90f48c5f18d431745298a52148c39345318a5a14c482a462d8bee18b26abcd57203a4e12857cb9312da04d457950ad82de42a63a3853a833316440cc50a18b3a119a72cd09f1cb2111c6cb509f8892110c6ca509181ea456460d5079853a280a832c49920c941de396822f04c1419658d864900661052831d42f19b941360e790478a2e057a820c4770baa12b281fc021081d40ee243883ea06f4404423502b81d24362814c06f2245407e02981549fff110c60d868d1046206420f4fe588820fba60dc44318353f463c3807a9f9b32943358a2c9f8f01440414f8fa6124c0c1844f7983460e3a5d5c6cf17553d160b0846b1e67004c1fe409993a202644fa4b4d8e722d32796c74f27e13c6e09a84f4923b3cb448e8f1a9e5b023c04991ae923b006c015891d04c13c9e35891a69e471adc7ee4f1d84f20b1a78dc08f01264c7a78cd3eb0e153c5e047801b012600ac13083029e2b1d740c083629e1f361c3078d909e171724783c58b0b0d3b9e06a91ba9d731c24a038702835706ac0fe4eb38c320ffa72dd0b107fd38ee6a490d51bbd38e626f8588957f131c3898abf198538de17a839303d6039271ac20d02924a72718c4250b6a1602706c2dd1bce0c2408080b49c1719843764de386c20d8c02c8d0e9bbb17ac3b187029b97195c80886a29b8f174c0e981fe9b8b125436e4dc3872e416a6dbc6570cfd356e10d85629aab1cb457f865d160124560bc8372920b24541bd8904958b0ebc5b94a5d84460a14137475f93ba2d0c1218a5c84831d7c56282411479351e1ae92929a870b7494f4d37a1fa01ea695c0f521c534a68fe804b031d134626885ec9a4f0dec57c4d2398063cb45ef4d1d8e56457a68cccf90e05345e08081c89a2b102c29c4c5981f63162687c2dd05be097a686c417240d2c8e1908b229a17090c9924d038a4a40422bcc3d70af210fa680c203006933fe00f917c99f7218401a4cf989364b62450c42d11411a560f68694930b137c4c241c58ec60712678c4d719d71d1c0b5853c81fb162c2cb81a68097012c07e4cdb85ee0d2a66ac4d724a5334699385930a9e333602d8506999705ac0c54cc9928a0e4a509c6011425331637c944c9987166c2864cc1896a475a65fc6cf240d32f60498aae99730c6c1384cb784e242bca284cb18e460dc2653c62318653286311831b2229028e24280a29937122c2094c9984f20b02649c5990a1d293e2f5810d0bd9292e1588c62948f04247f088cf805a0392333c4850ccd19b66c88d891b2612141118667877e2b3a331c6630cda199c5258661148d199e32e8667149d19b6332866b0cda336a331c663183d233634688ce840303ac0d788cd232e0802638c03d18e1323e15290f4991700f48724c858f7e1fa263fc72b251931e6249938a98e718e413e4c71852e01d2637c7bf03fd319e06c80e30981319635a86b31522026c5ec4c53803a314a631c3670765318623d84851c1d3166189906316211f5e6c68d870fae362a629c03107e531366c491371b15311e08383ba901f073c407906c9883022c18682e520c930fe1868330987b07c47f24c3b89220f4420a4c3984ba44fc61bc05906c530d630f939b0faa20ec3374c33a4420ffc618c00f002a0992316c65d0c5930be216921e985b46b4891838c985305ac0c64c1b88ea12a25ffc05d04c52f56369864e978700d409e8362977313242a384f294c7298c4b34bb78cce2ed63a88bb38e1a184a5d7c72d257d2eae300864e975336f436886a28e3f11e40ef871e974b)))) (q (q (ReplayFast.packedGroup 6 0xaf407c81f5078601a423a808d243a0ffc40690b11032209485b88f1083e129c60d85650b9a1b8436083511b3e51241db521d893e105c8e684692596041c15e86191fea020c4fd8d87003e0a0c13e8d88a413473496580f908ea174c25388252162482290ad0b116ba4854902d2051b354856860921503a2073c0e68d8f1b02360c1b38d89051244a489a521598e611d41e190b107fe18645ae851101f201a4046883f0f321ee43f18819242a361c7fa920f01b2036c2e683ad233e170c6c48565051210742518330a42b31cc034808d08ea03e441f87e3078642c41ff8619075a0a5462c83311b3e1b848c84c73861a0c3c1898d8b1b12367c11a82b518e53fbe187847700d203ec24d84951b3636540468fef1b0a074c2e9883f24231ee4907c3ad03fd48265ae92058a3a144c6c091f982f636627f7c08d08ee01a47f790b1216e077449c51f587fe188c6ce51d79b1a03ec14b803d00ea1e0483d91d71b1247c6187822304d5475e6c680fb052e00f403a878b10561e243f587811016475c30c91db1b3e126c24a8d9b1b2a2d7428e91e18a2636048efc1791b31476e6c6829701f60c4c31286e726120cb41728d8aa3af11cc07d90ab1b2a12546cf86e703af075c25651d5845e361c95791bb99e6007c0198237237608d411e80db020a04240838d8d060608d46c582e51b32365c6c285d5006633cc206840f0a6218fc2f88d9d0532271a8ddc529081a036c04151af9b0201946c591070106039c08281071b0a36341d681cf052a31028cfc22f055a09f2799c2951e65441e24191071b353cce7998d89235e467c068830d0626362c6cf8b5d0806365430c869f11c946be40888150c761e2c9c2904d02ba057c6c18d85000602fc0ed81dd012201d46c78d9b1a8a46245ba8d9d234f16a46cb519f9e6636248cf8d4501e631c43c087a502ba057c00980cf07f9467e8cf847701f60ff400789a91b0a46241fd8d9ca33f365c8ce80cf090a120c0af8d9b0f5a441c3fb8d8f074e4f041c3519d8a86468c6c8805116ba0ff46ca83bd27c53cce1878223289650ac3e887d50c762054799815ca31746246c4810503063f1c6cc8d91061e0a248c58d8722a6365c5bb8811102618ec834815d232f0044135518b8446512ca1587d5102a468a8c4c321213e367c082806b07f218e415a930904fa4bd40c18d8b0056361c1818d9902ee0b946c082950a2e271429c91a924c9427e5c081771b0246246c6918b1b120ad45c081771b0246246c68485020a3f1c6c891a3102242c431d882500d605740af92c50396076c0ee80911b1e366c5ba80e51b2e124c84f8b90a3170c4c24282810c4e09c43e887d50c7620549ea815ca3132e0424291cd1b22468c4088813216218ec83488252312362418e862704e600440ae5189a39a364415e8105270a057c6c181cb017e076c0ee8091222e363c6cd83b109261234a1d8d951b2e1b8460d517da22e43466c490d10cd93fbe5ae8b819272145c2bb42cd820a01ac8a180e51b02079c16647c581ea01d22d4c57707f7041403583fb1b220efc2d491971b1a013c6c387c51b3e1b8c14e91748f8b3c3c6c38d91077e0fe42a1901708ee33e46cd851307fa20343e28b811b2a12548a1853917d90fee80b810500d611dc0348051232e003c1e18d95233a45f424a918907f603940e581e703ca366c6c785cf1fde36348c587af0e9e20bc2a6518988ee46228cec05108ee367c30e919d23134624201519da32e004c408863b02ee360428b815ca32f465c6cf861d256a1b8c409882d23c609fc148829d1b12361c8ccc22f1625465e23b917d07fa462628b8938a2fb405c082806b08ee2044858863b104a46248c58d8d22fa45fa8c5c10500d633e407291431b3607846c092c527c9462640888070936366c28985cf0e9e15328bfc0fb0dd212b22d4c1f71b3e1ba407d85a9093612546cd8d950a26306c7f88b5c8b531ba480b810500d603ec23b85a921622094256917d8b9e4b5c6cd45a996ee24e22bbc1831b31113e2bb93d283af121442390ab0806113c6ca85a903ae366a8bac61d1e1e4ad4266866ea2c30a9c03d515982f635123f0c31905a61f84366515186a20d2417983650af30b7401384930af145368668d8ea28f0e2c8a2d07f1b0544de89b8d830112422289bd131226b0e2c6c5513181164f5a88dc5270b9116ae045808d1b1636542449122873309c4844907b00024782140c28d05020a2c6ce8d871a8a0bbc8a98d9685df0a2437380fb047a0c743138485186644343f3882516220cb425683990b561db439c918905dd44363138485216243041ff80152731442e07d831d0516028a877c0f703a643ba883c47d08ee36546cb809516e944062288d90927305dc6c042658dca187c1469017061e019c110800d002a00141148d8b05c20b8c1c5832d1b061f9c8588785256a01d46c98d451272366c24381d904c924e6038849703e62dd48918d97020a11ec49c81cd1b0943c6372861f051a405c187918b090a11ec2438d931b2e366c03892131b0a09c486087e721e143be372861f051a0994870c08b0112437e6c5838b1b050996187806704ca1e7c85e8221045220cc1718d8b0d9a0e2c3458854a1ab16ac2564deb8c32079c24b80710c9218dc6c48d9d061e0a3480b921301ca365c0828d451be237ac6ca4df1811a) (q (ReplayFast.packedGroup 6 0x6c96f82831b1a0c0c17289c0919f233c6c482b50c7e4aca467c4911b2a122c6cb849708e601ac08281e5119e367c9488d8d10f6473415e924524a94a4618e81051fea36540468d9b1b2e0a2407d8d87044605dc6c0826b20d24e0a467d4110932233a8b5d0170c46187c6c9916b1b3d4a3e14480c104e1440688084c0a51b076c032800d216e0584860801104e50036005800d27514216045822927a24e846c3827f051604dc6a2466f84e61eac9c244398dce4ba21e5c1cf2519089604586491b2601a431c8d9d01ce036c06c80d5044a35140848105132e365c6c28d8d08ee1ba418682e5053242f419687ed105646948208d98844b089411e86491b2618e46ce861901ce036c01e829f00ea48643c087830f123654861866f0eee1fac6c6830d05ca4adc126832d0d163c3c37483cb1b2e114421c466f821e365c337847708f6364c3248d9e8cdf042c6c2810f1b2e039c3d2880b0c32022c3378d93108e004c84280cd062e363c1b3906d1b0142160319085107e4a366c081d124b70d9c6c7466f821636140878d9701ce036c01e8063011619246cf8319210a20fc3e28d8103a6496c30c823d0f021e2483d882d25063624324863f1b3e367414f86e30cde463c7875283844a0c54142826ca223041c6a2803d021636140878d9701ce073c9418d89222211d423b92891b2a364c13e8c3b04fe144403a907102bd444607381071a8a042c6c292831b12073c01e808b01b633cc8888d93251a09f413f8075210a1e0418b87a51b1e057c1b48511196944460858d85020e35140e7808b00c6043c6cb80e701b6036403b851d191614446cd87810f1620fc41583191b3e464437091110b914a3601980db081d4a26679847508ee11e46ca8d931b3614c461d5283839e0c543e9528185ca0b4293dc4950912367c6cb861d1b3a0acc15a86251a8949e60ee81d31b0236140bb91d71a8949be6798861022600c4048851100de190c0ae87af102a47246c9926f23524e3434d8b5d1b2949de3d2836724db057c6c05263a70a360292dc5331b3543ee23c90fa9e1707cc34f8f0b0b9549663e98d88a4ab11a496589faa4a3144418e942924a2187c6ce9253a2a6512c6c35251863a09c200ac013002a056c3d5826ca48f2044409863b20d2056c008826ca19f09fc0848137219d491602790ce933320944109095133148fe13f8ff50106361c010923d0506362291ec63f2566103a91cc0d501052d6e30c86230dba1be46ce499780d6041c072451b86ce41fc6c0422ba3fa2d6a105cd9b0416144c6cc81791b0a074c28c851b20f6064c03180e7132e363c1b38d89051e43d43c5882b04563f8e41f800d04d508ae06d80d901ae0c3c892831d1b2e354c11586ed0c4609ba4cbc1d30ff6064c0b5806301ce0ea441890fd107e363418d831f021e36246cf8d97089e174c6ca81ff24061ef491c91649063031c1cd420b9b36064c1058d9b1062202c06d85cd043236140e985b10aca0ff45ae83bd077e365421b8d911fc6115c2f7420b82d6064c1058d8503a6039c06d80d901ae118c4cb8d97021e44946c68d89075a318c5b249978ba62faa105c1f52592082c10c81791b32173c28981b7132d48e613f829b1b0e01748cc522f81ce035c87a8c8b21ca0a3c6c380371b1208bc4d1522b80e6042c0c2819302d6043c6cb80e701b6480c8c78d93215620543c590f51916439413f828f1b0e00dc8cc8d88a407043c6cb810b1b0a039c06d80d91b224b2c87187810f16205c41588f1094e15942e685d30b86366a87ec1d1062220fa6f5c2a707fe251687e90f4889f0d9c6c7836d0326058c0b3806d19e6025424a80e501ce37ac6cc81791b0a480c6c5869f089e33bc1c786431289480e1d481d101160c5c901444f846a1a7ca268cef071e113c170510581160c5c85b4deb81ce125404a80730a86063c0858d8d06220a841d38c710f0e1e243fa87eb22120cc46ce86e10c72513436c92f50faf1a2c3eb419382ce01b4239922f245644140b58473082601b40b59223245e063c6f58d971a8a030c0b381931b3e12042438d951b36025490941938c3232f43248d8b1b124dd414781929bd7030c067847708ea11e423d8d931b2a366c6cf8095187633e46f58d8ca45f488c6a280c301a211cc0b5922f1b2e11dc23a847b1b2636546cf918f1876364430c864921c636243c0828f20f609c2917c47302d6059c91a8d93090648bc6cd523599e6326c206874523b1488e0bd9222a24b0c3c18a8d8d224a362a919c48f245f178c2e4522382ee48bc9118d96a45f05ac917522b82d648ac0c781091b2e48be23b84751b2648b68088d94a457030c06792c9021611dc23a847908f636346c98d951b36367c6f58c3aa447488c913c109031d488e0c7816b02ce01b42398a47220b364c23e91051b29485646a8d82a41340049614c7180de33cc63880751b0e00dc117803f006a40046c851a5839e05ec6c046c181f207d41e1806908ea023403586c11b1a31cc90a881b104a42dc0e881d3039e07346c78d9b1b02360c8d2904123f1469604884750dc21b9c6cf91a925761a2c210856528f647f4a2446c181f20f0c23a806b020e473496592091b361b040e881cf039a363c6c08d8302f602446cc91a9234a367c41290b107fe487e313921d86ce3622360d2091b3647349658d91020e) (ReplayFast.packedGroup 6 0x363c07d8d85039e09fc14e8283052a3b9c6ce8d891b1a473408380831b22441c00f83bf04fa18643398d9716ea366c28e8837a7ce057a339d1cd1b220efc883810701f6361477381cf00d61b046ca83ff102218ec0af906d073a1474962943b0692366c0f6849322390fee1fd8d970cdf01a407d8d85039e11dc07c866f1b120ea41cb86710ce642543de81fb1e0606d2339c0fb1b0a073c034815f20da147400592c51b36034c04881ed06220c7c6c68d9f020e4502338c0fb1b0a03e40e7863b0f7e41fc0da81fa8cdf088c141831b04d6183e3e890c10c7616a685b800b20d90fee07d8d85039e02646c4822305060c6c1358def0fa2360c31d815f0a221474181cd9b03da178c4f6409981f636141cb80991b223f9c15882b51b1a0ecc6ce827f075209e490587fd0ffe1fcc3f483871aa219845b6409981f636141d48397047a073c1b283fb056a44f46c683b30622363414a89d110c608f4034809913ea091c18190932612121431c8d9e87f703ec6c283a9072e367414e860f14062dac168c2b1076503ee13280fb056236341568d8705a2364c0c18d9902ee3604166c5171e6503ee1668d9d0b52060c6cc874f05a2364c1fd8d971fce364413280fb1b1e405c035866f1e1e19c46c0836d0eb62932338c1db0a2e411c3d7881516fa484c6cd466f84ca013c8cc42d185a216a613f82cd1b3a041414e8577826e361a168c17705a2366c24b806b020a079c96642d184ca03ec6c78d8105a213363b38d9e85a3099416887ad0fee13348ea8b1a899b099407d8d8f059a36741588d8d074e48048848d9885a3405c082806b093203940f092c5197909962bb826505a209fc6c482cd1b3a405c082806b099a36443388d97091e16a46c983bf0cde362c9ad8d8f2426366c2418ca08cdf09943388d9705a209fc80b810500d6362411483150596123c5579213228619ba338c26505a209fc6c482cd1b3a405c082806b07f6364c24c8dd11b160c5411480e52286079c337c1e11b02366c6c18c4d0a2a19bc34590e68b5324e46c482651ba2362c24c82d104fe405c2d48d8d22d2360c0f08996899b09946c482cd1b3a13346cb83fb1b2612646e883c91b1623fc2d48d8d25222952266c2cd1b3a1d3c0bb8d810a861d742668d930a2e29645fa44cd84ca123c0bb8d8105a209fc6c490171ba23faca0b8d8b0c3214442d487cb285236340e5884c84cb0b346ce84cd030636643a78d8902ee360416880511b3e187c13f82651b0e088c9cd87d510762bc43398d930dc21b8c1e48d9707ea3f849938fe884cb060c6cc82cd1b3a36246cf861f063a0b4413f82b71b1a1b9413244cd859a36746c48d9f0c3e0c74168827f099a060c6cc8c35056e3634132c74f0ce620dc83d883d197209b49478d8f04ca1a2c87844cd859a36746c4861f05a209fc3728d8d056e361c787939b0faa20ec2bb874f0ce10b466c482d11b3e13346c682cd1b3a187c18e81831b320a443a782710faa20ec5c08fe72502365a5c0c61f0ce23fdc78744cd859a367430f831d051a1b940c18d990e9e09c43ea883b0ce50b466c482d11b1a13346c984991ba2362c2d4d017020a01ac92a80e4899b0b346ce828d0306366418783fb0c46365c7f38d9102ee360428b8cb685a3060c6c482d1076244b2168cd9900d60b346ce901719f2366c0828351205a1bec1718d970b52364c24c8dd125be265c8a18d8b1b1e07846c082291b0614546ab42cd899a364c84f82d11b3e363c1668d8d057a47340c18d911b322e046c481771b02145c0ed90470f5e2054a2891a308e62d6a5c0c6f90c72411434044cd820a13346c482b5247a008404148cf82ae0dba266c8cf04ce44b2166d1891b120b345c0918a85a3427c6cf80fb1b12133415e8d8d05a2123c7f78d96899b427c6cf8b81020a13346c6918ba31624e2266c3b121b903ee08292a101060794082806b04fe0ac415a8d8d1b3a405c07d80e51b26133424791a6899b405c0358d9f0b5218743728d972426060c2448d9b1b3236543a7851316ba133433952a183ca01ac00d804f00a23644950827f05620ad46c68d9d01f6364c1df85a91b2e2abc6cf86e522e94a8600f827d2542367431f86391b26427c6cf52a180a2013c94dcd871e1e41e207dc06b020a079480b80e50916365c24c8d9f0dc6125c6cd84730cb24a6c6c68709054603ec2bb874f0b9e12b441288390cea478c30c919f1e1e0f2402883f508224c9c604529b80d604140f2901701ca1264245865907620ac4a03870328754a460f2810700d605dc6c088cf1b3a405c148916b25be125c24c8d9b1b3e077428a831d230f461c0af48cf919e0b42940c6e323c5498e93e8d94a403076c18883a70306351407982a12402428a92ac30d0396079c0f281e103c6366c6c78d81074e4b141cd87fd212a32f26e8c499020a01ac049935b1b1e03948a1831b0396079c0f08d811b364b1465e87ad100241a4a258d871ba236341d3839a9ba30adc1798207205932f66e88576859b04147fa8d8704fe50943e8863b0f9a42e415e8d8d0636088c84f8d9f24aa362c0498cbd01c607840f182cd24c6360a65ec093020a01ac65e8d971fde039292ac1051fea4a046c342d1820a3fd46c3822300d64d6c6c5831524aa09fc15e8d8d05ca09ac3e690b905a14956035810526b6362c7fa8d870106))) (q (ReplayFast.packedGroup 6 0x4bb289ec6010d3e193a89cd01108a2275c99383ee909702646c48293018644dc6cd84831b26212c03e5137813236240e581f103e636049e38d8e909741ec06880991b12212c30c827090971e9406180991b12072c4258d8f225a366c0f893c71b01212e0f281ef03d607cc6c28d81258a366c425847f0a2230ec6ca512d88fe498a893c7630e15439e07b80f31e07361407d8d449beb07c40f68d81258a47a26e3c1cb03de07ac0f98d81258a45e46cd4837861a0b946fa40df86263c0a04cc09901be351441b82ab055e36346ce80f31b8e1e04647483781be351441b8d87007a01ec3c08dc781be1e942008d851b8e439a200c1e303c21002542c1ef03d610068a28d80872b0e9c188839a81bf026413c81cb01f60ac415681671b0a361c6c080df1b3e06241ca87ad20fe057c6c1851103d63cc46c783fb1b250e566c688010746482c6c7409982ce0e5404c8d9d01f636142008d9f1b0220dc0e58b811b1a03dc18986e5150a0eb40af83310fd61eb204cc4011b3e360406c91271b26026430c92b0a24f475487fc63f04f9100641b840101b2007c0418395872a371c6c043959b0a07946c781e71b3620dc1ca840109990e566c281e503c208d41ca4a97807a361a542c1f502ae06240ab8511106e036447a8d930a3a366c0f98d8f150a0fec6c3822f233e3fd42008a9691eb038c06c88f5010520de41b90e782ce360241bc83721cd424e3d78815080520de87f861904fe449c31c863f1b3e364c04cc48501b23f1c6c880fb1b0a424c6cb91531b0e20dc04c8d8ea12712141df80f921260ffc6c7881103d607cc31d92c527ca366a893cd9d1702443e1518d8ca1ff09fc06c92b0a1cf35148738d9d21fe4bd430d50ffa1ce367431c8d9f21fe36040f781f1229943fe8738d9d0c72367c31f8d93090a43fc6cd81e712a143fe6c9851d0c32072c0af90f18f5e205481650e7854e3512200c27d0c722c6c6c986bb0801435680c815ea13f36044a8cdc71b0910060e581671b02100428e8d9b03da079c6c18d8520fe371c3d6909517021fdc3de8d8d01ee0eb41c38951241d10060b38d8104fa18640e5815f0f5e18ec40a8787213e351403d80070801427e07d8b811b0a36345d283ad13d140b628e840281bf09fc81681e501be3612816c27f1b1e0c7c84f80fb056a0ac46c28d9d1b1a0eac37280f706621f9c84a907f1b061d9c816509f9b1e371c6c281e72199037e0f581f31b06366c04480df1a6f121c15a82b11b3a363418986e501ee0eb49c187eb0661037e0f98d9b090e07ac6c192c50396351407880df1a6d424e0e5831f090a411c28e8d9b03da360c96290798112429a823c46b1352022c0078d8b080a1864984502d83da366a799c2f306993c0e37283309ba321842064dc783ea355e0ab818481bf038c06c80df06320c7c6c58d8f26b607bc0c24d378112423203cc063063a187c03c4cbd80e24b3265bc31d052611cc24b848b0922366c6cb8d9501ea43546f842258c3a34dc2014025846a362c1178d870a2200cc01580250632367c11291a91b3614746c986491943126420a42258632367c1868d8d044a4442626d1a91b35310680b80d1018219640879117109a123c2448d931b3e365430e83c3170237ac6a24c35861a0c646c68d9f021e123c88b4b81820e0ac40418d9d00a2013c7878d87056241e238cc36701f61c6489e8d968e3347346c880fb1b0a0d9c6c783a907961c64158913904f91c6630c863f0c72364c6cf8477077e0c7c1ff90ff10211886981861b8536361a113c477007a1f143c5882b0f02202c07a82271b3e1b8c30e84ad1bf242ac6ca84930b4e366a113c03d0f8a1e2c41587811016125424d8d951b3642ac5ae85130a3a1464310861b1b3236041138d5302f23612113c0db007a1f143c387bf0f061ddc370865b02f236145be83a5069e1c64171822704992df607a8dc693eb09fc24f82b505660abc31c8d451b1a380c6c3803d13ea364c3e287870f7e1b748eb849b1b0a366c0e98af1875a449a4fac03d0c72127c24c85c513ea364434587c50f02430c40b92b71b1651346ca8e5908ea0f0420f4aaf8dc61b9c6ce82b31b1927d624c86d893a30ad491e49399b220efc8ba474b85620ad46c681f71b3919c61fd8d8f08ee0f146c486190e9619c46cf861d1b3a0ad495846718c3211dc1e28d8902ae19c46c682b104fa4c2400f91ae8ce311dc3a58619078a362407d8d8501f2073c034806b075a31043388d8b104e024c98491a9056a366c41ecd9d0ba645fa3a5c619078a362407d8d8501f2073c03481071b1a0eb46208d8b01024c221e2c0fb1b0a03e403583c50c32189c3118d9f1b3a1b046ca874b020e363418783ad289619c43e8474b892a02548d480e51b3607ac28e8d83011245a48878d8b061e33146c643c5844603ec6c280f9039e01ac13787d10c7619c40af906d226e0eb428e92c5063a36346cd80911b3e041c8d4430390760fec6c780fb1b0a073c1e28d89078e1f4431d815f20da144428e830325890f1e1119399289609bc6cf830f091e2d6c6c643c581f636140e7883705620ad46c68d9d075a405c5ba8d9b0a3a057c3d687af0fee20541c383810e960d641e3861b078a0ff21e3c405078e0f1241bc10901f636140e78ee71fce020c5ba8d91003e366c1df827d0a3a186441b483b87f6) (q (ReplayFast.packedGroup 6 0x9ba069c0791b2e09a40b483c51a8a07a40f18d850132362403381cb0636034c3df85891b0207c46cd85d3075207fa2c4c0991b1201e46cb826903d2072c18d82911b264a34844851104fe23d20f4c0791b2e09a41488d9301323624071808d0112031c6ca8d8307a207a40f58d811b1e4a34288840c878b01e46cb8269078a0224000800b1b0607a40f58d811b1e436c8f443c580f2365c1348169013236240e585891b3a0a4c88f831b078916260f18d8500f2365c13482911b2602646c480e30b12367c31b85c51b221c6c18d8315061e363c6c58d8d03e633146cd90e31cb2174c87c471b80f2365c1348169013236240e591208b1301e46cb82690522364c04c8d8900ce072c071831d216e1e1487190e51b2200dc00183c9081a457c1f98511278a0584132c52b1b01078e03c8d9704d202646c481cb04ca078c0f28d451b024c5c6c7426981ea03e478141698c3209a40b48d44880308c417982e082d303ec6c282911b2601e46cb80991b12038c207841324fa0f241e985111b2a11a404692cb02d236045758d8f03d607cc6c185891b36159c5e642698c320a446c980991b12072c0718269081e49f41e48d951b22023401f828f171d09a604c8d89063609a41e2cd8f0c822a12148c0991b120a446c081ef1b1e0c6c03c8d9703c6361407c83c51a8a11dc33086270802367a330c28f273d100603c8d97052236040f18d8501f207a46c18089039602646c4806703de363c18d81f11b3643ec37080e3078f186436e43c5852236040bd80791b2e0a446c081e31b0a07c46cd85d31b3217c4289816917d50a4603c8d9708ee02646c481cb078e361407c82910a3a366c0f981ed1b1e360c962831b20f10a4603c8d97078e361407c84770522363c0f58d83158202646c4830f1b1a0a446c780791b2e0f1c6c2847701f201dc6a280991b123fdc6c3828307890a4603c8d97078e361423b80f900ee35141488d990132362406c831b251a188c6ce8ff507f6361a1e3c0791b2e11dc04c8d8904ca07840f381e51a8a360c6cd8d8f01ea147487b429180f2365c23b80991b12145c1488d8504ca07840f28d451b06363c07a90f68523145c03c8d9708ee02646c48067039603e42ea904d0f5e425440a882b105e0ff42018dbf2082153400790b7061e382a03cc0991b1210046ce82910e3619846c680791a8a02646c483c71b0207bc6c794250df73fdc6c343c7878e01e46a280fb02ae06221e3c71b0cc2363403c8d450132362407180d91fee361c111826b04de0f1c18e86191b26367c20986fb0f57155c261471b80f2351407d8d85013236240e587d10c761ffc38d8d8120fe360c0f58d8f06360ea41cd471b83de363c3d5871b1b311eae03c91588e371f443fa84011b3a01e46a280fb1b0a0ea4884466180f2351407d8d8501ee10046ce80991b120a340e580e301b21eac26185cd0e361fa45638d8f075607fc3de87f3197219841c34ac78b9a03ec6c280f703de07ac6c092c5126b0eb440747e981f6361407b81cb0fa21efc90747ab8dc21c6e04c8d8900f235142008d9d051a03ec6c280f70132362418781cb075a0cc43f387e9212a43043df81ff0e36366c2e88d9902f636048cb906c8e3707cc6fa8d8e880301e46a280fb1b0a02646c48cf30e36363418780f708011c6e07180d9057a1c041a684c31fae319a200c9351b3611fc38d80890016360c0f48d810f56100249ac93503e2360249ac1ed1b0607cc6c780991b12435c3d5c7ab126911fe241847f1b2524d604c8d8900f2494c6a2471b80f235148a98d870132362403381cb0f3e41a404c944b1b1110060e5906c80f310046c781ef03d636046c180790c7641fa03cc0791b3a10046c781f31b3607ac0f28d8501e21c6c6c9847f1b06022404c8d8900ce072c3c390eb1b0e24d4069447f890e11fc6cf8da51b2924d604c8d89062a0c3c5aa471b8802363c0f58d83011207946c280f103e6366c0f78d81258a01e46ce80991b12072c241851d27ca1c6c49a863b1b1a0c543c38d8b21d6212c6c3440180f2367404c8d890396038c06c831b080236040f481f103c6360c6cd8d85011203c45638d8d0e020ea46e387b903fe17342614dc78132362403381cb25d620fc6ca84870906367c6c98da587a25042563c4011b02078c6c280f103d2360c04481f11b3601e46ce80991b12072c07180d905160eac56381ff0b9a130c04c8d890636019c0e586e10dee35446cf903b0fc52b1e2008d8103c6361407881e91b0602240f88d9b0132362418d806703961ee43df883f158e120c30c912d1b25100604c8d890636072c6d284011b0a03c43e94da5813236243d69069051e02646c480791b3a072c9e39425225203cc6c38b559b163634425c2f31b4901e604c8d89052601e40788d8503c607840f28d811b06363c2008def0c7600147e84079909602646c48293039601e46c9862318660c6c6c78dc70c8341c487a4079a036365404680991b120a4c89b8d9b1096072c0718cf300f2367c5aa8d992272438c6c8918f1fd61d0c29186410e4d44e604680991b121e043c287a51c022a146c74b558132362414991371b3643d43c087850f4a38046c781ef03d636046c18515258a2d5280dc3d10132362414991370cb2038c93e90112036186489c8d91007e01d43c0907b0f96362c89e90210346) (ReplayFast.packedGroup 6 0x5c18e8d9f005e01e4679869d018e366c06584e31d6a14d409440cb9e16139c2e540c79b120c546c5831d1b3e1a7c6ca868b0636363c1c58d83061e3634014801700464b7c6c28c151b2e034406681130062174c2b38ddf0f6e207c41a84210b620f0c28888ff1b25005e6c4831d1b3e12546ca84991b260f0c24d8d9b004630546cb83151b160c3c6c6831b1b1e034406580c702260e2c6c185671bbe1ecc3db90b1103e1084478868b1b2250e46c38223002e00f46a291cd23e9305618e8d9f00f2123c8924bfd986a0c546c4477d8a22173c6cc852b16ba364a294d44d1b1508de6fa8cf30a62366c11b85291b3208d4019801f081e367c6c58319011609a406d84911b2a1aac34685af1a8a0ad404145af8b9e11ec0318c0723ce30545fe84ad0b5e1df26fac033082137be0e990fa996f187c18e829304da1f544158cb69b8f1a346c54da580ca019c90e8d809a0711ec24284811b2e364c6ca809510992f3601e827f04d201cc03c82b31b3a405c5e68075222e1e1c08587bf213e3614134807906ce363c0e883a916fa38fc0ff8d9b1b32173488d4bcd8932089c6c941b5836a472a009c1db00ca09a45e68c670f021e1440587a502be41b4288800b00262d546cf90651b2611dc42391050c32322e9848d8a98cf09a48724bcd83b601941348001000e000c01e906d1b0e1ebc84a9303102a18644238d930c92367c5aac47b063e42da59fc26923852bae1459402958f0bcc30d4ac184d2127c6ca8e5908ea129a542c0fb1b0a36642ea849f130e36342d081d30be211e41348a8524fa18643248d8911824f42542c49f093236545428d890c92103c1e4846925962f3a542c08d08f209a4033830f27a24bac30c8821081e0f2496584a6930f126403c9017132d16a66c482231b264e643ea88151b7e48146c48d9304464e643e8863b2182121418e806701f636141e98d9704d219b46cc817b234a16a46c0466d84d236246c9822327321f5441580fb1b0a19b482086e70dc636348e68d9c8ccf043c15e807900d63b9c8628d9f239a36448a98d87130e36241118667109a364a333d0cf0ccd261e03c806b021e0af477390c51b3e0f4c6cd8487010600848a98d870e0218f491e86890e32364c3ac83031b0123d607890e4906f361c4258d8a8f2f1f5483d88150f020ffc003807a8c4312140348319011618840ef81dd03a6363c6c08d850ffe1e5a417cd9d044e361a3cbc269090a487c3cb827f014648723cbc10b04d20d440bc86e11b32144c2e7911908051886134848500d20c64045883f0f0220bc3cb86271b124c0c6c3803d0c4201d23cbc08b0632121403482690f2d20be03482690f42205441f87810c3240da404c26900d203ec8e68d851b22074c85a47ff874a09a41d88d8503a641d45be42d585660d34171849305a63654855880d21721ffc6c583190d1a0b523ffc4931b2a42ac40a878b04d20bcc3f4cc8b1b0d162618c898685a709a403c86190b1235143f48d8905664c0c984936704fa0d346c38d8b0936124c11082e3007a367c6ca83190d1a0b4c3ed8785053601d23f4c6190c4e1c6e8c88d9e8b1301e407d82bd1b0a3b9c3608d950a5b124c4cb43e981f636143608d950926025403c83e91b1a041c88b86f91b12189c6cf43e98c320fa4237c46f0a4b0a546c3446fa5ea0a246c443e998e61b8407d8d85234a186423b826900d20fa46c392f5075a362419887e70fc643047f143e998e61b8430c80fb1b0a1b046ca847704d201a4035846f07d2362c2928d9f0c4e362415a93088a4b1a7c9c6446f8926025403c80e487d3022c17290bc87a70424246828380d601e496641e3906e448c6c541cb88d60ff2069c0fb00d601e424b81cb07920f440698d9d078a078c1418188878b008443d8d8d18e603ec6c280f707a2365404683c91b220f4c6798d9708d2396423a83c51b32175425388ad104220fc0e78d81257e460a1e2cc7301f6361407b92ab234a18dc31f8d9f1b121b9c033883f075a0a2485f40d383960f446ca808d079236441de802d092e03ec6c2807901a6365c2348e5908ea0f148d28997115a365c134865900d6363437482a315a22f5c4fd8d8f0e1202048d443c59b2e09a432c80fb1b0a36642ea8bcf094e209440483e91b0e3fdc6c686e917ae0a4689385f2850714cc52341e3892e14942f18b3f0b863fa4359858f08dd072e24b80fb1b0a250c20685110a4a14cc6cc8d8103963624324863f1b3e367480b828703c60a0c6cb41e388f6078a143c079062607a2141d01700f2042488b41e3839e019413485d50dc6266425641cb892e10342968cf3039618c46ce41cb83c6034c6cb849701f6361403c901702d2072c18781e9932e36320e5c9430c32125c20685110a6636040e781cb1b1e09a48988ac121bd078e0698d9701f6361424b840d0a6636040e7851112861864068847b1b3e50446ce8169230d072ea148cb882d30a1c1468d871fee3632069c49700d601e408492cc813303ec6c28d81039e433c928407980f2365c04c84751b2a11e46cd82911b26034c6818d9881a701e46cb809908f2366c0f98d8f03e236040f38d8503da4b1413485d50752203a04cc0791b2e09a40b481e31b0a0f146a280d31b1e07bc6c081f31b36174c0f592c51b0602646c4907f101e1eb41d690691b1a3fdc6c382230506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x346cd81291b0600c403c808d0002365487284930afa10dc3c585c3088220ac8894463801a366c09281291b0609cc6c981631b02005c0898023005201e46cb9213091a361407281cf0212351423185110a2e36642f185c30afa3654046908c88c709cc6c9801708c50496011802900f2039c13480e5091a365a006c00d1b1213340b18d8103ba09cc6c9851d0252360c00b8113024a05840459134824b09cc6c9802f21ce04943f48d8d0f5a367a266c00d1b1209cc6c98023005200bc03c84cd01ce09a48738d971b1a43146cf87e90f5b187430c8d9d056609f2266cd8f04e6364c08981631b02077428e801702c210fc266400d84e6364c3d68d9f0c4e058c6c081dd0a3a005c08987e9001a05823d6c1631b0207741398d930a3a005c089812502c210fe0948d830062022c0468d8b1b2a125434f81a5087d1e869108c31080904a63d687b71b3e04a46c481631b02075400b802900f204943d089970fa635123d0c7b71b3e058c6c081d5011209cc6c98065002e11cc24a849b0f4236546cd8815078614741fe47ad9b1a439c0948d890f5a09cc6c981631b02008c014807908e611dc0728d9702124b246a288491b091ede1398d930252362431387e90f6d1c6e8558d94825309cc6c981631b02044c0118029005e01e440f812901ce09a48738d971b1a445c862913304fa12246cf8d9b056636546ce861d1be504a604481631b02075400b806503221c6c1398d9302c6008c014807908e6120c6cd80e50252139c27188e2903f06441398d9302c6008c0148079103e04a427384e30f5a11cc24180e511c6366a40fc6190fd309cc6c981631b02044c011802900f2039c13480e51b2e12342448d9b1be636523dbc2731b2612143d6c1631b0207540448065002e1c6e08990968db7122c6cb45798dc21b9c38d4287807e09a484884a91b2a11049bb427384e6125c6cd81631b0211cc0ee848b1b2e09a408980170922365404690a684e701e41398d97050e15e46a24287850e1edc6c6428784e6365c0148079109909ce018840f0c32103400b82690fd2366c0698d450f6e1b6c6c687ad0c760a1c83487871b12439400282728f6f00c420680170db61eb431d90690f0e16c43db8d888fd309a4018840f0c321034271851102c6360400b811319e6077423c8161001a031c6c445b1a1ce438c6478d91170e3672143c029005e01e467985b1222e213468182871b2d1ece3d980748f6f0a2c57587b3800a09aa36dc1631b02044c288815c8d430a4c1cc45b182c6360400b8113004600a403c80e5132e039c0858d451b0a073c83690a70c7600043c390e4850f11d46cf8d950c920a1c2d8469d892e12446cd85671b291a6e20a85112709190607d80a31a89146e1478d44862f124c6ca430380f20a341498d8d132e3512092c023005201e40738269024703942478d96818f19143258726802f0c5c6cf81231b26031c00b80d1022601e467983030c32190c36a80cb10c204942738d810b96366c87893e486070c5c6cf81231b26031c345801701a203340608113006200740118029005e33cc13e827f0d36363418683111b16363c34e869f06ce0da43938d951b023f2409383c31b0619046a282ad1b0e146c16687a71b32206418183f5083e4b2c6cb46418c8241b234dc07926060ac41598d871a8a36745e68c411b2d0c5e0918d93018e005c06880c1005e1aec18f83190626363c6c58d8d062e36541e1869b04fa0ac41598d451b3a18746f5469ba40e09e4356839d19b50c5e06383191b161a841898d8d063e363c35d81231b26005c06880cd0182044c0178cf306ce0da43938d81024e360c18b861904f2193434d8d450cce19cc6cb469ba3f641b46c8863b120e1e1c3f4431784fa4c0c13f82b11b0e351401e915a8247031c00b8cf30246365414383171b3d0a1e01886490d360a1a18bc1231b2a124406383191b161a840188cf31ba1048e18b81231b1d0c5e0638017006233cc18f83171b3e362c324869d050f21846504123802e033408983671b02048c6a2906d0f4e1ec41438499092e367c6cd83191bbe437a143c017006200a41438d9f0c92103a2bcc023005204248474123802e0d9c018802900f2048c6cb8bfd0916362c1c5812909c61032091c0cd002e0d9c6c0811320da18ec3c383630062048c6cf86492391048e063801d005e0c646c582dd18ce098c54b40c7802e031c6cf83191b160c7c6c7838b1b06044c03c83671b0204a427381231b2641648108d9b1b2a377c3d9909520fd048e0188017018e367c18c8d8b063e363c1c583670252138c2738d81073a0c4c6c6937305e60d940918d95087e15e480780db09120d446cd8d9704f22abc93d851d1945048e00b80c71b3e0c646c5831f1b1e0e2c1b3812909c6139c6c08d83062636349b982f7019a044c67981231b36170436485171b32177c3b246c98db6056a091c5670a3a37cc3648c88818f044c0638499093612546c98d9b1b2a048c6c0851d27ca1b6e80c8b5c8247005c0918367071d16c636c834504f9031e00b8cf3018e1b7c065c64314f1031e0188017022601e409284e7024e138c6c0843f1b06365436f86190c92364c71d85cb1b35005e0118029005e01e46c4831d061e0c546cf8d8d1b16005c06382e1223a1b6a063cd89062a362c18d8d8f071600c40148023003a) (q (ReplayFast.packedGroup 6 0x361c01e810b1b0a043c6cb806301ce0f2c0da829b1b3a01d4159878504fa4c249448d8b220a444463c41b5821e365c0858d8507964c0c6c3806301ce0a7c87a87810f0a1fec0da8d8106ce363c1d4883116aa367c0c98bcd220a322a0dac0e72606361c14f90f50f021e940858d85007a444483f8d8b1b0606d4266c38b1b1d118e6c682a508c61e1c3fa80730a8644241d38d8f08ff0d9c0c5446381ce118c6c39303191e3632231c03d01ce23d403a8d85052e042c6c644578a2e2cea1e3c28b21ce45921ccc3c921ce45fc2568d9d0dce50446cf42738f1620ac3c0881708ea17146c892cb007e42441e08b91083e1b844498d9e813302646c441298c724d9a093c1271b1a367437b848f093e01e409480d501ae4b240848d851a8a115c6c48273109236042318d8b0732074c6cd852724650e6618782a1075a439c35d83991b2200fca0687890fd61bac1984399861e439c8378d8704620a84006805d134600d46ca83c91b2611f41e3839888c7049c24f8d9d02524b246c281091a8a123c37b84571b12049c6c683ad0d76127c3758de884e704a424f92c9244d04a66c686f7091e01e409489ad01ca024c6c582731b12115e31c86dc84e70a2487386f7091e115c83d82730f020eb46c280fb0449115e1e387ca84e70a2418790e7218241ec3f3878106560b946c39153044b43d46a241298dee123c26184c11b1a01e42f185e91b36361423f81d3075a09cc6c482250c32115c36c812901c9115e035806d087f21ac6a242739b1a439c03c806f0c724d9c89182af0db209fc3eb4225a1ce01e41878289210a0e646c58d45012601ac07241279b3a1bdc247810f024e186433386390c6e35146c48d9309820a3ca298d9108a2365423e83c307fe1e5c40a87cb0f16362c03d884b152d05862608595098504a6457855b0cfd049e6ce848f0dee1b72061c0c11b120a3c13840c186ce431a002c06d01e236148738d8d04d2365c06180c101ce01e480b90c5109a44cc0938d9f1b26366c409861d20d202fc1538225006e001401e826d1b0e362411782ab162502fe28991de802b405c8738d8d04d2365c03c884d1b26030c0608d81002a14746cd913300de0a9c6c486230f2e09c200acd81202e439c6c682691b2e01e44268d93018602fc06081291b3644cc246806f1b120c0c3118015248e0ffa094cd81202e439c6c682691b2e01e44268d93018604a4093902d00de188c6c441299022205431d878b27ca000c8b0412780f2039c1348d97202e439c6c690c51b3e21340728d9309124ad41e18d94824b04946c9827d0c3201e41df803f024e367c68191fb07fe09a407888151b2e36143c583b100f63b2c1538d9c824f186403780790c7236740939017002e365a093c26908ee37aa092c3671b0209f43a2861900de003403c8cf3163643fc8ec80c71b3e36745c08d03202e41546a2884d006a0a9c6cb803704d2319c8ad87890f16360c416882b23c612a46cc8441024a364472c84910afe10da092c4fb07dd00a686186bb00f204946c5868d0052364c31f93931b0e4adc6c682b304fa00ac11b884d1b2d04963d2807786ce451c6c04029872e0f0c40b880b218612043cd868d00524adc6c392f50c3252fc202402989020f0c4058d8d1d660acc34690c304fa088416b4017821e4312006c0790052008c01882731b2604a46c1800d08e6120c23e84771b3636546cb857d086e031446f400d801a366c03b8d9f087e049423181631b02005c089812702c23612093c4cd001a366c09280fb1a8a25141398d93024e3624014802300ee367c0068d9b19f2363426680fb1a8a2e543118d9d0c32118c8c886f3093604a46c1803116ba0ff46ca83bf0afa10dc6c884571005133603b8d9f024e36240068d9b004600a42668d8501f633e46a2828b1b19133603b8d9f087e00346cd812508c6058c6c08017022605860e7816080ef00346cd812508c604a46c182731b26058c6c080170226008c0148079099a36348a58d970bca36140e780771a8a265c2498d95011a05822f2c5e504fe00346cd8023099a363423181631b02049c6c48125002e09cc6c98627251a363c01480fb25b20ec40858d45092626fc1a88dbf050a365437088131b0e20cc1798dc70d9917960068d9b04e6364c0938d890c4e049423181631b02005c3d081cf0c823612266c2731b26049c6c48627001a366c092846302c6360400b802300520a043d081cf1b0a03ec9098d452216365a231c00d1b3604941398d9302c6360428b8d990a22049c6c4800d1b36005c23181cf1b0a03ec3d68d451b3e0a3c05144638a22058c6c080170226429c0068d9b0252360c011802900f202346ca84930afa238c0724127801a366c0948d8302c6360400b8113004600a403c8125099a049c6cf843f093603940b081db1b1e49bc0d288e2824f1334231800d1b3604941398d9302c6360408981271a8a01dc6c285e50c32100c408863b02b917960938d4504e6364c0118029005e09f413f862526060acc41792d8899b118c0068d9b024a058c6c08017022613346a280fb1b0a073c0938d9f087e429a093c1291b06049c1398d93005e33cc3a5827d257a18cc6ce8b8103ee3632266c2731b26058c6c085171b321444231800d1b3604940948d83002e044c26690a7039e36142f281a50b811eb624d8db4899b) (ReplayFast.packedGroup 6 0xa046cf86c11b2a125403c920f0b9a17220adc0fb1b0a078c6c080991b2e09a41158d8d18e611dc0e78f450456363463981e31b0202646cb847701f636140e7826908d6072c6cc82811b3e1b046ca84950116002c0078d8b02b6101434f90950c321b643de83e915e2366a0e5c477039e145c0e5800f1e890a061158d8d18e602646cb826901f636140f18d81039e019423d86e70766364c1408d992082145c4cc42819b2602646cb846f1b120a0423182ee876702646cb847b04563634639826901f636140f18d81039e01941d680d31b36174c2bf87b9107e002c407422b81f6361477380991b2e09a40f18d81039e0194083822b1b3e11ec7fb80831b0e00840c483b31b2648f46c4831d0c1e512a1d9c0991b2e078c6c083f908de20ec2d4422b8132365c07d8d8500f2261c2bc8d930d82365204cc1e301f606240f18d8107a6366c04c8d8d0a9a364c28e82bd0cb2049c33387010d0e367c8a98d870ab220ec51686c31461026632c81271b3e078c6c080fb1b0a04241e98d9b090e454c6c381cf00ca01ac03c90e718e608ac04c82b51b12512c86085ab216d026632c81271b3e078c084808300423f8491e8098845731cc8738659024e367c0f18d8101f636141e98d9b090e073c6c985350a3a01442358d91203a362415a904683c747e41d98d9702120f4c6cd853322a6361c07d8d8500d601e42e8822b091615346c682950afe1f043f581e28a9b122c333903f10f508ae07d8d8504560ecc6cb83d31b36174432c81271b3e121c29985111b2614d40288d91234620443df88070afe15346c68749057a199c38086868aff439c90745358cb2049c6cf91531b0e0424041827f056a16a2299c0fb1b0a074c292c3d31b350ece11580fb1b0a33cc1d981d3039a366c6c185330a6a364c3608d95092621042be937d086d0ece11580790766363415e91cd020e3b9c29285790afe367c6cd84930a6645f437d452581f636146ca86c10a4a364a2bfc5a10766363407d82bd1dce14a424f822b00f215e46cf857f0a5621ec1e885f1247a28049228d888aff11e42d083b31b1a47346c8852904d2127c115851101f6364c1df83fd2162209425686c30d8a20240bd85f1118115e624a8996845703ec0bd8d990af215fc6c98d970a5208ac6cd85f10a5b144c5f5422b80f215fc6cb80fb0af2364c6c286c11b2a08ac1d98d8d012a14b2115cd8500f2074c0e68d9b1b06124c115857d0b8515fe2bc8d93244605ec6cc80fb1b0a0f4c6cd81d30ba2144c2bf8d8d21ce0eb40ff87bd216246722bfc659024e367c8a98d87239a1c64868457980f203ec6c2806b01a640446cd81d30a4a365c2458a468a4b365424f83b31b1a0af48e6810708d24b2c91f89fa876714a4639832101f63614134849f0a4a364c1d6817b01a607fc6cd85f10f7205ac8088d9525d636941d9889c8a5303ec6c285d523f114960bd80fb1b0a1b046ca847700d231cc1348d990baa0eb429281ff1b121ef43e087b9051244343f5883f18660cc46cf808b0c321b84294452581f6361436085251b29072e0e785170395149607d8d85075a0c8415a809500d600346798525052a361c117804f006a0f5ca0081888a4b0eec4f4446f8e9603ec6c286c11b2a0fe40bd8d810af242c42bf8d8d0a4a36442d88619256611bc177452580d600340288fc71346036c117852505dd16c623b91708aff11dc8e68ff71b22361c1df883b0ce20ffa2bcc17b1b021d2c07d8d850d82365404a80790af236344cb8ff72566361c30c83fb0ce6363a2bcc7bd01f636140bd8d81039e11dc0348269001a0c4c1d6920f216e07ec2e98089035248546cd42ef9b2603ec6c2857f1b120bbc3138d87273643043f385788aff07dc6ce80fb1b0a1b046ca80950dce0c4c035847700d209a403c874b0afe1fac0bd8d81039e0eb43cf886f1a66218a2bfc0fb0afd14c607d8d8508ee125424d8d951b361b0441e44639b2636242988d870446118c6cf910b2732351486080fb0fce15fe6c28579875a2c42298c30f00d209a423980db05de367c24a849b1b2a366c046853118661e7c41f862320d21e046ce87b31fea3512298c1d303ba36146c080fb017e35144a28b5c88c70c3c19084951b2a126c6cd808d04d211cc7f78d45007a475c5c781d31b0908d61908d9f0936366c110806904d211cc11782351b0e362c172927912a50a1e6c686e9093e196487384990922367c3848d95050e08bc11a8d871b160a643ec42878922365404684971b3612646cf86e908e6439c006827d04fe10541438d4501f6361469b83ad1b02316452588aa882b07740ef8c78850f018c046831308e610e45c792cb006e0f2480a423784e6366c23c82692606361c01e8287093212446cf8d95046e367414f86e300ea42443c0878b1b221e9441583c9095a173c6cc84110a2214ac6c081dd02bd08de159823721fd09ce24b8273050f405c2ad4273a556366424b806f00f233cc6c68273082a144429985311b0216c43c0878b0f4a20ac13e827f0d36360c0af8091019e039423185791b3a0a1c5c38d9084e700cc139827f04f909ce1e48d91007e0f446ca849704d209cc03a455b80f206d488b4527854e0a6c6ce8d870c724c0a039cd8d01260a840398d8f0796439c006920b0ffa20043c290a318e20db46c0407383ea01cca0541b5a606))) (q (ReplayFast.packedGroup 6 0x73c23b806902d2202c41f800f07fd05a637490f282b7037c6c980991b3a04246cb8477020e363407380db0246186480b80fb1b0a0c0c187816903c5048e06f8d930132367480b80fb1b0a056c6c486230246036c073810702120c0c6c68d9703c60c3c23b81698a524f0c619412381be364c04c8d9d02b6362431180771b3e405c07d8d8500d601e409181691b1a005c2bc8d9701ca365423b849b0786366c1ff8ff11aa505a66c480df00ee367c04c8d9d202e01ac03c828d01ca123c2318d968247037c6c980991b3a056c6c4862300ee367c80b806b00f21b840338d8d0dd2048a033c0df1b2601dc6cf8067202e03ec6c2806b00f2005c2bc83511b2e03946ca83a504d211dc24d83c31b360ffc0e985d318de20420adc06701f63614984827d233e0f2c6c5801f1b0e020c04580df1b2601a404c8d9d01ce041c0848d8d1b2e0c34172829908ee084206fc06701be056c0f48d8702d236248dd827c82d302646ce80771b3e261c6c681e91b0e0a640b48825218247c20f4c15b0132367403b8d9f130e363406f81091b2e1ba48cf8d89061e0a340b488290fd608aa0b4c15b0132367403b8d9f130e363406f81091b2e1ba4873849902d2103a0adc0991b3a01dc6cf89871b1a037c0848d970dd2439c80b806b001a18643248d89061e0a340ad87e70fda4304415826d0442088c6c3804f006a05a61e483d11b22306c6ca415b80ee367c4c38d8d013236743248d89051a0c3c06f81091b2e1ba411540df80ee367c24c828281a70b94196407780ee03266cb80671fce042404c8d9d026e4a6a03bc0771b2602646ce81f71b1a041c37180671fee3f1c6c3829d127101de03380991b3a01dc06d848b0922365c6ca80c91b1a3fdc7e3846925963c3c5e840c980ee12446ca808d01f6361424b8d9b03a6122c6cb85d301323674371826908e6036c35d806706420c4c38480c910da12ac7e392ca8193036c03380991b3a0a642bb40778132367403b910f00ee02646ce901700f2041c88b81691b1101de80b807900ee36240648d8d020e445a064c0771b1203ec6c280d31b3603246c781d107560f4c6cb847b0132367437283210d76019c6cb870910de21b462c40c98132367437283210d76019c80b80fb1b0a2dd46cb87090796369423d80c881a702646ce86e50642405c35d806701f636140358079090e074c3b38d8f01ca04246d28d970e12032643783ad18b101de0698d9b218e121c04c8d9d202e03ec6c2807921de07a2033d01700f201dc6c6806704d2365c426827f00ee363415b8d87056201e480b806b00ce09a46cb80170b52367a033c0771b1a0adc6c382b11b12088c083827f0132367480b806b00f2265c2398067063a367c4c3857922d6364c6ca83c307fe204c834826e80cf02646ce901700f201dc6c6899708e60ac46c4827f01f636140338d9f130e126c6c98d9b0c46074c61940678132367480b807900ee36344cb84730562362403382b71b0e09fc07d8d850c3e4e6c86080c9216e074c6cd848d234a125c6cb866d1b3103266ce8d890c3e1aec04688cb1b2a124432a4077a02e01ac03c80771b2e042484780771b2e042480b806b00f2037c06480771b2e09fc04c8d9d01f63614372831307a6366c0e9822b190a15fa064c5cd0191037e8628d9e8193364c0648d8100ee365c084827f202e01ac03c815b01be023484d8d9482b7120c29240df81f636140ad8d8f07560c44034810921ce02646ce90fd0fc608ac06f86e1124a367a0adc0690212439c04c8d9d202e03ec6c2806b00f216ac8cd8d9f0dca0c4c242822b0fca1f8c40c883f03a607346cd8d83187a123446f8565224636543cd8d8a819303246c788cf055a361c1fd82cd1b31032607d8d85039e01dc6cb810921ce09fc04c8d9d00d601e42d580c91b12305431191072111032603c806b021216ac13f901701f636145ba80e51b36123c69b8d9e80ef439c13f80991b3a405c07d8d8500d603246c482ad1b0e0eb41408d81039e01dc6c981f70cde0bbc6cf8d8f0ba6020462640778132367437490e701f636140ad81ff0f7a1f0484a87eb187e35446c580771b1d056e07d8d850ba6056a177c47703fe1f0c8bf42818a5203ec6c280c91b120eb41568d870132367437490e704fe05ec6cc874f0502364c820882510521fcc41c87eb071219d412383328503127c07d8d8501a6366c2f8847903a62a1446088bd18b2367a064c0991b3a1ba413f830f01923604294822b0fda20ac911917e8457439c07d90d283c70c3c23b862322fe209485890c12325032618790e704fe02646ce80fb1b0a073c0648d9308ee329a064c0c901f636140e7830f00ce02646ce86e921ce43ec0adc0d31b3503260468d950112360c0458d8b01920c3c873901124fa144430c928d0999026607d8d8503c6360403281cf0132365c134815b04fe0af415a82bb1b1a36246c38c73075a512c3e890c120d218ec3df87e720da15fc198800b09421e7a0adc0991b2e09a407d8d8503c636040e780650456363463982811b3e056c6c98637282249f41e28d951b364bac2e9921082b70a046cf80991b2e03ec6c286c11b2a12540f18d81001a01e40ad85110a3a366c17780891b0623542be91fd0b850bbe1158d8d18e6078c6c0806501f636140e780991b2e09a423b883f0f72056c28e8d9b0a22) (q (ReplayFast.packedGroup 6 0x361203ac2e32736088c3e690b90d1216248bd82f71b15005607080dd1b3a003c6a2807904fe0ae41598d871b1200f400a8d9f27361f5483d88150f0250346c287c51b2e44cc2448d9b1b2a35248f092f0802b003c6a281271b2e09a400a4017800a36740078d45002e362406f827f0572361c01e807501f6364c313815b1b3e049c37c91ed1b2e0b8c134847705a603243e28d9b0f021e0c405907b102e1ddc125835902d212546ca808d07862d743b885190a3a046c89481d882d3189c6cf861919e6489436c40fb800a367430c80fb1b2e1c042458c9b0986155433f40fb80ea003c6a280051b3a037c15c8d87007a09fc00b8d890c3203ec2398497092212646cd8d951b3e0c740b48d91079210440468269001e35143e28b8f0f0207744058d810a5e1df429585091fca3ac20b4c49f1cb242441e087c50d7a1e0440b841e81f7186403c806680eb00146ce80df0572361c13f80171b12186403c80fb00ea365c0ad8d9300ce09a40078d4500c611cc24b84910932366c6ca8d9f011a0c743ff8d8f1c024304a12415b800a005c6c480df00ea365c1a183a5001e35146ce82b91b0e00f413f82d30f8a366c3c0878720f61efca128b7d004b00946c740fb8ec6003c6a280051b3a037c15c8d87007a09fc00b8d8901f611cc03a8d9704d2056c1a782e306120b2c0b48d930c4e0b4c6cf87c50192366c24a87810f06365440588170eee02341e18b5d04961dc428c851d06b2046c0eccd1b0ace10820b4cd9704d211cc0078d45007a125c24884991b36367c18e81d902d236620ecc03d0b9e03247588e59276505a62488d95011a125c6cd8473001e3514031816882b709a4239800f1a8a0ae46c3803d04fe186403186e10df2367c18e86271b2649f424b8d951b3602340ad40fb802e362430c80051b3a01e407d86f91b3e019c3138d9281f71d8c0028d9d01be0ae403c80fb1b2601c4891914881f703ec6cb8763001e35140028d9d01be0ae46c3803d04fe005c6c4861900f2189c1698d9f0f8a366c8f687810612202c8918cc500da36546c0851d16b903ee0028d9d0e02058206fc0171b1218640028d9d01be43746cf86271b2649f407d8d970e02359c7f5848b069605848f940fb800a367406f90dd1b3e005c6c486271b26186493e8d9509020234038831d001e3514031807904d203ec891834906a2125c17986e11b36361c142803d02b7056c6cc8169a106074c0ee8d8502f236020adc5cf237e1f1207dc269000a367406f90dd1b3e005c6c486271b26186493e8d950902023418e800f1a8a362c114868d01f636441e485c50822250c4df8d9b280e0b8c35385890b5e1f7c6cc938304c903ee24083c123023ffa06fc0171b1218640028d9d01be1be43808d9f1b2e0c743138d9300f2340c0078d4500c6019c93e84971b2a366c04687ff218d037e00286190d063672064c285044600f43e2824d0f921e22033c07100ce039203ac61900f2049c6cf86271b26122c4268067805a103a00bc619000a367415980172256365a00bc619000a367415993091b1601e400b8d9f26ce01d46c9800f1a8a21e43108d9b05a6124c8c28d950d1a003c6a293031b0e0acc14d8a06802f0acc37c91b91f1e1ac436b4005801e351403c9017000a186406480671b1201bc2ad93031b0e01d46c9861d1b3e005c06f4075801e351411b86da80cf001480b80790c3e188c6cf8ced1b25001600288c9121a001200aca5d007a455a002c00f1a8a0a9c0338d9f202e01e400280151b11001600280671b3e405c03c911700ea364c07d8d97091236540078d4507864ad440a878b202e1d1404c807a81f7003c6a29017001a33cc13480fb1b0e08bc3a292091b2216c401f8123902a1e2c3e2407588e6003424b8491080e366c6ca8075006e09ec80a4075801e351480b8079109a365c371826919e61f14848878b1b2220ac25684a90b9e11041f78d9909f6031a002d017001e351403c80751b12156c9818d87000a03ec6c9884d046e365a07dc00f1a8a00f490c8d950912037e1138d9680eb019c6cf901700f20056072831d202e003c6a2807908e600149cf8d93109a125c2488d971b3636543718df1196e07640ef82291b0644d46c74005801e3514002801480cf405c0078d4500f2005c6cb80e504d2126424a8d931b2a42ac40a878b00ea032490c803d1b0e4c0c0338d888193003c6a28293053e36249818d8680eb01e480b80171b2e003c6a284951b2a12646c990ab102a1e2c13480671b12191c04c852700e902660078d45001a33cc01f803d1b22361c03bc22f2411019e0078d45052643d2012c3b11b09003e03c806b202e01dc6cf81230c32003c0128d8d00ce1b4c07240258192003c091861901be364c03b8d9f202e01ac03c847701ca12542988d95104a0f0c72d400f813236740838d8d0546056c6c480991b3a041c6c681091b2e1ba406f8d9308ee03ec6c2800f1b0214a48bf88290fd6354492d400f82b6362404c8d9d020e36340848d970dd2037c6c9847701ce048c30c806901f63614035800d039e05a48bf88251052208485887eb07fe16c42018d51001e0f0c6c88d8f107e36540288025134505a609180771b3e056c6c486430212365c0838d8d01ce036c30c80df1b2602646ce80fb1b0a01e467985cd0ba6366c0b483111b1e51244f085c882d3) (ReplayFast.packedGroup 6 0x1bc03c80071b361234966400788fa02340018d9700de0014873800f1a8a001c6ce81271b3e0c4c00a8779171e186401e92f51b0d00560078d4503be363c014807c800f0f0c00290e7001e351403c901701ca123c6cf80152569000e037800521ce0c840078d4500c601e40038d9d202e0a9437480e508e6005c1438d9303ee367c24d84951b36365420a808d000636041b38ad11b1d000e28e86c916ba000c0914017801e35146ce80050dd20a9424f8321002e364c324870904f2282200bc619001e351400290e703ee367c24a8d952156005640a878b191d001e0028321001e351400a8d93002e186431c8d9f0c4a0c4c37380670542439c0078d450f8a00dc003803d108e361c409822f0fd6097c171832c80cf1b9c23b800f1a8a439c3c0878b101620ac0eb4017802a364c0028321001e351403c92f51b0e00f414b87c50f121fac8ed801704fa08d49b34017802a364c002832125ea361c0078d45052e00f43e287890fd6476c6cf90e713ea1b8401280171b15009618680d2802f01bc0028321001e351403c912300e6475c6c24015800a439c0078d4500c618fc9c982731b0e366c01e829708f200546cf8313082a49f46ca808d2105005631f80790932019a002c00f1a8a36340028d9d002a00946cb80171b1218fc11b4017801e351414780751b0e02fc6c58d8d002e1f2c83d8781004a365c0078b3f1a8902fe05f80251b2e363400a8071000a36740078d4500f2448c799890709221b846c88d95007e424203ac0251b2e363400a8071002e003c6a2807900e902fe0128d971b1a00540388017000a36740078d4500f209fc15c82b31b0e362403ac0750f0241ec941939b1b16367c24c912280eb003c6a2826921d500966c6801500e2005c0028d9d001e351403c81270916367c8918d8b063201d46c48229004a09fc15c826d1b0e41ec01e91d0804b01e40028d9d002a122c03a8d89004a43b203ac2b30c7e4d9a012c0051b3a1c0400a848b19e6030c0938d9f00f201c48918d8b0632005c1a68229074a003c6a2807904fe0ae41368d87109a41ec01e80910f02360ca0687cf004900560028d9d19e6364c00a8075024e1c046cf80c11b12030c064834d04fe02fa064c3c3077e44046ca40c3898205847fd40c18182005403c806f22464a7a060c0051b3a01d438080c11b120acc1a840c19b2600146ce801500ea1c040608d95018636441df81271b3e037c05f40c388a21302060cd93000a01d40938d9f1b3a1c041e180bf04fe0d4205fc485159e23f4114883680eb00546c9801700f2365c03a8d95017e362c04991171b12003c6a290ab102a1e2c59f40bf859601d46ca8d931b2e00540028d9d00f202fc6c482b310f204a488b86ab119a367a05fc017001e3514855881320d20a3c3e540759b2e01d400a8079012a445c6c48d93002e03c46cf80bf167a362a05fc477001e351413483150cc1028e8828099a1824dd203ac01500f2025488b8d891b2e364c0028d9d001e351437c80e11b3d00566c98017000a36740078d4519e611cc00a80750ec603ec04c90dd1d960d446cf8d970dc2028c6c488791f1e18f405f8d950926366c3108d8b22a21c9a05fc00f1a8a09a403c90ab216220942568c1b095217346c8844107de140c2cd8d99043e41046c240a385c611cc0078d45063a028c1428d8705e6362c31082290181026600b8005001e35141d280991b12046c6c280c31b2e03c46cf849b017e366c064881081e3003c6a280e1863a0a3c05140c3801e351408d8d8501e211cc07080dd00c601e40939133091230546cf8d9b1b2a074c04690b7216243046a480c31b01046e07080dd001e351403c83b11b1e0a3c18d8cb90faa205405f8d9f0146365c89990cc8147003c6a28269014502fe0078d45024e125438d8d96813303ec19e8763000a005c00a847301c203746ce80791f1e18e46cf8099017e365c8998d9b023636141d890c68237003c6a280f123f6364422f84bd0b260fba05fc0fb000a36740078d4505aa366c3108ac71b1502660028d9d0c72367c31e80fb067a005c239800f1a8a02646cb826905aa366c08d8d8f06ce0ec46c08b291b09026623980e101ba01e489984891b36365404c80be823700146ce800f1a8a0b5486640fb800a005c00a84731b3a003c6a291b9069a367c37087011b2e09a407d8773242e4e646c48c391b0e00f46fc87c50f021e2c405882b215612b46ca84931b36174c28e91e11b0903ee0078d4501be362461c861a81bf003c28d4075800a005c6c980151b3a003c6a2807501be0d3437e9261053609746c340df801e351440182ff0c3503063f08d9b0d1a0c5a03ac005002e364c00a8d9d001e351467980751b2e03048dc84951b2a42ac40a878b0f8a00f48db8d86818311cc6c9800f1a8a005c03a8d9704d21dcc90b8005002a33cc6cf93991b1203046ca84931b3618846c5938f0ec903263df8b7c818311cc6c98017001e351403a8d9704d2485c3b98d9f273236240028d9d19e6105c24e82d50dfa1d9203ac005002e005423980e101ba36740078d4500f2049c38091330912367c1a68d9b1b2a01d401e8d8705fe45ec344407585c61c0405f8d8900ea361c4258d8b0d1a210a05fc0bf0f02202c6a480c11b0102fe1e180bf080a204431d8415018249b205fc00f1a8a14746c080bf281a)))) (q (q (ReplayFast.packedGroup 6 0x85c82741d78b7217c42458538837b164c0a7850909b613744c08364836b2ebc4b241a1823e069a0cac11f03c2069a0c9c0ff00a602d20b4c6af277d0586017801d04bd056e35882dd061104a625186ea824f1acc7ea41258d6a095c22e412389ae136c546411b82ce507207dc6cf11e503c635a833d0e1503861f693f481bf30dc1b040cf82d6155c52c827904f60d8406784e1081214f2067c0d3019d035e30184090c99034e02c804f0315033e01a813d1625032635b830a8187127c2f840c195ba2b2c2518a9e817f321c2d38cae81471c8c1b9408d8cb61baa03bc06f00ed01f62a9926880f31aec96340758a8e26c2039c1f30b9101c635882dd0d51018e58683eb005300d430482df004b10b48de4017806a3f241f58cc2802b07841b1811f0341004e35b867680230b3c3b4400f8ace44ba006c0f9238d001e9698db9285a307a002c6d70dba1254354400388b64c02000c0051b02003c6ab80010006003c6a2810b1b1a0c3c1888d891b1e003414b80071b0d00360008003021636341888d8f0626367c1878d89019a00146c0800d1b2600443c092770a22115c28e8d990f5a366a006c0010622363c1898d9f061e3624066800301ce036c06a800f1a8a0034679864906d232d42888c7124ee1e02000c0051b02000c073800f1a8a0004067801500264b2200ac0051b02003c4a84013a4b2004c6c9800f1a8a11e423d8d9b1b3e19241394013800a3604001800f08ee4b244a84007800608bc13f827d0e8a035c06a800f1a8a00346799209054236440928d8c8003000c06b80d5001e35140068cf30002004c6c4800704fe0da4150829b1b1a361c1178077024a3642003c0051b02005403a801500221e243f587811016430c0028d8103ba366c0ea8d830002004c6c490e1000e363400192c906d2005c6c980291b0e44d400180e7256e009434586e10dce4aec6cf402980064b240028d8101ae03540078d45001a33cc11780771b2216c41df8b770c320ff46cc827d0a2218943d68d9e802f000c96480051b0207746cd81d51b06003c6a28cf304e615ec0634015800243840028d810006039c0078d4500c61ea2009c001002a1e0483d87a5000a36040078d4523a641fc86f4007800a3604001810b1b0a073c073800f000e3512000cd8f002e3624009800b000200146c081db0006039c0078d45260a4392009c0130006039c0078d4500c6365c964810f1b0a2b846c64013800a36040ed800f1a8a004c8528d8c8027000c0078d45000a36040da82790025005e002826706dd00160b58004802b003c6a2828f0023000c073800f0449001600180e701aa003c6a2800d000a364c0088d8d002a36241b3836d1b1e0a8463887810ff6082c00180db00f20e541e58d850432172200ac0111b1a00146c980790006039c06d800f1a8a0a2c00a80290222086487a87810b92082a00ac0111b1a0c3c0078d45051600146c981930006039c9cf4011800a364c0c9800301ce003c6a280111b1e0d9c6c4828f21ea1e0483d94570006036c3138b5b1b3d004600180051b26064c073800f1a8a00446c4831b20de361c00a86190c4e188c6cf8d9d0df20ae434140158006039c0078d45063641bc6c3810b1b0a074403191fb0d4236446ce89070146362a008c003021636140e880051b26003c6a2810f1b2e00340c980e700c606d430c83a923f648ac6c88d95245e113c3c087851b3e1fec4188b54800b064c00180db001e35140028179231e004408892032459004600180db24690016001800f000a4b240c740058006003c00280151b1900160088d9f001e35146cc849f00f2064c00180e701b60c840888219054243d43c5882b000a005a033c5490a962e1200bd17f073236746c8863718762b02008cd99002e00446c64017801e000c00ac10b031d00460078d45093e01e400180db0642044410c8635000b173c2e48d9a8007003c6a28005002a364c0398d970006004424b84991b36367c0e981dd1b0a36040bc8d990b9e18d2008c01500ce364a001c07d1b16024c00b80151b2601c400280031b120c3c0078d4521ce018c03c8011216e02346ca849101c9004603e8d8b012600546c9807100f20394860800f1a8a018c00290e7002e000c6c4830f002a364c2488d95011a1e643d8828b00fa362c05f8d8f071609ac6c180110d3a065205fc0050006362418790e7001e351403180151b2612446ca84971b364bac3f180731b2e12646cf86e71c2d01f60398d97002e00546c9800500063624187800f1a8a0a2c8738063011608a489892f7216e18643ef878500fa36441e4927d239236546cf868d05ad01f601f87c480eb073c6c24073802a364c245806780f232f200ac015002f033c0c98016802b000c6c480151b2e00a4002830f001e351414590e7273d00a63138623024e367a00bc00500063624007843e802b0fe400280031b120c3c0078d450516439c03c910b08c611dc6cf939f0c32188c6ce80171b16024c072806d1b0200544298006802f000c6c4800f1a8a0014145830f08ee439c9cf86192216367c1fc846304521b7c1e3868b0fb60b5a00ac00d00f233cc0ea81dd039e360c6cd8d8523221bcc3b281bd0ae2069a003c06320c1000e0378005001e351403c80031b2e42746ca80151b260a8400340158006365c037807909164b32003c0031b2e) (q (ReplayFast.packedGroup 6 0x276189831f1bfa3b647a7920d03023922020cff7013a0c7c189804107fe0d9c0bd8f4e87ff0ab4027822f1fee0c6674081af83022c4a020c09d06260c7c035804f055a020c8cf80d5045e178c18682e301a218cc3a2861902123fdc260887720ee150c0208e791cfe0ffc39381890a760f5c1de83cd04160e2c075404186260c7c06682ad009e020c0848ff7098221dc1b381731bfa3d3476c8e490baa01040d78e44813b013c156822f1fee027433a8e84813b013c156822f05c6034406684c110ee027433a82ad009e020c8cf806b01aa08bc2f186330e8a186408480e7098221dc83b8ea71b661c9c0c4853b07ae0ef41e68e9f041618748ff8e90813b05ec0c08e6f1b6638ac02081af075a0272186c2e3055a3fdc26088770ce20c34339836707190c36186831906263b4c6f68f41241a0604721430d8d0e0c347a58dfb1dae06049068e468d0f3db47048ee30302483472846739fee19cc3434671a33e18647fb86710ce619dc343ce77061a3a1233bc2ad009e08bc33ac173162519ce7fb831f06320c4c73a83671e7919c606880cd0a2e424c0af45ab8b563d7c18c8f3e8b570c341898f42882b105408c907f0b561e9c7bd8e130f1e479220acec91d8610546e4466f83aa1c9a2dfc5bf02bd11460ee851d21aa1142044c08912dd0f5e04a872707ae14ea336c6610cce072c7c384491c4d199e7bd84491c25198677684491bb1191e7c384431f5507560488fcf0c46068207cc47b00ca02240ea81190872429c07c8edc81ef03dc1d693cf05461ef43f98380801f3d6c7a98f691ec63d9475f8443001d19062d8880d21621e3c41291e51836385231ec6e50dce3be231dd3cb0c6918de7c986e71eb50ca6191832915b918b67e4850c877f0efc316463594e233ea318ce051dbe483472645c58b8a3b8a20ac517082918b603484852165189e3a283728c4b06a446a43ff9cfe39942ea8e8081df025430f828681d703ac07780f91b4503ae30e84a7104a209c85887bf07fe03ac7438dab23fe3a4a311c72709cf139c27280348c43013c130461f87ae2eba105cdaf041636b42248e9c8c3b1e443ca90b110560ffc2538e970baa39a230dc1cf20d9183e9068e4a8bd3285c5c145ab8b5641b2075cf5b1dba3af46ff85d501d517962a3854b1451178e3a2822f0c9a0984301828688eb11dc23d84751f2117160e58f5e8b87294c4e7832713f112b623d86e7095916fe24290928b5f41342d5c5172125042e08583b1069d16a62f981e70bd516263a09052892b01c424a88ee8aff02042bdc219022115e625d87068aef325466c8cab0a8a320a16dc6b10c120b6c352457185ba45722adc3990bdd09f615a89d10c7e00cc13e4415882a486c8f24141a00a05022aac0932015154630386090399153601381b88a7b152c54345358a6a3be42e789ca8a7701ac0268d008a6b17444e542019cc23eec7c48f011c523ed42ea8449040114ce26f853a8a632b748398ad68a5f181c21a86aa887311ec21c452b9f661b947b241218e4e0d8c09092088a530d8c39385012329017602e822f04c201bc04983632412050c8ca408b81160c3485b44c3821e130a293c595096a1c2c23681010a4b11b49fc84668a47239c4b6451b85b6182453d451983ee195a281c4a30de1133626b807d0aa60f1c0e683c90a0d130608281368957125421b44a18b7642b224ec2cb1425124e3358b6a891b093c12b803483ff03dc1958c8503fd03a607493208907135c9454479a9822c1a237c6c3025111ae532837b13a9118e25a870a88bb16cc3bd445b96d64fbc57f445783224972222cfa71f5e388c6bb844520550cb63b186a2839b04fc0a6803481d7073407542d1821a0b42132c26506591146241902c839703e40e5444f8e7240c2223c7330c5910fe23d8b9088431ab45d443b38e4a0eca20dc47d2771105623b91a288130bd44c840d78e86035a1bbc2f906ed0ff602790d887f7166420d43e98b1638c21e9c2b128750f463598cc0879708cc5ff43c78aa633c20e0c6b5132506e62c69248832707040c94195837206521e2c6ad197d0f0e26b8cd082a7137c0a943c18e7a47aa1d9c4e513d50e662c5888c872b1cb49b1436d97d2169c5fb436981fe4fca1a4c49124fa404429180c70c6226ba0d5c059208503ae07581aa866716542f9431d8d3e408a145c31d05150cc62eb8569093e105c850432d9e46002218dc65d0ea10c5e26391c101450c56984838c860709ec11d42ef8292063a172c55d24810b5e265930b0ad604ac2a842d5874e1bb2169c3a720e50b4624792dc859b155c29c42a58e7a1d6214fc5951a810a7652784c10bd50a6e1f783f500ae401a14cc24725250a5e4a78ec513c60dfc5774293852633943638ce685271afc3618ce2851b1d0c29e428b890a189c88a428781be2f0a142c153086603940ccc5bf03310a0e04d82f085031b74351408d8d860232139cd190e1509b62cc850684d30b7c11d42658d5e3f72126c5cf28dd092e1b18361029644fa11bc5f50e1a4cbc35242358b360722115cfa5230908a671e8ecf1bca39cc78f8f21088a2d3a113c89b17c9089639a875084471bd43b242119ad611146b4420b9b5e3a220fbd1d9081907a622484471ec1078e0f18a0280b7016c8ca41e3a86227f20e3c05900aa071a0f0c1212961076e168836e83b3) (ReplayFast.packedGroup 6 0x1a44c7836d08a21694750820b01d501a67d786411f0501767548f9b08a23eea021cff709820eea007c00f1d010106027822f055a0982006c2ad009e020c005919f0c8618e411784c120ee150c3a2810901aa01ac31186350e4e400c04e400b845e013c1568083233e1d1430c810901ce036c06c80d51fee130443b907700d6178c3198041035e01742a186770c76002c034800d0112022c04f8e7b1cce36a437380871bde010c746409f8b620c4c8588da71b4620942ea84ac811736cc1898e90811311dc0e5851708a2100c85888250116129c04486608117150c2e685c91baa0c4c9724089895a129c76d84491b99003606a85430c761d1430c80db01b20034735845101163bda006c0d50a8618ec3a280e701b60364044800d01171724584815e801b150c2f8852d001902262e685d10b9200367518fb71c3a145c24280871351002e035804f045e0ab483b808301aa01742a186770c76042406d80d90982002c777800d0b9a17442e48f94801b0ab402780830212002c7cb84c11dde3fdc7ac806b233e035411785e300ba19dc74a90770a8618ec31980e701b60364006848709023e547c6830d1ee6172c1d5857d101e0464763400d80d6013c1568083233e035411785e30cee04240058e9509823bbc0e788771c1e021c03280410c661d140739077107e429c04487b9022a3b1c0fe8e55035219ba005c04f055a020c02e867710ee3fdc020810901ce13040068dab1b9e384c6ff8065039e175463084ad104a208484a883f0016186a006c06b009e0ab4041919f01aa178c02e86771fee1d1431981af00820424260800d1d0e11247348e9b0116021c2ea809f0dce10e446888ad0d661c1a04fce7d1ea205cc2248e191c95022e006804f055a08bc589805d0a86013c156822f0106467c3a2806b01aa178c31980db01b2130483b81730c7639a40e98e990087188c2e5400d80ba150c02782ad045e3fdc041919f0e8a01ac06a85e30c6606bc02080e7098241dc0ab800d1de63b74772847b0dce112402184a901f2208c757878f013e1c9c0d481d503110036032808700ba150c02782ad10ee3fdc041919f0e8a01ac06a85e30c6606bc02080e7098241dc0e785d503f6022c33685c51ef6395c0218203075a24d49e781190f761ee4764878f107e003404f84750c4a3e82045c2ad009e020c073804100ba17540e78065010e11ec41f878d0f724f3c02782ad1fee020c8cf874500d603542f18633035e0ff417191e5075a3d4202ec041055a013c041810901ce3fdc260887701a2019404581dd063206047088f5b1de23e7404381cf075a18dc23d805d21150c6602782ad233107ee0e78087022a2d3c853847b0ccd077604580d1055a013c0418109098221dc7078f931dde060472a805d2419022e156804f0106467c03580d5045e178c83b887709823fdc07381090e8a18cc02081af01a2022c589806503023d947d98ef51c3614ec1018485075a073c043883f011226a43dc8ecd0a3a07ec7d781a911aa21d41ed41afa0ee08bc2948260811711dc06880650082013c1568083233e08bc30c80e71fee130443b823d035e077418c85b11022204c85887bf0fd6209458981811c4e374c1d686e7087e073c0fd832f0116258a18cc4770631077611782ad10ee013c2608ff70106039c8cf8619008203440d7847700d603542f186330e8a036c06c9077010e0c4c1e68181077e38b408a90a703ba3bac39385210c46238a1dfc47700ca073c4d4883f214e144428e87b9022a0efc72943cd88ee055c032806b0c763ba40e789a9107e14743dc8f83077f17242e683ad279d0c660688041055a013c041919f00d6035411785e30c661d1407384c120ee09845899049030219bc7748ec1039e0222189c5b1101a1e3c89f82e323c906be0278b1303023db476f8e051ea6073c04383be81a3013c156822f1fee19dc18c806b009e0ab4041919f01aa08bc2f181af0cee0ab40278083233e18cc11787450212036c06c80d5098221dc83b806b1d563a8473686e7031214ec1d68627061a4004234820b16c234cc5eb405d85c60ff2020c2ad1fee130443b804107fa0b8c02e80d1079a0d9c0bd8f7506223d6a068c0d10626384c7ce8ef3241a060472b40d19eb63b746ff81810c1d01767fb8041055a013c041919f00d603541fe810901b60364260887707ae08bc83b854302ae18ec2d582e301a203342f186330e8a1864130805d209203bc31187271f96172c1ff84151f2d0ffe2a185f106263af47ab8f5d0ace0db21ebc041009e0ab41178ff7162605cc1e6ce9b062639f2186c22f009e0ab48cf8745098241dc1b383d70311057e2a180d50c461c9c31a809d9f9226d447185f080830ff4068806b009e0ab4041919f01aa08bc2f186191fee130443b82e300820274186831102be0f340d78efe879b0ab443b84c1009e020c084822f05c60f348cf86330e8a035483b806b162606041018f77075a0f5c90484690c8e0e745b043cd9f663bec7108181241a397a0afc0d1019a145c0af87af102a10141de828704c10c3677185af0d0d0276020919f019a186404e85170b7d0276189804100d6013c1568083233e035411785e3061a0b8c31987450212036c06c8ff7098221dc83b809d0e4e188c31a83ff0c6214ec1eb83cd08d20e2c2e5800e87ff0ab4027822f035d))) (q (ReplayFast.packedGroup 6 0x124636a93910922481a296c05504c114a61bc8afe8a430f74095926a8a3b199460645198596009228ac34101c9112e2258c0089cf053c1b24443866e0392011c0231a9e110c2248d4c899b274c12389c0898334c400b44ad93422bf2098c131037112362468b06895330142a48bee82471c9409144a78e4a1462246c2471521122e335865d1409121e08080b8803300643164485803215520eac01903a9120600c862288f700642734477803218d2077c01901dd11d600c855088b3006426641ab803206aa228c0190919073600c81cc850b006414242d180320b42143c019050d09ce00c8272887300644ef422b803208aa0dec0190379033e00c80ce83c300640f04415803228da207c019148106d600c81b4881b00648d0440580324822201c01925b9005e00c801687ff006471b43fd803230b21ebc0191785061e00c818682cb00640b241978032065a0a9c01902a50f4e00c89a2879b00648d640c58032031211cc01904710efe00c8980877300648814395803248a21a4c01923510d1e00c91aa865f00641a3431b8032403218cc0191fd9039600c80e4806b006401a431380323f22186c2b90e0d0ba60aa88ee85af13242a38bbe840b08145b842c3a092055a105c20b16c109f639681f6842b0f8ca0a870d0c2103fe10a80ff0a4a09f405942ad8e5a049a13ec021201d09060ab8b6a845f3f0c30982cb0bea1a92058c6b701620c22114cb230dd908761bd8b0084232e9c5ee420b86f62bd2014c3eb07da00a2101c72b24fd080600c8c2f034a495c21686ad071608ac35391a9097202949f040638032018c1f68b0c83fb04041a741e983d20e2c61741fb8936419a0f4c6af085a009435386012321077692b87250b1e10b4012838b0b09074e5f383b91825072e00c84e7173e00d2014c01907e630bc0d2802882af0dec57f415580323e920a3c55324e9048609e8119803216f208ac13d0213006412889810c0e188a036c3eb04d901ae13d88fa804708446a5401982120484433811500d601b415c8119028e074c011801906c2055208cc115023211620a3c36508b10456035865911b221f40a3406f85720d82035c8d900de045481a8147117e055c0354115839601be2a1806b80da048408a806f00d6219c1a182c511a608f45db88c48397051c22c41578a9622ca036c1cb02ae01b40e581d3829e11620e5c06d02562ce40e588bf276222ca036c8d9024201bc036806b0316150c4339483058d072e82b81148243236408a8121035f086c229412183960454037806d00d62ce42b18121031a06bc150828f11c20ec479741cb82ae40d422c41af80d601bc6ac8115139a0a246b183b111c1057e2d282d682330454036806b041a04620abc55d028f0454036806b04360632099c58d24e5032605880c88233051c0c24115822a04241b1903511b201b4037856116660e5408c81219172151c459411982564e94397890d00da01bc2b08b33072a04645dc88b2823323e418d88f6822b042444b888311b10426037806d0ac22ccc9b24107854a1a0a082c6b524c103e62c985ea81ef162c93f40d186820342075ca0b1832197c60940d1842e0eea063c2af1b6d027e2cd850e813b1d4c5588547154501961859372800309e40008065081602740848083003601ac072864b02350276325864904fa1c24035810708160ac4041801b02360392045c9d306fe2b7a032c0011fc2103406d8064810f09043af40658c9209f438482b10e064e3c94f9406800309e4000400f8dc61ba47b6400d843a337c9258ce68003000408383d301060134006818308a50036325800d03120d9c1db400d82ee0ec41b9400190ee002c006827d00d6003c1b38001020a05f40c181e501060d94801801b003a03942458491092e102c0328087018e17ac044c58b0b2613a2043c7610bd501960348065018e01a40438e4f1d063c4c7b58f671ede0d742e785151655021e2348069010e2c2c287859b1f9651b410f4087936a3c947c2829503c5019639589b51a7d000613d86450c96002c13e806506ca0002032c04d0302022c04190030e561d841dd810900d217cc69f8d2d1a6a0eb42b94001801e0d9c43b800d04fa002c0c4800102123f8424587aa80030d9c0c486490c8a0224043800100ca34d47708e4f1d063d541a481e9169d021e69783490451019614a808700ca347c7528ead1d1e0d2422486e708d22852043c2951c663c1431e835d13c9019603282e9052a021c1d681cf241a3974731847b18b1000670380011bae37946d883ad039e0a548434089a74e01a2007c27d274e002c932840d01b6020c973804d092e3f840068877011209f432583b500d2003c0bd8372801f17c400785350141022e02692390a7502260bb864b06e501a6034813328663042034cc1f286619a4505405d8a7a2a42020c491130a4042007c6ff04010036028800d010634741e482790586250ca1e8cd5232900361e480511a3a01ac06a80db081e103413d86450c69002e027822f055a41dc041919f00161d1406a806b0c424764143400b845e013c1568083233e1d1430c810901ce036406a8ff7098221dc83b806b001618e4321800d00820d5c82486230c6a1c9c7e5867711c60d8c1438393024203bc0c083bd08d2003c68792bb10aa1b84171805d00d23e4c7788e971f32174c07b40698be2) (q (ReplayFast.packedGroup 6 0x2db216bc2d717be0fd45f685470992120c3a48bbf08b50fd616b81570896405c1fa872d02d616c49328a590aae0e5c13a904b18d611da1fac48304810b5e23c81570896120c00086590cba2db416b8bef07ea0dec2d943f597c2151c264837b26662c045e9924d0b62118c35984b50a4e13941a2842b01660fd47fe42d7800219742ad82d70b674124580455b800219745f0847902ae112c4bc82d716024934545855704e62f4c1f1885f082e479c7968bfa89cb050435988e50a4d0b5e00084830cba0dec5b642c3a73a00620abc2c30b7a139481a81568587139460184e50ab6216c2d982c318ae0b5c824899a85af169c9c4898c8587139416184e506f6177c2d382d7271225522efc4e517d9174e0f885248b7b13942d9455b8ab61394241844b0002405c52c926516d609d41cb837b15fe35541b185b1027a11dc97e8155181d16ce2418b6a8ab713940008c0c8a3b0dec59744e58896000432e8c0509062db480b874f06f635545808361206a0d8c824825117c204ac4bc8287184e07e458a8bfb12163aec2d08bef03221d1c9be8e38862b0c5452a44918066008412f448388f20e7424140a381464fea173c2e71959122e398836d0ed9066626f819889070ed41a1844b80020dde245851d1405000623c80010e8a0e7408d8d2106ee150205ec0bd180d11161b08c3906e10ece189872686ef405c32c86ad09221b3c197870483ef1c942c041f181b2310a0c4c057039105be3958726826f1cac26c8726821b05e41ba40cb8d2231a2045ca190a922872039c16706dd009e1d180e48003022c81a813700021d1423c816f0da6009c03985c903e20dca013c001026e022c0b7872d08f21d14369827d0312032c321827b2092009c3a287490ac6178c396901702360d8c1b0828701de03940a581d5001644fc272838f07260b8c1b6836706ee1114086818c8313405c32c89830c0a16f20b7c08b0e5a1d1432c816f04f6062430191d90c99062680b828682df1cb43a290170cb2195432791d90c0a0a1a09bc18901160004013847903ee1b4c0b7858b0bbe17841b088e30b9604dc3c9416f83ee0004045818908f21b4c01384830e5a1d1480b865906e22a4c0f985cb06c20ecc2e9816e83ef11e4045872d0002009c3a286590896186c31281f70c990626013847901161d1480b81890b661b4c367811b06c60d84072818102fe04f425d860f0ab650e41bb81108b67022c000818908f2009c3a28659089616cc241c27b0905189613d90170b7b180c14344838e5a0d8c1b093d30296097a0c4c47901161d1480b86590906062436980e502ce08241ba818d00160d820c4c479004e16f40c446238b321884284850707d60732310c59909b60c4c0e683ed0a1d187630287250c060734284461b81b612cc75c40a58b1e4f842c080a508f5183e07280fd248514b6182852d060d178e2e2866b0bab2fb42a38bde8b8b27fc2a389fc8313405c32c84831bba12cc0728209253206222ded0170cb216f40b385b7897612cc072444b8caa193c38e860303ee3f8406d8eb8800300042db808b0e5a112c9328a592892190c4f045b7a02e022c2258a5904f6192493884e1050d112e32c80d70116405c52c827b050d022e013844b06f6022a0b7c1ab06c500062ab847900021b4c0b78479202e19642dd839501ca08642f987630e16265c614416f82de11e2000c557000116ce3b185e70e0505063598cf4800311e400085b90b7605021e1c2090319013e1e1804e89273334284416f8da6405c32c848301ca05bc25085390c921582241d43f0976449c527444b892627a20a0d0170cb20e54072870304321d8c2f940018cb205ac06b90170282377429c8d15000212ec0728209185109ce80b865904e5009e0df802684e71acc25a877b04e61542027c3f30905009e23c804f0bc616cc32c85d5004e16dc57c82790b8a112c57345d584f21d1432a85d506ea12cc24b85bd8e061d8c6ee81790bdd112e23c85b7009e16cc57c874904f217142f18027089516de23c804f06f62d941ab85e304f219642e28b670b160ecc01386550baa404424b8580804f1b4c47586590e8a09e45d590170b160ecc01385b70b7a0d22013c0270b01175613c87450c9e195438e81f6809f19641a18f1d1932013c13c8745202e2a4c5d280810ba9178e2f188eb0b660e5c57c8f0d15f9178e475839706f62da47868b648983052426045bf89b216fa2eac0e5082a2f522dec43901023c722d9c2790e8a2a4c80b86590b6511e63a480070e9201a40df874908f2001a177c20f05dd11e63a480690baa16f43a482790e8a2a4c80b865908f216ce39685b10b6517163a285c48bab24fc39f85bc8ba30e74a3e946c8b7b1d242de80068807086420145bd8b7a1d240df80688b7b16f43a485d100d1174e1d98bae8ba324fc5f687450e9201a413c85d10b8a2fe22e8c2790cb20ecc3a4901708b617363a2827915261cb42d881b48b8b16b41b883972759101e20389828b7f1cac01d91728b7b1d2400345b3882a260c8ec8a8c8b630964973431986c60c641b045af8ec6141a2d5c341077508461088bc88ae710d403845678d7e04a20dec55d0379118e35984628aab153c24145338b6614ca2a8c4b5066514f621a86a286db0db42d285ad17d514ee19a905684531afc114405d80ba2a0229ac6d501c9) (ReplayFast.packedGroup 6 0xd84011864d00de158c02d803d001a033612a85b104fe0e941ab836307021fd43c3845f0166417c85d840703b101be01e802307821d7201ec36104be008c60e80cd00b609fc1d283570046097c1c487f30fce0ae482b864d00de0a9436b803d08c1033602d82b920ae19942b1405b844a016c06a80cd06c1035682b933904360e841a680d501b650fc1a3858b0b95033601180cd044a079401180cd020e0894326805b0e8a037c1d28357227e0034222837506ce35e2083c689019b0894083405b86c2016c11281070046003434480cd065706ec60e40cd8dae03320f2c6d7001a1a2432680cda3de3efa02dc225020e096c1298619044a008c0068689019a063c30d872d0e8a03bc0f2805b065626d41fe9056865735e477e8f9b1f5212947c24107820e1d72112c54300460cac000822517e10f061b1843b072e192a195c543004630745f88be309921954279402380460cac1e083cd86c200043a48ff70016415c4da85631e6e3dac144804304aa002c1d28357204614aa195c32b06c10f0612f802286cf408c1b383cc8657008c0008749074a0d5c12f8453042e086c4da8563019a09fc12c82550166117c8b68786819b086c2b189b51af20f047b582a1019a0e941ab80df1872507c29540cd9ed60b8c07982a1074a0d5c1b1838102e21fcc3fb8ea90fce428c066832a8783086c10b90bb069a26d42b18e251af20b8c1e043cd9e9210fc79b43c187820fbc220902a878326d47128d79079a3e143c1878f23ca21147d8844109790ede000935684bf1d2433f81d50d11008e1b081af004626d41e093190046158c20e825f031a0edc203cc63058d0ede0118563136a0e941ab841d04fe0e243fa878704be0d0485d82ab08be001c12c8563202e0f5c30d8415076e063420391c488bf35e40748e24883b010c20e443f851e45ba20ec02300d2097c1fe9057136a158c6bc8f6b0542282a1fec401253d0f364da85631c4a46d46bc425f86c2008c12f82b920ae26d41dd83c183ea0cee5fa890b181509f61b2804d02fa020e623808284bf008c34441e58e5a09f48ec90148047008c9d340f5851e3cea06ec04306c1008e1b080f50e7a1d64011843b2079008e0f28b0901ea1cf4011872d072e0d8c09e814b07fa105406e92bb15423ccc1a6839304a612040d040dd86c604f40a58b09072e0ff420a80dd01b60cec89f825f00660f0206ecb09072e0ff4799834d04a603741e643fd9186432c45d40dd86c6052c09e873d0e5a037407184150902215a0f2c0f50e7a19943ac40f580461a0a03dd0450e820432011d3a70cce008c037d45d19362c242d8806f097a130c3ac80dd09121c8c39083d708be0f6a011c023007b09fc1d283570b6203441c487f50f0e46d403d90f5007a03d492680b281eb03d470182b91bc1008e1b082b906c209541d283b520460d8c1dd905f03ca096480b945d0dae09fc1ab80d107ae0e241de87f10ff22064415902507fa06842398565085e198420e844107de008a20ec41d1ade10fc6b0466785760d82037c06f0ccb0eec0bf903c8cc335d46b6868d1abd11866b88d63162235ea007c00f1f7e3dac3738fb088bf118422f917a8cab04ac81e44c38986459c1dd464d97e22f8c2a28c068c972fc48658c068c9305f498c46478cb618a62fb93368bff52145f245338e8e155c0b585328a2717fc36386cb0a2618a2322cb8b0a8e2e622cbc1490b2d190e20a92bc8c831ccc39a8b9a8c7b1cd42a487508c77184438984f488bb024c047830881ff1acc2ab85950aa212d422e80ff0ef518e657c854715ed115e9c484571d7518b63168b190a922c7231bc4390e0d165e1078597039202ac94e82e50aba4d8404f41058b16041231ac361071a08f445244df918e0f4c009437786260b649ce42ef8aba0bba075c37701d50cf619e863480d7181403543fb89b60fea067c743019d06d639681b487ff023c1ff43fda02e0ff2142c4df050918d615c8c3880c74c8c03146318d6238321c8c39117390b5e16b854b0a9226222e6c723094d075692681d48a030f6c391865287e31c9c800850107e102b6056805e83ab0d8480b836304a21d1413c8a930b62412439685cd082a075442a416d8e8a09e41ba872d02da283c1df452b9e9245bc79b400f801e14aa13bc2770c610f5e1eb802f0231048609083628c6724bc5068a29089a2712318c2d9047517be2f783128c5b152c2a38b2a8c4b31d42a38c9c8c37063c08e818c8bdf0b642f742e792020b9a307c0ab0249068e0d186950b09161e0d18586819725ac06540bf817e169464845ef84ee4e72053c0a706c117960698262843f087c18245e38d6e47722f0c55309ae166403681cd00f9177e20a864e8b7b0df457f432f876a0edc103832e8b67012c0e4455b866e020416442cd82d60b32168c4e305a1149e23d858089630c4c25844e58bde05fc2f54347876e17b41a385f2897305cc2b042f385e64a7a045c5e5011512c60e68aa8890712ec25991c488f3152c2a38c2a88ab059c1d1836e88970e84039406780ce2e5c2a38b8885af22444c542d18e8e2a6a10fc455060d03c658f80f105a234820dec4b9096203920abc0db01c6087a000c00105ae055c2258483202e06f412043f58b261cac0a4820f0aba027c2f993d3100a0722000c0010906112c0ab82d70cba405c0de821d843a))))) (q (q (q (ReplayFast.packedGroup 6 0xaac157820687430d8c44782cb06c209449268473025608f403a80230e5a40d493f80a583a6001c05282c7073e3f0c569439b858e31da1c0c5310c2e0e7c5de8cdd06d70c9c94b433da02e11ea18fc74106ea05d48224117994a31f4625811719a50b5e64f8c77252a333a0a9c15318a10b1e30a87130bee13d463e42bd80be121c15f41d5994a31f42a28cd2814b02945e341d18c2a4b3c2fb8ce281db2f1c5de80ed1781044656d935f15a502965de8445172501d6926807480a718c4029815a80eb01d4052867903aa1d1413c8baa814b0294088874706c60d84812811f202e096412880350e5a47640f0800110fa33aa088c0a506c2094422f8363204a047c80b8259006a01d439681110d660ab448884730b1e10a423d81bb88421602088d035209201d4052836104a2117c1b19025023e405c12c8035000211cc610847b07de04440cec5b7204a047c07e84e5255215f42da83db0dbe10e439087090a820aec2bd802682231cc43a489b50ea103ce157836081ab0dd40b982c481871ab42c6804d039610d42c386d10b91029681a80c3013a41241b0825904a201d4356868b00021d2480b836302420ab403d94090d761b4406a8455037a03942e480a50342370c1c740d5877a110413f82ab055e002c79889b50ac63ea46bc8f9b1ed611f4079841f22ca206a061c09d206a030a04ec09d202e00c409040c386c24124610825904a201d43a4872d06c604f40619017024211540aa80d50da2103421c8081058e1bdc79883ef022249fc0dd82190b3d03561de815508aa1ab402686a303422dec29f8431071e039421c85cb06d602042bc819d0ac60352061c36306c20964128807505560abc00580c30da204f480b815502424124356872d24fe1c2c79883ef0376167c21f84bb002a009c1c741bb88f60e820d8c3a31ef1030e03a86ad05560abc382409d8b621cb452c901704ea055423b407391c6172c1a48072809b013404981550a7a00d203ad035076e01d40ea82790e8a1cb4300888106e225dc0f7854300021d242d88a59202e0d841df810923b226d404e86570d761b5429a88e30806030c375407580ea0edc2a1872d209216c480b836106c60484128847308f606c43a391d919d506c603a8361047a0edc00085d501974c940dd409d97ca151c5f940758e5a00041db901706c20d8c1288259047a1d2401190490242181c23b809d111e0b2c03a86af00f6502414083d7091e02cc80389b480eb01d432286170c2617dc284407580ea189415e84a480eb3f0c0658a99067a2b3403a8ab481974a4ca378abb0b5a2aca04ed0170242181c1b0825104b211ec21a809d0d5e495c2619408813b405c1b0825906c604f41288023076e08f43968001209204843038477013a162c0e585a108f610d47838191025609fc1ab80cb0c8a0e043f787fb2782412c309831f073617dc0e881b112d1032e21a8361047a027480b8363027a162c0e585a108f63c1c0c8812b20960e5c1d383a90c6a06c449e409d8196019c16b8c95013a0c9c44c828308f2308a284cb7f07c62e32280c749136913b67f982be8987126c14044a5a52631ea249c6af23b912265e289bb1d76335a1ead27d0372250c1ea92a888e7215422f81a088c3164c945849322c5117e170888a81db2f140768a7c888b2f043238b8284ef181413b443f8e5a4faa21dc50924d21c8c535442f843216e4206863686cb0d9430b442193da174a20ec07f057d101e391872107b50ff627b84ed09e10f5e06d86dc879b012c54443c98c0614021e0c081043206321d8cf05075a3dc21d0c43507b50e7e30b8ce087130db427982110bae2f721b3c67f000e0a4c36b8f8a868f4b3c1a34365a59e00321a3c39f19010c361868702867b31ec5538fc317190cee2e585f0840f081c4f940d981b20d3a15ec61725260f8c62442b98aee320c670890318a10a96673932519c1005600a947b03190a3e3b1852f2322072a145c42b237906664af858282a70f8c64140f1833203c40a9427d859e3f0212fc6af000909562b78bdc809f153c2aa83c9009d008e9338022844b1ab4385421b892a1b72103c6ad1e31079660f8bd90946302a011d049206a008a083c68500df01bc91d40f1885e039206ac5c106da3e646bb8fbd1e6a0a3c14540cda6b247ba011c36101aa008a03dc09508560f5a02dd01111fe1aaa011c36100b6008c03d924f040e034499d83430d5a16c41b1813d202e0f5c20681551a7a5024210915480f7016c03d80f120ae4e9c2b189b5274e3c7406640f180f6016c15580f1020e114c10d83b1136a522c066c0070199041e0788d5b08a503c69d3807b80b60abc15c807b0cfe0eec1b1817112ed01ee02d82b9055e01ec1dd40df8fee207206ed41f0099001600286a480b7008c6f1929e809b1a94353809502a9008e011805b009a0356324836280b70d84011805b06c6035499d924f03ea05fc3ae89b5019a000419d40d580b6008c229806f014e008c02d845302fe1d7410d805902560d5c0379023076226d41d2913f042614ac0008083948a289c94a8a3280df4cac078404d86ca01340be924f0105016e1b08d3906c6008c19e845302e20ec41b740439a0e300a01ecf3107b5008e01e805b0046010c1e68c1c808700f402182bb057a4d12021c03d04fa010c01e405b81ba199c78a403d835e) (q (ReplayFast.packedGroup 6 0x7044ba8a87048e076612489628383064c1db805d002a2bd410881af0a86005458289a5095a221c2818913078e05ac1908b01081607645d280e483270edc2a1828d038247dc1a1923b1a420afc0c9847e851b0edc1d08549051a0d0c02e81af15060e441d5cba5039d0e860d78a87051b06bc1db854300ba0a341a18247276e184c1ee871516160d7c095926b076a0e5c245428d84220edc00a81af00ba0e84581935f07ba150c00a84ad051a135c2d743a18d5a0a3639880151efe133c1cb889515f508460d7801515f906761238bb480bb000402e81af0e92348c9ab405d800206bc9ab819d035e3f7c9ab805d066a0e841d585430e9217fc4da8211116e05ac5d2891303b22f840728fd308160a321d5c54b07c64cdc4ba87131e350e8e123828280bb0e847ef9357035e01740cecbc90a962f3a02ec1af0e920e8c2a184bd136a01740b5824703b202e44b8821103390e8e3a483e3276e01721d0cfdf002a53040d780150e9227dc9ab439b8c724d5a1c8c3430cf232621c4c24701363792078c08106820b22016c02d01e10e16127827684d3182413442d180620b4219dc01514c50c0e30283028517181c145406d89b601b2063c0c70d11080632e8d46822b04548b941cb8676072a0f4c20103d207721c0c46b0bd10d9e08083fe8587143402f82c2823f28c49358a2480a70b74318811f00a60074099884f24bd0d5e0388495086d001635882dd11de222c29a800486a31ab463f433d864a140a19dc091012a1612112c487289e02e4384822527190ca61a8831f91c650fa18ec4d925790c4606d92bb094d077e1e985268287077c0a14189828a06220ffc25906220dec5818b0503fe0e9c943431196ca2dbc2898b6c861b3f141bd84ac8573073409942ab8b2637da147c27504d10a0601a82df10a1096639a87330a3a1902128c7490ddd08e60b585570315019e033837f0115081e52c8557056a332a0ffc6bf0dd907be2cd8946839f37dc2c681c789ae154c3a3816b0b8d06ee0c083cc80a305ac0c58ceb00a224820d8c2bf18c606120d6c39d05be0e441b741a1a53e51b4984947b06dd067604d8de082db269457e414386220eac0ff412194360dec31c411f8c62015c0ad411d885a05a414083d7091e1492052c0a50b8504661ba817506c5045e23d81b4822b0054396901281e7154c93540ed8c02372a052c329178e0ca405240e7802a378a06fc13d029600d206ec85508be3f2a059c1c714bd029e4998931125a085449540a5864a29f204ec4d507cd01ee6548cd70a8a320203ac08b148a28cc2a28a2680e7058406e40158e5a01d400a9017249a1d1413c897706c60d84475811d03de08f4128825902da10141cb8119036a10540b89035209203bc0ba91d9067a11cc1e483c50cf6195c32c86bb0daa01cc03d82cf0edd01ee2f8849f018a1bac0e9839e802b00541b193a701e60c7c00ad049202e0d8412c82510e5a01ec23b836303c21d1c926801500ea008c04e84730c16163c9b891d90dbe1d94359829301da296467582ab055e05fc00383b0813b027403dc0150e5a029444f924d014a005435982ad06c209641288363202e01ec239902508be163c23d811f023210a40dd407b814a0054156836104b2094480b812128121b4403d81b108f6172492b407b814a005480b812128121b441de836104b201ec1568493136a1a2c220807504fe0d5c2e082cf0ac6104c7d38f9908fa107c06f8384814b412403a924d06c208f41b1812b004602cc8128191206a029c05280ec814f0d841288363249a02cc2398015202e096423d845f00ea0a4c36b835707d2029c01380c50432039c0ba833281cf086404080e704fe001c33f8f051d5a35fc1c281cf0fee428a053d24d014e02ce03a924d06c2096411e8363202e005401186af024201ec303940905020f5c24780e301664f840d08469071e0f741cb80070701042616e888e814b0b5c0528ebb146902964ca899d252a26aa026c1ad09e9005682480750e5a405c1b08363047a094412c812b002a11ec026874708ee029430591d9206a33ac2a1855903a613dc1cd40a5813a01361b1812b06c2493403a8023009a40940c89035021202944dc848912b2045c16b40a5a06a04241b0924d009a0d8c095823d00ea02943a08541072e03345a6876a814b0a4c052897b1a0904261b0924d009a409412c8363206a405c00a81a5077e06c4128847b184204241f7819c821301d4026903516120fbc0e98366809b00541b0825904a20d8c80b872d206a04543568121027a10d4084804d0da20fbc2098406822b0d8412c9017002a0d8c39681430e8204520a1c143206a00541b1812b06c20964128823d249a405c03a8121027a081c16580a4840f10d4303828f0d51050e81a836104b2405c128801506c61cb42c58121027a10d408481cb07de4aa4203401586c649341b0825108e602741b1801506c209449268473202e04843039365098e26e412c81431612411409585430711050e80b8143062605549b240a5863a0ae4831889905ad00561b08251249a0d8c239888f059604ac11e901700ea008c39683a10ec640d41f7859f014a04841038015074608e418686d108060cea00ac361071e51ec00a800b06dd0c761638c451366258c56942078c0e1d8c2f38175061a1b44798831d07b6101c2b0811b2052) (ReplayFast.packedGroup 6 0x98630f83c483f741741ba4065838a0d84129836300b21cb4032833b202e0c640f092be80cb07141b1814f00ca000401180678e62019c3a841c580ca024469d892281271d240328684812301943a4868880570244049808f038a0c2200dc02b00360982032c1fb00ca0c5419c86790d6a1d242ab816b07820944157801d060a3f640a1877b09421212128c557041e30a415a8a5880cb01947ef80650e920942032c01500d601940fd8599078e33546fb863f286901961598001002a019218ac1fb02d61d2433f82cd84f225da159c2b3207207ea159c1fb003a0abe1578a5885331adc2ce905083f707ec0d281fb002a000414682958b2e035a146c015061a0eda13bc27908ca1cac3a28a9300fe17bc3214259802a0962133c4830be50966000812103d107ee0fd87491fbe094649f867e83f7005400081fb01ad093635b80ed0daa03140728443015215fa124c0150002007411e823a81c7038c36f411f85ba047c42b423b82422ed20fdc1fb0bc6082a112d017042b1574036859904f21d14549872b0c3a114413b86210e4d082e80b801d04ae093c13c874515261cac228820186264afa0ffc01d047a0c345da40af815e05341f6805e807b0faca04842b007907ee3a4867f002a1cac0fb859327a507de00081eb861a07a612c875083831b0c0e041d98b2a2a741f480e4838700043a841c19c160e9c82d41978e42245c11d413b8c021b3c1e2813b084e065a09dc59d0275069e131823122ed056e118826282af056c3928156827705140d1819b0276070a0d2c3352101068ea0492c705be00d20a2c1450ca1022e045837d0c59056e216869282af167421681691142067c0d181fa820700cc51c40a7814e3a2a031c5950d5e12d42a8877b0b5210ba014c4d926460bb439586af24ae30bc6e08029034a3fe40818062828f091c1754143896a53140a0402989b200a4262411f885a01c491b872503d1039e1b180e7111d041e67f8bfe80bb2ee450f401d86c201741bd801d15fd033613a8a5880bb01745b5801d86c2017400e820a814f0d64309401d86c20074000805d014e033207cc157077103361869356814f007402e800100ca33542d08698810f2ba431e8ae480d70004032c25126ad010630e86790ca6048c230401d86c20174491800126ae150c020801d00ba0194475804f072e412c2d0813100d60dec57c94bf15f501ae5b294bf16cd019600085930e560aac9ab873103fe4f4c07e837b16062c042898af88083007402e800100824d5c05380d700024d5c52c9265072e416c82585a10a8638bc27084e3059a1aec29980cd239e37742f582070566223c3b1901f00c901063a4888517460a5a00ec05d124601042c9801d00ba021c035837b00024d5c2a18b01110e4ecc1ee85070a1e1c9426d828f0399021e00093570a861cac3a2860104f223ac0278727072e136c82d904b0d76168407c865680d7000407e404180ba248c000805d26ae0074035837b014e00049ab8543073605ac52c926504ce0e5c82d904b0d76168471782cd0cfa401402083f903ae1a8c22381f50d5a2d5c5528a6080d7000402e935700d6029c04340f99fc203e2027c04f078d03f65b68adf0532108a06bc12126ad021e0438a6d0c5229da053c27914b20482043c0a7048e021c05cc79d0c25029e571862915d9021e09a8201171901ae000806b06f62532035c961129624ec1f193b6803b056c318925f246e379c1b3801d03d6069c07e84950b6a10cc0fb405d835e0d84035805d06fa2d0c000839d24ca18f4596405d80ba280c035c05d035e0d84035808700020df4582837d0e921a2425e816d0de20a54790408780d60df41b08d3b15ea00041b0806b06fa02e452b894d0486342c4b1849d160501ae02e89fb00ba06bc05c8361020e029c0008215010e1d2431e89fd141204a428186bb06423c5c5d2868913fe035c03581c7039a051a053c1af00ba2802043c05d13f606bc02e80b906c2041c043800126ae150c4e989c10c7a0854123887f276e184c1ee85f50e2a0d7c095811f02521aec05380f30a1e18cc51787631a19029e0538a23089a4da44b14087810e271c50881d91261041e69d805d13f6000402e80b906c2274c4e08929013621fca2f849d140d02e602e81af0e9202e41b0810701e30004171814301e20df40009357160a070458040f185c600041d280f114110706126891281e32814434886501e1050e0a1837d16922d1439881b78d8617dc3159292828727744988a11147e050c52140b980ba06bc3a481c10cc60d840db837d26ae02e42a5854904920a3466a85a1141251bc50241b786c21d2433181b713a6295c582833d15e9070602e81af0e920d8400081c106fa0892146c9c5053228b2124ca210532270a112c685138224a44fd8225071107060009357036e15240e08211873a0c520e0c9d914b64c7459741b7810e4a4c5a240b9810e4a4c51f837d1689017600080b917a224fc02e81af0172300c6088c0d0946244a02ec343035e02e402e9357180615241d58bec81730edc3a780b903270cd469c40f18d86244c839946f0e3e1bb205cc1c1017229fc49f824725262f4a05cc93f032606dc0e087490cfe03c405c8211151e11bc5454211848e0e249498978836f06bc1088bce82871b0c489877f040241cca3786ed0892050c0db4211835e))) (q (ReplayFast.packedGroup 6 0xedc05e92670a0102f6064805b0036023c1db8543017a0e74a36947b01fa0dbc13a800b0c46007205ec93f253e0b2c01d801d005212a405e86c71a3503f6a3d818d032a062a01dc03b02b5034e56a8ac907b22ada045d2670115032648f805a815f00bc00b406383de08342d580b6802f05241fd820d028a005c13a929f035a002202dc05b0036018c049ca5900d700541254063924602bc00d805b0002024c03581bf00c6032407e40638aae018c07f40c986f62c140e08b00815f248c00d805b02d600040668093003a08f41318bb50a86034a049c05b00d605ac2ab83c1037e083c064406b8036016c035808f811e07142f0827b14b1023e81c90350e8e013c00e85bf0125016e047873100b6286c0e1405b80b6005404783b706fe1712047d03500b5021e3a886170a860f74649405b80b602ba01cc1570071016e491808700b6023c085c72b024d023e0fb808700b6000433c887d011d021e491801b0216016c3a480870aba188c13a80950cfe040c11e812100b615741bd8b05030e09b4658839720e62c02090c20511322db2081c2c1058a02041a740958aba188c13a802f0b321cac04a861d01c225dc0b3947b018a048411882bb02ca063c10c8103204905962ae8171066504861ad827512ee1d141478311069e0afc0bb8332810f0c3400d8001024205940ce8001010d0596537863d14e5048618680010ea21cd4693410f84f21d142cc872b27ea324c7e9817b057e0d3c080810f01b60b0c23884690b9a1a5c67740e18e56136407092bf06b60732070c72b09b20384321410b9246016c08583f5000207ac086c14907f61d1413c867902462a3454986050981042e491805b0036000c186800103d2006c02d800103ce032a001c1490aba083c17282ef0c46027c392808123fa000c01c82df2379040e29a92c6819705243a2806704f20fb45498017082a01be147803880b7000402d80cb2092005400e823d00de079c00e40f18cf22eaa065c0af00b7006c02d855d0b26032c00a84e7029e06cc28740cb80b6006c055801d018f02ac2c9855d020e4a2c2878b0b09b60734118888e8157164c10781490b660bba02dd03500b607dc186800103ce006c00e8923011b166c0a4867904f20b140dd843a80cf09e43a281490e2e027c7e9810d02f608d4032c1fd057d016e00d800103ee07fc02d89230b361d1413c8067057e019404684fb015606240bc810b06dd02ae39592bf07e502360a49241031e042c65840678b36052402581bb039249040bb8fd280cb166c0a4809f021a345c1a7405b8002006c0ff859b02921d14395874904ba09e4059800911d625dc30083970716463409184db00b62cdc063402b85920d3c7f98d168037405c00d800106c60d84129802b0e5a019404680ab00ce08f406540ab8b2a4892046c01b0046000400d836306c2094c0158067047a1cc43a8801500df286c1bf81e30c2d019e81a801a80cb006c0119017003600541b1814f00020d841298067005704f402c872d06760784207401b811a06bc046926702ca0484032808d00de040c00d80010e9200ac045856301e21adc2ce80aa81e31d242b1808b07de12f47c28fb103c603c411340ab9a7e1d92015c20d00561cac71a81ef0292166c055908105ea0c0c189801918a6190a0b2c08d05e602348408103811a499c09080010206022c9ab41038206178c00e408f80da16643a2808e820702341798d39011901de39580770a1d03c61be816c8037006c09082110119006e09080010e62006c04587508037048400d9039078e33540e289430206007200dc72b011a006c0f7859b2362420200dc121011a0194037800100360c840788a0906fa2c12078c7310ea212a43618b508037000400d801d0e621adc22e83050ea200742a182d90c45006e3958121011a006c17f82fd03de46cc078401b811a42041db8121011a006c07885430c4608c494f40f180ca023403780f08243064c04640d784ea093c16040958b2a1d142ae806d011f1874484827b0c450236491808d04f22964146808f012902be09083b6812b0a34046800101ae08941058248811b248c057808d0aae05ac03283c1012a1ad448e83390e0a1c2c247867d0692499204ac0af011a05ac2ab83c1012a083c98880c983ae19f42dd80e4812b02bc046855705a2025435b85330e8e0004102821d038208a45b782dd0236215a04ac2ab0aae0b4400e94450472002c52c408d924602bc046809507ea096204ac0af00ca023419c84630002007411e823b015e019404683390d6a1c2c259870506a21b7a046c0af011a023e0008294811b248c05780c90d6e16540b2808f012a11b424f8205011a08720b2c0c90002059406b40a9896e02a419b857e82cb0594048c2570121059603280af0aba01b42ca84b104ea093c1628165030f0f74102877f0439059613684b90a1d032600e823d040a226410e403186720324127860f0e8e046c0b281bd0062137a016c285005a061a057c1f7015e40e403540af9246405c05741e7847a2ed2057c1f700d602bc0e2c5991bed02be00e824f08b21634049ccd5078e125c2a981c7288e079c52a800b1851024603f80ae80cb019404881c506c20cec80b80ce812307141b0823d06c6053c000809301223c9c06540918122024c0e28361047a0d8c0a7800106320984065c0cb26ad) (q (ReplayFast.packedGroup 6 0x1d1413c8a9301c206fc04682cf0e5600ac0a688eb12ee190ca3d81730626012c188834f204e0afa025c397082a01540d1402b811a1d1413c8a9301c206fc16783fb11d6012c1f6802b082a1964546404b837e1664087823d009502362af867a803b4d7c00e811080cf001c04540198b12006201cd29301722d6200cc0170036005400c803900c2026c033808c813716346fb84d90256302c04d8b0b0a862dcc22b897e813713642c6813f029a1cac67f81df07e616841e780c305c20fc43978f470719022e0458c1880c304fc0a6872b037e19e420a812300c100e600c801b002e005401c808d00a3033426b855301e60b44028408d98162dcc5fa8b0717b225fc54890cb0136091c1d382f081171234949408582660f74037cc190bee2c1c1fb8a9080731cac3a28279037e19e45498123175600e4032835b022a0b840108a8d1662059c42b40658e8a09e454982c500fe1054030d2bf151900e63a28279152619e439580150b1a16fc16282c100fe088c2ef4019802e006c00c8039000e19fc030806500cf1d1c08d81c680cb12f4031c5c1059e07947da4061829a00542c68df7004a041c1318b0b04ea05d41b78bf5250a302a012c58d1bee19fc003813f029a04ac00a810304ea01141ee8b0b03020b2406c834f004a07c40c881b90396105c24487c7183100e609f814d00721cac32184db09fe1d9414086b8803312f400b801b002a006411e8107184203cc09985c1059e0184003867f0c2e3ed471492930892312a030c13301e60b3c11e874504f223ac4bb839728f6012c3b1902501da015635d876e8097143409186591766022a00cc01b002a0064003804507ba03cc09982cf01820152022c06727662b5a00cc72b0e8a09e45498019024600ee162807f0c85006600d8017003216343a28279152600540df811b10ae0b2c4bb947b059e17043b1872b0cb200ec022872509f2012c00f828f01760c441a7805513de43a405f8fc3054901560468a7c80970c4c03f806500bd011631780ed1a2100ee1ee84fd0c2217d40b740198e8a09e4549872b00fa00e416788eb12ee046c3b286b910ae0b7c30086970032193c32c802a80731d1439584d9099e1ae430087268033143c00c817b057900ae1cb83dd0c221c343b6402589b2066200bc017034a005c14c8017004a093c12b83130292166c587823d0e56006c01580390b3600641ee801b0406074201cc4bd0cfe001c91282930dae00de0f28fb8805705242cd8257049e00641f983130e564afa012c3df002e40e42cd872b0036055c2e082cf004a14dc33f8007244a0a4c36b8fc0804b05242cd872b04f209dc15f83210eca0bdc18081c9071a07d41cb8ac4802f005401281ef0056005c0578084802f05240158025003609fc1d283870fe21e8c54a83df207206a44ab85c1059e005c0898163059a19fc0038f29008a3982015c02503de00ac02a8062805700940a4820d03de012c00d827f074a0e1c3f887a3152a0f7c81c81a909d606c41a080b72602007c010803705721704167893f0cfe001c7948e6106ba04e2012c061003600ac01c806f0cb2249c0a49039004a0b3c01d80b280df19644938c0a807708f40a483fb0cb2249c81c8abf0ad2105c01d8717013e048c2a180070d660cc201dc23d002a0f741e58bff151a08c48de81d0804b08f400a81330b7e00ec1ee83cb0e8a00940e840398056018432c89270036005481c80ad024200e416780b3017a302c064872500de0c4a064c149207249049fa854307ba176406480cb848e18542fb8c1881932bcc59a83a9297d02f681c810d019502ce32c8927180100ae0308659124e006c00a814920720324015823d017a0b3c55f80b3192e27c465940b3802a006c32c8927017a40e416781490b3602cc0c8856b16822eb464690cb072e0e9c1c682cb028d032681c80c901fd00ae0308659124e006c0ab81010e4a131c32c81492072166c3958015059e0024147831300fe0b24015832104461ab435186a5082e0b2c2b48147168104060a490390b3649046618b0f059e302c2a186590bb207d40dd81c9031202dc08082c882af40e44cf412180360484548406180c21cac13240ad829201fc1f680ac8243157c58786230e4a01ba060c5c1059e19fc79480bf848e2c1a046cacb153e030456e85db075a140a033d3b727662d62030c1492072166c00d808d00ce032407f855f00c22c3c33d83dd098e2de40c893b3157a02fc2b540ff95862b2c4518ab88193052493a855f1521023681c8015047a023405e82cf0c261c342fb808b183102f60a481070265023600a810700c1022e7a388ea80cf05242cd8015003602342a1850f07ba019c4dc80c880cf052493a801b07be40e42e08015059e019c045408da072005400d80bd137203fc167808d16962bcc59a85d90752432a046c9b9048e4a4c0468c1881ff26e400a814902660f74064d3b3276e02345ac40bd87be40e400a80bd0b820b3c0338b5f16964cfc58b4067a76e091c1ee8f2900ce19fa05ec14924ea04cc2af83dd276e022e5af8af3064e0794378401ba02e006a043c247276e15b405c405b8a4202e200ed3b71605006e02d802300b606bc05e801b00b6022c1db401b8036023c06480bd04ba007400083b70e9a12b41be8087138e15244e24087848e021c09580b881fb091c05c40bd80b6) (ReplayFast.packedGroup 6 0x86027855d0b2602040be81730bda17cc1b781f3096600ac2e5401d802a1964584808a803315742c987450081001658480150aba164c554850f09b6041c1f9807f058a196433c808a8007005c00d8003000a02442ae806d0c4601540668275049e2c2410a86d70526001c33f84111f463efc1628063155200840b981971d5a145c65440058036005c0018005161215742c980070cfe00740a6802506260064945402b826216d401340258066093c67f8919004100762ae85930a1e00661ee803a800b15742c9874504f218745498005003215742c98aa90a1e136c228841d07e500162c9855d0c3a001400cc14d00a5001619b83211612164c2ae861d04f22aa4287843b19620f7432c91cd000a0e5c9af818f178a07d41d74003802e006c00e8003004a2c242ae862304ea00640958015000e19fc081823d007100962ae8623019a025200ec01b002e0074584801500cd007600c814d027e105413c81bf0e8a2c2409580150aba1cac0128035006e00ac0b98fd3251604541ee81030cb2007201bc55d037e09e400c814d027e105401280350e8a164c3958037007a02040b98fd308c2195c36a8349053900f600a8279018e0afa01bc2790e8a0dbc6588173022a0afa01ac31f069d0096395831c803315749a393271552000c58480190c46025433f827502061584118947b15521c9412f902480332c242ae85930a1e0f7400a804b1552136c2ae85930a1e09e400a83f3020e01fc276818e8007000c055401780323f7c01a80190b12006c13f83a5070e1fd43c38017066a00dc49f80250dae0a4c003867f01ae188c0c0850502fe35fc7c58f05007e503201bc5891a8600da00bc035003609fc00c83a5070e1fbc83d87f11032005c01e8589127e1b5c14981c5088204ac2c4872b04fe001c33f80450aca0f547d1841b1f5a10a421281cd044209d42258f3b0a2a09ac1878f70805709e400a8f1d00560afa00bc0350032005c00d803d0b1204ac49f81c500c2011600a809a807b005c01a814d017600642c4801b04fe0e941c387f50f0e24fc13f84bd03ca001c33f8e1f01d235cc1ce817d02e6076a01ac0191fbe00f400c8589003609fc1d283870fea1e1c3f7907b0f4a1fc43bb8045066a01441fd809100ae001c33f86d70526035c7318f710c4600d4a0281631afe3ab40c181591e09015e2cc807d01220fec171827f0c321d1413c8a9301c2114401a85c1059e08841378e4120d63c22022c01b0032162401e801500ae166403e893f000e19fc36b829300be04cc1ee804480af00f400c801b00a3162401bc93f006d00f600c8fdf0032350c00c8589003600f42cc807d0d5e0fec13f83a5070e1fd43c387ef20f6005c00a893f000e19fc20880510b820b3c73080651e52015c6be807f056e002c0d38f6f1e7237141878f9f04e1015ea0280e91ede42ec71440518d5e166426c9257085a07c47fc8524807b00646a180190b1212f400d81e5007a24fc02880070cfe0b3c2e08fb4807b006c00a893f010900860e6827501a9006600c85e3004100960e28475011a136c01e402180ae008400c8017013e02b419c86b5004a073c4eb80e30e0d009600a801b13720ce40a6812b004a15341678c190d963072012c6b503e21a5405a821f0eaa0c2c24280250e1102b60468475027e05346ed84db0066030c084409f803600640108057013e162401bc6d7097a001c33f8293006d027e09f814d08ea086c174408d827e0734228851a80af0064010814d027e1054029c7450e560e141d940218032178c00c8021011a26e400d80531832256460e40538032008400b833900ae04cc02982dd072615c4a3d836923ee0612029c25700a5015e6298cff00ae05541e9807080af015c092408d86721ad43a282790cf22a4c1608f1d08a202041fd84be80c7093c13a837680bf170413e4055849e146a010c0190bc60084028801b0b1212f4003867f00760f74099806280774ecc60c40218032005c00d874504f206fc0468a9300760b3c010805500be02b4395864280bf023413c801b04ae01fc02f82c5057e1964180809f031e115407c409f8a86307411489bd178e4e2466c40558036023413c872b07ba33fc1b2823d00aa01fc10083f280ab005416282bf0cb20c849af8c4f160625f42818ce6804300ec00d808d002e1d1413c8a93037e0064358860101da1aec36a80550042027c056c4db08a20dda04fc2cf0a16150c3b48739133a325c9c48ba080431ac4010825700fe017c21b82bf05ea1aa202ac2790e8a06fc00c86b101da1b54300803b271601c201dc01b011a1d1413c8a9300321cac26c813307ba01541b2823d183a4d7c32c803a80ab163439592248057196411e932501722c0a012c23d0cb200e200cc02505da0062012c0190036005c01581c5002a009402a812b0b12026e0038039047a03045658add15720f6456b40558036005c00c80250056071400a809b0abe249c64986230cb20f749af861704ea005411e826900a9026e2e082cf000e19fc0228e6107ba324c2a18065252626dc669938917810196003823d06ba030453340258b12009202acb03048e034c56c4025805601540958015000e00e411e802480c3166423a86af0239015626c801524ea4fd42af83dd0097001c022402b8e5600540df802b0cf2048c030806507f64fd41e58a8c8057)))) (q (q (ReplayFast.packedGroup 6 0x9419c86b5161200c4054814300563f6436f802d1b7a126c09683d1294e1dea018cbd90c523062016c6b5161202a40a1802b07d21b7a00ec0051612003400380210006005400d8be7003a1adc054803900571adc2ca82dd246e222c1458027018a109c14d914e804300340028b090006005400d8021005605ac06685570a6649941e0802703ae16e4259820f0a7242a480285eb24fa126419680dc80572c1c5f3802b005a074c306827317ea150c4bd8044805b032c548402b960e2fd460c897b0992012a010c00d000a2c2400d8007007e307a00ec1d300590036002827911d625dc00e800d0d6a0ce433c84830e15003600e838511d60e5c3a282791526046c00281bf1612000c00a801b004200ac054824d018a00c458386b70b2a00e4006897f026a00ec1ee8c1f08ce105c347403b89ea013426381d88073307c1148c1c8057006c0028b09002a2c1c0028b090036000c0e983ef0e8a09e454988eb072e00841c289770056196401c8365047a0d74162804d00fe05cc20a8d13090100e630080712022260a018c20f028a137a010cc8318ba1ce43b586bb0d7e23cc640401d800a06fc5848003002a006c00e80390042074c0188b07295a0cac967835d007900c65938aad1902091c967401d91d60e5c00281bf1612000c00d8be7003a00c40208c1f17ea1ce4a5f92870eda300401d800c8083074ca568543007a04ac09a897f041e34a201ec4f5114e13244544031872e00c45fa8a910e7252fc43f876d1802307401dc5a103b900c60e9802a805b001c9d98b590057185c1ae863a804b2c245f340218cf209e40a084630da610e40b3820906de07cc14f401d802a2c245834019a08a1d041ce891508a5001600e8fdf003a499c00d827f003a0e941c387ef0f4a000c00a8021066a2e94018802d208a069406883bb0a8603940fa8019004a00144ba8beb19fa2bf2002c03b07ba00142ec85dd06da127c2c78425229d0096604801d004248c41cb90cb17e50066001801d0042006c13f83a5070e1fbc3d28031005a48c41cb93a70cb2005400c8441004a2f8402493b2804b31ec62d8c6d0e76432200cc003003a006c13f83a5070e1fbc3d28031005a41142a180250031008600d827f003a0e941c387ef0f4a000c00a8031007a01049d390450cb2150c02f802100aa00ac5f74021982e17dc0108b048083302c60c8c1f07b22fd201ec01517ce4e9c32c803d16422c7459283d9163100f65ee8be10bee00f41ec8bda807b276c55540318006007400d827f074a0e1c3f787a528ba00b64da8be718162fd4015d0cb252a13242d3873926fe147a002c22707c600142b783d917950096113802b17b9007600e8025037e00f44dc8003002a006c02086b506722dcc5838c0b183200b40e9803112fe04d4474809706160c1c11e8ed105ba256476a402d803600744dc8025037e306439b8c0b002a2c1c5b9800300820ce435a803d005a00c44bf8135058e08f468488e8805b17dc00a801b160e03345ec86290cb2185411e83590ab60b2475b8e8b00fe132c0168c00808300744dc8025037e00f4066816b0e8e14440018015003630642fb804103a60f841f28b0711ae236c6058a910e6e091c487835f1da20d541a98543023649943ba85e5037a0e5c3d3876d02ba173c7384041803600544dc806e807b000c00d801d13722f9a012c01d1372009201cc74504f203c200ec04120660072010c9db151d007601e801d0042000c00a805100ae014c01c805f980a2fac57e84c90e76012a029c0530cb60f6401a8b6480af11045f0804997b622d457b88b100910146028800317c9015644c83d919d1014e5b6804f17dd01465f98c0916e2013e2a28036808300f4020404b8bee029a024c65b0bee1cec3098049047e0d6474584d301390116264894119ed010600d8c1f000e2dcc01a8c18807f2dcc60c836b152100f6a2e827914b20096001801b136a2dcc605803717e9007600e802480771dfc01d84c917dd00ee278854517dd00e632d8c04806b1b0c01a40378e72169c612890a804b006c01280370efe306201bc00300362f9c0018015003600dca568b06806f06fc4da40258036307a010c00300420094113945d000a196c12a9297006e0f8c1698b60806f11bc5e4402b97922f6c2d3933e804b008400ec00328ba40cc00cc01d004a185c01585430031009600a877f004a00ac2a18be1295a2c02012c77f0c221c4c01b8be109ea0d7401240378c221c4c2788be0803b005460b93b30056150c00e403585aa41ca010c0030036074c1f784bd03ca008433f80071f01008600d800304f2008452c8562805719643ae8006804b1c445a24021897a0fbc0df867b03a626d40f28f7c803b2f94a568b0480330ff430a85f717c1005e30b9293000b2f4c1f18be08007005c0d780170006042c00b80030b261cac9e9801700060fd42ae8b090b26005400d800504ea007400c872309ba136c18981cd00fe01dc1648321160e2f644bf83a31521006600d801700060074002855d07ea164c00a8aa92516041c00c82b102fa0a442f6839516ea07b41c740199612005400c82c906420d1421c84b309ca0c6c583897f1522319412382f0803b001413c801c8033059c1e14005809e157400a8005004200949458019020e0b12012c55d0b2613642b0816702e2134200cc0190039) (q (ReplayFast.packedGroup 6 0x2648f8008802700f4008c00d003600ea004c00d0012006c01d803c801300240068003002234ec03440118006002400680111e221d14075401180060e7401c9267001a004400d8003001a23b494f82cb0cc600c401f866905460bac56e4011865e10cc1e280ea8013006c0068b070012000c00680250142008400d8011003a0a5c00f89050e8e499408d83970052246c2d2876d0e1e4d2c20b8419070206f400940298b22067c1c98da10fb9007e00680030036432c1cb838f045a06442d1891a803b0044012800d00060024010801b01f60b7492f9237033e0e5c48d94bf120a29644b3905d00661824058835680230094001800d0042002435a80a10036148c0088297264a08f4122835d13f23aec47481f90322025c1c7909906150046001800d01f60b74445801114b2259c82e801f005e047c3184011a46e0e5c482897b21910026001800d004a008400d801113ce299c1218af306460074004861305d617dc1658a1316b100460108025000600340508011003600a4476800900561ab4006800300364edc30985f50e2600dc4828a5924ca0e5c11b93090276074a01bc44f21961aec1cb86a30d4a08b401b403b86f22dca015c025000600340508011003600a481c8149120a169c39c859b276e021c3b683dd0a860e5c18b8cc28023006c001800d004a00a44768021264a0a5c35680a1264a0a5c07e93b70c2600ec09583dd0bea1c34389802b0266004435d86a30d4a00de20b82cb2696051c51d8323175900a64e7837914f90096010800d0006006c0128d3b13ce299c121891f003b299c5a5895b264a184c58185f50e2617dc5ac83c514261b3c20b82cb2696258c00e4025923e00840068003003634ec4768025253e0e7416583b50642051c01b402591da4a7c1ce82cb00720ed4267932506421ab41758ada8043006c010800d160d00860128029001a000c01e8245264a0a5c358923705ba0e5c0104029923e00a40208003001a006c01d824514150106001800d0052006c9f680250142178c1c081290a06159c35d8321052e0b6c35882dd0a5900ae2a9802a805300a400d800d004a000c9338d43007e091430993250e2626ec03d907d190100fe49b8a2700ea33f4519403d801a006c0018a0a8053009400180290172185c09583dd02660e7401cc1a10e8a1742014c00d0006006c1228a53253e350c1658dbb14a10096006801b00522d2c00189e714ce090c5af8325264a2c0c376833d0d762c5c3578025045e2bca012c00d0036000c01289e68053003400d800304ba23b40148038807702e4857843d06f204d449b4029805200ec00d800d041a0e9400188ed007a4c940d480b90c26185c09580470bea17ec2fe85f7007e010466c8ce71906054c277859d27ee057c04b8cc70a32517a020c32514921bc417889a71aba1e4404c82a8807f0e1c4388873144e1fc40978774807b003400d8a90807700a400d800d00064a7c16588ed006e02e442e8a49126e04d4513403781722ab409a89488053003400d800304ba00a45af89e714ce0c94121803b069600da01dc01b001a000c01489e716be00961d283830fde1fd4012907b0f0e299c12183250c2e1bc41758d2b26ea0aa2014c00d0036000c12e88ed005200e61a580a5006f1a2478940298036000c00688ed04ba4a7c1ce8037005207bc204833e806f3c443a286810dae0a4c7954029873a00c434081a10052079425e8f2080631d1430081370ba100ae02d8616803b2c5c0b48b40801b405c584801d0e82000c006802b0eb20d8c1b083190066052c09e812b206a1d042a1855902ea0dcc0fd8397022e00c467b8bea80633154a5f8c5e805b1d04817875902ea07ea015c7410eb200740068361063200cc1b1814b027a04ac3a0800302ea0dcc0fd8397022e15642a18023206a4124015802d252a25cc1b69388805b05449c489708057432c5b2402783f605d4341875a801b0074001800d004e34ec01d40278e821d642a19033003a009c015803f005a00dc56f402da06600fc3a087570cb209141bc90cb264a0e5c91b8b6e8057003469d801c804f1d0400687590a8640cc00e8003004e40cc0018d21072e432c4ff400da066162400e8003001a006401d802b005a00c401c803d1a4900e601c803f95f20de45b240398e821ca426480370e72169c56f907d168e25745b7860105ba01c492f936516f633240cd84e8805b00ac57b837916c500ae001802b004e15144ff402b800627f2012c6690e6e06da00ec01d0e821d643a0806b0231008611b8612803b008400e802b206640bc3a087570cb21d642a18003007e00e40168024807f009c500402b80061d04819802b0eb100f61bc8710805700ac01dca0100732da41bc8afc8057150c013802b0cd200c6582837916e100ae015802d86f200dc57c402b96e229a4192932505d61bc430982cb176217d43768b6100f22dba013c9e9006e27fa012d29316d90076001801c80430084229401d803a1332010c003208a05e4012839d205e0082012c003073a085c1a683b480431d0439480a306dd0076121824514ad00369d380030d05001635780db084e12bc2924003a02e00140d78005000600540068021003a1ad419c80270cb200942ab82d104a20abc103901f0615009e35a870b0e0a12cc25d8027246e1b7a012c01b000600140068021003a) (ReplayFast.packedGroup 5 0x13c5b54003a02e0024008800306c2033c19d400380120044006872d0036001400b83630632053c1b0823d00060984093801c8007000c00680090022001400b801b06c6053c1b0823d002641241b1813d02960c64019811706c21d143968595111e400430f82f923e5005e00287450022002400680030036007c2488161002e0d8c035828712ee0dc4118817102ce05d424183990be500760e98615068e17e4195401782c2124411e90490e8a1cb481a836300d60a1c0d5801312ee05d40b38171204e21d406285f08027074c0348616800b0024008800d0006007c11e8363029e00141568016800b003400d80090006007c00280130dae0a4c34086631416008400593031afe0a8400e40218dae0a4c79d80f5051235fc7fb801c80270d8c18c90490051001600f823d002600248248011001a1cb4001801b092200940a5814f01be08cc0028021024e005a002d41f02c2124411e80050d5a03dc093822b095601ca002c663005e165400286dd258d00be30b86130bee50ba00bc0eb002d00863318681014a0d2c00e401180121cb4008836306c2096c129802103c20c6495f833a80430024008836104a6096c11e836302560084006872d0006006c018874520920c6409e814f04c2180c08b8083005e170416793250cb20a9c151888f23b210044c1800b1ac900c6004836302560034001801b0062053c041865f1f9a334c94a8c7c806300240088361047a0d8c095800d0036412418c814f00524c9401740298c0e00a2017cc8119524a5466b40118012024c00480110cb20084006872d0006006c0178745003e0584248803106c606ac03582870256052c80485610bbe409c04181730aea088c1094031a06a0022017c0030022003407540118012024c001801f092208f40068013003600248248021264a00441b18287025608c48138a1303221222010c009004200ae396809306c60c6409e814b06c21384207833a8043003400180690012412400680090e5a000c010836306c2096c12980110e8a04f418c814f022e1054073888f01de10148ec82fb05f249842cf846922762222008c00906c208f41b1812b001a006c0a78010805315cc084401d8dae0072010c00d0012004c39680030036029400f823d092205840108745004a04ac02c814f283e105499281ab20120e4c66481910aea12243da86ab0d761bb40a9839e804b0d8c0044021803e08f4009801b001a002430985f7178226dc6698ce515ae07e45dd401f86c2002200ec2931ee1004e01180088023184c38985f718fa075427940098036003446e800d00362c1c00981af001a006c5838003001a002400d80111415))) (q (q (ReplayFast.packedGroup 4 0xc00f801b05ad007e5158a3d252a287a00ec363000900660028009000e005400183630256053c008801900370dfc5cc8bb91715006600280150cc6000c66e8bbd006a338200bcf6b054235e2009c37f0c890046515805d1499003e53a89c906fe2b4a006d035000900260028009002a0d8c0168360801300143a0801506c6009c1b0400780460016002800300220034001800500320022002c005000e000c9338240800f000c6099033000b000c00289b908b63f7c002c007002e0012003c0031822000c5f680031806169c00180070026003c5ef85450bad004e2518bd0801f000c2c4845b0006304400280070b1224fc19a8003001e150c606801b02621684a37400f8cfe12f40018d4300261b5c007401b85ce51ba00bc003002d001e0018005000e005e29d8b0908b5001e0018c110006001400381a508b6000c5f680031806517400183d91819001e001800708b616240018c0317da2f7ca1b9294800f000c00c8017127e001c4da93571825005e0028019127e000c19a867f01ae188c009cc130a86001c42c8750800b000c0098241035e0012009c00516120032008c5bd1405001600280031805001600180050e620004a0a8bdf011e18f45f64005800a00360018c128013280c2948b6a800b40cc00180190b12300c0018bdf17da) (ReplayFast.packedGroup 3 0x2c00783290d1201a400b85d51825003e0a7812b0006150c5d784c709e62f7a006c001003a1d143ac8003161205d43138397008500260018005002a00740a7812b00120044003834b00021a24035800d12ed002600e80010e8a003c0048976801f01ac0024001800a4124000400d82e6084a004c1750eb1000600280150006001c0048019001a003c1b183190256007c00880210002004c9ab4021820a327c0968cbb0b5a0ab40148c451fb6337a007c00d000a002400380150006007409580110036000c00280150012003400e812b00220064003801f001e26cc5de8323004208f414182ad188900861b08004803f)) (q (ReplayFast.packedGroup 2 0x7c0da8003006609ec044897706e205d40b882668007000c0028015000e0004004902f029e41240958011003e037c1b0849100360082004c005003a04f4000814b082a1d1400a872d00120c64006800b0d122d4a005c005002a00740a780070256003400f8003002204f40a5800100120c64019811706c2) (ReplayFast.packedGroup 1 0x202e00040158004800300240008005002a001c8178745003a04ac0a5813d029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41819 : (runProg 6 (evenMask 217) (s41819,get4 s41819 0) p41819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h91 h93 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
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
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R (R Z5131 u36 36) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1789 u36 36),(R (R Z5685 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),Z6986,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u76 Z184 76),Z4248,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z971,(R (R Z5248 u36 36) u100 100),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5784,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2714 u114 114),Z7244,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u71 Z363 71),Z4634,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R (R Z5358 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z2923,Z7486,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z587 76),(R Z5006 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5604,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R Z2342 u125 125),Z6884,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5152,Z811,Z811⟩,⟨Z1897,(R Z5711 u114 114),Z1897,Z1897⟩,⟨Z2621,Z7030,Z2621,Z2621⟩⟩,⟨⟨Z270,(R Z4447 u114 114),Z270,Z270⟩,⟨(R u28 Z987 28),Z5268,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨Z2764,Z7283,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),Z4714,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨(R u121 Z2955 121),Z7559,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,Z5032,Z638,Z638⟩,⟨(R u91 Z1585 91),Z5623,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,Z6901,Z2401,Z2401⟩,⟨Z3390,Z7831,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,Z5174,Z875,Z875⟩,⟨Z1924,(R Z5738 u114 114),Z1924,Z1924⟩,⟨Z2651,Z7104,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4487 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1018 u92 92),Z5289,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2079 u100 100),Z5830,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2829,Z7373,Z2829,Z2829⟩⟩,⟨⟨Z473,Z4927,Z473,Z473⟩,⟨Z1225,Z5395,Z1225,Z1225⟩,⟨Z2241,Z6702,Z2241,Z2241⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7639,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z689,(R (R Z5061 u36 36) u100 100),Z689,Z689⟩,⟨(R u1 Z1666 1),Z5645,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),Z6927,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3473,Z7852,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,⟨(R Z914 u114 114),Z5203,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1962,(R Z5762 u114 114),Z1962,Z1962⟩,⟨Z2671,Z7170,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),Z4554,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1072 u87 87),Z5341,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2123 121),(R Z5860 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7442,Z2878,Z2878⟩⟩,⟨⟨(R Z519 u27 27),Z4981,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R Z5587 u36 36) u100 100),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u76 Z2287 76),Z6833,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3205 126),Z7718,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z733 71),Z5083,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R (R Z5667 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2484,Z6954,Z2484,Z2484⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z791 76),(R (R Z5135 u36 36) u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1805,(R (R Z5690 u36 36) u100 100),Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z6991,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4274,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),Z5792,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7266,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z367 71),Z4658,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),Z5363,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z6102,Z2185,Z2185⟩,⟨(R Z2929 u128 128),Z7498,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5012,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5610,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7815,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z5158,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5717,Z1902,Z1902⟩,⟨(R Z2634 u179 179),Z7034,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z289,Z4455,Z289,Z289⟩,⟨(R Z993 u148 148),Z5273,(R Z993 u148 148),(R Z993 u148 148)⟩,⟨(R Z2053 u36 36),Z5812,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2770 u125 125),Z7288,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4909 u36 36) u100 100),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1200,Z5382,Z1200,Z1200⟩,⟨Z2223,Z6334,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7564,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,Z5039,Z652,Z652⟩,⟨(R u28 Z1612 28),Z5628,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2408,Z6909,Z2408,Z2408⟩,⟨Z3425,Z7838,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z5179 u114 114),Z884,Z884⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨Z2658,Z7119,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4494 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1022 u92 92),Z5294,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2086 57),(R Z5838 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2838,Z7382,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z479 76),Z4935,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1229 u87 87),Z5400,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨Z3071,Z7683,Z3071,Z3071⟩⟩,⟨⟨(R Z704 u94 94),(R Z5067 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5653 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6931,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4143 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R (R Z5235 u36 36) u100 100),Z924,Z924⟩,⟨Z1972,(R Z5768 u114 114),Z1972,Z1972⟩,⟨Z2679,Z7195,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z335 7),Z4573,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5345,Z1088,Z1088⟩,⟨Z2131,Z5954,Z2131,Z2131⟩,⟨Z2897,Z7464,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z526 76),Z4986,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u91 Z1385 91),(R (R Z5591 u36 36) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6857,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7727,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5115 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R (R Z5672 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2498,Z6959,Z2498,Z2498⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,Z5141,Z798,Z798⟩,⟨(R Z1815 u100 100),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7018,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z5256 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z5797,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7271,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z386,(R Z4679 u114 114),Z386,Z386⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R u57 Z2941 57),Z7516,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,Z5017,Z599,Z599⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5614,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7822,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5162,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,Z5723,Z1909,Z1909⟩,⟨Z2642,Z7079,Z2642,Z2642⟩⟩,⟨⟨Z293,(R (R Z4473 u36 36) u100 100),Z293,Z293⟩,⟨Z1002,Z5278,Z1002,Z1002⟩,⟨Z2059,Z5819,Z2059,Z2059⟩,⟨(R u126 Z2807 126),Z7308,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z457,Z4914,Z457,Z457⟩,⟨Z1207,Z5386,Z1207,Z1207⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7586,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5044 u114 114),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z5633,Z1640,Z1640⟩,⟨Z2423,Z6915,Z2423,Z2423⟩,⟨Z3443,Z7844,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z892,Z5188,Z892,Z892⟩,⟨Z1951,Z5750,Z1951,Z1951⟩,⟨Z2662,Z7127,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4501 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1044 u29 29),(R Z5300 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),Z5844,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2854,Z7417,Z2854,Z2854⟩⟩,⟨⟨Z484,Z4942,Z484,Z484⟩,⟨(R Z1233 u87 87),(R Z5405 u114 114),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2271,Z6767,Z2271,Z2271⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7705,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z713 7),Z5075,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6940,Z2461,Z2461⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4181,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u27 27),Z5239,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1976,(R Z5774 u114 114),Z1976,Z1976⟩,⟨(R Z2690 u36 36),Z7210,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5349,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6022,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7470,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4992 u36 36) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R Z5595 u36 36) u100 100),(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,⟨Z2325,Z6874,Z2325,Z2325⟩,⟨Z3317,Z7732,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z5119,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R (R Z5676 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2505 u128 128),Z6976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z802 76),Z5148,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1879,(R (R Z5700 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2613,Z7026,Z2613,Z2613⟩⟩,⟨⟨Z265,(R (R Z4423 u36 36) u100 100),Z265,Z265⟩,⟨Z983,Z5263,Z983,Z983⟩,⟨(R u71 Z2022 71),(R Z5802 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2755,Z7275,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z398 1),(R Z4688 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5373,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6158,Z2200,Z2200⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7543,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z629,(R Z5023 u114 114),Z629,Z629⟩,⟨(R u63 Z1563 63),(R Z5619 u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2391 126),Z6897,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5168,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5730,Z1920,Z1920⟩,⟨Z2646,Z7090,Z2646,Z2646⟩⟩,⟨⟨Z297,(R (R Z4478 u36 36) u100 100),Z297,Z297⟩,⟨Z1009,Z5283,Z1009,Z1009⟩,⟨Z2072,(R Z5825 u114 114),Z2072,Z2072⟩,⟨(R Z2821 u114 114),Z7336,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z466 u12 12),Z4921,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1221,(R Z5391 u114 114),Z1221,Z1221⟩,⟨Z2237,Z6674,Z2237,Z2237⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7630,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z679,Z5051,Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5639 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2432,Z6920,Z2432,Z2432⟩,⟨Z3469,Z7848,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,Z5198,Z904,Z904⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨Z2666,Z7158,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4506 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1054 93),Z5307,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),Z5850,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2874 u87 87),Z7435,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4948,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1290 28),Z5410,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2278 76),Z6814,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7713,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z5079,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5661 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6945,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3519⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4215,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z952 91),Z5243,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u7 Z1986 7),Z5779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2699,Z7239,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z343 7),Z4602,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R (R Z5354 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2163,Z6046,Z2163,Z2163⟩,⟨Z2911,Z7481,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4997 u36 36) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1405 28),Z5600,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2332,Z6879,Z2332,Z2332⟩,⟨Z3322,Z7794,Z3322,Z3322⟩⟩,⟨⟨Z774,Z5125,Z774,Z774⟩,⟨Z1765,(R (R (R Z5681 u36 36) u100 100) u114 114),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z6980,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1790 u36 36),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6987,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4266 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z972 28),(R (R Z5249 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1995 7),Z5786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7246,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z364 71),Z4635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),(R (R Z5359 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6090,Z2173,Z2173⟩,⟨(R Z2925 u128 128),Z7487,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z5007,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z5606,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R Z2344 u125 125),Z6885,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5153,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,Z5712,Z1898,Z1898⟩,⟨Z2623,Z7031,Z2623,Z2623⟩⟩,⟨⟨Z284,(R Z4448 u114 114),Z284,Z284⟩,⟨(R u28 Z988 28),Z5270,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2044,Z5808,Z2044,Z2044⟩,⟨(R Z2766 u125 125),Z7284,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4904,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,Z5378,Z1193,Z1193⟩,⟨Z2217,Z6306,Z2217,Z2217⟩,⟨(R u121 Z2956 121),Z7561,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z641 93),Z5034,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5625,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2402,Z6902,Z2402,Z2402⟩,⟨Z3413,Z7832,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,Z5175,Z877,Z877⟩,⟨Z1925,(R Z5739 u114 114),Z1925,Z1925⟩,⟨Z2652,Z7107,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4488 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1019,Z5290,Z1019,Z1019⟩,⟨(R Z2081 u100 100),Z5832,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2830 63),Z7376,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z476,(R Z4931 u114 114),Z476,Z476⟩,⟨Z1226,(R Z5397 u114 114),Z1226,Z1226⟩,⟨Z2242,Z6710,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z7672,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z701 u94 94),Z5063,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),Z5647,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z6928,Z2449,Z2449⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u114 114),Z5204,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1963,Z5763,Z1963,Z1963⟩,⟨Z2673,Z7172,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5342,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z5864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2884,Z7443,Z2884,Z2884⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4983,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R Z5588 u36 36) u100 100),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R Z2289 u100 100),Z6835,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3207 126),Z7719,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z736 71),Z5084,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R (R Z5668 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2485,Z6956,Z2485,Z2485⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),(R (R Z5136 u36 36) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1808,(R (R Z5691 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2556 u114 114),Z7003,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4286,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R (R Z5253 u36 36) u100 100),Z976,Z976⟩,⟨(R u71 Z2010 71),Z5793,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z7267,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z4659,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5365,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6110,Z2186,Z2186⟩,⟨(R Z2930 u128 128),Z7504,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5014,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u93 Z1487 93),(R Z5611 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2377 126),Z6889,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z7817,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5159 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1903,Z5718,Z1903,Z1903⟩,⟨(R Z2635 u179 179),Z7052,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z290,Z4457,Z290,Z290⟩,⟨Z997,Z5274,Z997,Z997⟩,⟨Z2054,Z5814,Z2054,Z2054⟩,⟨(R Z2771 u125 125),Z7289,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z440,Z4910,Z440,Z440⟩,⟨Z1203,Z5383,Z1203,Z1203⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7566,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1614,Z5629,Z1614,Z1614⟩,⟨(R u63 Z2411 63),Z6910,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,Z7839,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z885,(R Z5180 u114 114),Z885,Z885⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5745,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2659,Z7121,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4495 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5839 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2840 63),Z7387,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z480 76),Z4939,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1230 u87 87),Z5401,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2254,Z6723,Z2254,Z2254⟩,⟨(R u28 Z3080 28),Z7684,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z705,Z5068,Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5654 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u127 127),Z6934,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4167 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u27 27),Z5236,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1973,Z5770,Z1973,Z1973⟩,⟨Z2681,Z7197,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),Z4574,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5346 u114 114),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7465,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z4987,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R u91 Z1386 91),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6858,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7728,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z745 71),Z5116,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R (R Z5673 u36 36) u100 100),Z1743,Z1743⟩,⟨(R Z2501 u128 128),Z6965,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,Z5144,Z799,Z799⟩,⟨(R Z1816 u100 100),(R (R (R Z5696 u36 36) u100 100) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7021,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4298,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,Z5259,Z980,Z980⟩,⟨(R u71 Z2018 71),Z5798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7272,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,(R Z4682 u114 114),Z387,Z387⟩,⟨(R u7 Z1139 7),Z5369,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6138,Z2194,Z2194⟩,⟨(R u57 Z2945 57),Z7520,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z620 u29 29),Z5018,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5615,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z6894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z7823,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5163,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨Z2643,Z7080,Z2643,Z2643⟩⟩,⟨⟨Z294,(R (R Z4474 u36 36) u100 100),Z294,Z294⟩,⟨Z1003,(R Z5279 u114 114),Z1003,Z1003⟩,⟨Z2064,Z5821,Z2064,Z2064⟩,⟨(R u126 Z2812 126),Z7314,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z458,(R Z4915 u114 114),Z458,Z458⟩,⟨Z1208,Z5387,Z1208,Z1208⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7599,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5045 u114 114),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5634,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2428,Z6916,Z2428,Z2428⟩,⟨Z3445,Z7845,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3927 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,Z5190,Z895,Z895⟩,⟨Z1952,Z5753,Z1952,Z1952⟩,⟨Z2663,Z7149,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4502 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R Z5301 u114 114),Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z5845,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2857,Z7423,Z2857,Z2857⟩⟩,⟨⟨Z485,Z4944,Z485,Z485⟩,⟨(R u57 Z1244 57),(R Z5406 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2272 76),Z6800,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3105,Z7708,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5076 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5658 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6942,Z2463,Z2463⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z4183,Z141,Z141⟩,⟨(R Z943 u27 27),Z5240,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,(R Z5775 u114 114),Z1977,Z1977⟩,⟨(R Z2691 u36 36),Z7213,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4590,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6030,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z2905,Z7473,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4993 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R Z5596 u36 36) u100 100),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨Z2326,Z6876,Z2326,Z2326⟩,⟨Z3318,Z7777,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z5120,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5677 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2506 u128 128),Z6977,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z803 76),Z5149,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1885,(R (R Z5702 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2616,Z7027,Z2616,Z2616⟩⟩,⟨⟨Z267,Z4432,Z267,Z267⟩,⟨(R u28 Z984 28),Z5264,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2023 71),(R Z5803 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2757,Z7277,Z2757,Z2757⟩⟩,⟨⟨(R Z410 u137 137),Z4694,(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z6166,Z2206,Z2206⟩,⟨(R u121 Z2949 121),Z7545,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u93 Z631 93),Z5025,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5620,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u126 Z2393 126),Z6898,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7828,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z859 u89 89),Z5170,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1921,Z5733,Z1921,Z1921⟩,⟨Z2647,Z7092,Z2647,Z2647⟩⟩,⟨⟨Z298,(R (R Z4480 u36 36) u100 100),Z298,Z298⟩,⟨Z1012,(R Z5286 u114 114),Z1012,Z1012⟩,⟨Z2076,(R Z5826 u114 114),Z2076,Z2076⟩,⟨Z2825,Z7337,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),Z4924,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1222,Z5392,Z1222,Z1222⟩,⟨Z2238,Z6682,Z2238,Z2238⟩,⟨(R u57 Z3032 57),Z7632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z5052,Z680,Z680⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5640 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2434,Z6921,Z2434,Z2434⟩,⟨Z3470,Z7849,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5199,Z907,Z907⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨Z2667,Z7164,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4507 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5308,Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R Z5854 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7436,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4950,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1291 28),Z5412,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2280,Z6816,Z2280,Z2280⟩,⟨(R Z3121 u92 92),Z7714,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z722 7),Z5080,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5663 u36 36) u100 100),Z1706,Z1706⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6947,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4227,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u91 Z958 91),Z5244,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z5780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2701,Z7240,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z344 7),Z4606,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1109,(R (R Z5355 u36 36) u100 100),Z1109,Z1109⟩,⟨Z2164,Z6058,Z2164,Z2164⟩,⟨Z2914,Z7482,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4998 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1407 28),Z5601,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2334,Z6880,Z2334,Z2334⟩,⟨Z3325,Z7802,Z3325,Z3325⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5127 u36 36) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,(R (R Z5682 u36 36) u100 100),Z1779,Z1779⟩,⟨(R u57 Z2515 57),Z6981,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R (R Z5133 u36 36) u100 100),Z788,Z788⟩,⟨Z1791,(R (R Z5688 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6988,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,(R (R Z4267 u36 36) u100 100),Z194,Z194⟩,⟨Z973,(R (R Z5250 u36 36) u100 100),Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z5790 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7247,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),(R (R Z5360 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6094,Z2177,Z2177⟩,⟨(R Z2926 u128 128),Z7488,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5008,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z5608,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R Z2345 u125 125),Z6886,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,Z7813,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z5154,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,Z5713,Z1899,Z1899⟩,⟨Z2630,Z7032,Z2630,Z2630⟩⟩,⟨⟨Z286,Z4453,Z286,Z286⟩,⟨Z989,(R Z5271 u114 114),Z989,Z989⟩,⟨Z2050,Z5809,Z2050,Z2050⟩,⟨(R Z2767 u125 125),Z7285,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4905,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,Z5379,Z1195,Z1195⟩,⟨Z2220,Z6318,Z2220,Z2220⟩,⟨(R u121 Z2961 121),Z7562,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z5036 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,(R Z5626 u114 114),Z1606,Z1606⟩,⟨(R u63 Z2404 63),Z6905,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,Z5176,Z879,Z879⟩,⟨Z1928,(R Z5741 u114 114),Z1928,Z1928⟩,⟨Z2655,Z7112,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1020 u92 92),(R Z5292 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2082 u100 100),Z5833,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z2834 63),Z7377,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4932,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1227,Z5398,Z1227,Z1227⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7673,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z702 u94 94),Z5064,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),Z5648,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u127 127),Z6929,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4141 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z916 u114 114),Z5205,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1966,Z5764,Z1966,Z1966⟩,⟨Z2675,Z7191,Z2675,Z2675⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4566 u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1077,Z5343,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z7461,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z523 76),Z4984,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5589 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2295,Z6836,Z2295,Z2295⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7723,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z5085,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R (R Z5669 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2487,Z6957,Z2487,Z2487⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),Z5139,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1813 u100 100),(R (R (R Z5693 u36 36) u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2563,Z7016,Z2563,Z2563⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4289 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,(R (R Z5254 u36 36) u100 100),Z977,Z977⟩,⟨(R u71 Z2012 71),Z5794,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2735,Z7269,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),Z4666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5015 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5612,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7818,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),Z5160,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1905,(R Z5719 u114 114),Z1905,Z1905⟩,⟨(R Z2637 u179 179),Z7074,(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨Z291,(R (R Z4469 u36 36) u100 100),Z291,Z291⟩,⟨Z999,Z5275,Z999,Z999⟩,⟨(R Z2055 u36 36),(R Z5817 u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2800 126),Z7292,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z447,Z4911,Z447,Z447⟩,⟨Z1205,(R Z5384 u114 114),Z1205,Z1205⟩,⟨Z2226,Z6342,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7582,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z657,(R Z5042 u114 114),Z657,Z657⟩,⟨(R u28 Z1623 28),Z5630,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2413 63),Z6911,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,Z7842,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,(R Z5181 u114 114),Z887,Z887⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5747,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2660,Z7124,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4499 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,(R Z5298 u114 114),Z1027,Z1027⟩,⟨(R u57 Z2091 57),(R Z5840 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2848,Z7388,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4940 u36 36) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1231 u87 87),(R Z5403 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6725,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u28 Z3081 28),Z7700,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z707 7),Z5069,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5655 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6935,Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4177,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z5237,Z940,Z940⟩,⟨Z1974,Z5771,Z1974,Z1974⟩,⟨Z2684,Z7198,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z337 7),Z4575,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7467,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u91 Z535 91),Z4989,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R (R Z5593 u36 36) u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6869,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7729,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z746 71),Z5117,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1756,Z1756⟩,⟨(R Z2503 u128 128),Z6971,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,Z5145,Z800,Z800⟩,⟨Z1817,(R (R Z5698 u36 36) u100 100),Z1817,Z1817⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7024,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z981 28),Z5261,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z5799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7273,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4683 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5370,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6142,Z2196,Z2196⟩,⟨(R u57 Z2946 57),Z7539,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z625 u29 29),Z5019,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5617,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2388 126),Z6895,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z7824,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5166 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z5728,Z1914,Z1914⟩,⟨Z2644,Z7087,Z2644,Z2644⟩⟩,⟨⟨Z295,(R (R Z4475 u36 36) u100 100),Z295,Z295⟩,⟨Z1006,Z5280,Z1006,Z1006⟩,⟨Z2070,(R Z5823 u114 114),Z2070,Z2070⟩,⟨(R u126 Z2813 126),Z7326,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z459,Z4917,Z459,Z459⟩,⟨Z1219,Z5388,Z1219,Z1219⟩,⟨Z2234,Z6526,Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z7627,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5047,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5636,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2429,Z6918,Z2429,Z2429⟩,⟨Z3446,Z7846,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,Z5195,Z901,Z901⟩,⟨Z1954,Z5754,Z1954,Z1954⟩,⟨Z2664,Z7153,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4503 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1047 u29 29),Z5303,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2099 57),Z5847,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,Z7428,Z2863,Z2863⟩⟩,⟨⟨Z491,(R Z4946 u114 114),Z491,Z491⟩,⟨(R u57 Z1245 57),Z5408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2274,Z6807,Z2274,Z2274⟩,⟨(R Z3118 u128 128),Z7710,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z5077,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5659 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6943,Z2472,Z2472⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4203,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u91 Z945 91),(R Z5241 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u7 Z1981 7),(R Z5776 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2692 u36 36),Z7227,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,(R (R Z5352 u36 36) u100 100),Z1105,Z1105⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6038,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z2908,Z7479,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4995 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z5598,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨Z2328,Z6877,Z2328,Z2328⟩,⟨Z3319,Z7778,Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z5121 u114 114),Z758,Z758⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5678 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2507,Z6978,Z2507,Z2507⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z5150,Z804,Z804⟩,⟨Z1893,(R (R Z5703 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2619,Z7028,Z2619,Z2619⟩⟩,⟨⟨Z268,Z4441,Z268,Z268⟩,⟨(R u28 Z985 28),Z5265,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2024,(R Z5804 u114 114),Z2024,Z2024⟩,⟨Z2758,Z7278,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨(R u121 Z2951 121),Z7553,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,Z5027,Z632,Z632⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5621,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u126 Z2394 126),Z6899,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z7829,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5172 u114 114),Z864,Z864⟩,⟨Z1922,Z5734,Z1922,Z1922⟩,⟨Z2648,Z7093,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4485 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1015,Z5287,Z1015,Z1015⟩,⟨(R Z2077 u100 100),Z5828,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2826,Z7346,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4925 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1223,Z5393,Z1223,Z1223⟩,⟨Z2239,Z6690,Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z7634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z682,Z5054,Z682,Z682⟩,⟨Z1659,(R Z5641 u114 114),Z1659,Z1659⟩,⟨Z2438,Z6925,Z2438,Z2438⟩,⟨Z3471,Z7850,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4098 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z912 u114 114),Z5201,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1959,Z5759,Z1959,Z1959⟩,⟨Z2668,Z7165,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4508 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1058 93),Z5310,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),(R Z5855 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7437,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4979 u36 36) u100 100),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 Z1302 28),Z5413,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2281 76),Z6823,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7715,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z5081,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5665 u36 36) u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6950,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4231 u114 114),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z966 u87 87),Z5245,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1990 7),Z5781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2710,Z7241,Z2710,Z2710⟩⟩,⟨⟨(R u71 Z361 71),Z4614,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5356 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2167,Z6066,Z2167,Z2167⟩,⟨Z2917,Z7484,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4999 u36 36) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1409 28),(R Z5602 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2336,Z6881,Z2336,Z2336⟩,⟨Z3326,Z7808,Z3326,Z3326⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5128 u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u36 36),(R (R Z5683 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2516 57),Z6983,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R (R Z5134 u36 36) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1803,(R (R Z5689 u36 36) u100 100),Z1803,Z1803⟩,⟨(R u121 Z2550 121),Z6990,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4268 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R (R Z5251 u36 36) u100 100),Z974,Z974⟩,⟨(R u7 Z1997 7),Z5791,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2717 u100 100),Z7265,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4651 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),(R (R Z5361 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z6098,Z2183,Z2183⟩,⟨(R Z2928 u128 128),Z7495,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z5010,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5609,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R Z2346 u125 125),Z6887,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7814,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),Z5155,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1900,Z5715,Z1900,Z1900⟩,⟨Z2632,Z7033,Z2632,Z2632⟩⟩,⟨⟨Z288,Z4454,Z288,Z288⟩,⟨(R u28 Z990 28),Z5272,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2052 u36 36),Z5811,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2769 u125 125),Z7286,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4908,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,Z5380,Z1197,Z1197⟩,⟨Z2222,Z6330,Z2222,Z2222⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7563,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨Z647,Z5038,Z647,Z647⟩,⟨(R u28 Z1611 28),Z5627,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2407 63),Z6906,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,Z7837,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R Z5178 u114 114),Z882,Z882⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨Z2657,Z7117,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1021 u92 92),Z5293,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨(R u63 Z2836 63),Z7378,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z478 76),Z4933,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1228,Z5399,Z1228,Z1228⟩,⟨Z2245,Z6715,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7675,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R Z703 u94 94),Z5066,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),Z5650,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2451 u127 127),Z6930,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4142 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5206,Z917,Z917⟩,⟨Z1971,Z5766,Z1971,Z1971⟩,⟨Z2677,Z7194,Z2677,Z2677⟩⟩,⟨⟨Z334,(R Z4567 u114 114),Z334,Z334⟩,⟨Z1082,Z5344,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,Z7463,Z2888,Z2888⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4985 u114 114),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1384 91),(R (R Z5590 u36 36) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z6837,Z2310,Z2310⟩,⟨(R u63 Z3231 63),Z7725,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z740 71),Z5086,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),(R (R Z5670 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2491,Z6958,Z2491,Z2491⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z797 76),Z5140,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1814 u100 100),(R (R (R Z5694 u36 36) u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2576,Z7017,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4290 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5255 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),(R Z5796 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7270,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),Z4667,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R Z5367 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6126,Z2188,Z2188⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5016,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5613,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z7820,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5161,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,Z5721,Z1908,Z1908⟩,⟨Z2640,Z7077,Z2640,Z2640⟩⟩,⟨⟨Z292,(R (R Z4471 u36 36) u100 100),Z292,Z292⟩,⟨Z1000,Z5277,Z1000,Z1000⟩,⟨Z2058,Z5818,Z2058,Z2058⟩,⟨(R u126 Z2806 126),Z7300,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z450,Z4912,Z450,Z450⟩,⟨Z1206,Z5385,Z1206,Z1206⟩,⟨Z2230,Z6394,Z2230,Z2230⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨Z663,(R Z5043 u114 114),Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5632 u114 114),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2417 63),Z6912,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3430,Z7843,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z891,Z5184,Z891,Z891⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5748,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2661,Z7126,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4500 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1030,(R Z5299 u114 114),Z1030,Z1030⟩,⟨(R u57 Z2093 57),(R Z5841 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2852,Z7409,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z482 76),Z4941,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1232 u87 87),(R Z5404 u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2269,Z6726,Z2269,Z2269⟩,⟨(R u28 Z3091 28),Z7701,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z710 7),Z5071,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5656 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6939,Z2459,Z2459⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4179,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u27 27),Z5238,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨(R Z2689 u36 36),Z7201,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5348,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7469,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4991 u36 36) u100 100),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R Z5594 u36 36) u100 100),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6873,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7730,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z748 71),Z5118,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5675 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2504 u128 128),Z6975,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z5146,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1871,(R (R Z5699 u36 36) u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7025,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R (R Z4422 u36 36) u100 100),Z247,Z247⟩,⟨Z982,(R Z5262 u114 114),Z982,Z982⟩,⟨(R u71 Z2021 71),Z5800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2749,Z7274,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z392 1),(R Z4686 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z7541,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z628 93),Z5022,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1553,Z5618,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6896,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7826,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u65 Z853 65),Z5167,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5729,Z1919,Z1919⟩,⟨Z2645,Z7088,Z2645,Z2645⟩⟩,⟨⟨Z296,(R (R Z4476 u36 36) u100 100),Z296,Z296⟩,⟨Z1008,Z5281,Z1008,Z1008⟩,⟨Z2071,(R Z5824 u114 114),Z2071,Z2071⟩,⟨(R u126 Z2818 126),Z7332,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4919,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1220,Z5390,Z1220,Z1220⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7628,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5049,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5638 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2431,Z6919,Z2431,Z2431⟩,⟨Z3449,Z7847,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3951 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z902,(R (R Z5196 u36 36) u100 100),Z902,Z902⟩,⟨Z1955,(R Z5755 u114 114),Z1955,Z1955⟩,⟨Z2665,Z7157,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4505 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u29 29),Z5305,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2112 121),Z5848,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7433,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z493,Z4947,Z493,Z493⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨(R u76 Z2275 76),Z6812,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7712,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z5078,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5660 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6944,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4207 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z947,Z5242,Z947,Z947⟩,⟨(R u7 Z1984 7),(R Z5777 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2697,Z7237,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z342 7),(R Z4598 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1106,(R (R Z5353 u36 36) u100 100),Z1106,Z1106⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6042,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z2910,Z7480,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5599,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2330,Z6878,Z2330,Z2330⟩,⟨Z3321,Z7793,Z3321,Z3321⟩⟩,⟨⟨Z768,Z5123,Z768,Z768⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5680 u36 36) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2509 57),Z6979,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z5151 u114 114),Z808,Z808⟩,⟨Z1894,(R (R Z5705 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2620,Z7029,Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4446 u114 114),Z269,Z269⟩,⟨Z986,Z5266,Z986,Z986⟩,⟨Z2030,(R Z5805 u114 114),Z2030,Z2030⟩,⟨Z2761,Z7282,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),Z4710,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5376 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u171 171),Z6226,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R u121 Z2952 121),Z7555,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z5030 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1582 93),Z5622,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2396,Z6900,Z2396,Z2396⟩,⟨Z3388,Z7830,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5173,Z873,Z873⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨Z2649,Z7101,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4486 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z5288,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2078 u100 100),Z5829,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z2827 63),Z7349,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z470 76),Z4926,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1224,Z5394,Z1224,Z1224⟩,⟨Z2240,Z6694,Z2240,Z2240⟩,⟨(R u121 Z3047 121),Z7636,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,Z5060,Z683,Z683⟩,⟨(R u1 Z1663 1),Z5643,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6926,Z2440,Z2440⟩,⟨Z3472,Z7851,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z4106,Z87,Z87⟩,⟨(R Z913 u114 114),(R Z5202 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1961,Z5761,Z1961,Z1961⟩,⟨Z2670,Z7166,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z327 71),(R Z4531 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1067 93),(R (R Z5340 u36 36) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2121 121),(R Z5858 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7440,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4980,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5415,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),Z6824,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3204 126),Z7717,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5082 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R (R (R Z5666 u36 36) u100 100) u114 114),Z1717,Z1717⟩,⟨Z2481,Z6953,Z2481,Z2481⟩,Z3524⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4233,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z970,(R (R Z5247 u36 36) u100 100),Z970,Z970⟩,⟨(R u7 Z1992 7),Z5783,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7243,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4626 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1115,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1115,Z1115⟩,⟨Z2169,Z6070,Z2169,Z2169⟩,⟨Z2920,Z7485,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5000 u36 36) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1412 28),Z5603,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2339,Z6883,Z2339,Z2339⟩,⟨Z3328,Z7809,Z3328,Z3328⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5129 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1788 u36 36),(R (R Z5684 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2518 57),Z6985,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41819 ok41819)
