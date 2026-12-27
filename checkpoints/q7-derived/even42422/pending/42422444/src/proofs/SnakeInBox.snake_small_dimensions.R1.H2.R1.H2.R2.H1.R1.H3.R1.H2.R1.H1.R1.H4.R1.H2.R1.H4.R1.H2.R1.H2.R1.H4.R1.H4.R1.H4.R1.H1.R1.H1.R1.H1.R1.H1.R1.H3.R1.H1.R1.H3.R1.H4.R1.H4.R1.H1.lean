import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s31959 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 1144050653250650119) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235375299) (lf 105558888251456) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 7969687075554907602964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 85764591550471) (lf 1138699) (lf 1138699)) (node (lf 10920940892388331929636) (lf 900814488306286632) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7969930299079227113608) (lf 9150621008329054142554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15973613744) (lf 828753600967917590) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 94563100704812) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6125039683181291503624) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271870) (lf 7305703374689027883040) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6862900449933387776138) (lf 1116998269764829248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1035937872303685686) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1810589) (lf 6493920523659648335884) (lf 1810589) (lf 1810589)) (node (lf 3326251) (lf 8191327237512327004198) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 109956934762568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 828752501322055700) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 85770967367708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 136347495350312) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1071933685383413772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 972878684648833046) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 5100716043) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 8412580083304722071596) (lf 417827) (lf 417827)) (node (lf 65427317907527) (lf 7969732104954111623176) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 891800694129475616) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 1144024265575612488) (lf 103914386186389) (lf 103914386186389)) (node (lf 96114251522628260181950494) (lf 1117012562409111606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 139652943691934) (lf 6125012663782550487052) (lf 139652943691934) (lf 139652943691934)) (node (lf 3359031) (lf 107764488405060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 7379562406379015110684) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 15973761194) (lf 891813891221798932) (lf 15973761194) (lf 15973761194))) (node (node (lf 81605370723245044590002182) (lf 102258474024971) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 1035933474257109032) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 999881587628425238) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 900822189115768890) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503480342) (lf 981879282807259180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991321) (lf 855785093397463048) (lf 991321) (lf 991321)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 119852807929867) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 8043681238323460374586) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 8191102043237306908684) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 7674755369545411149892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 981870486714236956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1117019159478976588) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958095) (lf 828750302432985110) (lf 1958095) (lf 1958095))) (node (node (lf 1187857) (lf 136347495235591) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 125351037157416) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 666607518621007880) (lf 5436448841) (lf 5436448841)) (node (lf 1007709) (lf 8191327230915257237530) (lf 1007709) (lf 1007709))) (node (node (lf 1261056276323008520) (lf 1144016568389681163) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 103916399583387) (lf 900822184887795766) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 891787499989942280) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359011) (lf 7969786164642314584102) (lf 3359011) (lf 3359011))) (node (node (lf 12819095703) (lf 1117012563415990362) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 8486484160886587736122) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568226422340206628) (lf 5682272796012252938260) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457353)))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 105563922071696) (lf 774704900767809564) (lf 105563922071696) (lf 105563922071696)) (node (lf 55530505150469) (lf 981890277923536960) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941383) (lf 6493974571253223391252) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 774704907143184412) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 1026915279751708712) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211803272) (lf 9371981942711529554020) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 1035922479140667403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215841098488869093392) (lf 7084387488397454164012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 7305631303900850290696) (lf 14564237461) (lf 14564237461)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1144019866924613643) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 119852807847990) (lf 35738356244511) (lf 35738356244511)) (node (lf 8523604055) (lf 7305577262904345001996) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 999900284157935664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1117002666804346952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 6494001592850987663380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 102259682132008) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 855766400827375638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 7969876227838769135638) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 119855827861558) (lf 1946329107) (lf 1946329107)) (node (lf 12550824083) (lf 900814489246040108) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 828753600028393480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 5771984907) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200686117039) (lf 1144039658134208566) (lf 140200686117039) (lf 140200686117039)) (node (lf 6376071249) (lf 7969687071156861091852) (lf 6376071249) (lf 6376071249)) (node (lf 3359035) (lf 108864000032838) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 125355399856260) (lf 900805692481929244) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 9372062992111659581512) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 101165002719252) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 109960223064104) (lf 1433745) (lf 1433745)) (node (lf 103915728511141) (lf 109956934729768) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 630578721601978376) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264484952) (lf 7453205266386399789082) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1543675913) (lf 102260353220619) (lf 1543675913) (lf 1543675913)) (node (lf 2031801) (lf 1144008871808516140) (lf 2031801) (lf 2031801)) (node (lf 1794139) (lf 972878683709308936) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 936849888569327652) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9371846811632964010042) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 765688909446594572) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 936856481612562500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 1144000075715493916) (lf 126455515504774) (lf 126455515504774)) (node (lf 99135754527527676485877768) (lf 1035947767908483158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911023) (lf 7969714098252183502870) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 139647037456424) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1026940568519524392) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 6493929528659879837704) (lf 14027399313) (lf 14027399313)) (node (lf 1802428) (lf 7231862355198526914592) (lf 1802428) (lf 1802428))) (node (node (lf 50031738707987) (lf 900825487919087680) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 1026922976333217846) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 8191291192222633558024) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 2214846493) (lf 1144034160575987723) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 9150611983537613340730) (lf 4765294659) (lf 4765294659)) (node (lf 15369781444) (lf 6272568606372032331796) (lf 15369781444) (lf 15369781444)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 900805692213231644) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512800755716) (lf 8412697187890150195264) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1108016365720846534) (lf 7453205263087864905748) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 837755296490422283) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 102258474139688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 666609718919331852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007667) (lf 8191120063133374562326) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 102258474139655) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8043618180232095678508) (lf 106114751766673) (lf 106114751766673)) (node (lf 118761350267028) (lf 720650714149552136) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260675) (lf 999900283084193824) (lf 3260675) (lf 3260675))) (node (node (lf 51129237069845) (lf 981894678989979720) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823350956087) (lf 139646433067062) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 8191020978444014092300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 891817192172601406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020234789) (lf 981870486713974812) (lf 3020234789) (lf 3020234789)) (node (lf 98531217821735768159698950) (lf 1035937872303800392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 7674593213570546450452) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774704907278172292) (lf 1116978478555529244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416781) (lf 1035930175722176552) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 101165808181280) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 126452897726518) (lf 10537312389) (lf 10537312389)) (node (lf 20669939732) (lf 9150485875051465343020) (lf 20669939732) (lf 20669939732)) (node (lf 5973401673) (lf 8191102041038283653128) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 7674593222366639472676) (lf 3162383) (lf 3162383))) (node (node (lf 6936696433977169445004) (lf 125351037075467) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864796144299262110) (lf 7379562422871689527354) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 5973352481) (lf 7453205258689818394636) (lf 5973352481) (lf 5973352481)) (node (lf 3506491) (lf 114361558171728) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 8486403079600620503068) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745223) (lf 136347495612492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 891794097059708948) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 9328836648) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 1144024264971190312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 6051198663690790535176) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 828753601236353050) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972877321) (lf 981886982677020730) (lf 5972877321) (lf 5972877321)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 7305793433487435923464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293467) (lf 891802893152731172) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 136347495612427) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1035930175722324026) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859779) (lf 999900281742016524) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 936857581124190278) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 57727112241189) (lf 8486529180390187106332) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013063) (lf 1117018059967332438) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 6125057705276382412822) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1035953265466703912) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 7969669054559328321544) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529086) (lf 828753601639006240) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421711769747) (lf 105562445103168) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 105558888153142) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 761947) (lf 999873891047030792) (lf 761947) (lf 761947)) (node (lf 3375401) (lf 999900283486847014) (lf 3375401) (lf 3375401))) (node (node (lf 2214830097) (lf 1117018061242564708) (lf 2214830097) (lf 2214830097)) (node (lf 6644392003) (lf 9372062984415078187066) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 7674521155976508391444) (lf 1892455) (lf 1892455)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 15369576645) (lf 8486529200181396406336) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720617126) (lf 720657311219318804) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217674757) (lf 900805696709787676) (lf 42334217674757) (lf 42334217674757)) (node (lf 11611234467) (lf 5771804712) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 765688910721662988) (lf 14698504387) (lf 14698504387)) (node (lf 13651140118577370775602) (lf 7969786155846221561878) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10403111059) (lf 105562176487478) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 7379562415175108132908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 828752500516749320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 882793494874718240) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 1035937874518523976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823216705567) (lf 136347495612470) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943790286) (lf 6051207673089068548108) (lf 139652943790286) (lf 139652943790286)) (node (lf 3424565) (lf 999903583229689918) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 837755298369716252) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486430125394151096454) (lf 8486484168583169130568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 7969786154746709934100) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 1144000076588236828) (lf 385035) (lf 385035)) (node (lf 11068532859376786292748) (lf 105558217064488) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 91267720347686) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 936831192845123606) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691241495) (lf 136348770959414) (lf 3691241495) (lf 3691241495)) (node (lf 11437260579116744491030) (lf 1026915279751970860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401673) (lf 7305703361494888349704) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 136347495530507) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287591070) (lf 8412580091001303466042) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585318751787155488) (lf 6272640659568023879692) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3309887) (lf 7969885257028256448574) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 981870486714155036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1144034160575987788) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 828747003898052630) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 125353654517800) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 126450682921000) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (node (lf 1040507) (lf 999900282681540634) (lf 1040507) (lf 1040507))) (node (node (lf 5972959241) (lf 1035930175722176523) (lf 5972959241) (lf 5972959241)) (node (lf 11585104751532957843482) (lf 9150620983040286703660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 882780300735184904) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 139647305891926) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 1026922976333447226) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531981545509) (lf 891789699013197836) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 972891875701358672) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 9372062967922403770396) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1144050653250650198) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 7231862349700968775702) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 94567060308012) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1144040757645852712) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 7231817306008113594376) (lf 1794259) (lf 1794259)) (node (lf 140204310388927) (lf 8191102054232423186464) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073885339) (lf 1026926274868150283) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 109956263641142) (lf 12685107357) (lf 12685107357)) (node (lf 761885) (lf 5903624713299868942348) (lf 761885) (lf 761885)) (node (lf 3195179) (lf 7969876236634862157862) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 1117019159478976523) (lf 4362346513) (lf 4362346513)) (node (lf 13624729795) (lf 8412616123096857378880) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 6051225691885624573972) (lf 61029942616103) (lf 61029942616103)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 105563922088092) (lf 1144050653854679160) (lf 105563922088092) (lf 105563922088092)) (node (lf 1613893) (lf 981890277923455040) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 6051252713483388846100) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 106507) (lf 85764591550475) (lf 106507) (lf 106507)) (node (lf 10920940888539839889416) (lf 94563100622888) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 936859236700815496) (lf 9371981937213971415130) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1704112) (lf 7305658333195195957270) (lf 1704112) (lf 1704112))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 981879282806997036) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352197) (lf 6493974564656153624584) (lf 14564352197) (lf 14564352197)) (node (lf 140204243140798) (lf 7674638256163890004000) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8043492070650799079562) (lf 1116998268757737483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1117002666804314166) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 999900283755282474) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 774704903586414620) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 981894675969966152) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 7010501419716539875348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 85767678558219) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 139646432886824) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 720658412006014998) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859763) (lf 999900282413105174) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 9328754742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 8486367059599694495788) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 8191093033839028895752) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 936836690403262496) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 1144024264971190283) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 1144034160575987766) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144036915530023070) (lf 6272586616372495335436) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 936857586492899398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 94569074278532) (lf 864776895462899740) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 9371972920119112007752) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 936849887495585812) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187979) (lf 102263909990440) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 6125039693076896153626) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134634630) (lf 900822189384204346) (lf 10134634630) (lf 10134634630)) (node (lf 1573049) (lf 1026915279752052780) (lf 1573049) (lf 1573049)) (node (lf 8120901705) (lf 882806691161735176) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 882806693040783396) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 119856096297046) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 8412616119798322495546) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 747674510937079820) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 909834883848290372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 1026906483659030556) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874249) (lf 1144040757645852748) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958063) (lf 7010483406417541988374) (lf 1958063) (lf 1958063))) (node (node (lf 1140957193) (lf 136348502523944) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 126450683002920) (lf 4228243499) (lf 4228243499)) (node (lf 5436448785) (lf 5903633718300100444168) (lf 5436448785) (lf 5436448785)) (node (lf 893021) (lf 6125057710773940551712) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1144016569262653498) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 102259682132022) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7674755336560062316552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 792724800862027814) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 1117012562409111563) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 9150566947541339553850) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134550210374361710628) (lf 5903633724897170210836) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 85765531172892) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 1026926274868330560) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805726941351) (lf 828750302298767380) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 85770967105564) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 1035922479140667432) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 747680008495218710) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681310224) (lf 7379535393577343860780) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832672917) (lf 7674566185375712411656) (lf 14832672917) (lf 14832672917)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 109956263641095) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 125351037075510) (lf 69823350956091) (lf 69823350956091)) (node (lf 6376054815) (lf 7453151215494289850380) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 101166881767472) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 900805692213346332) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1144024264971223112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 828753600833699860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 702640716170477700) (lf 1026906483658555403) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403964941) (lf 102260353220648) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 972859991139221526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523817079) (lf 882787997316579350) (lf 8523817079) (lf 8523817079))) (node (node (lf 237589) (lf 119852807667723) (lf 237589) (lf 237589)) (node (lf 102266595197074) (lf 8043681230626878980140) (lf 102266595197074) (lf 102266595197074)) (node (lf 103367511405016791359471638) (lf 7305658325498614562824) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 119855827861580) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200686117023) (lf 1117019159478976566) (lf 140200686117023) (lf 140200686117023)) (node (lf 6376071201) (lf 6125039685380314759180) (lf 6376071201) (lf 6376071201)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 900805693153017884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 119852807929932) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 7674737328758622568468) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 9328754728) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 1026930672914726952) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 5534689829625983565832) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 7969714100451206758426) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972877333) (lf 102263910219834) (lf 5972877333) (lf 5972877333)) (node (lf 16644571321) (lf 8412697176895033917484) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 999900281473581064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 999900283352629284) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 126450683002891) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 102260353368122) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 828759097855049740) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 972885278631592004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (node (lf 1035923583015338118) (lf 8412697168098940895260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1117012562409111638) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 8191075027137100775446) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473609) (lf 139646432772107) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1035947767908483112) (lf 7449600047) (lf 7449600047)) (node (lf 114912791167120) (lf 828744803935240200) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089087) (lf 7969732118148251156512) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 105558217064459) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 1116994970222805046) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 936823496263729160) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 4362346527) (lf 1144034161448697946) (lf 4362346527) (lf 4362346527)) (node (lf 5033730115) (lf 9371972912422530613306) (lf 5033730115) (lf 5033730115)) (node (lf 15369781412) (lf 6493929535256949604372) (lf 15369781412) (lf 15369781412)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 85767007567900) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 8486484164185122619456) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 7674566191972782178324) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 105557411676200) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500821782538) (lf 693631316683603980) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 811091) (lf 7231916392896497319958) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 8412553061706957799468) (lf 12953460909) (lf 12953460909)) (node (lf 120960373522580) (lf 6125057697579801018376) (lf 120960373522580) (lf 120960373522580)) (node (lf 3293443) (lf 101165808025632) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 981894679258415176) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956079) (lf 119852807929910) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658223678075989245982) (lf 666609717644263436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 909831590682116158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 1026906483658768412) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 1117002666804428872) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 7969741118750436147220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 139275) (lf 1116978477548142603) (lf 139275) (lf 139275)) (node (lf 59926403915789) (lf 1116994970222805032) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 891800695404544032) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 891795196571336726) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 126450682740747) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328146415636) (lf 9371846803936382615596) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120901719) (lf 747672311913824264) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 8117288054694580748428) (lf 125353654517836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1144019871287689390) (lf 864793388137316410) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1585318752055656528) (lf 7969714092754625363980) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3522875) (lf 999917876880851032) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 56627600613411) (lf 9150485866255372320796) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964745) (lf 1026940568519524428) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648386740300070958) (lf 936830093333495828) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1302663) (lf 119855827861544) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 5771984936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (node (lf 16712122584) (lf 7305676349792728727578) (lf 16712122584) (lf 16712122584))) (node (node (lf 2214764553) (lf 1026922976333217803) (lf 2214764553) (lf 2214764553)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 7453367386077380771848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326235) (lf 936838889426518052) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 136348770959446) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1116994970222952506) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859747) (lf 101164465848332) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 8191327255104513048646) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 9150611967044938924060) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 1144039658134208598) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718415) (lf 6272631657866327261206) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 837764098019508268) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8191029983444245594120) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902398014) (lf 7305658338692754096160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008792731) (lf 981890280943468608) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 981890277923356726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869901) (lf 8781650052977196253192) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 101166210678822) (lf 3408169) (lf 3408169))) (node (node (lf 4362346525) (lf 1144039658738401380) (lf 4362346525) (lf 4362346525)) (node (lf 13356277955) (lf 900825483691229248) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482311) (lf 7969669061156398088212) (lf 57731273482311) (lf 57731273482311)) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 13490495621) (lf 9371972915721065496640) (lf 13490495621) (lf 13490495621)) (node (lf 9076870067985174806694) (lf 6125057704176870785044) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 85770967285788) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 119852807667752) (lf 12550774955) (lf 12550774955)) (node (lf 981897982089117834) (lf 855760903269236748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 855785094336987158) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 105557411676171) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 864785691555921964) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 7231862342004387381256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 1035937872303685643) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96111964126363120197550110) (lf 139646433148982) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177917086) (lf 6272568601973985820684) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473717) (lf 104465953521726) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 6778298373) (lf 8043618171436002656284) (lf 6778298373) (lf 6778298373)) (node (lf 1035937878814244998) (lf 9150566955237920948296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040681643) (lf 792714905257377812) (lf 16040681643) (lf 16040681643))) (node (node (lf 647179) (lf 9060139048) (lf 647179) (lf 647179)) (node (lf 11068532857727317475340) (lf 105558888153128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 8191327228716233981974) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 139647037456438) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503578662) (lf 1035922479140929580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 7674638242969750470664) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615890572) (lf 136348770959436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1144019321196232862) (lf 9150449853951027707962) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585317652275527712) (lf 6494001588452941152268) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3326271) (lf 972881980096708670) (lf 3326271) (lf 3326271)))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1026906483658948636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1035953265466703948) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 6051252714582900473878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 126452897726504) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 136347495530536) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 7674728324857902694426) (lf 1007707) (lf 1007707))) (node (node (lf 1261056276323024916) (lf 1116994970222805003) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11585104749883086422042) (lf 9371981911925203976236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 7674737322161552801800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473693) (lf 828759099599880230) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 1035930175722405946) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930430971941) (lf 8781541968785162420236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293511) (lf 999913473465630800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960357789828) (lf 9060139019) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727649128485) (lf 94561624227880) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 8486529214475047567450) (lf 119310502109321) (lf 119310502109321)) (node (lf 1949904) (lf 7969732112650693017622) (lf 1949904) (lf 1949904))) (node (node (lf 14026940557) (lf 94563100622859) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1144050653250650152) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 7674539163777948139528) (lf 1728707) (lf 1728707)) (node (lf 140204310257855) (lf 747685506053357600) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407194820755) (lf 1035933476472012864) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 109956934729782) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 6051198665889813790732) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 1117019160754192486) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 8486403099391829803072) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 1144050653250650123) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505150531) (lf 1116998268757835840) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 6125039689778361270292) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 85771235426332) (lf 221195) (lf 221195)) (node (lf 10920940892388331913224) (lf 94563771711528) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972888033719779464) (lf 9372063002007264231514) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007735) (lf 7674593214670058078230) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605713) (lf 1026915279751790636) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836805) (lf 828750301493461000) (lf 14832836805) (lf 14832836805)) (node (lf 140203706269886) (lf 7969786161343779700768) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043618172539944263818) (lf 1116998270033264704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1144024264971190326) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087639) (lf 7010429357724455305228) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 855785096081817648) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8043555121041219354652) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 1026930672914759752) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 7969732111551181389844) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293082253) (lf 85771235803164) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 864793387331960872) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 747680009770287126) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 101165136936982) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 9060401206) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 9150449846254446313516) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 738665112659066888) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 8191327234213792120864) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 1144024265844047944) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 1035953265466703926) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376104025) (lf 828747003226963980) (lf 6376104025) (lf 6376104025)) (node (lf 3424567) (lf 972886383511928902) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642914) (lf 8412580074508629049372) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 9150620998433449492552) (lf 48933166964805) (lf 48933166964805)) (node (lf 15168258218) (lf 972878684514615316) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187975) (lf 105562176487464) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 1144019866924613672) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 139654621749478) (lf 6272613645666841002010) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10604437638) (lf 102263910137914) (lf 10604437638) (lf 10604437638)) (node (lf 16644571321) (lf 1035922479141011500) (lf 16644571321) (lf 16644571321)) (node (lf 16711885001) (lf 891813890416492552) (lf 16711885001) (lf 16711885001)) (node (lf 3424537) (lf 891813892295540772) (lf 3424537) (lf 3424537))) (node (node (lf 6375612447) (lf 125353386082390) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 8486403096093294919738) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876195) (lf 7305676342096147333132) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 7969930296323065118788) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1035913683047989276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 1144050653250650188) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 7305631311597431685142) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 136347495235595) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 136347495612456) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 6051207670890045292552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915397443676) (lf 6493992592248802672672) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 50031738724379) (lf 900825487650652224) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 102260353220662) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 909801898499457032) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 1117012563684425818) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 9371927876426256826426) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134568224772871192612) (lf 6051207677487115059220) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 837755296490520604) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1035933474257289280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 85765531074571) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 675614719150833672) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007715) (lf 6494019608349008805910) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 837764093791649836) (lf 11879702701) (lf 11879702701)) (node (lf 120960776290500) (lf 7969714090555602108424) (lf 120960776290500) (lf 120960776290500)) (node (lf 3227907) (lf 936849888300892192) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 109960223178824) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211759) (lf 126450682921014) (lf 35738356211759) (lf 35738356211759)) (node (lf 8523604047) (lf 7674512144379207122956) (lf 8523604047) (lf 8523604047)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 85767007682588) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821732469624815622) (lf 981894675970048072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 7231871355800711905300) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774698310208405636) (lf 1026906486276390940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 981886979388424232) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1071939182941552662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 172037) (lf 119856096297014) (lf 172037) (lf 172037)) (node (lf 3422855189) (lf 8412616112101741101100) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038389123694614) (lf 7674593206973476683784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244301) (lf 7010510435711887654948) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 119852807847947) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 1144040757645852726) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376005665) (lf 6272613637970259607564) (lf 6376005665) (lf 6376005665)) (node (lf 3440955) (lf 972891881070067792) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 125355869642884) (lf 8043681221830785957916) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 125351037157452) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 7969885233938512265236) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 9060401192) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 1035937872303685672) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040730831) (lf 5682263782215928414216) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 828752501724708890) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214780937) (lf 981886982408585274) (lf 2214780937) (lf 2214780937)) (node (lf 16644571321) (lf 8486484153190006341676) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 101164197412872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 101166076461092) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 126453166162006) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 981886979388571706) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007363) (lf 792710507210866700) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 999906876395864132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2751602697) (lf 3539325) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663461) (lf 9150566931048665137180) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 1144034160575987798) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 720658410730946582) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 94561624227851) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1117012562409111592) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 738678306798600224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 105562176667712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 900825483422728246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 8191327221019652587528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 1035953265466703883) (lf 4362346525) (lf 4362346525)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 828744804740546580) (lf 125909249589412) (lf 125909249589412)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 85767678656540) (lf 6644097059) (lf 6644097059)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42333143965709) (lf 864776894657298443) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745468587) (lf 109955995058216) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 720652914447876108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 7305703369191469744150) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 102258474139659) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 8486340038001930223660) (lf 11879686289) (lf 11879686289)) (node (lf 120960776175764) (lf 6272631650169745866760) (lf 120960776175764) (lf 120960776175764)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1026930675263766600) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823350956063) (lf 125351037157430) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 8781316788803793485836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 936853188446388286) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 6778331173) (lf 1116978477548355612) (lf 6778331173) (lf 6778331173)) (node (lf 127007486173379) (lf 1144024264971305032) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757367775272) (lf 747678908983590932) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 385041) (lf 1144000076319801372) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 1144016568389681192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 972865488697360416) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 7969930271034297679894) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 136348502523958) (lf 1237015) (lf 1237015)) (node (lf 20669825044) (lf 94563771973676) (lf 20669825044) (lf 20669825044)) (node (lf 729175) (lf 6494019600652427411464) (lf 729175) (lf 729175)) (node (lf 3244303) (lf 747687705076613156) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939732) (lf 126452897726540) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1144019871287689374) (lf 864793388808405050) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585318752055656480) (lf 828752500785184780) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3244351) (lf 118759604682840) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 9371846795140289593372) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 1035947767908483148) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493358686254) (lf 8191327227616722354196) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 119852807553035) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 119852807847976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 6493920521460625080328) (lf 14966972615) (lf 14966972615)) (node (lf 16712122552) (lf 7453250302382673575962) (lf 16712122552) (lf 16712122552))) (node (node (lf 5972959253) (lf 1026922978950807610) (lf 5972959253) (lf 5972959253)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 7674728314962298044424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 8191327236412815376420) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 139647037456470) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 1144016568389828666) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 7453376395475658784780) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 972886378143219782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128487) (lf 9371972895929856196636) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 1117019159478976598) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718383) (lf 6493992586751244533782) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1144039658134208552) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 675614717875765256) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544365527102) (lf 7674593220167616217120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102814874558611) (lf 981890277923356683) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 1026926274868150326) (lf 12953559227) (lf 12953559227)) (node (lf 6241869853) (lf 5534689831825006821388) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 1071957877524906022) (lf 3457321) (lf 3457321))) (node (node (lf 270353) (lf 1144039658134208523) (lf 270353) (lf 270353)) (node (lf 13624713411) (lf 900825484362317888) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482279) (lf 8191029990041315360788) (lf 57731273482279) (lf 57731273482279)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 9150620994035402981440) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 6272631656766815633428) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 85767007469579) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 125351036895272) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 891789700288266252) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 891813891356016662) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 109960223064118) (lf 14161207443) (lf 14161207443)) (node (lf 450611) (lf 864785692227010604) (lf 450611) (lf 450611)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875768844) (lf 1117002668079775816) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 96114251527134608856891422) (lf 1026940568519524406) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 139652943790238) (lf 6493929530858903093260) (lf 139652943790238) (lf 139652943790238)) (node (lf 3506485) (lf 891820490707484740) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 8412553052910864777244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 9371927884122838220872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15235375275) (lf 855785094202769428) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 3624206347) (lf 647199) (lf 647199)) (node (lf 11068532859376786243596) (lf 981890277923356712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 972859989864153110) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 864793392096739386) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1116987273641558060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 7969786148149640167432) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 139647037456460) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 900822185156345914) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1116978477548535836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1117018059967332428) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958119) (lf 6125039690877872898070) (lf 1958119) (lf 1958119))) (node (node (lf 1695919) (lf 126450682626059) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 139646433067048) (lf 4228259887) (lf 4228259887)) (node (lf 5436465229) (lf 7969660047360073564168) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 882790196339834906) (lf 1007675) (lf 1007675))) (node (node (lf 1261056275651919880) (lf 1116994971498381370) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105016045559979) (lf 9372062976718496792620) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 7969885227341442498568) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 7305703377987562766374) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1035947770123173978) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 1116994970223034426) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 909804097522712588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 999917871512141912) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960827576454) (lf 9060319243) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727112224777) (lf 837764092583575592) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 9150612001129799385178) (lf 119311039013001) (lf 119311039013001)) (node (lf 1949872) (lf 738672809240461334) (lf 1949872) (lf 1949872))) (node (node (lf 10805715081) (lf 94567328743468) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 864785690750533676) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 693629116385280008) (lf 1728659) (lf 1728659)) (node (lf 140203773386943) (lf 828759099197227040) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073901723) (lf 1035933474257109003) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 981894675969933366) (lf 12953559197) (lf 12953559197)) (node (lf 1810651) (lf 6124985642184786214924) (lf 1810651) (lf 1810651)) (node (lf 3260715) (lf 7969930279830390702118) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 1144040758250029158) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 9150485886046581620800) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671)) (lf 3342673))))) (node (node (node (node (node (lf 155659) (lf 3539287) (lf 155659) (lf 155659)) (node (lf 105563922088080) (lf 1144050654123114616) (lf 105563922088080) (lf 105563922088080)) (node (lf 55530505183301) (lf 1144019866924712000) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 6272613642368306118676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 774704900767711243) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 981879282806915112) (lf 1400875) (lf 1400875)) (node (lf 972891882211819656) (lf 9150621013826612281444) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974947) (lf 7969741119849947774998) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 14027202705) (lf 14027202705)) (node (lf 91880723694654925561987088) (lf 1116987273641377836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832836757) (lf 7231844327605877866504) (lf 14832836757) (lf 14832836757)) (node (lf 3162371) (lf 792721502327144480) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1144019867529101376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 5771984950) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523604059) (lf 7231790286609372577804) (lf 8523604059) (lf 8523604059)) (node (lf 3440941) (lf 936849889374634032) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 8412490002516081475612) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 1035937872303718472) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273269289) (lf 738671709728833556) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 900822184887795752) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 101165137092630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135255098540210) (lf 7674728322658879438870) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 172051) (lf 5771804683) (lf 172051) (lf 172051)) (node (lf 12550824099) (lf 900814488574951468) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 6494001586253917896712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 999887085186564128) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 9060401228) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117051) (lf 1117018059967332406) (lf 140200686117051) (lf 140200686117051)) (node (lf 6376103969) (lf 7453178237092054122508) (lf 6376103969) (lf 6376103969)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 9371981927318366765128) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857051963562) (lf 999900282278887444) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 109956263641128) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 828750302701420570) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 102263641784378) (lf 2214780949) (lf 2214780949)) (node (lf 16644571321) (lf 1116987273641639980) (lf 16644571321) (lf 16644571321)) (node (lf 16644776136) (lf 936849886690279432) (lf 16644776136) (lf 16644776136)) (node (lf 3490073) (lf 909828290805055524) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 125351037157387) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 9150485882748046737466) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 8191291225207982391364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 1116978477548617756) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754527527676485877828) (lf 1026940568519524438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911055) (lf 7674566193072293806102) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 136348770959400) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 139646433148968) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 6124994647185017716744) (lf 14027448521) (lf 14027448521)) (node (lf 1810621) (lf 828752502127362080) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 900825483422728203) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 981886979388424246) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7969930263337716285448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1144034161180262490) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8486529196882861523002) (lf 1597507) (lf 1597507)) (node (lf 13134568226422339960868) (lf 6124994653782087483412) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3473755) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 864776894657396764) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 1116998268757917760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 7305631310497920057364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 85771235541020) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1144008871808172072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 50032947060803) (lf 74775045931016) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007699) (lf 828755799991205910) (lf 1007699) (lf 1007699))) (node (node (lf 1812111379) (lf 1144008871808172043) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 837764094462738476) (lf 12953460911) (lf 12953460911)) (node (lf 120960776290452) (lf 8191075019440519381000) (lf 120960776290452) (lf 120960776290452)) (node (lf 3252619) (lf 972878685319921696) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 109960491614280) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 136347495530550) (lf 35738356211743) (lf 35738356211743)) (node (lf 8523603999) (lf 7969660049559096819724) (lf 8523603999) (lf 8523603999)) (node (lf 3211569) (lf 882809992917844030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 6778298403) (lf 85767678771228) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768226848774) (lf 1026930672914841672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 7305658332095684329492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907479523466) (lf 1035913683047514123) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926672416805) (lf 1026922976333217832) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 747685507328426016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 125351036895243) (lf 10537312403) (lf 10537312403)) (node (lf 20669939748) (lf 8486403088396713525292) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 119856096297036) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866527) (lf 1144050653250650166) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241853473) (lf 6493974566855176880140) (lf 6241853473) (lf 6241853473)) (node (lf 3473723) (lf 999913478834339920) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 8412616103305648078876) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 126450683002956) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194458083372) (lf 8191246162823429537812) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1433739) (lf 5771689995) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 1117002666804314152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 5903624711100845686792) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 6272640667264605274138) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5972959255) (lf 981886979388424203) (lf 5972959255) (lf 5972959255)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 855758702970912776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 1071957877390688292) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 136348502523990) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1026922976333365306) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 936849886958714892) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7969930297422576746566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899086345) (lf 3359103) (lf 4899086345) (lf 4899086345)) (node (lf 22542605918217) (lf 9371927859933582409756) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1035953265466703958) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 8781370837496880168982) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 94567328563244) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1144034160575987752) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529118) (lf 6494001599448057430048) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897410068490) (lf 105558888153099) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 105558217064502) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 972852293282758664) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247))) (node (node (lf 270365) (lf 1117018059967332363) (lf 270365) (lf 270365)) (node (lf 6644359235) (lf 9371981919621785370682) (lf 6644359235) (lf 6644359235)) (node (lf 15369535652) (lf 7010438369321756573716) (lf 15369535652) (lf 15369535652)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 981870486713860124) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369543875) (lf 9371927879724791709760) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 8191075026037589147668) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217707533) (lf 900805692213133323) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 5100716072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698537163) (lf 738667312957390860) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 7674638250666331865110) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 102263909990454) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 9150422824656682041388) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 7674728328156437577760) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875818004) (lf 1026930675532202056) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823216705591) (lf 126450683002934) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 5903633720499123699724) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 972881985465417790) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 6778363941) (lf 7379535384781250838556) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 8412697192288196706376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878283) (lf 6494019607249497178132) (lf 16040878283) (lf 16040878283))) (node (node (lf 647185) (lf 1144000075715018763) (lf 647185) (lf 647185)) (node (lf 11068532859376786292772) (lf 900825483422728232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 1071944680499691552) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 8191291199919214952470) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838659603) (lf 136347495350283) (lf 5838659603) (lf 5838659603)) (node (lf 34638307581975) (lf 981879282807177260) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 828759097586614280) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939724) (lf 126450682920971) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371810785588751483038) (lf 8043645209526441345082) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585318752055590944) (lf 7969732107153134878732) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3277119) (lf 122058139566174) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 85767678951452) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 1117012562409111628) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648386740299874350) (lf 972858890352525332) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 125351037075496) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 16711876792) (lf 8781415875692177211418) (lf 16711876792) (lf 16711876792))) (node (node (lf 5972860937) (lf 1035930177937129530) (lf 5972860937) (lf 5972860937)) (node (lf 11585104751532957909018) (lf 9371972904725949218860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 8191237149027105013768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391773) (lf 972867686445547556) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 139646433148939) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 981886979388653626) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162520133) (lf 7969885229540465754124) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 936859780147445834) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 9150620974244193681436) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 1144040757645852758) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203773452495) (lf 828752501456273430) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715085) (lf 900814488306286603) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1117019159478976552) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 5903651732698609958920) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388959) (lf 7969741125347505913888) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 1026926277217255488) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 1116998268757737526) (lf 12685107373) (lf 12685107373)) (node (lf 761933) (lf 5682263784414951669772) (lf 761933) (lf 761933)) (node (lf 3162411) (lf 7969849215037097885734) (lf 3162411) (lf 3162411))) (node (node (lf 532513) (lf 1117019160485757030) (lf 532513) (lf 532513)) (node (lf 15235326147) (lf 8043681241621995257920) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 675621314945531924) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1144000075715117084) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 9372062987713613070400) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498697) (lf 6493992585651732906004) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 126450682740776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 999876091345354764) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 936849887629803542) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 109960491499574) (lf 12013756563) (lf 12013756563)) (node (lf 483379) (lf 8043645201829859950636) (lf 483379) (lf 483379)) (node (lf 47834326425623) (lf 7674584199774221926408) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8191246169420499304480) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1144024264971190279) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608856825886) (lf 1035947767908483126) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144036915530023070) (lf 7969669056758351577100) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 936856486981271620) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 9150422815860589019164) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 8486529204579442917448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761226) (lf 882806691967041556) (lf 15973761226) (lf 15973761226))) (node (node (lf 647215) (lf 9328574504) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 8781623039076013375510) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 864793387331960843) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512780695877238806) (lf 1144008871808434220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729161) (lf 792708308187611144) (lf 729161) (lf 729161)) (node (lf 3277079) (lf 792723701350400036) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 119855827861590) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 900822185827434554) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 891820485338775620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1144000075715411996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333810761) (lf 1144039658134208588) (lf 57730333810761) (lf 57730333810761)) (node (lf 2089199) (lf 6493974572352735019030) (lf 2089199) (lf 2089199))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 119852807929896) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 8191020976244990836744) (lf 5436465225) (lf 5436465225)) (node (lf 1007725) (lf 936833391868379162) (lf 1007725) (lf 1007725))) (node (node (lf 1261056276323024904) (lf 1144016568994218042) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105016045559963) (lf 864793387331960886) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1035947767908483083) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 8412697184591615311930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568226422340206660) (lf 1071933684510949388) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3424585))) (node (node (node (lf 109960827576452) (lf 136348770959367) (lf 109960827576452) (lf 109960827576452)) (node (lf 57727649128457) (lf 864785690750451752) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211819716) (lf 9371972930014716657754) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973613744) (lf 6494001593950499291158) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879456905) (lf 94567328825388) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 900814488306368556) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 6051252706886319079432) (lf 14698569923) (lf 14698569923)) (node (lf 140204243271902) (lf 7231916398394055458848) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073868947) (lf 1116998268757737479) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 1026930672914726966) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 6272559594774731063308) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 936839988938145830) (lf 3309867) (lf 3309867))) (node (node (lf 864779649745649808) (lf 1144040757645852683) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 9371846814931498893376) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p31959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e39287f88e1f09fc22a80590e1d455639880c0a2a7093412d5047a08e0c2a423c865108e1a628a8c38b1521453e18983e0a29b0d4c1cd514b8e4a1e428a4c3bf061520f637686588ecb1d9412f47b7907a1eda85fc011018242fc385477f902a1dfa8a3c1132289050e0318142a28b018c0f18140a27b0724042913ca287018c089913e8fa321343e8514184360b4289fc1d502811f763de87dca27b0e6c0b587b9102a1d4289dd1112273425c88051378436090a399c73301810d361ed834ca26b0bcc33d5133a23a0f22898c6c706910a361a9828ca25f15c427785850aa142a603290a8a25b0c0c1e4512b87160f02894c8730f5721943d55127907a1df2892c061008a3fd2891c31f213141360308045209944861898242a23f1ff43de872e886f019c26483f3086d0b2e07c82cb063102a604580f9059602a288ec8530f85446e40a871284c70bbc13151198d96445e372885110ca218a3bac8430ee9445606380d321a1444e0318113028542a617790a8a0b341642da51118d561b2a887c8731017219440550878d621b2c19d827507811cf639e877a8f53421c3d4510d8b6a442e82c86cc90a7215442951098e720302883c805103e21da882c1470661440e18f8330a11b0f0484687a88de71ad42c486f2a2030c7c19750ff83ba0eea87ec61d1ffd43ee192839706ad42be07b90ae90df21c4437909aa1f30c7c1ab87a910e2213c36550f7899a037a87ac1010d0543ce03181e1027d43ae18f90ea8ef3030485f87788eef21743bb50f1842217fc13050ef909a1da2876c1e102891c964268724828b018c0a250cd80b60304866813ca1d70cbc83d8356a1d321c43d450e7820a081a872c0db0775438e197878fa12e1b2a056c08b01591cae3c7872aa1c31de43c7c78f0611437e42f872aa1bb42c418450038d321b948018844a1b71c7c37940a9809a02a286ac08700ba084486a828f0ece432e42f87788ecb432c3b4471580ba4352384c0e5055a0c22002c7650eda1c2438a87210fb600123ebc73501811c3e06087310e6a1c2438787210fae00160028072a1b321343eb50d78eda20543ed50d58422096a869c3ed0a4610c23c7c85f0f1d43460228074a19f024426380de8e7b213439e50cd8e7a432e42687348f271c543c94005800a10aa857c08b034e42ba864c2fb218f019413150c5907a1d3a861c08b015542e685c8764a18321743b2474b90be1d2a3e9c85d0fa542fe42f8732830b02340c250bd818e0c6285dc0f500e91cfe39f883d0ed542e642e8720a16f1c543b6424d8eda030438a8738848b091400c824ca16b11ec03d50b384220962183c307216303043c6885d0e6142be02580a8a15b031c06483baa157019417d90a98432098a03dc06100f5429e7f986c8a14b019c1f9843aa0270124809471f90de1c7c430c8610dc93fd607e8074830f02340c343b58d563fd21d9c3b501b20eca3d3c6650e011c7638e87a6a0f741ec3d450a38446089435350a18a8a1b4a84fc57903de16d284ec165032d426e355907ea0df41bc3d450998662425e428879790ca1e5a84ac8510d99424e83b85b28e33214c38c87c30781424618083c0a11f1c243fa84e4a1071ae421285268b6f1b942db908310c5423638f87be848f086c0268246a1171adc379508983ee0f0a843c71f0f7e0f0a842c7bf0f4321c43d0508390ca2062840c1f3078541fe36c86f28f331e641e187190f8541f6437907b90e21e5283cc331206f1b9481b8798a0ef136c33d507582760cf2839c2550675212642486989013202443887548e8f1afc380471b8e361d1a838c871101141be438884ea0db040c18c506b8e321e9419e50698aa21a64406885510911ffe43887fea0cf1d64832c8550f31418e18b830f01bd418635e853520bf04ec294505d86fa1ba23e6c2f7053d13de27b840b00221f3442e8706a0b716cc82cc85310aa206a82bc6b707220cea82ac21d04360dc2829c21b058a0a7a828c3a706d9413e030904d81fe01d280cc3f92031412e8258d67089a3572825c45f1ad611446ad5049826600ac12450478eca21743c6504586ee0dc2821c37b0dd1410606580db0401117e22f844b1ac140fe033843680ef018407e80768fb31f6441e873ea07b034406b8030a077179c81cc6e5104a40de42a8866a06b087410f86a6a067019c2678436a0631afc2cc502f80ce1b4c360843ea05b19ec34182f309b2037a815c4cb204d40a672a8df50a36393a813c1d90b3540962c385b6a04703f40ea8200a04303f480fc06100e9407607e806108f601da104c0c501a60812101c209018e080a80dc06101fe01e280cc091099e126a808c09107ea40422cec4c900ce11ac1f984388b33167406d8598a02f0764265859ea02b018426484730871404e030810108f201da808c4c70935403e2648473086d403637283c110c621943e0500b8d6240262a086cca00f0dfc37450058a9e1b94404900390e22182800c221053d3ffe36585e110a2208e43288229ffb0adc7fdc6e50f12210c4344ff98c1a09aa7fbc5710aa13fd636586f11fe7213c7f8c87110dd3fbe357853b0d993fb635886cc9fd713ec27e80309fd31a2c1974fe78dba0c941c2835484d7088417a826a9fcb15c436d858509de153a7f1c53109c2119a7f0c5330a7a2fd27efcc0f0a622ff2233c42508cd) (ReplayFast.packedGroup 6 0x11f403e51fb8a3204f28c7c5d3231d47e62a4859a8c13132c2d046058c0a182435351f789f215aa8fac5810dd147ce28386e8a3e30ff41fd86a6a3df021c17183530ef147b685c825aa3d70f6437451e98b0206da86bd0d70521479e178810307a60c628f2c02b0265478e1ea86e8a3c319cc37f51df802e407a8eec5c50bd1476e32f8642a35b0b84108808700ba44243bf91aca3b30bcc18c518180c646028ebc0d903fd47562df85e4a3a7037427551d183ca0ec23a4c35305c61d243bb816b001a0a428e7c04b218505ae1a981c902d50e961d280de8ec70bc40f29176847b083c1478763047947361f48428a397198406f51c986fe0b4a8e3c4d5087947162e28644a3870c7c1aa4ddd894a027a6eacdd50bf637728e0c32f0f2e1f041e051bf899213aa8ded0e910c146ee1f9903ea37300bc210440f84b61d9c3e7840ea36f148c09e51b5831204ca8d9c8150cad46c61f9843ea35f15ec8b751ad852246ae1a783b0a35317c421f51a7809a430a8d2c72500e5468e26b83f30871435e86b877aa34317ec8cfc3e908554676264843ea3370f441a1519989ae037a8cbc6fd0b41462e37e82ff0771461e81c85e4a2f303dc056515385b2454a402c44109d51a664028698a2eb03ec861516f8dca1f241e1515f835a06bc374515d8f421e528aac2d90546083c8a9d0e1051d1d8e3b1877aa293011480f5115909620742d950fb822644540a050f9820a13aa878c7f1109543ae0898140a1b71d8483291008e571cac04e50d7a1de45b286ac4410a8d02ae02581a70155434e86b842a907b131441e50d180ba454a3b2c05d0ec9422e36c90da89ef1ac487c44f589ea13da824c0f322e91c3e044870ea08f0b6c823400580be00127fbc2e323153f8602e9186851b021c1464fdf85ba4522438c08922dd21b6173915e90d7017c8784869897a434a1dac6d90769219e028904890cb3f847ef486380ce45e242fc08322b9217617090d490ab1b74875484d8dba43ea424c0510485211636c908a88bf118422f407380b201ca2abc6db0aad154e36d85528a9f1b6c2a7416b810a05aa12cc05d04b1028604180a0851f021c147416d810a05b20b7c08502dd10b602f842c8857017c215409d81060272248c089092110a602f84288863017c218442f80be10ba12ec05d04b9098602e826084b7017412d425f80ba097a09ec05b0279124e0448492813f020c04f4291810e0a4224ac08909291bbe36c86ee86ab1b741aa45558db615522a8c6db0aa1210e36d8ff686b71b741ad43598dba0d621abc6dd06ad1bc636c86f08deb1b6437a484180c6434241bc8551091200e42a88028fbf21543ef47a590aa1e923a2c8550e89209642a8824905f219442247eb90ca1faa3c2c8650f091d5e43287568e1b2134386482d909a20ba3b1c84d0ec5207e42e91548e0f217438347e390ba20da3e5c85d0fc51f263e587c88f671f2c3d9479f8f961e7a3c5c7cb0f151d7e3e5875e903b207c40e4811903e2042402c81f10091fc640f87f08ebb207c3ae482b908620b23f7c8430fdd1f8642187e0904f210c413471790e21c5a10bc871042d1ef6438882a8c9f1ef4327483f8f7a2102419c7bd1065205e3de88168ffb1ef43fe4815902a20fa418c81510611c2e42f870a8f9f217c3e746e590da1b92425c86b0dc9211643186e4906b21a4372476190ce1b9234cc84b0d311c5e42286988c9f20d432742178ec2085a008c71700211c4e38980108e231c44008470d8e1a0042385c70b00211c1e3838010a32b0d4c0e482e3073545b602e916c84c70194131512f8db644ba379c6d90de5464e36090a08f9b023c3e65053811e414a807c067201d126e048849a8163022c0584ff980ca3fe2133c06504cd0996032826484d30194134429f811e0a7a800c08f200110e6033843880fb018403e40af811602ba0a0c063028101e60308078830702340c14181811a060221dc067087510f6033843ca3231b04369503387f240ca80dc04720354076024901c84d70194135518f8ba200c23c4c8430f1138461bd82cc836707540a241b183661b9c0d84db19b6206340c58d8a9b6336c40c78e10827f018c0ea813ea317021c0e48353231605aa055c08b01ee02aa8c6c1d9040110fe033843ea3171d3c148518983b216828a6c37706dd449e32f87048e9f449c3a747b9902a1ee2859c2e700ba07248a687692165461e17381c906a642cc1d087698ed221343da51858d3a1c0a88dc58916811fa63de87e88e9321743a4476d8022446c3b65183811a077c8bb513f80ca44fa8c0c1d501bd45fe06380cb0b451de63bc82908e6f0184023807881831cdc06050bb8086018485d517d808e40828bdc047209d45e608384c901bd45de0838ff58996037a03ac0ff0042006403a413f827e005c7fa407f809201fa8bac44f09c945ce1de8206a11f1f4c39047318182423c39851718e961f52823c059208d45be1f684948ecb1d94060516d85c242ca8b5c10722d11f9642f87e4a2d3023c17680dea2cf0164060873110ba1c84039800322a5459618a80dea2c7040c100516180ca0bbc06f515f8392021408883372199457601a80a08e73030439c8815107e1962387c0eb09761c3a823c273208d456e259805907da113c2155047a08e42ca39ac0c10e6a1c94039473b8e7603028acc6ed0741)) (q (ReplayFast.packedGroup 6 0xacc19a4227844e08a435352ad9fca14cc2c2880b103216d2955c08705b24422954c21904c91c1e02e820d0e0d4a9e13f8f72a54b0b9c0e887d6858703e416180aca547040c950c1d701bd4a7e08181d901bd4a7626b843ca5370bb415f929984360a7a437c86f109d4a5e24f849d1b0d4a5688b8feca527363c0a88d74a523443c2a84341820a03dc6c6433986721a2c1a04ea988c2116c754528f8c1a0992946c2f107614a2e1788318a2af455c2725289903a212a943c08f05ee037a937c10d022235da391c70b0e45493e16c820f05460a3a924c4c30bee10aa91dc0dd0196099400c8078a46b076c4ffc1190281155e267855693db07741b382f70761272e1b387cc936f41943e1497d8b7e17824acc5b5115f207443b44a9822a06021adc4a924761d74041835b249222ba254d23b06b622bc4be89ff010a020c254852f139616240f7909f03321d5c40c44a992b212a44db864913da277e2e2927892b348ec4be89ff0db2212a499c6a10bd10d6e1ad89df12fa27fc04280890ae2161c93a880d1006272c27790611265242627c850c86b70d6c46ec57f0dd10d6e0428083010e0dfc1bc890912b20c7c1ad87af0f1248d446e505385f2414a2abc3f9087112a6254812512fa27fc04280890106155c2b785810afa22bc4ef927510261d7c0cd45578dd2155c37392870f071a7428645578952020c04389b70a16155c937857b115e401c484924f0f062372927d0e9249d49be2018083011226dc2548557095a1fbc4be89ff13f31b6441a45578a16155c4fc864d12121b5c374837b0685266e369869b0bd5203e18e879f065d12a64cd897d13fe0214044808324a6277c944856f136e138493a880f0fde12ac2548649080649ba944c50f0d3a4a1e2ab86d313f14a162c392778ae216d2929c57d09f2143a2abc55710a24a122abc55713da494c91d897d13fe1b64417527389f2144a936c38b06b1155e942885110161fac2ab897d13fe02140448083247649cc93a89df0afa144c2018419133626dc27084a8a46f14f4366510b863a0e4419e4557a21648dc2ab89df09f2442c2b7812512fa27fc355928312b20de40bc85670b06272c7f78851109e1e5c7f8927724da41fa2abc12512fa27fc0428089250a21443cb880b06621a5c2ab859113954a167f789caa50749ec3d6906522054a0614d9044a49f49ec927527f8b8a18fa93ec3790dd149ee0428087247949b61c1836ca4d715fc93d524b8eba212a885d24b12fa27fc88584f924e6277c4e5880b0b0e14cc40c85b2a217492c09280850112020c885927d115e066c3ac875b0eaa214c3f7907124d614bc2d5855324d949f6925812512fa27fc35585810a821b3442888590f2e207488185b312b2160c2c389df24f705e42b3510ba49625f44ff86ab0a82442c2dd526d93be15f428689b7080612a2925d24b24d949e620c85e8a4ef0c6c198526d92fa27fc93684db12fa27fc35586cd109e3fc437786510cf549d62c38552a4e7021404484ed09f215544ef52718d2e0d6a937d1dd13d949b62c489caa4d725f44ff92698d561b32933c7cf0fed49960fb85baa4c317242e38030a46715e4919524b8a66272a8b2c30d22c948a633680dea37b44741e147f38fe61e2c15d497da37a1b8c4be92290f62160445780830eba492604281ef033148a692489ed237a48a40428087136e193448485c50cbe1c0432083830536492a92fc3830785492692991bc92fb497c4ac9249115e46f43718085010e4984484904312fa0c7c919835b24c743a43aa5261a46a46f292fd22924be27b437485c50cbe19041ae8700a4bf46f4325890924bb0ddc374525985361902929c649136d49268de86e906fe242491ac64d136d46f60428083010e46f42b78579115e1ba41bf83791212256418f835b24b21eba8ded249237a25f49298959246a1ba292dc6e50d0a1b3291ac083010e48d41bb875b121249663c488dd857608c446e52578b8a17aa929c6dd010a021c92952558dba494e430831f21d20d6a928d1170d91493e374837912b1493614d836aa4970d644ac5249a49216044575249a37a25f4919875b0fde022404189b70956136c923c65f0cf546f691491bd12b249161d3923ea4870c4c33f51bd8dba48a40428087237a0d64920c383247f197c380523d863e0d6a91dc577136d48e688b86cca46702140419230a453272c35f89f90a6624cc04280890106021c914897d1fda21443ab87ab10163f9c7f2895913be48d4374856f0afe48ca91ac379246a48de2bc88aea46b02140418379246722bc918c1f3033148a64e586bf13f214cc35480852452277c917d12f244e2032914c93324522564916c375245715f43745229810a021c192835b0f5a489e42986cca1ff0bdc1b390fea44b01743ed90d9216e1f5c004825aa447022425f881ea443022c07b80dea43f005c121521d87e611b481f521b809e430a90cc1050409485e86f87d4a42b0fb422a908f8856423c039521389aa074c2af859aa42307640828ff48fb3016c29188690fb204f2907c2dd077e0e6a906c03b01d609fc22e8072a417172c31f520985ba0efc88487b90735481e0ed8119030148162fb8654a4071a9c81a80310b8e092a050c0e7007a12940504185830206140908564a4031c8403950d785c208441a9833721ad47fe0eb8206a3fb) (ReplayFast.packedGroup 6 0x34246808d1112ef17ec316897b25d225da1e3cef50b7220843e4806500c24bdc6888efb25e609cc1e352f780ca018497b8d0104ea0f1c68152f784fe4bc41e3c3c70cf20e0c3a348c581a60314103806700c2232446281f725ca342c78d84551e454bd668082751a054bce03280611e0e3442978c27704fe3bba77cc06500c23be468782771e4d448603280611c32381413b8cce9c7738ec66a82771c513bd603280611a163bd413b8f229e63004c01091210685347e032806125e24bcc79882771a3d4bce032806104e209f469652f180ca01846b58f7f04de3d4a977c06700c6018474e8d45029a3c2a976c8cd027622ea975c06700ca199430c52e980ce0194973c5c30c2d4b9606b80c509d54b8e2ad849aa5c3407c00c90c6a5bf18ec31e8610a41f070c90752dd85b6434296dc00504b54b6684283c2a5af0ddc1b652d587d2111421452d38a66298a968c20d259f0ba412d51a5a34a1fe26fec0431bf942d602490b4a58f006c0118029005e3fac28852c589ae10e2783cf0704e63bea8f6c0db0196081a8cec5cb0c2145661fa849a8abf157c0c35069a146431a829c54b02dd3e660e882eb22b13e0e0e3811102793d1e02d81cf22113cde2b090189d9b0b841304ec7823a05026fec0f500f1374612d89d993b21dba3c0c28f0f02276641f8654936726cc32a49c3883e01442f649bb83ee46f436744a9834212a24b1c6370d4d257642888230bbd25562ba86db064a059483449518aa22026404819892971afc369493986ea1ba2496c6650d861bfa48bc6ad0d91243632684a691df192447748ff890a467424448f3808a01ea477c4070c52177a46fc1d7250d22e62e291c520a618fa452c5c30bd12226326809b095f20d43f784ae90ff15c42c3854e882b105420e8030891b192c119830305790a2e1c883c28513013c05841b79bd2025a0b4c76120ca0cba0b3d1ed00e5025e04b816712ba245c4798955129605a4428882f0db24aec4b141698ae2230c4a841679126223a04cc7ff0a51025e44481b7112626ec46189e5121a21fc048808b010200540478027011a47144f8824b046e3b346da8f471e6e059c0b48099012e0a24145848c8f4f0e0c2b6c6c30f4d06de44988b90ada22941be80d1019a022c047808d118616040db88ff0b36374476c8f8306a60a947cc83d31f11229645c88a50ada22e444988ef01a2033404689c30b3624e22b6c8930ada224c45c86d50d7e270c2c389d89173224c45c88df0b0624b47488dfc925b0244046857f0ad1237e44988df125a3a4635f86d4925b224c96380d1019e03341dd85a11259383636086d4925b023c0468ed91f320d4c09d8e909173237c44980d1019e033404688ef0b3624b435f83bb1bfa3b647cc8397258a059445c4dfd8b0a16244f54da582763a8a49cc1651db124b644986d491df224c2b6c6d501a20334048808d0d3a1afc2d0856c91bf2224449888f1271227e94485b4911f1b54048808f0d361912444c8931112226444f888f118624b40b2808b011a23bc6d2489f9112226444f88bf118637f436e88a98dca1e7c0959102913f230c4548ec70d621b74048808f113e15cc41788510d963834315861d11bd4b3637292cb8f3e448e11b91009d8f0244047864b1c1b471445648bf8c9a22fa491c6510de1237e048808f0c8a172c46f49038cba19f2477c09b124522264778893258e230c4818e0d0b0222240b28ec69c1b230c481808d1c1a22240b28e59027623fa763c889019a030c046820103de3b1a706c08b011a0df40dc81252246402a483c091011e241a704c3311c0f1e7c42d86cc920f19248e289069bfb15ec2ba89ae9bdf17846f5c8270f3537a61bd808b011e0c4c1684de1863a04ac1984dad863a0cc24a5cfed0a66252a4aac091011e192c8e2895493672054884448f9c0606346bd448d891a123c85f491f8f2e4402449c893069123460478dfd11a206340c78e0691a337f4045808f1afe062c6d648bf8122023c32589b29127224c44cc37d23e9224e96388930256230c00a80c3203e223c4428899114a04ec45288a901a203342cd85350b0a3aea449c025002a04cc963808f011a22fc4478893064a0cc43ca87a1114a0c947064899918622a406880cd0a8a2264452859b00e204ec2c28cf291870244046857d23ed22fe45f8025002a04cc0678027218e030c80f92c70116023446888c3129604ec6f38ccb1bc209cc1ed8dea91a322fc01280150266033c01390c70186407c96380cd0116023c0468de9027608040f78e0911a122fe012801502664b1c045808f011a245c45f8de9063e0cc43ce871b0eba15e46f781ef032e05840b28071125a247c2a292529bdf14bc0a79253032e05944964de99bd237841e88dee9c1b1af409d8de9067938267028ccf1bc60cdc1398e0d079e38226f0cde11aea06346f14de99bd20d4c6f050758d7a41d28f4c08b011a47a2964c015004e090a963c0cd004a0502762c835104e177a6fec08b011e02346d18ec5032637f2962c9eb072e24b290ac4bb24294b0e00a802704914b0619e92bfa56a1b2a4d9d1c513654af636e882ea577024404791daa56f1ac495b506ba0d621d295cd2b506794ade19e86cd256b1c7442d52b3a2ba0cf241bc83710e94ac632f867e9b67063c6d952af85de4aa2349c6870d26149a159c797105e))) (q (q (ReplayFast.packedGroup 6 0xf1e30c844101ae03146b3850913320184220850901ae03141e38cda9acf019c03093192636392c6b38cd8a637142430c4d5d8d5e1b3230cc61926324c6c98b806700c2356c2d48d5ca637114c0338e4ea1334264365531988824b9298bc06700c2114c8259317089635aa98bc06700c2412c6b75315842243422f3cdeb0bcd114e2298455089e3f6238ac2e10e294c4e4379110a6230ab486e530fa1de096a986c26d25b94c2e3c78dac9c0f381c8814f17829a3c5a984c68b06613f564288fcf8f2e36b2727ce4f08c2118c7ea4e4f9f9e11947e84d6788c639424ccc44f1c9d084e10a82130e2d186622080d7018a01844cc86191ace336e2758cda9acf18644cc844100ce01846b392e51ab54c1e12a88e2a60b111c6aa53038dd61682980c5c30bd53bee77d8d329acf110406b80c50c3213ac6b34e6f916207cc4c04d679332001403093011cde359a980c061133214246aa84471ad54bb61158334a11f1f943b34e538b7e177a30cc6191332110406b80c500ce394c847846508ba4bb4033850925ca3ef2976c4eb1f9d423e22080051cde423a729c441000a112422a84531ca6151c7e54e5388a6115430c89990882035c062850909d63f6230cc9990882035c06286191c9f11542758e529c5f1e5c19a4619800a035c069806700ca38bc7278e5104ee186446d8d1f0b41186631188e28c2b186434d8614a5d707046ba50d588a63ea2707c4491f3d26664cc846308c2383c220908f800a019c2a38fd49d0b1a5c3458526933300144cc8e6f8a7a14c44e7499980ce383c03089991ab9383e0028061089a113c22590d51add347e36192ea9a1f0e2c84d4cf790a233363cb832e997f08d48804cbd997a333c65d818d199932f665e8cbf031e33da65ec193031632f24ccc441000a151a4cac0d3018a081c758491d9a7e3512243c79922050f1e033806119c2113466c400581a624740628207090e019468f8999000a05340a4854512ca383c28488c9132a0cd43cb87c107920c0413f8f06800b266468f80d3123a03141038487078e3a1407680d701a6019c03280631cd639b47328e5d0b4209dc25a85fb000a398c687825a9cc7003c001908e9a1f0ba41738e6f0dfa398a4cccd1f01a624740628207090e035c03092ed1a1e3a242d080611a22019c68480651a0217ec975854513314bb668f891d090e3a162a28e849a3f034c48e80c5040e0f1c9768faf1a3e4bcc09d8ef4a5e7019c031806119ea113467652ed80ce018c231844f25d33acc0a68f209f5f019c0308d11089a34227cec4251ac1265611582350bde2652798c37b06260f92758c06300c23ac278fc571211534fe227845b1f3924762438545123926d61be88dc92ef15fc821491d890e0f1c0318061123a25dc738844f089a33d497680631ce2113c030844d19ea110c6ac80651a661b440098021136a4ba41248d250a1209b46708d3f028e0f6c68849b580c239c42268065089e34cc27089b504aa10944924e7180ce01940308e711a56358478f827104ea34747988d389e3f0184033806325da33b2738c06700c6118c03892ed1d6525de1e380610daa3a24979844f089a35c248ec91d00c601844bb806511923c7c7408e8b19ce09fc13e8e7f1e6239c278fc06300c2004c01088c904aa266436092e9132a092411a8e7d04ee3392243c3c709b6019c03180611e3e3ebc24386d3123a3a244c6813b1d753ebe78f83c71f5e4c0245dc33711754c0603380611ada113c7e951c1863a47027aec51b1ce13c7e1e384db00ce01842438f1e9e5f3cbc13c8f5ca5ff08d44e252fd84da09bc69e52fb9bd60cba8a5d14b06114be673d8d21029a3baa97bc27302ae387a890cce9029633527d7ce890da534c6743814d1ded0f1e6988e89078e1b4a78fc5350a7e2632744c0d701a63c7a698c3c700ca018c6988cf31d123aec7c08faf25d93f760a68f249f5f09dc7ee4e898a6a34c2679c06700c601846b68cf30a36357a698c3c71f5e018c03280611f0234c40a88e889f5f1b4c3608f279392249412a88cc9e3f1afc2d048c59a92053c67543c781ae034c1e385a111893ac67058eb119ae018c0308ec1828e33aa758c0631c1601846824e0b9c1605340a98dec9c17382c0a48e609c1f019c7078e1922423ac209ec2610e7e04f275bccef1c8f051c66d48c58a8a034c06280631e3e1b44723820725ca3adc46292ec9c8f15140308e4725ca35a2723c06500c63b047238e889d83019c7604f1f8a8a035c06284eb1f5d3be606980c5040e0df41004ec1829a3be47938f1f1d6311544644cdf80c601846798cdf1a1d391e03380631d823ac422a82771191337e0a38cde9a97352c75181491c8d4bce0338fa69eff0e4442283c11ebf1f2443c4efb84da34fa77ac1f712313a160fb89649be305340a98df09a770cc4696d0651035347e0fb896c878f019c0318545078e232468f8d2d25da3ab422a8eb89a5b018c03092ed19dd347e2a292e4878f3a442978545078e1afc06b80c509d623124bbc13b1319231603280610026008468f824904864ba44628d6b1a5a09d41898d3a918b01940318071123a266412a8f7f1d0a09fc0a68f5f07b63bd21e3c6bf118a0f1c0fb80d7018a259403884eb00ce01940308d5b1ad625dc696497b84ea345a1e3c0d3018a081c35f806700ca01841e3896500e2) (ReplayFast.packedGroup 6 0x48e43b0868b26d950768198614a837100c0928512a83315e42bb8a5c8b5f03bc98645a78722169c2d785a507863d7c42245a787223fb49d2884f0b4e3fc442254178aee15e452d5415824a494aa09c5770af2290aa08c1f30515503e2be84f900aa50360288512a8170c0c8065409a0ca4f7a38cc7190d95501e1c891c0a80b192c4175403846e08d453f5401902a1f6a83bc6ef20ee16ca7f4c79f1fd14ffe41287c2a12b0c744239094a70b07cc9c253fd8a4636429abc0ff26ad4fee18e9325065d4fe641887daa7ef08d454753f58b121bba8c2c17d075e46142b347bd8f7a213a9f9c64b046e43f62df86ad21f94fc61c19090a7df37ac19a5135a26a1a0a8ebc10323ae0c629f6c23719ef33dc7f653eb8db21b929f4c6bf0dfd4f9e35d861d22314f0635693c0a7cb19449f1c3010d014f8611b93df863a0cba9a6c57f06f24d329eec22b26014f6e11b8334a63b00bc00d931ca7b3026c256480f901e1b929ebcffb05754f5604d884b0fe212b298ec40107ea4c729e9c1f322dd4f4626d84aaa79f0c0433e49178c3a245a9e6c04d218603ec341538587224e121e2c75f0f9207cc1bb904506d6058c1c19231078a024c18082d0a0ef194483b53cb87061c129e4d0970d914de62639378a78f14040bf8566a78b08d44be53c38d3e41429e0c61d0d954efe3248d66a77b192444f53bb8b12227a9a1d3430e054ee6822836b03ba060a81cd0390bc133de18e8cf6a4c7498c93d53b78c5e188c57853b582ca293a160c2c10cfd117e22f86cca76702447f5850d0a1e0fd409780308a9f16442a753b18d6a164484553af915e16ca9d6c1ef14894eae06d83b8a753162463352278d56489a9b7c38526dd4e9e1e389a0a74b0e449b7535b8d5e4d6a9d1c1dd076d4c5e98b83c8a74304941985133a2661b329cfc697065d4e7635b83910de14e6e34386c8a733204443b86eea0f741ec8e153978716444483791c2a72b1b0c30d539388024e461fa85e8a71f08a410d85eaa71b41f4378538b83160f0a9c4c22b080617b29c3ccf70d9d4e163cc8daca6d31b649b45309905e1d84428906526121b2a9c1c5c31df93e260f9819c9dfb1b043084e2f9f0e3bf42d68f8888bf38bc428445388a6117a9c0c58726254dfe0798730a6fb0f2488e86caa6f7006c124537989a619fa9bbc0d9040d48f691e907b220121be43786cca6eb16242da53739006149a9b8c4251c993f567ea8feca6df46f47f6536da0ca0cc29b5c1d301bd4da641788512221429e2fd90a6a6cf0e2c42a536583e6065a9b1c4710c294d8635f8702a6bf074c1025129a2521bc29aec6d90d5648e29adc53324714a260f9928892a315d44a848898af622224ddc541137547be0e491ee89ef1b7427b4d678c3a359a978c0fd00f93c1e9788f06a6b303cc18552a580ba4a923ecc1cf0fb148162619204a09312e4824504781d6411a9abc2ef25c1201622a8804a0a7072c82951fb839e47ea6eec0e71bb94a8e17892a2a4eb15c493a428d85c60a327efc0ef1fbd4d5625f849490e312ec438486b85ca21aa434c05f10d140962b89024a67b15f499e53538446099a994c1df26514c7e0ef931ea51f0bf49475351872221128c5c1e5231548660ec921890bf038c42f505186ea41422afc1df0abd241e3268906a0030bd4800534f8bfe398a9a6c1792697159c3528370a693135490e53478db21b6c4f453458dba20d29a1c69f06d54d0611b82baa67f049419a533d82f24caa99dc219218d0ae67fd82b8a6731a7436953378c4208cc325897ca66b0bbc13453338c4208cc3259331850625f44118772a5b700ac00b8248a09708641334ecd87d210b2765c0fb015d398e73192da9b6708447664da99b5236cc7654e4f8d721abc35a8c8a88a7114c825445f88a635ac22f8d6e88a7114c727455f8242157a997c20d05ce0962996c29905a54cae27c8566a13b15d484e45cf8b9e00c2853c6ab214e1bba7dec3bb07720dd41b84f2f9e5e09cc7de440d808211642ee840ca65313442b0859ea64b4c941188235144d4c96504823714314c660818206a5e70a6c16652d585de09921cec6d90dba0e72205c457094a00f425a83e90a6a4b543ea87cf08154b960428111038e42fa967c07d00f6032c7d7c01b207d3ab632485de9acf1ab42df895d0d9518662ff92ce878f018c03083c70c32110406b80c51ace3ab42758cee9d5b0f1c9794d6780c6113c22a93191d710f1e1e381491d5a1864220806125ca359a756cfaf08823ab41e380d7018a01849948149264a13ac6855329828e0f1a993c6ef1fe61b327d7c3c7028e3eba986c20d26193ebe30c844f1d5a3ebc992cef9264714143745289a51216ea990c65d0c294c7e2b08182a63b090c2f64e718cb20f3c7384da98326062c6d4531b84e6238a98bc81d0f8d3ab630c844125ca4c5a30cc441078e1864972814900ce018c75649999332116c22e8fd0a60b09dc7904ead9d5a118c7594fbd84de3cea738c6eb0771336e33c86148c3301840338d4500c2019c22092e51ce2356a1e3c44101ae031427583c70c32019c0308d6719b635426b3c8051ab2110c6b54cdb9ab611646b04805889a4c1230cc0d70c320314402461999b6117422d861900ce3f4266dc619078e019c98c89999f7a118c7df461988aa113c22483c70882035c06284eb1f91)) (q (ReplayFast.packedGroup 6 0x7740c3521f8056487aabac5c50afe495cab69573a26e55c602a85e8aadf0fd40184cddaace385466e814d1be51eee1cf8657107e1eeaab6c5c50c821914330956ba63a126aab4c31305a9559eab28cf102a639a2ab2c14702923432ab1c3491e6141ce18f907287ff0ffc24d549f8b02527aa8cc5c52a31558627c949eaa1b0c0c57647998f320cba0d2c1a50dd1393e727950caabf0bec132417182e206d40ea8122a2171adc885552d97e20e145d754abaa5a08c4a55555d87160f0a48fc91f2949556e2e2927f0c8a086ca9d5559a7be4574885555787164e4248fc91f0f815556097949b82ea526aaa9d53d150155463128b2ea5731aac95c9268aa9f2b3c2708adaaa5b161c55e551daa3a54b2aa6c38b16c1552e32682bcaa9307dc896554795462ad41c28ac4aa6b08c491e5151aa6a454454955458fbe21d2a8dc4f92a350a061188280aa8308c4880553daa7a18bcaa05543889a118c6a255418c462a2aa9fcb312a7b2d643138a8caa771914331829eaa73171432291370bd554de5858b15161e3f8c5865519aa321902a98d5310d0554d61c88397154954ce17e8264aa6313ac266867c9fe71aac7f953278d564c9aa97c1f72a5715dca95552d97760e5c5bb552b89c216eaa94c37f23e9549e23b952586861b5aa91c9e70b0a2752a90cd4d1f1609cc7b951298b023fac018812f0a1d0d661c5912906b1547e1c58354aa3b0e441c58b6a9a6f1e9443a497792ee3d6c13b8d36aa3715fc2b2507ba2020e2c83d551986fe171432284d30bd20fd446e849aaa2f16244a3507da0fa4e72a8ac25520ad4e463cc9100a69714042b351c1870a47024bbc27504fe34a2011c37f0b8a0a6c320802312ee05e42bf934b23160dba4bbc5c5074b0a6c320864509a64e4424d402392ee0a6c2e286450c82134c048849b00460a6c1bf951507460dbc0b9866301bd0e8e1d183a4aa2b0dfc052831105a1544e2f3832e856f08dc2f28787056d54465fa813b16d9515e11b9456aa1f05e42b5550d8d6631d2a85c0c9018e0ee2a84c23716b1417e2c8905eaa0f04ec750550585e20ee282fc4ef20bd540e1a186d4aa031e7c9cf54c7a98e2182a71d4e3057919b67af86f0875b0eb43368700a9ff16042875433863a50cc94a54558276329aa19c52f2866143a2e7d4550bc117362e685cea20f441c29445518d2e1542a7ec64b29f921be355886ea44f1bcc91388748133026442754fd846e1d842f2c82520ca0cd419781250d2a179428954fb83ee04ec730522f8a6648baa7cc6f318d553de3c287c0a9eb07dc8b754f381e61392a78c64b046e1a2aa77c665125a19f43b1867aa12b1ac484a545f8662517c29452918d6a13bc2c8929120fd53b64008528a7ef08dc9fb542b846a50aaa75c237281125664ac907e908708dc18182b68d131a2442154e982923a622f2c4030bc9446e2c3911aa9cf4d4483ed07d27bd539618e94dea9c71e2c41454e181fa06eaa6fd08929bb26dc19854db8f2e1d0aa6cc2550c01535e268859aa333019c8cc54d58c3e25f28fbc58102f247da92fc58324be4d82a69d3df29a308c4565545d89de5172a67cb1f04662af2a2ec58528ba44baa66c2fd20d1532e2f4805504853fce3668ff30de148be357922ea993036c275411d823a050aa2cd4591fc941de40c887320ed531e8388550a98b07dc44f50778d6a162483b54c3a2f2530602781b8a97f13bc2c29060a97b52742b554bb8d6630c2a5cc0cb0b4152de41788730ddd52d62bb9368a96719ac273867aa963160c38154af863a0cf2a56c1f70791416e82d86cca2f306d48bc81b88d17496c3cf868b065d52ae2c38b1ea95308c40b454a7863a1ac419d54a586060f0200ec08d003a5262a51d49306d5509e3559426a943134426993e8a93f151c286549d89a216829b9d3731035526e1bc948d06da075c0da549986da0dbc0479492a92f14d45a354958186033410391e8a9270c9c1948030a9231b34a47c6b10d5e2dc29e1d3c3291152360da81b901ee081aa45c3830e05496e42d925a8d171a443459238a9130e9c38154878f3e15dc37254858d563822486d0f11219520e270890ca90315dc9ae547f8b0249f29d0c4ed0d2e4e82a3ec69d0a061b4aa3dc231065d51e630b861328ef135c81f5475824a38229d0d3a10a2551ce11590e28a9f13bc2a7547184624f7aa37c82f28db1f041e4546b83e6512c0ce54698b8617b2a33c09b192d51962c4909ea8c70ab419a546183de227aa2fc79710015176406880320c1516e2939459900620329b6d36d0d0a1a447045457a22233367ff88510d2a3332a2ac68b25f5514e42d8feca8a307bc0cb544f8eb21d7c83286e50d220ccaa26c6d90d56511e3249446a8971d643af90650dca51263488330a88f15dc91c53658af24d92a1ec64b28792d3611b8b4ca753161c9d454458aee15c4629544382564e12a20c5710aee315aa1fcba1182a0e44642543d846e203aa1dc237046a2a32a1cc5710af229b2a1bc853278105860388160a86b15c42bb8c58a867049483c543189c216caa17cf6d04e6351aa16c5710aee300a43fc69710fd50a63559428a85708dc54354298d5e31b2a13c6ad0d5e31da9bec1f326f95096351836aa8374194412833328361792a11c57d09f2143492983f500a61082a10c1251b59507e04d9230a6db) (q (ReplayFast.packedGroup 6 0x194030801f0026233409982010a8204ac0f78ccf08be09bc70242578b1223a429989bf0d3a0f1c6ae95a310a21e5c12b895f0dba440c092812b116a15fc2898419137a27cc2bb864926b5095e91689be806f160c474869d006e26fc12b8589078e568c1cec5331aba216438d88510f2e15f41ce81250256144c45a841924d626f44f9895f0aee192436e935a873b056c88181ef12be49ac45a425791d200dc354869d04ae1b344288797078e568c4ea89bf0b0615f42b3839d02f2545c8819101024a144c20c92ff11990e7606980c500c6007c009959f1141095e1e395a313aa26fc29785a51212269c20c89c5119a18ac3249368806f23a435486c3006e24944e4831d119a3c9c31292bf067d00de36185830b0a00dca9189dc806f16142c588e90a661bac1de86a900c6018474186cd109e21643d087ff103a14ac212839d063a0cfc95b85fd04aa095c84a86dd0dc23234704839f006e1ed4392807302a603b42dd439d8d5214cc366884f0ffe14ac4288797077a24a4abe85f30d52018c2ff85fd073a1c5c37c8cac8be701940318ca50e2e17cc745439d80c601842fe871719523234197839d04de1da4997557d863e48b44894e838b0a160c28e952300ce018c0328e831252234e12a88d2aa471a74ad450a78bfe429a04cc86f066e02646ae4e8980c60cdc75149bfaa4616242c389be93fb0f1cad148e980ce019403183c72b42001435f86c11d12565cad185452b561624ad389fd11d20954abe8e86ab571a744ea8587137e56a62be959bab36159aad3c06700ca1624291851913fa23a412a8f7aab4726342c489a0ab43019403189cf0692568cad08e80ab470d24471806300c2568c67595a584ee3a92ad1c9cf2b4304ec49a559f826608040f7812b1bc556765018589139d566e069801f12725666374837d0301565e4928589127556561a48eb0ab1f05240a38d10ab171b7418f8716a4031e5c36e831f0e2e20bc2b793a08e0f00e438392008e471c8c039557d8a2e3a0aabac325070a0ceaab6c65f2ac30c4c33e524d86ee4932aadd25905365092a87c41911491db6106876d265d4ab62b892aca6b30b7c9ac546d8afe543a979c37725e54d2e2bf934a921315f448450e185b6438241ec2eb107948260e19208a5ef09bc97b50d38bfe434c30c5463a8c60ac636f82b1056651b2a31c82f0ec21f048329463079155562d988af20fd55462b98760aa8b1afc37f82ff26c154fe0228078aa7b53bc2b65537820a43da84ed09d20ce440a8ded1bd0d9548a60958e088cd719ac914552d8cd6037aa8dc2f3253d53761d583a901bd52d6a6e955ca95707cc2bc85b4a93739146a481491d41521e2c38844a0031904800861a81eb1a7434f8122803b0de406680cf07720072056c0f50159171e2e384170bd1393e3558e4e876f07941db538da9264e32a16c57726b54e9e27c84fd030d119e2c0900708cd4e362c0955500614de62e4823f0bd54dde0649376a69b074c0c35203aa5a307a88ac1d70361436e018817529313b062c4911496470e2c9c6910088cf2c8c44c84670a5e55d427c9253290606842b58567092e168406390bd2a612c8e591957524f9382e7058d051d82335a5a4c31f2b152c8e2e2934d0bd5247e118891e8fc30a8c1e0446791321f84aba8467274e229420f84170b861974aad890d293649fa3f0c5c51646119caba8403083e49f49bc87e116922bec6328bf1046219347f1c5771d0b1b7486d4b498fc213e446185c5274e17ac115921f043a480c35486cd10a21e5c5a4910117a92d2632685770d151f865ae8b3f2aa22d6c59986cf10ae1f847f18b4888cf119c555c8a52602170c20f9137121b197432046f584564402233c5c52aea54dc55588992aea54e436c927d1d0a100c2e2848b26f213e423386d9285a1bd41188acf121a2b6a37ac38b20f64d9c880828702c61e5432085671fe219442c186f4a85b2f1c5e9890d89c219342bb890c88cf2cc45ac953f167a2c5c270838b168e1bccaa28466a6f3107ca554e8597762c94602958f22021934a434aab95561714591c5ed2aea4de2555c8992aea49f4591942d083e17142f5822b226e190432893271fe60e2c2c48e85155618bc5df4e85a4d2213c3ff8e850c9a52d2742cbd1177a2f2c9c38589084a3a12a55d57d24ad520eaba86e8a85b100c44c9575164649a4428879710a61b6493e9483091649fc32893270b06546ca1687610c9a2ecca559100a9071faca9e87eb0f2e44041188ab929062adaa9ecbb31762520e2bb94829647171459195378bda4de693e9561269b55b494d9378964754f493488570fc21714201841f164617ac89b957d0c8219449938ff30b064d34a9b5593850e470aa9bc38b2a6d526e048829d292644a4ab7850929352c8e58d8b1916463f8c58e555b8b8a4c0432e955b0c824004a0e5591811a023c1b8558f84622b0aac6c38b294955be048956eaaa707941b65551951e18bc599553daa7a5544aa9558b87160d5aac4c04700f54d2e0bb934aa9970374a65558785da0bcc32055858b8a4c0432e9583a5361902ac0c2ed053d55fe024807aa993031ca6455398b8a17acab89538a17b036485e557da26e55b2abdd2572af355b4ab5d1370b8a55c2a65c0cb0631377601e8ddca6f3556c9bc956a843b1a8c10e94caa6f319849bc927eaaef) (ReplayFast.packedGroup 6 0x84c0308ce300ce399406a8057016a02cc07580e304b2397c6cb876705961c2c72d83ef065a1c5a458c099006e522a450c06700ca018c72e85231de514ae29580371142522448948a18a6a161406980c500c6018400f8013040e337409988a103ee24f499e89729143019c03188a08a5714d44d5803701a60314033806300c214a429582072ace21bc4c081f7114339a42918f1c90df1abc703452b80c60184381893507a21abcab38e068a5300dc369439d800a24d429a8d5d10b2207484f888b0b02417400280d3018a0d1c48c82070a51067e13c83e90e0d026604c819f0a560e74898819e873b14bc6ae884f1fe20f1c06b80d30b42018c450886f134204ec75189bf09f20e72450c52f01ae034c2d0893b00ce01942c493271f4e3dc432890a70c2a24c2437c0650b1221bc379452b833e0264297852b024a275493488510f2e36b449246f98b964962295c099033e275406b80d30b4214ac29786f924d2079c42c881d0b6a15dc4d3452b878e26344ea86ab0db214bc4df84f90afa144c20c89a7288e27120cfc19f139e001429580988df3018c66f86f91c2e05346fa46f98292054c735419f8132067cace852b8a8a27f20cfc0d701a616840028349033d082635a906b0de5067e0318da5126902660cf809901ae034c2d0820924a626fa104c06300c21be20cfc541033e14d401b852a833f067c04c80d701a6168401b82090a571b4c4e7420980ce018c2c48cf31d760524814419f813200dc4ea806300c214d466e81e70da6280c6ae8859103a494c4df927713cd026601b801f0026049404c89d50a6a04cc0cf86d31405067e4ea80d701a6168403186af1c0e35744af8859267a20744df89e719e63aec2b8814d0b69026606b80d30b4208244df80050132273c492819f0a5521be7448f708a57049484d8fcf10e5067e49285411299026610489bf01ae034c2d0809901ae034c2d08cf3000a03140328063033e14d47c08ebb029a3c9410383db26363e320cfc06700c63a8c7d9851b1f4d026600f8013236a007c00981330a66018c75d8cf3029a1ad429980651f02018c75d80671fa6147c04c812501a603147928207033e0ef477081c7022214ac0b6875110de1ee470382e7073514ae29986b50ae24432104c0d701a6168410488a119e6001427c857d0ace018c4ab852b116214d40cf8fdd1d75255e679853309f215f42b380631d76007c0098133033e3f72450c00509f204944e7852b1142150418f94848a57007c00991b48413035c06985a1024a00dc00f80130a5646d427c858911420c7ca4282088a571504104c6d32b3900de01b82090a5e255c36380050d7e261c4df959724a6049429a89d50a5653924abc2090a82082429a89ce91773d7caae4209806e22ec4c38209000a265449a80d3018a018c4ab49959176082400289ce841300dc45d898701aa034c03380650412273c35f86c10772565c4e489d507220f1cad185451f723ddc2fd8fba92af081c1a394fa8413265445d959d006e1b0c4fb869d068a24d42c289e10b060354069806700ca018c4de8e9d1ed20cdc4ab83b124d639bc1048f0a937b01940318523260e3a024d5c06700c63e942918ea0932b00dc45d89870b121afc49d80d3018a018c10381f7027639843688e68930f260400286bf130e16244b648bb806e22ec36386a912320d1c18e9475132922ee35486cd10b61f24363803701a60314032806300c207dc844820707920d1c6828ef11cc209cc45d4947870a17ca450c8a124d6251a4abc06700c63a6c2918f9091d315dc41748d390b61f2442c881d03f216e407983c88a5725b41c889248a5307dc788425786f20db201bc8e9006e095c295852913aa279c2778fef109e1ffc830893a8a53255c29580d701a6095c2d0803711d21aa429486cd10b2207484f8899114114a636383bd0d523fbc4379327109e0bac3ff88d320be14a2469c06311a624a2294cfef10b2207484f884f0ffe21443cb857109de48bc2da8529026e051c881913c92af1504474494d80ca018c7c083371d75234e1a48da48a5715f449c80d30afa14ac00f959891371eac2f946f99d7635b40a48e548a57035c06982570b421a744694257806e23a406b80d30a56095c2cd86f7136a1aa43668859103a424c2bc85771135095e474852b006e1a7412b86f9129a15fcacd494d8df21a74069801f0302234e2be85668ed3059489746f98d521b0c3668859103a213c3d08851224e0e0c37c87690b6616d407888d3129a202c3d5869b124a244c7f291c309160a1c323494d8db61ffc3d0880b0f561e5c02b831d06760cf44a689c912ae13bc7f2912f220644048e1852704260fb425d803f05c24b924a6c14d00ce01846af85ff1ae5234e49489dd063a234c19d47698ae215dc4d5452b8d8614cc3b489c884af034c00f93c3245a060c2c08938806f23a401b852b04ad1da61e3898d00ce018429789a7090a0f1c4c6840308324efc4e2452b8d5222643b4852b0276222cabe85a4916b0c742d247698d521a7c069801f030641443b4831f116a169445048b58b0a04ec4944769928e16144a645f3863e0d5a12bc8e90d521a744df825713aa0f1cad185f32a2e0c7c2a085a51c122284092857f0a2610644d3944d138917ce12b89bf0b0623a4354869d24d614aa2d2c541245114ae45080d3018a))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c7de86a31e4927c613b827f04fa3ca2473c9f111cd3d7e2bc86dd1e7307cca3749f1811e3bec4f88621121a27ea6d5c37f23d1345e0c78daa998b1e5c9ef4cc1998a345c66082a3198d345e15282a71a2d3cd62bc92889a2735ec2ee8d8692f725ec6894f27872e422a792c091011e191278ed0d908553456047808d1a2934d6047808d229934561ba836e90d321a48b89052998b331468a82ad1a691996361866523390b0632f82c100c50cae017802d06553c463718d978c56365a785c5710af228ea14bc3771e160a5ca514f0b806205fca4c4f098b8a00b414d832924b2471482284d302fe126a77dc08f0122471277cc29b06ee4bcc1698ef581f2430a336c38b0cda5572779c32302520cc2770c579105d02661c580992ab93ac62b090269d5b19242e74ea18d621e3c9ef4e9d8d2a0cba450c8a1085d3a2e88b93c09bef192c6fb4e898d6246f2741c4e90d0524ee079893a9cdf172c3204e6b846a44ea732c6bb29b132a632f867b195219f272fc87b266a19f270acf731d4a0cdc7cd4e0183a6458a6fdc1d903a64f0a052c0a505a937de11b85ce9beb00648dc4da5809600c409780b09b2f08d42e74d7381fa08026afc4d92a3533ce1cb86b10c4a41cc95a911099bf077caa94ccd8d8619bc3094ccb99963bec6924ccb999609cc1378f3e99973cd413c8f62995b1aac325945699534fa43b18746994b1ad4883907e89e71b9c16840ad8b0213ca021c0430159328e029850c86ab0e5c1928354991b0a6c1b7836b0d46047c98f8644921b172c4864115822a045c2b34b3b8b02144a59cc65d24152cd60c9818b1b41280e7c885fb1ec927de173825e93e7130c9a749e781c601ca4f0c4c9087927767f38385211927564ea8f4d1f1609b47b949d593aa09ec1388f5a93ab3ce413a8f2a8d13161c7f890710d121bba4e7c4071d5927267af828a937f26fc6be49c5803601e20c6cd8f1c02063470a49bf9bf6063470249bd9b0e35f46c484c3041a0fa422290d2935708d41188b04934309cc6e148c5934223124d3c9a702b2053474c49a7935633a202bc9a702b2015a4d5c14f1a79269e690814f19c926860ac814d1d4126562e2899482db04440b64995ab0e45da4c8c227053d26362689158930f0fb42a584949303053c66549738a92060a4b6c2270f9925961e586e892c705346fb495f88d610da4abd2390d621abc5bd4935802e24d24a6c32506ad25060f18144927b2b6404d8a8a8e47015401884170e4524ee16f90b126b124d60168420926336146ba8d771afa435c6bf4929828e360a492c2d90615246608091fc9227011c2f4824891fb088417a90c691f309a406c8144836b52340ea81b491c703f410348d3828a050c063801700f1233626783f9087d20ce2fc92d10ede20cc31948c9a44a10ac458c00b001e4342450d4010ca9226e26284b90b65222e262865a90fb016c02e833e8c071874301487b85fa09a22e7c87b0d0e173a43dcccd0d951c1e075914b00e514ae2c29276883b1c1c59e8a830c4a18ac3178b3b16722c9c2e188a52602107489b852a906f12cc272472380aa092a383cb350e0e2a0c2a2919121422cec34d862124f22ce2383cb270e0e2a0c313919116751c1e593870716761c8c58047358af2227a391c13b063a23e447e953d167e0824391839716362c3449c8a830a0a18b44528b388e470e441044707964e189c54147038a66489a295c90d167514a641b907e8a43134424d451d8b96184a279cfeb0a1913c6373850e884f12642b2440d86f6453a1f7c0552add0f3635b9558878f1adc8358844873b016439a433da146099a165c49d08190976080806103ca3fd2114c08f05ea037a0cfc29f045218fa0afc3cd0dd104de0e791b681a7171432040b38cbe19f204cc89b0f81018e32f8640806f15f49954013806e034c062806500c2018c009896d040e07dc7898d051de209dc466401380c6034c06280131d623be48fa820080c7018c1a44013803e004c44c813280c700dc1e3898d0a8a14a202bc14d1cf500de04c80371296015c29a813b006e018c1a48ea0806f015c04c80b3027600dc00285830e060e0c2c286bd078e0c7419e87a30f4a1eac3e18545132215f427c856702c617cc4a094892112259206bc383296102d607580728167015c059813b00ca018c030834911c633acad28e808167015c18e8099027614bc35e83c7006e035c0698fef256e2144427885907061e5c3d087ff0e362074381833f0b06166c830857d09e613c49d08509016a057c2da85b901da15dc67b887d016502d60f39594816709bc3834057878e034c062806500c6018402b8583000a02cc10380b50a5e21ec1a38919126a3ac497781f71fde1abc09285091cc2341477888d32266117c7848137033d02d629a8347123207dc78740b380ae160c00280d301ae166c49a85351fde216440e909f136a222a02bc099006e007c010839d0b0a015c37f948912520cac2be84f912c6159202bcef512320e7406280d3040e228404c852b078e019c03080570a4634249779305068e15144644057873a031406982071142018c0308ce300ae09dc7364057873a0314069820700ce018c732851d0a4201846718ca3114214d41e38057116242243e187bf0e8a084c0ad812d024e02cc03987212182096412e80b9084e1c8a059c0631946) (ReplayFast.packedGroup 6 0x110439b430985d2130c2ff8f8b1e6e0c227c5c2751b253cde2ff84c321b243bc215800f0c3127ce07982e904e6113c4f94ec783b236426e8c0ef038a324212ec4bb096a362c6c6809104b9353e6a78d7f13b3276438a4d4f89aa0794030928701fa35e40e092351ae932462fc827505b627dc0048dd093ef0b6c02e89b28feb17e40008d4e82cf36342f882db0002459c25a84b9096e36246ca8d9102be35e40a68d7503c61fd2000c0010012059a0afc5f103b21354033860d1afa364c16d8275055619a490880df1b1a03f465d8463115e057c6c548af811212cc8b3415f9b2603f465d860d1afa09d42f881d9115e36143fa8d7502be0cdc6c389f721724832457c4d511431bf48c4415f8c1a35f46c980670556357c6c08275115e3cdc31d893103b20bfc37e815f07711fd60a08ec7023618121dfcd9303d70b7c07984b500be11347c581eb26b209fc13a827b197635f46bd917d215635e46c281c3077e4924005873b107e48121dfc2df0fe907ae0f5827f04ea09ec65d8d7d1af645f48558d79077e36120f5c5f7089a0b7c25a81eb08561fd63ed8815240907ae16f85f7089a12d445082df0bee12d40f58309907619520f5c00b05be03cc7c583090bee113425a805f192220b431986350c96481441f87e30e761fd4a79857703d6162c299889e9f170b7c3c687e324093c1e6c98ec984e245ec6bd4b3fa94a26dca3d47bd8c96192459f4603a7821ef43014e619752306c1c28bea9c97391c5ba83971771391e1c8838b16d134167878d0502a2398271dd51d240538d67f68ba88c0716fc3014de382a2055c0ac8de28e7b0a3439e8f8299870ddc6614d999b320a9c1518d9c9b3336641528e749bff03b48d288369b9b0fa49244dbb8cba19ea6d8c01b087136a66d484e49b57127441b8da98fee1f942484837893a20da6a7c2e904ee459a69dc4d70cf5349e26b843e99df447c2724ced85ca195a28ec65d0a39332e6648f4d1ee609bc6a64cc9999209dc1388d1899933cac13e8d28998f23f44864cc3a08a07741b549a19342332466382751985332613b827f1b7526866e689a1199125de4bb952099533c1c97a8d10991f087412249fd825634ea4f8c10507ae26be0ec820692f738ec4bd8ce104e638d24bdcf8b04ea334a43bcccb10ee27c44bd4999820254fa456c3912a990c66a018abe800b0014447831890ef332c13d827d04e2349a402c64d05751bbeac385258cc619f218cc4cb29921682002c88f0d0619ec89a8661000a1b4c36b869d0dde149437390310b42031c0ef856b2846495c16483188ddf0f54292d22b2061084e36c86dd179103463248c20800b00148ee852f042619ec32e86610ca21a0c2c1888f0b4216640f281df0afa13e491585130ad618ec44785251856310c2bb864901a21b5434f837317921b7444f81f703de2ffc1be8a548a4b1dc4377887310ee1e5c40e8525024a15e42bb8a4906f2440c5de47718d6a52ea292c5b50a4a427c0fb8a4f06fa2fe2292c6d90ee2410ca9481f70a491dc6a02882f088b192459340d186020f545ff81f7262e16d2002c445000a19ec33091350d06034494f888f0a0a14242d081e31c16478c1a145258db22fcc520941317f207bc9de4445931a1a0a109c683100a2634002867b0cc244d4341865d238e22b4222880501a24a7c292821308aa113468585091c8d1496292867b0cba471c456877108aa113467747718a4a19ec32e91c7115a26642278cf48a4b19ec330888f03c61682109c67b0cc219748e388ad1332113c44782131a9e147e0f285a0842719ec32e91c7115a2664227913504260cdc1348d3284271a0c33d865d238e22b40028661226a034494f8999089e34440e080f1191e12d4180888f04d234cc1098cfd03be1682109c2e700be021443687d7084a147c29290ef0eca098410682130ee20a124ccc0050cf6198489a868301a24a7c6b58f23133240b40f1814d1d71266633d8661111e031c2d048058cf619748e388ad133220144d78fc9089235aa4d7c44f08863562222c45301fe01e4024844508a2111c2268fc4888b26bc7e484451fb126be221844b1f9522b633d8661111e168445689991ac2078c0ec92e89333234434148ad8d062344456498d81fe01fa468c0ff00f922b61558453115a356c22c8d51111e1a0c33d91350cc2001494f8d090a12168466c81e3117f051c67648af8ab22632456c0050cf6198489a868305564a7c2318f1b133214240a98e4a800b223c4fe8004911f4aec442c65f0e5f32a49f485830009193e457902489473fb48378fe6831b36a40c642ab8556230c4d742ab910a04ac4478015004a06240998f8d115a22fc46880c3011607bc9b68d790556128c6d5864f0e5e217c80f8cce9b57005401385d50bb6092470148bf8a82223a456c091011602346d88dff1d92064c6d34885911e150477d8f8d0116023444281b11b56049444788bf26d9221644788ad0c5622126ffc091011602346d88dfe9f4f04ac9b649af8aee15c44d74f8d819a030c10388990401241e045808f239122fe45f8907083927264e493509f1709dc13f8e289eef0a9c1528e1e9ec70dd4ac84f298d3e1a8c3084e3d8af24f4a6fcc1491c79239e18f94b4911f223c473448f8256123c6fc40d181a20334461859a911f223c1a181b7019a033c047808d1a2a)) (q (ReplayFast.packedGroup 6 0x3ac6c0806d0cf236528a7d14f044635f413b81bd22ee36242fd845511924536173914d1b0945de1118d7d04ee453c0de91771b1602248c0806d1b2a45346c291a51aea51dc0168142a34b0b9c19b87650be24a728a6c1d703c245328ced21d1b0d4606238806e8feb09dc17487f4a29f453c6c884c11b1212f46c59177826a01ba8b8c0bf044635f42fd84c104be36440f181e51aea0cdc6c2516b8c76362a8a7c1e303b245366ba914b829a35e289ec8cd1b153b1e23889e094fb03bc075883d9af2010465d449185be0c2a111c22301b21242111d13d044636540368cba8447036486380c70032407c65d883d1af2088c763483da22e32ea111c2191af600e41108d7f010e088c41e81bd1af2074c0eb8d7706e636141a982e314fa19e46c98d8d08c603b425b839c94fb35fc6bd8d81059e0a8c53e513f81b6031c23a8faf9f5e01e289ec0c701b24b8241ec0c701b2431c00c8219203e32ec6bd827d1b2501be6c7929302b207546bc406d9b2601bc6bc81d500da4a4a037c1591b1e01b621b80d900de35f403684911ae910de26184b9097e36246c68d8b026b11c4819406f8bf209dc17481bd00de35d40ea8d7901d21fd4220845508ba118c6c48d87086e3632037c2e9029a35e40ec81d71b22361419b825f0ede20fc41e406d829a35e40eb8d8503b2364437684c5026a4a4c328805b227a03b40378d8d0e0a44fc8a5883b21b245340368ad108e236228a6c523085d44f60eb8d8505d607646c886ed098a074c6bb8085037a036439d883f227a19628a5c1d71b0a0bac0ec8d910dda131432c913f81b244f62f88268a04323f40438d7e9f9f0ba413b84b109aa132426786591b2236346c5846301da163c4574fc589ce4582419d01f19751246863802b028511fe7e5827d08df42a46bd43eb89660fac2484041906611bc6c480771b2601046c7847f1b1a404c6c383e922fa40846898019002e44fc6ba851b1f9e54cc7e28d949f9f51a4570483380ee20cc6c9446f80ee364c2378833a2fa35ec13d93571b0111be6c9807700c203f42378d9103b20aac26a80df05fa458403e84730d011cf623989c5202911be0208d8f01fa16a46c6840f88e646fa088c33722da1dbc3ee851b1d9901de6be8d9301fa01dc6ca840f1b0245ec03e901f1af6110402482710221103e2078d891b2609d407e807d22fa11042378d7b0223344c41940779afa364c07e81111b02103c6c4807700fa45f42378d130bde1c2a207cd9304ea01046c7847f1b1a404c6c383e908a217ec16d80fd203e45f40198d7b1a26083420740419b2603f448c807d22fa363423a8d7b00823622088cd9301fa1cf448c807d1b1a11d40888d888e7b35f46c780611b260aac6af8d9105e604fc6ba8519059641b433c82a11b1a04446c484d700ee4a8c8358d7f1b0a074c10883370e7a35da020c04108fe3f3a3a0c44108ba10e41f98d8680ef135c07e8061011e237c17c8d8501be460417381d903a635d46c8833724de01dc3a090b7227a083412c82711b2501de8fd8d8f08ea01dc00d9476a27b45f46bd51338be20bd46bf82ef1b020bf46ca805b05ae4aac40a865901ba036437586ed0b423642898cd79223f053c6c7413d85ea35fc04382ef1b020bf46ca805b05ae03cc25c89b2801b073402d8337000e1f5c86690ef001a0982003c007001204f27c1c2610e7e3e0a88bc14d1ae944360a68cbaa20f0f3c8c550d7829a1f3a869c5230f9d42e63e98ff904d636242f8842f08aa364a858cd8d068204042388d791976429e0ac8d8ea14712e46c6509f83ca465a84ad0ab1af5424e08080ff0d0542368078d8ca0df0aac6c9506b80c203fc06f506183860b7440f505f810e0b8c3eb40b7816e02f425a84b3096e12e46c48d8b1b22365404888cd1abe057c6c0502d85b60b846c0916b1afd40a62669196a03b02dc05e8341020612d425984b7097236046c48d8b1b2236540af88cc9feb35d47eed2351aed3f662218d870092110403d4fd38bf6364a7ddc0fd068232ec7e9827900723f2a3e7c1411ae91c2e6bf8d7b1b020b3c15187ce8bdb08941108d7f0456032c07f8d81059e0a8c385846f1b2617b468987cf84f62a22385c02f207d18ce81f80cb00f10976260825d1b210d360eb931885970f6c6c1404187d23f4c25a82ab069a04442ee8d8101e61c2c2fd8d7d05fa0104214863309a6362c41b9267059518ce07e80612302037c6ba81d927f901062ee804107d21f543e782cb1b161f7439487db10623f4c7e58cbb069a04442698d811f7618ca7e5c0ed00e53eee2fb8d950bf635f417e80650fba1ca486c82ab096a017c079920d1f9632ec07e80df037a075c3eb82dd1b091c2e7dd842a8223360c23f8d8f203a361c8bd8d7b00820d3403082ab1abe36441f48fd3096a017c1ed931903a607546bb8d75010a044429184290faa1f3c38582cb041e18c66c5863b1afd0d3623f8d8f203a361c1f48fd31b2a07ac2fb92491b021f6c8bd88311a2618c4363834d1b0511fe07e842309b614bc7ec847f00f93f6602490209fa7113c225844319763f3e6c7901d1b0d3f2e0448d8b010e35fc0f5863b1b293f162fb8d871a26111c9248fbba7f218ca3c0c2e50f013ee68198d889f670fb41f58d891b0e11bc03f46538dd619cc3298d949f1b021c98a4f3793da35da184c1010612) (ReplayFast.packedGroup 6 0x36ca3a6cfcf1aea007c012800d1e39181e7e78d750056073c0e081c71b2235e46bb9213023e181c132465b9f9e35d4012800d0e9a36043bd8d7d05de196c8b0906b1d991ed617789b28cb71d346c0877b1afa0bbc7e78d75039a021c02d8493005612c426a84d7221236446ca88150dda196c2f882648ef73f3c6ba81cd010e016c24983370ef612c426a84d7018236446ca87b71f311d367e78d75039a021c02d8493005a1d346bb90531b16429c6be8337216224c43da87d707360e8490784b3097a0ef43758d791b1a364490c8177202d42c625884d509ae4aac6c890b11b29429e3a68d770242047c0158607214e037413250b18f723e62853c74d1aee047c0908607214d414e3a68d770242047c01684cf2162414c6be50b1899e1dee7e78d75092600b4108833712621dec1484931a1de46a46d9474d9f9e35d40e68383050e042c0b1874d02de152487b90b11afa3e2c49850f789aa133c6c8854b1b1542c62498fcf1aea073402d90b12556205401690f71b2a429c2f88654a16300b425890b121ef183421f50b19b2a12fc80c8d8a8e9b3f3c6ba81cd010e016c24990c501820a346be874d05fa365425c8d8d086e3f3c016900f0ea34a4c65d474d896200b400f8025001a037c21f860d1b2a12e4858903e851b1d443dc877f0e9a43bc1088337051a09641819194906709cc41950a7805a10fa829c607087d40b653e85ff261a35ec1df83091b191fd63fa8d92a02b362c2f888cc9feb3f746c949878962135c26c84d31b1236444c38d8a9fbb003413a82771b0241ac65d4fd9803e009400680e101da037c2668d8c8c1f17e46c946078c0e183c3534fcf801a0512249c2d70056431c2494faf9b1a0d040808f83a21a35e24d9c02b218d1f368298d8a8ea7113c7ec8cba892735f41738d851f060ba46ca8493213e3642249cd7d05c235fc1748d950c76362c1738d850f9a0d9c6bb834f05b63604006802505ae3e0c8358cbb003e4a8c6bc89b31b1a02fc085854b20a61d4c3f4849509260fb494b8d89243a429a3e6cd7d05b63604006802505ae3e0c1738d85003e037c1708d7f00561f3418883b09f0735f41738d8505ae00347c183bb05d236542698d8b09ae36241f684d91b220b846bf82e71b0a02fc085834f06ce35dc2a590530ea61fa424a4f8385d219cc6ca49b385d2365400684cd205920f637f869b0c7d1cc6006814525250b960e781cb1fe9009e2fc82e904ee096c3b7883f1f9d0086015800d0f9e12e407685f100b61cc40108d7d044235fc04382e51365008639880270042003441e8087011235fc6c582ed099e3c7683580df1d9b32ec764c103229520f6174805b097203b4105800d0fae4424877881504c20cdc6c18d8505e239c239bc3b90dd61962398c0270042073c0e081cd1b2235e46c284d52545120e17485230bfe3e0a230c4631b250b2e6c281cd1aea07247ee40b584e602d2111cd871b120fa425a805f01221104076800d09a2088c6ca82cb1af2118403080ff20d645848b482f11afa35fc6c285ff03863c7482f446189b6120a165c00d02060b2c103422389a2136c00682f320d6120a0edc4d7001a0bcc837906a81d70bfc030800d01fe0f3c837952d077101de17990f680df040403e406d801a0b5c16f906b1b0100360368cbb00de11040068d8901b6031c7d7406d80de01b46c6800d1b12036c230845b233a363a037c06d1b1a01bc0068d890966362c1fc84b91b2a1974693406f80da36340378cbb00ee35e40ed80eb1ae9076e0068d89227e447a037c0771af201bc0428d7703b6445a037c06d1b1a03b403782231afa06f46c98277229a459a03bc06d1b1a03b403782231afa06f403b81d303ae32ec6bb8d85010a0b9c8b381e184ee364a076c0ed01e220f2037c5f1001a36240368d8d00de32ec0208d7903c2145e23a85b11b1d07860068d8901b610f2037c5f1001a36240368d8d044635f402e81bd01b6078403784390aae0fcc6c58089252e1cc20f0c223229a35f2037c5f100de00346c482231afa06f42368d931b0e09dc01d839d011244f20ecc443239900360368d8d001a35d40ea8d7901d7078c216400d80da363425a82231afa01740de81e11b1e07646bc80f1001a148c6c881e503be36146bb82e7010a1f5c86c814d197603ac23cc44108f6364c8d08d86801b01b46c681d91af200346c281e5085b16b46c8400d80da36340ec8d79096a03c41118d7d05ce3f4c00641d980da363425a82231afa01dc0e981d903ae32ec6bb8d911b0a03b4291886c83c301b46c684b5044635f428d814f1af201dc0e981d7197635dc6c280ed10d901b61118d7d00da32ec6c9842d1b023b240368cbb008235e428b8d8f03c2053c6ba41e1885a36040368cbb08f2364c1118d7d018e07848bd8d851af6407c173820d0036405412d4517885a36040368cbb08fa234223cc42d1b0201b465d876f0fba23446c9806d1976088c6be844108fa11cc23c8d8f1b12361c2fd8ecd0a2e146c8a78d90885b364c0368cbb008235e41118d7d037a09d416d80ef0e6e110423e847308f2363c6c48d870bf60fa4464917109821dbc6c887dd03c610b428d8d74a02b17c42fd90151b111cde1118d7d1b2609d40368cbb018e404c03c87371b0e344c00d85ef1596111c8078d88a29f078c6ba40eb818e01f2036cd93229e))) (q (q (ReplayFast.packedGroup 6 0x73c0908d890a46124c08590cd029a24a419b8cbb01d6361209ecfcf1aea073c0908d8900b6124c00b8a7d027a32ec0208d7904ba3654131873b029e1f746c7847900f5098e04380890c61097653e8fcf1aea073c0908d890a46124c091c5ff1f16048a09eca7d1f9e35d40e781211b12148c24982731fa6048e91288b1086103d607a82631b2a3f3c6ba801f004a00341798fd91e3a098c6ca8fcf1aea071c04281211b12016c24984b109a61364266873b1b1636446c687dd024503d61318d951f9e35d40e380850242362402d84931b0229f412e873b0fba03d426984d9099a362c6c88d8d02470fb42918753085103d66c08a7d1f9e35d40e38493010a016c12e873b102e03d46be8123066e361414682631b2a058c0168017003e0094006909f1b2211cc09e81211b123f3c6ba8523038e00b437585930a92152c24d8d8a88e704846c48fcf1aea098c6ca8d81051a048c07a8d7d066e361484f8d910a4629f40e38493010a016c12e873b102e1ccc3a5810b08e61bac2c9854b22d511ce00683bb0c760d3c3e6425d9f9e35d407a8d7d02460cdc6c28d81051a098c6ca8163024236240168017003e009400684c1097636446c586fd0c7604f61dd94931f79048e6c0828d024236247e78d75003e009400681231b0a04f425884b504ba11cc06f413d9b02048c6c28a7d04c636547e78d75038e02140908d890926042c00690cd0a463644814868282470a3453e82631b2a03d46be8fcf1aea071c04281211b12016c249800d02461ccc436813d0fca148c6bf8d91130e18ec6c583ed23f21252091c1211b123f3c6ba801f004a0034091447386823e0a146ca7d04c6365407a8d7d1f9e35d40e381211b12124c085800d01ba0bfc17c8d851afe0cdc1a9828d027a05bc26085491b2219d42d1426381ea35f47e78d75038e02140908d89092617fc26185190906360453e902d04c632ec19b84731b09120e28c80dd0242362407a8d7d1f9e35d40e3810b001a0bb41788d7f1b0a08441a98337090621ac6c887670e9647e40b745198242362407a8d7d0bfe3f3c6ba810b003e0094006851901c203b453e81e101be36346c083370996131c6c28d831b22362c1e791ab10d114660908d89098603d46be85ff1f9e35d40e3808500b6124c884873b216e1f7413185191b023e2c30c800f027610c228ccfcf1aea03d46be82631b060cdc6c281211b12130c0e38493010a016c88488150bfe00347384263824236242618fcf1aea071c249808500b61cec3ee9109216e03d46be85ff0eca09847c5800f041a36042158d7b088201c480d8cba83c304846c48fcf1aea042c00f8025001a038407680df1b1a132c2638d910fb2362a07ac0f502d700ac133413d9f9e35d404281c70216124c02d91090f721ccc3a5816b06a646540c49209077a080c6bc4123896212d47d780de81eb3f3c090816301ea0bf44d940f581ea3ca430886a1024504860908fcf1aea04e41318d7d027a32ec0f0802d004a3f3c6ba8121066e361424985190be2196409e8cbb08e600346c186331b020f3c4318d8d01da0ee402d8f8d1afe27b46bb808522ce442422088150ca640fa319c13d1976196428c85f1092600b453e82730c66135c81f84410002459a319c49314fa196428c85f1027a32ec1398f8d1afe3f3c6ba8121066e36146ca89f70c6602141de8f368c6729f44fb830b00124c3c3c8447385e20bdc6c08d7f14fa09cc7c64263827a32ec32c81211f9e35d402d802b04c623f48638d931b0235fc17d8a7d04fe36140e6865b25560e143c98924827b14642f881211f9e35d401580411af207043a68d85066e35f431990c708e604f46c6474d8c663f3c6ba80411af2070432c8519003e0094006843308e6424c6c68d9301be03b417f82f105f636546c08c911af918ce01680170c65196632c874d1b09196632c8cbb017a14642f881211f9e35d4016802b066e35f4863813d21191d3632c8cbb096200b400f8025001a424c06f82ff1b2a403c8514659896204847e78d75003e0094015800d2526053421b8d791b2a4a3c6be83371b0a0bfc80e80de8c0f36149438d7e8c0b3f3c6ba801f004a00343024519805a146421f46058ec6041c6c29161066e35f228ccfcf1aea00b401580dd0962135426484d704ca36446c68d951afa073c076843b1aea11043a887f5197504867e78d7500b6124c085802d024212c426a84cf099236446c58d8d039e0224076873b219a1ff428c8d8f0c0a10ec220846d106e361a302c12109aa36447e78d750962073c2648d8d01da042c24984cf1b160224866805b2212205426b8d950be2162432c4121805a048481f40b58082053c6bc400384e602d4001825882433f3c6ba8ecd1b0a24c405e81cf0382071c3a68d911af235dc6c08041023e048465d86071afa09cc249802d001a10fc2f8860504be36543b7883f26061962303c2fb0c0d24c67668d8508823f3c6ba8493005a007c0128751087e32ec2f89293029a11c46bc8d8d1b264a8c07680b712613b362208fcf1aea124c016801f039a10fc2f8875119764a4c0a684711af236346c980b701da1d34498c77b1afa183630686808ef709dc00087648ea3010423a91308e9b3f3c6ba805b092600b43a682ef05e20bb46be8d851afe073404389310fae03b46c6903f08e211cc3a8473f8e7e) (ReplayFast.packedGroup 6 0x36540208d7905f20bfc6bf8d85016a1c52024c049203d059e036887b1b2901e6849806d1b2a076c6c084d71b260aac0208d7900c2003406f82d705fa0be417f8d7d1afe361413a821100f217c412d80b5a1de1e447ef4079808235e40368d9505fe36140e182f91afe021c0ed8d811b260bf46be827500ba0b5c53e80b51b1a3f7c3c6881f0966362c1fc8d2680db364c1558061000e01b42f885f90bee35f46c480b51b1a03b425c81671af6011c10c92a9006203241f383f307f201e46c38d8b088236aa0b3cd9300da17dc6c485f91afa17c40b380c90bda09920b3cd9300da17c42fb8d89016a36342fc8d7d008235e428b807980f248ec6d840b582021cf2036cd9300da02d46c690131232363c0c38d7d02ce35ec13889bc82cf02d46c6806d1b12130c6c990131b0e111c1f4842b0fb642dc0b381871afa0404030800d061236040df8d7f1e0e1c520dfc4e722d1061e0c3826b1afe364c99a904b1b020b3c6bd827b05462a2a0c3c06d1b12130c6c980b51b1a404c6c3844707d210ac86c805f0ca201046bc8007001a18540c381411aea42a447e90ab038236046bf8d8514fa417a0c3c65100da18540b380b51b1a404c0808061001a51a40c384e70451061e6c980b51b1a404c689816702020aac0068fc50e15059e05a806f1b1902d60368d891b2607ac6c088d102ce363c0368d891b2607ac6c0844d01da01046bc847b1b0e09342d690d91b221fe411180b482cf01042d88d78816b20dc6c5406d8ca201b4264867a80db364c1558061000e01b405a8d8104ea09ec6be8d7b008e086401883f307fa244a05ac06d1b260aac00680ff22c23c1c6be406d9b260aac006806d1afa02d46c080ff22c102d69f28101081d01b66c982ab00da01046bc80b51b2207140b38d85037e360453e81871fbd06fe05a8d9102ce36143768d93055601b4030800d01fe45a46bf87150ede20fc4454167898a364c15580411af200346e88d8105e241aa05acd93055601b40208d79016a02f40e181bf1b0a353c6bb40b59b260aac03681671b0229f40c3825f1aea324421b80b51b1d061e02e8d930556018400387910f1a43bc911825b25a2362c1058d7b07f2011c01841679b260aac0368061001a03fc8b4906b1afe0bc46c28187066e059a0c3c7150ed61edc3b387e501fe001c006826104c63f840c383a084c71c543b390cb04220e2c1484261800e0034859839b030f35dc1a781870a9215846c584bf1f66125212fc0411af2001c7ef90f31b0909760208d79000e16b48a28d90849b12d4221919e83ff01046bc817789b210b20b5cd891afa0b6c07684b1077e365426c8d910ea60b947e988c882cf3f3c6ba41379b0229f41328219044235ec6bf827b22a904860a0929281eb136c1398a7d02cd03ae23b84ea81d332ec03bc0e91af229f46c080ed1b1a00346c1805b87b6439a012c00d00ca08a46bf87270f261c843f180590556037c8b082fd05f636046ca8d8514fa09fc25f922309220e54676401f820e01da003c02d0242362407a8d77000e12c426084bb1b2204dc6c5400782d635f40038d9102423624006801f01da29f40758d8d1b02037430282f305da166c6ca8d7f0bfe36cc84781fe803f04846c48fcf1aea05ac6be80071b2203d46bb801f004a016c0e081cd1af236140208175197636540bb92111b1a27cc6c0929f07a647b20bbc0c901ba462481383a902ee4d7a02dc16b1afa04846c4824d1b0a016c17882f705fe36046bf8d95010e08442ff8f8b25b9016e02d826304ba365202dcfcf1aea05ac6be8d83049a36140908d89000e364402d8493001a1cec41f8fd304be3e2c6c09107079e1cdc6ca425f82d635f407a8d771f9e35d402d849300563e348688d7f041a0d9c4e589ed1af64a6c15083bd060e3602126c1211b123f3c6ba816b1afa001c6c88337049a097c6ca826309b23f4c249816b1afa00947fa876484bf09340b58d7d000e364407a8d77024236247e78d7500b6124c00f85ff04ba1f5c3b290d921de3e2c1308d81001e08348c1842b1af63634227917b197509760908d8902d635f42ff8651000e364407a8d77003e0094006808701120d6c6bf8d8b09a2158406f917f0c7a4e52126c16b1afa001c6c880f51aee04846c4800d01ba093404380891afe362c17c85611b2a168c31e85ff272a0d6a126c24d1b0203240b58d7d1f9e35d402d8493002e1f5c877825d1b2a0be46bf883322d909760908d89092617fc7c5825e849b05ac6be81211b123f3c6ba805b09260bcc1768d951afe17fc043824d1b6505ae4d9816b05de360453e8fcf1aea0bec6c281cd226507fe07a8d77024236242a4856110e2362a0f0d1971b0905d626c88a0827b134475841378ac2126a075c01f004a003407080ed01be132c6c640078056001c6be90c91b0a001c6be87b51b0229f47e78d75039e00ac1339133218d001e7e78d75000e0cdc0ba8d84800f04f46c081211b1203ac6ca85ff026e3f3c6ba81cf0a46124c08581e1000e43320bac13d1b0204846c480eb1b2a17fc09b8583001a360c1e783b927d20d2a09bc1211b123f3c6ba810b05da0bc46bf8d85066e1cfc09b40eb827a36047e78d75039e04846c4852301ea35dc249810b001a0bcc7ec8263219a03ac19b8d791b0a0f4c08183b102ea07fa075c13d1b020bcc7ec8fcf1aea)) (q (ReplayFast.packedGroup 6 0x1b43eb8f8d0e4a17c4906859d1b0d01b6012805b1b12019c264800d1b260aac06f82ff0595009603b805b1b1202f46ca805b1b121324006806700ee009405a92871afe003c6be8061003e0b6c0058cbb04e62762012c06d1b16022402d8d8909920184033801f001e35f416d800b197609cc53e800d019e3e340128606819f016c6c48077017b17c44f0402580c2007c0078d7d05b6002c65d827314fa001c00680250ec902d66c284c9001a07446c891c70ada168203bc05b1b12002c65d84710e6101b602d8d89119a003c006800b1976001c0369363024101b602d8fb880c3002c65d8fcf2526016c6c48067001a10dc6ca80611b2212dc25e8d8d1b1611c486786690aad018621b8d951f9e35d405e805b1b12007c53e800b2692361c0308d8d08e23e0c0af929c80c3002c65d80bd00b6362400f800f1afa12cc22d8d8b01ea233202dc007001a018405e805a80cb001c00681390f9d01860078d7d1fa6002c65d801f04e60b6c53e80611b25016e0a0801f001e35f416d800b197609cc53e8d751b0601942f88d9300c21c3c2608d8b1b223e0c02d8d8d205604f42ac89f103724632032cd75003e003c6be82db001632ec1398a7d00ca36542ff84c302460d6c09d876480cb016c6c6801f001e35f416d800b197609cc6c984cd0bf61c3c6c5863b1afe1c548608721241a4a4c0758d8680b7007c0078d7d05b6002c65d827314fa113c25a8fd31cc5009619b87ce801f016c17e801f27c6016c00f800b1976009403c82d705fa365417a8d7f05f6361406e8a7d001a0194007878d1fbe0c2c6bc83bd21cd003e0438a7d001632ec02c800d0eee1f2c3f1881f0cae07440e486eb073236446bb859f05224ca42a4800f26aa362a032c2d705fa365417a8d7f05f636140058cbb14fa130c25f84c51b12362c6c8846b1b26361c90687210e4e1e4c7ef830b1af20ef490c81890e9204f46bb402580b60bd46bf801f14fa002c65d8d9304fe00948aa8d7a804b007c02d82fd1b2a364c0058cbb04fe0bd40328007043200941f78d8708ba24342ab8acd0bee3622012c219003e002c65d805b05ea0bf416b80dd019e01940038d8b004a48346c3805500620fdc323405b80ca003402d8d8d219e362c03b806d1b1101e613f8d9280ef016c6c68065001a132403b406d80b63634032800d00da36442658077a0de037a036c05b1b1a01946c9801f001632ec00682ab01be13346ca85f705be0b94387405b80ca007c180800d1b260aac06f81371b26007c26d830100b618346c4405b803e07ac3388d94803f360400f8d92804f00ec0134041889e3f2a013c45b1bfd008686b8d78803f007c2f88079003e0aac00685f90bf636546c482f32331007e0058cbb003e01946be827711b6360c00f802100ce019430a80d5001a441c1e7892d077100860058cbb00ca35f413b80671b1201dc003800d1b0a0b9c03084b521ae360c6c6805b1af1007e0058cbb003e09dc13e846f1af9007e00f8d950556002c65d800d008200846be861505d2009c8b480df1afe03a417880870e2a3614877806d1f9e35d494981cd066e10dc3bd406d801632ec22e84651b0e363c9a48437254a3642010c041003e3654155800b197600348b080211b1242a46bd807700d9008617782ab000e003443184d5086a10cc6c68d91016a00cc010903c816b002c65d82ef055600344318d8d08c63f2c39388310c6a1b1c2d485471b1d01060208079a66a35f2036c00b1976115401c84b1000e003490a80731b161c8426887d31b22434c2174041803e36540058cbb001a0ba401391691afe03a438a90c10e4201046c484c300c101060058cbb0e82002c65d807300763f3c6c3929307e611b421c402785d20aac0058cbb001a0374258804100c2362443184d5099e36346c88d8b08c622bc01381cb03a208446bb8d851afe0d9c94d820d1af5018622a8e628083002c074401f8556002c65d800d003e0bcc6c680df01da12c426b84d309b236246c58d9122b6022486c806100da485401c8d7b255e35f4339804080db002c65d827704fa35f49578d7a80c30034155801f1b1a002c65d84d31b16135c6c4915b0fba1ca486c808909b23644258846301da0bcc33b80411afa11fc0058cbb007211ba020c00b1976001c00692a51b0a435c1dc83d31af1002e00680611b260aac0368d9502ce002c0208d8105e6199c06f40418016059c2f880791b1201b46ca8d9305560184003800d00823634266901301be361c17e82f905fe111c6be8d7f1b0a246413a8d8f02221f3a020c00b00da36546c982ab00c2003405a82fd03fe037a005cd93019203fc6c0816b1afa002c13d933b1af5002e0808d8d001609746ba400b82ce01b46ca81011b1a03fc6c080e1019617c403c8d891b2601046bc800d0b5a364400582dd03c1002e0e0844d096a017c0bb87d3103e002c21541778f1a07dc185416b80f236246c981011b1a113425a80ff1b02038406580c902ce17c415580411af23f7416d817682cf01e46c48d93055601046bc81671afa17ec0b580c90196038407f81011fba36046c682db096a11340bbc25d25d623220b5cd9302ce01b46ca82ab008235e4030800d016a360400f82f31b1a05dc06f40b59afa01e40368d951b260aac030800d04ea02d406f84cd02d6363205acd9304ea01e46c485fb00da) (q (ReplayFast.packedGroup 6 0x91e16382468cd3172c66646678626384232dc03513cd00a63758e4e802b00a400a465988fa2662329c0fb243509ee13d90e08c670de486d46318c964d0230ccd1f29dd183e2c093b2803b052cab24015802a0072306c37b2ad1181e2cb91848c0b18a49db45ed87e60fec28945df899243e22e6cc2d0b1230f22d8c375293113ce1228249043613ca2d1c46b237d03162b080c48b4304cc02989088b3f0394988459d81ca1caa2cac4471b99164e0e886ed0e71154648e8fa28a3304c409785cc85f70bec13445178ec24944412868711dd136629e827d1032206c4118853273623ba26bd55d223a0b5a267c5892aa912f63d2833a8967162423040ed827603b2258c6bb20e512564af861489270c5c74144918b123c9a241c13b08dd11fe82c8d5c88f70c4c146956888f31b049c192e726020bf499d4473a4a21b24346895c88df0e5c192820888c307cc4e44437a66e4ffc8964435864a41d2219c57502ca531a218c4cd001510be29d9506885b55d442e8fe6816f0dec05b44159ace100c9e088512402213a207c59523c10fde04d857b1ff60af21f3c66f24150efe1bc88dc84bf097c6cc8d9a87532ca457f86bd07520c7409291130276440c3ca879d0f421c6c83a833f072e2ccc4a5852f1502057413b826f1cf90ea65858a8107521e543d08aff063a0efc36991910d522cbc594825502760cfa1dfcaff28fe14bc5108b2903de056e09d815a8753508457f43a18af251821ced3ef12f90e6625c937e86cf15bc3b043419de23a040a68d288617160c01b4309a10a0cea183c6b122310a0e3b9828285eb08d417442f18dba0c9442342e9906a1b94413879f05d10bbe325823710461e5c174ce9d0bc10b962de86871246190216bc54124d10b4e89c9268859714f493442b79b2e2a9a148c38b0de50a361229141049109fe8c7864484fb15dca184265863e544a131c61d0d5a438a130d09b10e61eac405855106ad097e0498d991ce60ab4746425da3e240fa12cc2fb23a1093607b80ae84531714ab985ea844707dc5d8420d870a0e5c5ff41ff898e126a0f5c051009a06e20f0c7610d1a177a0edc37705363c2401193b8839b0dec91541c1809645d20adc12b02b6536c6d641bf8c960ada0c3c64d0c922d2a0bbcc570c9a2d3a0bac64502d7134c8ac416782ce05ac681826f1ddd05ae13c826d1a01059e7728cff04e63b8a0afd4e30bc104f614d837705a504e659c890d20324b7a09bc65d0df1048e18986828243198c8e541118d1a3ffa084c1ed235d03d611a8aee81db1b3c0ad871b10b103ae016801b026503a674f8e430292351a06ac58918d1033e0e98d72818b077ca6b40bfa93602fc6f6815719d502fe0a8814b19ad02f6a998640816f0c4c1ee40b586fa0dd40c04079918a341203bc31d245101ce32693d480db193404d857b27ad01ae20c89330a21019e34d927880cb19440694061a06e51c2007c379001d016e14e841523b9010647e90190c2900ee3cb93dd220100e61cb8325027614ec95c402587225292010c5810a1e11dc59d400fa4d6003ca36401f86fe48aa007ccdf2939003614d864480170bfc950400786fa0f82001c1dd222900067e78d75001632ec8a580030002040c6c082dd1b0a0b646bf82df1b2a0b6c6be80bf1f9e35d40058cbb000e362400687212172148c0ba8d90801b00040818d81000e362400182dd1b0a0b6c6be8fbb2129001e00182d91afe0b7c6ca82db1ff235f2001cfcf1aea00040058cbb1d92000c00784db0002031400580b70211000e0018fcf1aea002c65d814d1b06466c6bc40039f9e35d4000800b1976007c0058cbb00f20004070800b197601647e78d751b0a073401d87d721de207c39080cb0042361c0038d7d066e1d94001800f0be201ac02091b11b11001e0058cbb000e00e46bd82190002032486340079f9e35d46c281cd001632ec02c800101c200ec40f87210192001c00690d71af20d0499d80251af500ee6c28fcf1aea000406480c5000e021c04480091afe362c01d8d7b04360fbc6c3805b00421c848608061267635f2030c33704b1016e00080c9001632ec13990c71af90086000800b1976001c006806d0682008201dcfcf1aea36140058cbb04f240846be8337117900960058cbb04f20004070846100e5007e7648d80801f3f3c6ba8faf0003016c6c48001001e13541728d90801f000402d8d8900ce003c6be801f001632ec0068fcf1aea07340e08d851af24a1c6bf806522e6411a000c0251b1a018402d8d89003e003c6be82db001632ec1398a7d00ee361c01d845b073a0004044901480ef02d46bf808f00c2016c6c48067003e003c6be82db001632ec1398a7d00b200341f980770fae02246c584cf01be0be46ca80bd0be200042209032817b003c6be860f06b501de02d8d8900ee40fc03b806100b6362400f800f1afa29f426b84cf1b2a362c044843b0be227da05ac0251b1a018402d8d89003e003c6be82db001632ec1398a7d00b2003404382111f1a4aac3eb85f10efe2054392806d1b0e0fcc03b92c50872365406e893b0522195c1de838b235a361203bc00b1976007c0078d7d04e600946c6872500da361c02d8d8908da1cc2036c03b08b63f2a012c06100b63624033801f001e35f416d800b197609cc53e8059001a13240128d930556037c17c8d7f010e) (ReplayFast.packedGroup 6 0x31223b2c6d900a6084c36d8c3d0afa24e45ff84f918861a4436f868d050e0a6c599823728361e1c4218ad08df71b6436d8053187a15f427c856b092e147c01b435d8afa0d72347c29b284a003231ec01306f205e48fb8499293116d620f89c30a2502c605882890096144a213c0b1051201342f743a980261404213803086bb0d743744053911e16d40298cde844f4204a5583830b06449a111c5c500c5014e37d86bf024a088c10986e10dbe014c2978509044e18f4028804b0bde04f41d4876514822fe45f9809b03de1a3a3b2c6e10d221ed4198468f846e1fd231ec2230b6a1bec11380530a5e084c2be86bf024a13e43b286a7026605fc9e3856b0b0618f41b983830d1e1a143dd8b6d14fa2fd23ddc69129bd1d961948132844f004c37d85b50d7e230c27c821323ee04bc09882270d4e1264a49422791861bda029c0130b6a15f427c82130a1a014c3b2837902f24cf48fb860f07ea0c9c11347658b6a15f427c850d00a6084c37d86bf0eca15ac0bf85a08ecb004c2be84f90a1a230c1fa94930eca508a37dc0130df616d42be88c309f2084c2a3850d00a60fd4a4987bb06f205e499e82270c1d1eee2a3840f0446080c65a8715222632ac0f695108df716d42be84f9042651b42b5817f0a8e168237bc013231d089e009949906e21bec11345b58db6197c1118bf70dc21a1436f80b30cf6223c18084db187630b4299925b20b61f242c193cb078114862e885208447088c10985b50d3e1a6c37b90510d93031431f45b5a48a084a207c5350fbd019614380648447084c1d391268427084c36e822317621b6c5e08943195e2f1c20786c3178a16d43128aa68b6b1b7410989430db62f041118bb1195e2f1c5df8533081e1b0c5e28b610b6a1b8434886850d1a1b643648857109e216441587a1103a2a9c12a8e6506760bac44d81c30f75103e009840e995f223c10945b58026084c36e822317621b6c5e089430cbe33ac34d86c300c618fc5e2826b092e40cc2da912729ba0c5c33f90f9196632dc2ff8cae8b6b004c36d86dd1782084c32f8ceb0d3618fc24b82231762250c2cb85b499d7004c36e821304462ec436d8bc11286103e91f840f075616d683180b28447088c36e821319d62f1c35f86e101ae14d45df42238db61b745e086910f2e0cc409292530a5e1b746758bc7077a084c11185b50b061ea22dac2130dba33ac5e386bf0dc216d441087c924824222675c6db0dba2f0434886850d8e1504704812519bf151c92941bba69a06ea1e9c6db20090d361e9834c90bb148c42e40ed8a7603b266ac649137933367aa8d6d04de3e0265dcee71e9616b47a44c9189c642fa646ce2919aa09bc70f4a7d82760c74a2f49f78afa49ca4f9d4e91c71269e673826d19c9059e0b389a702b2053c02b826d19cd27c61378e7e93cf0e0c3e549d98a92126a4e7c5351cd11f861c287e11fcd272e1bf82cc937b1b6caa8477b863a1dea4d9cf450bfe3d3a4ccc2791a5d261e14e837092bb014ca6048e78b0a239a49dc93b12ba321c3168c4492bb189c3108c4092772b3c579861f15ed185e351869f0d4a185ca668f28926718fc32282f9132124c6328907c879b04ec1e649298b021452492d15d067d17262e482190bd524761c29073256a1d9a489c08d26d523be4778dcf01e6372a477c0e501ce3e1a0c9cdd303263c4a473c4ef0865237604180891b4d236e35388c98aba13441ff48c586ee0daa458c6a70a03140427f8030915f0034269925891430134124488b8db21b745f8487b8a8211fa108c21105c20a3a438c5d305321902436c1511ded21ae6fc8d4090d30ddc431c29b05a121760ec9217014111a62df823508d1211e2c38585186920fe89c86c8906f3d0c1388f6690671b6440748319eee000240fc1b1037615fcabb4817810e0b643eb47fd810e020c6e247f5a89e06723f2c29b01a51f8e9b285792495057e32583030466057a3efc5410a7e30ca3ecc69f0d46184a3e9c7d318ba19345aa47d38c96192459e47cf8c96192420e45e38c3e16fc4e744698c42178a160c22b0f3100ee1bf8377147e1b74a0c8a5d007629cc32486e50f3e32fc50e403b86fe297416087c90f3e17141bf803b14ee1f3c1bd8a4706ee28fc5339279143a294c3138531084a138488083c92a5609e440d87df08d10b061bf94190f9e0dec5238377147e299c4108879052229e42e282c124f2136c52985310b751f3e1bd837f0f9b07dc523403b86fe0ddc51f8a672a1e294c298941914ba00ec40c94310b0616244968a788f971acc2c3907e86130c241e147b58f2e035a3d4c65f27d11e461c287a9128d058629f81608ef71ac484c477796ea19245b7476f915a2f223b5c5832955145e31486490a2d1d9e35686250d95035e40c87c103ee422406b85b48ecb17143534753825628da3a8c4d309351d360a783c28e930f0c88e91108e830a1c737473f8c920bd239ec287121909860b2857504c11ce636e838522dd1cae095872a8c071ab430147379c32563c736473183e61cd2395c1ed11cd1c9e13588768e430b9c1718f588e2b07dc520470f83165572385c34512ed1be67258e608a4f13bc2c885268863041421844d783ee135a376c6b527e919de1bb8c8c8ceb18ac7354673897253ca30cc6190ad919c62bc92308bbf09cc95342c788e2177a0ecc4b503b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470a39ac1650aea1cd23f6c8fd28391dbe33a8a948e6b2184874884c8dc34ed461b420d8dc22db4370820d17611b863b78385115a2e12364c6bf2489168654a815b159106de44781b6881f161439a41b786be06dc1b0c375074e0ade32f923f224e1a7c34d86c906d906de0db8c41056e103c37086e719362f1c18f8a530af22cc43258c290136197c2d08c3b09f20d8462285bf28361e1c3f68631057a0a1c18091db0cfe122c9e845a197062f1c2a485a08dc306dc2078a5318822e0c5e3922b187616860e88c45186616fc35d858509de2552207c89906bd0ade0db8bc718820d7c02981cd2a5230ec5298c290c92239c61941b786be06dc40483a70ada0adc2d0947f196e014c3b088532782273c20743ffa9a62dfa15bc35f036e0e9c2b6880900a6073449c856f056e30dc7458c38856f0d7c0db83a7081a24e42b795290ada202415b83ff081e105635888b4881f014c7458b8087ff079c23f8a4a856f0e9c20681e7127215bc23f8c2e836f16840db8969088906de15b85a106be014c20781b70af20ffca1e8b2b0afa21ba1ffc05316fa2bfc27c857d29f906de0db81cd178210541ff440f86be0adc2d08053081e1b8444c8a21196e50f2437c053165613e4a1946e196fa26d4515440f839a54a452642b7856e168402986e1081e05942ba886f10c243a44a683830ada4f9c4e7c053287a2cba437c053259a2bfa207c57106be21bc3588053081e48e2437c89914551b861af81b7056e1684a9490430ade1b840b2831306f6014c430925521d20a1c43785f28dc3014c51586e1060d0ade15b85a086c3197c36185cb06c22ce22d0c5a10cae25a6ab6835e8b430d7c44c8a4f0af216847d3486f8cce0b441c191a701ee0f82404c8090cca1112404cc250c9a1994596447f8a6611fa20ac5bf0d5a105232bcced1659181e3128c3e86bf0d7c0c482030c0e2ff40f688088c0f0d7c0c48cb70cae0d7c0c4820310de07bc2a0860690df21bc1af49578c922fca303c54717ea11fc5fb857d0c0e273a32bc35f0cae2ff45e38cb5090d195e1af886f12d22ec409585411c0e1ab432b486f83da06241018809881e255a22fc8090aa90d7e1af8cb706be15bc681927d08be15dc614445faa52103c2a3886f08be34143e088511fde245c618856d070642245fa4d058f2e448a22fcbbf046e15c4357845f282a2f02437cb29161615c443794151655340e1af8577184933fe29d8bbe99d70e0c8e1435f86be33ac101871512af0d1c2a38f0e86bf54a41af895728fe33fc2d0864b0a822cc267fcd030c962c645988cff1615340e5fc8c41178633fe0fb936e92af0d7c207952900a6255c372882f0f3e21447f693e11661255e029929518810d7ea94835f16fe192c57f435f881e255a0bfd23f0dfe05fc1af4ced8c9a30924abc05312ae2e0a0adc1ef0a6a056a4e7cbf52a2205144e74ceb8a82294a2d0c5411881045608a85a099bf15e451b4cb78af215dc5244cb5978e2ff41c28b82996706cc752485d9f52374c7db8fb11d4a21747d041bb80ae06ec77581511cb506ee02b8cfe837306ec0dc4caf8b0a16da616cc3b0a7630b2655c237150129f635e8a7c99430e140fb92d90869327e2998c30836b48d40da432b8656097264dc2371661326635f923e81f303e40574c939bd611a25fdc73f1841244e31093c48027004c48948b1802622c2280c0130a0116c600985b08a33004c28c4431802610c213fc01304fd016e009805a8243004c09049ed8026433a1f7c01307dd002e009800a852f004c14b49c3802649824cac013132926960098da48e47004c39140ad802602b24cfc0132a6d19ae009866a9287004c6af48df80264e32461c0132add0e8e00983a29137004c894483d8026524a307c0130c1d20e600988de8feb004c8b447df80264a7a3ddc01322c91ed600992208ef3004c908476380261d8a3b2c01323051d2e009906281bf004c06f4031802600c237dc0131fd518ce32f829b0c651b8630e861914a1199632f925905361a8c34d91db208a031437f46578c322fea319c35f0dfd16d60f683c888ff161423f44458c9611122b0c65f224e1bfc34e869b0ace27b4031448783da04ac243452189162ce21ffc61918710d86819900082ff0bdc0cf817f12d90d7e8ed852100c50d76315861d15990d5e009865f0cf602cc95d883d0c7e1d8c34d923e84270e0c1ab41d18cca40641f3417f8d3a0ffc46491e082173f347e1854b1db9014e00986d90db61b741098053133e26944d18c3d0dc2171461584f90afa16d4085817902fe05f452a835d092e12642b094930062082c14e903f01a60484070835f118a2ccc213809b193e326464d8c9d03a20b8c260877886bf1b6402982130db630f41af810a86bb47141b0922a8217004c36c805304261b8436d8c3d134a15f449c85c509f216d401b856b0932524c08583732316034a085c0130db21b6c0298c3d04262694370857d09f215ac24b84990b8a16d481f925d166630ac36e829d0c760d74319803114aa109c085809b1926328464d8c9d09860bac32b81c910721d2c0b746e18db2014c10986db187a15f449c8bff0dc21b7c61586fb02c605e452a925d166604aca25941e86bf15f41af86e88df71b6402982130db630f42be84f9188600dc2b594230a5e1bec3b2836f06ee2e1459993ed000a) (ReplayFast.packedGroup 6 0xdac0ee8370937f155c8d1863e84bf097c0a48cc08e6f1cdc4df8ce09c3f193452d4e198aae387c0178e1888e71a142394e458a02159a27fc1790afe13fc24c856a9c5303749d54e198ba2386225ec6b70de212f443a46578db252da222c4450cad1e0e3c18f969c3f10e4962855701ba067a70cd53b0c7d120621f84809c231b6c36e8be29c1f161463f4e07839e3b626cad4bd0acd21ae4358e9a9adf3a7c7ca83371ed934c672b8d951add168e08385a2997b026caa5448f891e32f2137d2f904de34c26b2c54b1ac9258e791844f1e411cde39b815312c537fe6ff8cf499a333441368cd2903f207c1f04cf19d6a3aa467849bfab1e33d23f6c65d16721fb4486448f891e09bc4df4dff9d72116c7554d439a863ed2218c4311e6137e6819929d24fd37b682090f89bd73dbc0a88e809ba337442fc85fb1f5537467b485f71ee937367d88fa1094a374a6c0cf7b1ef2110c7be46f78c82190c04886f69a4351dc24a499993324bf469082731e7926667b089991e6527ce6c0827313e5360671981491d0d10c66f48430908f032406c82008b9b211c2e64d43a1aa35323b9c7731b02118c22c8d429b03353422d8fa09a7f36046e645518aa234fc7078d469b9b35347d8844f1f5134fe69f84431a85324606e90e48ee73ec46a3845d1f3d0a163b9828498ab15dc2b88c5496932f3c2bd8a3c857b1b8c896830305791c3e5a4870f2205208e36e876083c31b2c4288853104607820c8c94703224af2483c4051921029648387bb014a037a6e5c385128e062c7444dc58afa49726d9c7971b6308d49ef42bd832a08c415e4dab80fa37f447994e09b4f04c409789c29b4b08ac7504d9b82763a92681c4491a9910be68188d3085d340e21781452226075468141718286051408d8170988715c452c493b9b3607b49d640398d8e00e21aec35d12752476356891c8a4f1ad429344d98c521362088c68502211a3e1bb868e935f04144d748dd836e310a3b6c08511b910ce36e843282eb05d432046df80ba1db2294c6d90a510f162bc83c480e715ec039439985be0e6202dc08f00b5044636f811080ef1ac403b49a581de4182045c08b1349210e3258842852f34d414b49959df626526cdc1f7148936661c88f9a8b3f020c2cf4d9582923af21efc14521da07541ef4d7d89de16442194d7b9afa15ec6bd4d93824a27da56ac57b0aea2b5268bc6af0d622e523c1ce9b02a235023b1c7630dfd184e30a93630c26257c3c14b35a2024f7c5b449bf937e2cd468b8ec29b0f1ab46c340d58b0e03526c8c0c7274d32d665a8aaf0c3a2ac265ac62b0c4a2f9a560ccb50c3a18ac56043dd86920f726c5c5791b15363e2bb8579142536361c887028b2713142c94d8b8aee28b26c4ca330af62e2a021cecb0085361e35786b1172d361611585ea9b0721847f89351072216ac8b74d81aa86351c22a8fa29a933e9422a8d489aff53241dd4d7d94d615cc52d4d7b8aea314a6bcc6ab0de135de1c88ad09aeb33dc5514495892a19ea6b9c2ab0c311c7e2bb871f0dd935b62808564984f189461340bd84d602f2089d2350225357e06490c29a9f44dc4864d1f83e654aa689ca210c9a2922682c3db208243e4341421d8d460872681cd491c8a054c7874489ab1255fc2f7421d843a17aa218d561024610c405b40438512010c2444cff87164ec2209c413113523a632488e899db048433d4cdf95d2189463d4cb59832189455f46078c0e2bd43128c888c0f18743158af88c0b143c23b851286bb18141ae86050c0e2b2a0cfc19f0c85328e27590f9020e0f8a64dc0c7297111ee1bd847a988b1974ab04c418a2615f42cc4c3989f21a9a616c4e709d2037a5fbc7630cf514662c086a10a32143a5e4ce9f029a351a450c2cd11420b425becca30a1d2db635585710b0e416a23fc57108fd2cae36e9404964f0b7486e43f78c9a0fda4dbd101136e44aa4e7c53315c106369ad8ae08227044c0c649c98b1225624b4c5890a664c9a4aac58910f525363818a6291cf0ddcaad48ad8b0e4cf4595476f944215ec5934735863a51ca370c12516750f3601c8261970609841e68a53178e0c940db8c49072e1adc62086e1187607345988c3302764acc9f046e1872e15d40b2929118650f3644c826180722ff40db8c4917060984a218a5284c300e40db8c4918822e0c5fe952919360f3461940398dc225a4456876f12aa00e467f89c90a5e098442692530f2a5082130cc2d072e014c130859101a21cd2370c96912aa293c51b8675142100e69348851109e1eac01c89cf072e2534426816511ce1b824e7d26910b220744278ff110a2014c5e18cdf280a2c2c0e68bc1290e4a141c181e7081900e651b8039149525563b78969036e310c52a86b100a630ac324857b12aa44624b4c8991159239e1cb926910a21eac16993ed238608ac4738b2a92ab18ac56848e7850e199a3b7c1b7170a2dfc3b78b60915b06dc10688ad12aa25a426b88e6939300e46174969836e08344568955176233fc7f6884f0f422efc09d910a92ab06dc5ff8bc912aa14ec61a4955864a1ac495b936f028e3822473c70317e922b60db820d170a1c0c5bd43c782760c941cb83c720e921361cb8ff121d221344224209827608221e3c7a3078e1eac426c583109a2532437c5871e3d21360b180369013161c4e447418e82)) (q (ReplayFast.packedGroup 6 0xcb642d87c910a21eac3cb870f16d10c1e07b92570022291460580770eed09662b38b0503e64e1423093a5024a161c2979253077109460db8c2a847749349f892f282df0c0438c412984660aea008c0111e2204a4008862b02de2a2c07b862b046a365c128804b03c338745b188db063e098c5c641918a9240620b7c129002218ac0b78a8b172105be00881290c5644449b4885104a21e5c6d880110cea297a094c7cf0021010e143951e802303dc0088ab9152e232c021861d15b218645698d8d15b9010e0088a970d6203dc55c8a130d9621443d580431bee4c2c541804b03222aa2021c011152e1ac407b8ab90d9621443d58a1324ae0c94985804b1b962aa2008c0f70c920044155861d0c5205bc92b81e11b1e1b1c094835f0c3202cc54f830100863d7c544804b196904a63248011055618740b78415025105be50d861902dd07861558ac115761864a1686d9158905be50f86d9285a2852094caa30db250b454c40118c92495c0b785cf002215ec5059325009628341c28a15027639c2008c64902de173c117823b26d207845ad8403080e10142ec8125065a0e3400886b1060e1b2c36d86dd109e1e8443e81288023049411d8df701ee2a8c53d89f7009609640088a9e871b282c4fb83070db6285a0b7c0f7152603dc507857b0c9237dc1838a7f0dba012c5524043a9e214bc150943d0086145a094c6b10d96216c3e488510f2e1d5c779937d246642043898711071e0e343c990c502de1c243384011824a08bc35693c11d16214442b885b0db61b743ab882b0f9225540f981292466420436f86030c02017c261871300221ee43ee8f9910f610a24aac9f714611a165b78a2d03e625545c341e183c21a1c3428ec494bf012c5b144f79722301c52f8bd50d620c741c28e8909ee062c84c44738a7a11ca5e7c6d90ec127e641389f888e719242394517846e519a239c517080e11ca513ce1f144d01de29d8076975b0c7436c907896b74c24342869121311d962bb8c4280cf019c85045938db2360a248c6b50921117e2ba845e899f0bac2c942b18dc60ac21d4c56907510f9635a84ce822b15f408a925283fb0df40fe834907c903de07b831786ae02cc32f8313061e0c5c33d89ed07561c04893869f0eca165c8288e60951708d47504677853619dc9a1478f850e18c2170c31d063e2a42128cd2b0f1e0ed20c1d2bb0c3103de07b952904a1012e14d8ef905c2012c00b801b13ee20e43518183250120e600688af093503de12886c70cce18341a48f31016e410407b88389213194447341118222398c88c47cf8c92365a24ac12b0669094612887ed0cba24346dd804111fa12549b189088f1f1ac43c7473d8e7a0aea128d25704a2181c44c8b5b1512363c3e786d915161874a1e8a9e95171b646c7818c95132a2430e8a8a96b71b6492b862b0c4a505c5a98c5b0c9a1d848328eaa84a3495c1288325175a2d6c6568a830a8252025d6ca8f1bee2bd25adcad70aee393a128d25704a2159ca138bcf046a43f45d68b5b0a8239ca128d2571d6a362482e82509b13444442887970b02362475c8a271bc22c125e7cba9179e2d5a75ad11110a21e5c75a4eb98c9a51c45c54eb78a7a09f275acd2b1b2d094649c82509b134444428879726d236246f093fa9d632c146798b129d5718ac3128b5328e22e921eec37d07b934ae6d883b4864b0c946954569811a02442b44ea981f23b2c3414ea5846e2a2a6b6c8c31ad905ae2e2864502d6034a74dc2e10bdd369e3508da7167506e62c08017026206e20f1c1e3006d3a365b78b63272e2e42741c29d11bd39f61c1840c9ce71ac49e494709af751c484b8766979f1e3ca384b498dba2ad20bac29b02e90b8677c804f027908f6170823c83bf15ec25640df83be037a3c0c57b27b10ed6324864b16010c96324864b15050946888884f0d561b641929119179e0944582864d171509461cb8250864b35ec5a4884d1b110946888884f0f4221443d583b5262613143558cf3064a0d5419d828704a224343c0864d18b52f3e5e7864d16251f3e3e78d2a9c9f1aac36c91112232214469594050c922a0a69cc53528c934ae544864d15ad2756665904f13a9010632e890d00822ce2661c541292d1b0e77d866a8aaf155c96286428d333cbc695826d1a7119bea7b82b48c670a6c72786328307330c0c141eb83d645e230dd42d15c1001e99a800687cf1af434c42598b961b0c337825907ce406430d4e718d620c949604e6d84aa2f82735c23320713876351869f1c3a0a5403146998d3252fa3c8c1f30f2139a67348b990d722eaa734c6bb0d7a31d2732cb47013631422e4c5c904cd24b67768e7d029a3492112c26711fa0894031476ba4a600dc297876a881f07cc207466984b219a246dc6c30b9624b446d83e6876f29dc2bd8c6085ff1a6c34e82ff076d387632f8e1d247d2ee65dc81f3147937c66f88eb69cc30d5c0bf8e611c9f1a6c03145d1883627da240c6410c86174424d404b9df2012c09e41c1a39e070406584809c3b474437f47bd906238722b3c7bd1c9d0ede9d183b70acd0bfe17f82f70c81398e343903884b319bc361892d04b21c02730c65f016619ecac0802f03fd05fe32f817e9cb7192437247cd83de1f32727cc5f0c9a2d5a725c6d90db632121dcc18718a50ae62bd809b05710dae1b583b91983) (ReplayFast.packedGroup 6 0xc42f492790d4e086c4c685570c82194493583f90a1e0e0469f86d10689114e4b18d1087030e0409580531a26292452a871f14950fe6092850908a60e0665b8053066a1e743cf875d0dca344c0cb81f300a62c641fb8bf282f71344a0783f50ab6158c19681a1012213ac33d84d30c6e17a493c83f920360e044da91e323d61d2c903817b0266382a1c0d01b226a0b2483690bd070212a423394ff0da248d470544eb87ea156c37444d1834217ac31b867a87eb0fd401b42779a823d9413b8f9a87eb23242ac925703420cb433d86e90c6e0b2431d890d191e1a9c3629279000906862e2927903410e3e94d867c8343495c3b2933b23ba0fd426385c524ae456427c838f006e0fe481f932109d604042be90f9065a48d436286e9034214243688e0a8343494c0d0811487f31a9c81a811f07dd0e3e1c7832d0c110e3e2e2927929910d8e5618ab307162bea196d1270cbe13448ee867b0cfa45642cb89948633017c04484bb0fad0b8648c86828443500c18c82311641078e0f79324837f452482690f48273175436381e3055618a42e5890d1672197430c81bf0a3a184411083f9027230e417083cd06f20d8c19642e189f213dc0568031071e11b40978c40837f078c1558619037e18ac34e869f0d5216940928041001e0b8470445a580821a74a7f8b3b0cba2ce44868497243a23f430a45198cb2413434142c3846a32aa0f1c5cb1e4a18642a081fd121a0a1c32e85810d8e1fb447e851d0c2a1f6430980410d3a1a04209800f03c60b0c1a583b31f6a38542368dcd1d1906fe2c0852f0d8e0aac28c890d1672197414385a50c1e21c4110941d0a3a184c34e8681060206fc66145a58b0204c45be92530d3a04e22b0c5a50a562d3a292c749275231ca176d56b04890a7ea3f821b053e4a6c29242b78f72111c22e8d088497197c95d83570166491c08384c704960adc031869b0ec648fa15bc2ed0fea165c2b091270afe0ebc94c801084970d5c92384c70166041c32f81ff090200bc00d931d05da1fd414f824b075e00441bc82b685cb4a04351800c80871a5402182e4916b21e4148487d992632fa42bc23723a90cae195903e909b172c32082bf0489039607288168e934ea470746998286051400b80c7203d146e3a4884d10ae09b434c851b19cd215e68e851b19c92136797827904e63d72418c15725ee20ae0a88de6803b33746f1882b003a0554671482b9bc62604667440b90563a5474b8d9d08163a4a415c14f10551d263a4851b1cea27c4674482b9e0636bc77f840b1e01059e0b389988f9f4544aa344218286047400b802d08411ee678a84551a0d1e4e4bd877b0f26052c0ab8ce904ea339a3c9c9f31a5e09d469e477b9a62052c0ab8cf4859f23f499a82ce8eef4ce428847658192474a37dc6fb0a211d2634c8f3a8e6b384c68581491ccd1c560f787148e2310f421d80cb13891c260fb8b2089833da42608f708d17109404d8dd68d0b10646d385e88ceb1b6c65743fba38e233421d83fb0ac9103e36d840e8b371b6c2c2882f29d915762ae859a8c7b14c432684e10829180e20191dc8c032bec3108c8a84a7419c0ce421784a6085a2f6c6d9169117660008831055a38da2e8c6d92775173e07585ec8b4b07bc5144029805241fa28bc5810262257459d44f78262106c59d447f8aee3182209c1310ba1078e91a81e3082510862108510882b1b6476044138afa13e46ca43dd8aee31921e2c5790ec90ed629e8c9e8373029c0dc40ad882602b21d4c7ed06b90e3e2bf934b07510e361c68e071cb10e360e381cb1d450d1e017937a865b16040bc863d026225744fb41fd8baa07f4183d56d04f507f608886c70baa160407b827b25860c4c49c83dd03fa3244ab0800b2ac509ee12280f684c7192c73542479b8617fc6ec41f98c9608dc7fe41e1869202da088c5d5002208ac0fc811103c20aac30e824719ee0c7435885a50a66295a123cd8b171a1a1430c8b9083c300441158ea1002208ac6fb8a2d16de2c041238b8d121a04dc14381e116c64e5c27b424784c64f0418d831f10b62d8c14d83c4822307e4088861d0c5600441238ad88223044412cc6b10e6a0042088c1f90022362c0888247921a2ce432e8245048e490c23d801b281e07fa088c22b171a1ab408890e327820ed418d831f109e07345b18ff1171218cc92689e7172107e6008822b03f2362c2a08cf683f30044324822b0a821a2a03bc8c3001900460fc92570022296c5c58077189907e612c925701ee00440fc86c7285a0d1c101893b1961096692b80111a2e298c45a8b94841f122c143864483f30c1c07b864d0dc6004492b81f90096289c5a1825903e611fc43d83b90b0615f42b041f981ee495c0088d17041e07e413d900910a2216442d87970f5620743e484150a2e36b41c783852716251a13dcd172012391c427885b065a3fc43e4907f05164ea44268bb883f3345c9698a3314c628f47f7936f094633dc1c2884f10b607e43d087c92aea0f0413d8210841f03dc92b80111a2e1b2c427885910b61e8440e87c9041e0e3420a8d170d96216c3e48859103a21443d5877b0a2e372c1c7c38f17b1145e37c9080882b2e545d4838f8a66089a1c6ce470e920d7c5dc420f9a2e4b4c5198a3d1d424dbc25183852aea07e4107871904da454a1afc85110b61e5c3d587c90e1d))) (q (q (ReplayFast.packedGroup 6 0x84c7b684b70616038406384a50c763d9c7ac82d901ca432c3bf87331e8e072c74089ff1da1039615282d900be0a3c927820b1e560fbc1df80e50396073c76881191d010efe39283b78bbe196a185c2131eda032c220830b1ede115c2258f6723763da2185c2131eda032c1858f7308b20e8e90e8f668617084c7b68f69089a3dca109c1011a52041477880c704250a061a08153228e38aa109c34102a643ac71541f9a7fe4cda0f5c281220107862b79006805307ac1db830b19161b6453b83a3045600a4372879f092900a663081f900522fb40f08c1d0426194483e8baa874707ac0fc802900962fb2185c30b03f200a43198bec861707e40148dc517d907e657b8b5903d629dc0f08c1d060616d45ac823103c2307418181eb14ee1f043c28cbd18c107ae23f830b19161b640f08c1d07462d640f5828705da495c64381f906062bda0f5c3a316b20c2c64581eb1902161c23f86d90782321c3258237077e2184372865120e21e7c321832f091621fa1e0c16b23b90efe36c864b046e1b947f4865687470c2c64581eb1902161c0148bed03c230740118c8715ee08d4a738baa83d700a45f6857f03d649745ac41eb80522fb463081790afe11fc1858c8b0db20de4150864d0dca1e7c1d18c8724ae08ac99f81ea874711fc1858c8b0db2318432686e50f3e4f845d5430b80522fb41858c87004608a61148222861700a45f68bab077e318464086330c9226f4a758b58805300a40f08c1d17560e1453b81f30f220f0c0b181650f821f1c6408797103a440c092876a85531b7437287b31d0a08ac80691c305470c0414389ca805354a457b802919160a8c643950922021e6c3c48b59069e078460e8843050e197c031869b247e1bfc0f2928d01650a8e5ac802919160c7c0f08c1d15ee51ec3ca822321d20a1c7f38baa805300a4880879f061500a60f08c1d071600a48e187b3061500a6115802906020a1c1518b5913960e8a014c1e1183a0e2c1e087c910f2078460e838b0dba0f044db87c10f56470c2f9828702c600a437282a916b231843248c872a320e8a014c1e1183a0e2c630857300510c2e0f08c1d10f20a4463a402999020c2c01443a383c230741c5848714ed0b46143822b20f5084e32487e5190d07861098bed03c219ac4fd80fb86260dec0919561099a0e8c07d886283c30784335429385260b42109c899042619ae3358c6084a715e40958de103de094a335c66b0db21b74645836117d919ae5ac867714ee19342bc903716b219ac5d546958c9a1d8233bcb5918c219345d5866b20ca26f44da8c808cd751c457b4213863e0edc6308a770256440c3ca879d21d21d741098165039a3202109c213032e066c0f3809b081a2d6232cc2ed121918de6bb8a948c271aec3598bae8a37146c4cc460995b608c459e45d98b124ebc37645c38f2e41da2acc13b0ab116962208711214a10ec4f0802d028633c22acc4410ab21c44852843b13c200b40a18dfe8ab33acc0d9911311a63c8472881531ac1097e12f85d90f79155e00c91e488a7114c2ab8455089a342a2abcf1b08c6342228ec5490b3113dea1d84eb95e608c45aa44d1822250ea24dc347093512c60118e9a87571adc19d8d3710890c4618e839129bd0bf618e8255124a51c213fc5c30d8251e499d80dd05fa40fc9c1415f91760a42068cb7b1592057c61980d116521fb46bd8c3082bf09fc4c7888481a30344619815f17ea1fb46188ac90c4a369407b4281845603da068c15f17ea09fc14084d107560e0c1bd80d1185e2efc18e87ed18622b2425887a30f2e1eac19791c304560a1c06982cd06221b0a268cc9904fd12a609581ef21390fd60118676850309fc0af8bf5074e263c140840d2ac2048c6fd81050cd50a0613f87ed18622ca4564825528e21e6c3ba80b306020a04312888f186509fe56483f5165230d43f68c31046209fc5df91010f2a1e845bd8397096109fe1fa827f02be2fd43f68c3106ea2dec72f82551652292c9158c211d5217342cc809b1b810fe6115925687eb057c5fa827f1592292c3f68c350ee230c45bd956102460c7412a84cd1bc21e543d090f91cfa0cea13fd52901a230bc0af8bf5032b0df4a41415f82be30d432f815f186a1fb4618898f0e5e30cc0ca8bbf159224745bd419581a230bc4c7872f18661fb461887e516522dec6bd8ac882bf0344617815f177e065432887e50452034a0cac19520fa2dea0cac22b01a2495c617415f8fda1dc418f838b02be2c8c378822b10e621e43d587c90342547c8958a4b050e0c0415189cb1651057e0688c2f0ca2171406982871b0a41ea068c0d1046a2b22068c15f177e1fb461885bf22021e6c4138ac90c4203442f0415f8fda30c4564862104fe2fd4029815f165249742b78bfa82bf1fb461886210b7e014c325843702be0bd40ca856f24fa292a13fcac906ea17540db8c350fda30c44c786e90ade013459493370c9627e2026c37505360c4c333886911424b6c1a3804d043e415413f88af25c50e062e58b3920663bf20d0c7c90f3e1ecc387417b98922ff41c58bc680b702440d0939300b6126c06580db19d9016e0d08683065a0fd4994855b09a205ec854865d2b0a2434a0e93c700b50a5e120823f006105ee268822b07ea156c2b1832d2652058c180939303420244a07817b107a4f1c14b89391386) (ReplayFast.packedGroup 6 0x1eac8e182870cce0efa19dc3c70f2a440411583bb17f223741cb86b7063e0cec1278acb04622cb4189860d1bfa21da1e3c8dd072e1e8421a80d087770eec46e935101a216441e38c36877723741ec834f10e621e43cb87ab0f922cd47f3912b04561f841dd43d991ba293c1ec872b17f10f661ec91010f3a207452788dd07d734e406843d9949e0efc46e8b7f072e08ac333828723861eb48328de0877f534459643bb850e0c044e58b2c876f0c749ce93511066415c26281c526190e8e3d5874084ff2294980847907e609fa109c21324ad0e662e2800d1e120fba1c7d561024613346f48765299243e4206865f01f60eea14fc37b074e0fd2105c1370415088e92b829f04450e063428466865b277c233420f80da083c039430d8cbe088c93f828719d60cb2149c377061a0a4a08bc11709610a1611a830305de0a121b0c4070c9218b411a85e71b610d4e1fc93de869b0d140054247848e377a1a0ce6514cd0c2e7908f190892344216fc57729f90b6663e823515d90a9611b8e8483cf15140f382a505be51fc70895290ae207dc41787611002419416c82a50a8a52fc44c8b7685bf079c152854528fe3844a9485450a5e15c43b0889f20ca161416cc341168d0a962a2947f18d622645f18c1519422e820f3c54505b2151415281e7287214bc16f41e783ce558c3e642df8db61d84832882f10320b7c6f0852b17310b7e2958a66854b151415282d998d629b40ad8ba0854b151416f87cd287214bc36d882f0ec2227c40c90650b0a0a9416c42df86c21514a1c852f1c2220bc430876110022064838906505b20c2c16f83418a8a0a961528b98861729b46f08ba085bf52fc8978a3502ca2daa16cc561168d0b1ea2c94be854b15144e98de127c2299c3428c70851f19741c04281aae2495a120c7970dea495a109c38f01a5082eac2890284032c5c5ae838b1649073e4d58a7b046e2a720e5d3f715ea08c45ab41bda64a07cc1104171983e07cc53c4119a22604740b841178b8a003411f82411e121264018410384aa002a073c64b07a5039657d8ac30cda2aca071d4cb217a1fd2070c6c12a05030e23b91dc816f016ca9c40ab8afe4972050c86d1a01027e3568612813b280c7cd40599fbe26943c64045896a1294221809e8017038477880b71a5202840558dbd016e34a40718059010601147b680e11de2030c0058201231a06f40eb81d51ee23d94740809d088211c423b8f6909823d9c29183e9085243643eb82eb05ba3dd433c8f5a813b038477880c3008a3db400594c90401002e0228f6d016e34a47b9800b08ba11547b3895f1ed1002e00580e11de201147b6809d058e3dd47b982ab015636f405b8d2901c6016404180451eda038477886151ba22b344bb834d1eca133c7b889af061e1de204ec0451eda038477884cd21f1002e0558dbd016e34a401a80451eda038477880c3088211c423b8f730556139c04e867900163d6c4bb8f6505ba1c1c15082a5055a3d641768f2a813b3d9c7b48f73088206240558dbd016e34a401a80e301c23bc47ba8dd1098616543ea87db0fba437c40a8729013a0edc32d82a11eb633248f382ed1eca1c8432a40b7808a3db448c80e11de202dc8928e2a819f04cc08b850c816f3dbc0228f6d20260384778812502963a04494902281570384778915f01c23bc40618201217634a40708ef103aa3a040a480aa808b011485d80e11de2030c067820103aa3a040eb8203008a34a40a48e2b016e42ba067c04501c2457c77840ab815638aa022c0e5019e3a040228f671a5237ac0a485091c5503960228f6701860122067c0e103663bc2050cf6f1bd6055c8a18e2a813f039c677809e808b030c022844108b601f469440459b7a12940708ef1008a033c05080cd069a040c98c40a181c23bc407284a501ce04641508cef014104660708ef101ca12940738119031233bc6ee411981c23bc407284a501ce13943fb90df1bba038477891d707b234a48b18e0103aa3b446f5818f23e638aa081cf65011a023c68a8ed11eb20d4c4a240cf808a34a47ad8dbd019e129439687e70ff2217c33982a51eea3d6431d83eb1ed5033e7ad83bf1a5101166de8103008e01147958e2b1ee61774252803d019e1f4420840cf81c23bc43968ddd0312063c0678ed081cb12e425b8f7512863dc2070c0c301c234a40728e81028e452471541038186407a072c0e11a52030c0818e2b02aa3dbc8ef91451ee2046423e80e48233030c03e410381c234a4061884081cb16b47b640e180d2079c0a98e2b22260d02061c0c301fe084c34140c381c2084c06180cb0192039477887df25624622072c1e71de20a0469440e184263db406580c701923dc425b85ad1de203f43da81031a5236f47ad80e50616084c7b680e122ae0eda072c0e51ed2031c06480cb04263db47b885ad1de21ed46de85a91ede12941d140e5818e032406582131eda3dc42d68ef10f6a36f408181191ed6072c0728680839704647b580c70192032c1098f6d0b5a3bc43da8dbd010603f4694805902063d6c25b830b03960a947ac863b1eea0b7c1cc90490b1e46cc3fd41cb818e032406582131eda16b477887b51b7a03f469484b706160384677885e8233084c7b685ad1de2031c06480cb0f6a36f425b83ed04263db424f830b01c236a2072c1031eb603f4694808300be)) (q (ReplayFast.packedGroup 6 0x100c47f8493229104b644c8001024e444c2ab80eb1092022c0e78a7b11e64be48578db701362a5a045c1252322019c107843b011604b454b8a7b0d162a7a096c13b09ca24f46cf412791320004505813b024e04948898557025a212473d93252322019c50d84e5041d04b644c80011416049c09281cd142e13bc2c28a7c824f2264505831d0002494c50b8157025a049c09d86bd11062204a5f83e7058e201c1f8871d20ea0cfc17382150e2642dc12d85f10b7e17f42fa8a190ab211e20abd253142e282c09d8df31282161472a41519d7a444c72b40a989260122050c4e500df3a945784057aa520912027c2451be6389409d81ce800322640008a99142a04ac0278ae10da61afc5698ae70af619245d6404f8002285454c8067071e2a14569809b04a500068c8804f0dae22640548001045601bc12a805725b6050c82588670142007429f83db02ad0286027889901520004115806f04aa015c96d81432096219c669882b1c6501be22b8b87172a19240a8405788f60912027c0a90002091423d86d7113202a4000886714ca04ac96d8143209600741ed897a800302a4027806f113209cc0008125014229945cb8c4f18de36b42bd82350f3a1d743068493168a452404d8057033902860008125015202845c38b950c9208d40a8c6210739028600081bf04aa1b5c44c80010aae099c02780a904e605442d080a082a3015c0a88d2f029e339a0a8c06904f205444cc83db04dd05460a881591cba0f6c73f40018dae226402780a904e613341e882cf07ae0f6c19b8a63189a04ac000809b05aa2d0a19bc2350c420cdc5178a5704aa19242ca85231ead0cde31082350256389a167ca65172e313c637812b046a00046f28e2301360cdc5a282cf1c35133644c804f015209cc2668a6518de04ac11a85608b2b188499844cd9132013c0548273003a01a426684570256095453193330c1a288a266c561099a08d41678b9504aa3814719814f1bcd09ce87692352226050c0d989410d3200ac00b802d26c2099c2d8848f147228bc5328a6314d2095411a83971e5902a6033806e809f226402782670b2a09a2027c899009e02a49e641c1803a0f6c139404f91320704329804f1dea1a0a0e0c6d7217601bc44c81c10b430f6c43b41c1838223fc01681430039070607581c08b2b00646af458f84d64d4c17d88c482af055c4f945619c0638940a78de4881710ec85292c680df03442b08627113201c4205845704aa163cabf807d0e221a6403780c901fa09a46c08155029639722c7c1250a7e099c01581430ef514fe6978155029634040d98ce688af04ac517440b81a201c42b0862711321b5c20584570aae099c6998255145e14fc0f7854d1a1a1d0c1ed879725da266222bc0710c4e3382205c0d111a255fc6fe807d11e65624388869900de032407e82690816115c136853f1c49115e7188e3308ae38b22b0c0d1113229945cb8de102561e7438d854d83de0582291c15102ae3792139c2731331133611a84cc800f0bec003451585aa011c27944e58276109429c85a51d5e444c726447ba176011c23d44cf8b9e40fa266c2311685130e29b8c728983161453743e7a8ba0b1c2a683e684e709cc41884c10296269a139cc8d19a209e41398e1a898320c4890440b88163c1474c81471c7102860508e5c89730c74a7383911efe09b41d544b78dca461c252c79f1d39062e2f9818b220510562988414893f41941a944958b7e36c411a86211bdd07e60fc94a4819f033c28a4487a01a3a14372830104561eccac982cc88ff19242bb82f4861708dc3258e84808b08ac02242b7856e0c2a23ec3790b0205e492e94c288f3019c107447183ee057a225cd2d220110d635894ae822f3bec08b44118c96215a167d04b059d06e61bf81b8881b19343c043ff8a7e54ba0e3c11b028505b60e3816c87eb361c73443f389ba241a047c08f1d050f9e36d83e684df01a413743eb86fa207a1e6c6db1af90ea636c871e814b15a46b6404586fe029201ec03d00890abe2bc82ad055e51aa1aac12b0af25142107c0770b02083c82e8ab6841f083c55380d119422a52107d47f00ed05be0958e1680ef1684508405580ee08ac92b833b19562b3c03b822b24ae06dc56886ab00aa2adc31b83cd026e4bcc1ae816e80870e2c0214077959e083c03b429fa1d20c32107cacf152a4f7c67b87950f2e1e843e083a900aa2adc10783830c6e016c1ab420f959e2a543588055156e1d34a574055959e03dc11583eb0676015455391010f2a3fc48748a950d620c34568839706aa019437840779d422a5202ac05515a20fac19d8acf01ee08ac5638053053e2a5449c8a810ade1934407405587d60cec56780f704562b1c02991dd0b8a100c02a83f31422083c540823f1e1201da1f9c3eb06761bac23343eb83fa2b3a1ecc3f9280d0f1e5c2833b078e0f645158b790aee51fc5b080d1220214d42e143d982560cd43ce881d07d50f1e2448a95045608c49808aff1cbe332c1dfc38f06850eee9bc839886770cec5968445184a014c2bb86e50f3e0ffa19dc3bb17f20cec5e1899701f70c4c1bb829b01f60c9c45040fb81f649321ddc33b17862dfc56588dd07220c7409b8c3f2a2a1e941dd87c321210eee14d837725e62284115893110e10cee5bf88dd072e0eec5fc83c70f2a4404115833b0f46) (q (ReplayFast.packedGroup 6 0x2524a3f88a2825b0224163891528fe223207cc9c11256056c44c88a6803b05b400e81b2815f094c493401da45a00042a289b5071e007470686d5015e0d6c70c869b0dde09a407c849706b602140418087037e04b46d08db921fe18ec651867a803b26d400080850106021c36887ed1cbe0d6c70c8ea901f206fc0968da11b72158c00e41bf86b603e404180871b9218ec123412d810617e42fd8ddb0c761ff207cc089010637546df401d93220c3c3b2801c815f093407c812d015d06e62bc8577113906ce0d989b5116506ce2bc816d140a1b640428083039a242c0dc86e510961d7c3f8819b0366364a0dcc90b0c9a26e20d9c403011210344dc416d82da26d40dc81b30afa24e448a41b382da26d40d981bb810a059a0dcc1b30106094a0d9c1b311220e9c446888311461af409d82fd0ada0d6a0d9d27b063e1eb4832947b110505b64da816d039a221a0b6c0850afa410c49c88f102cf498c1aa4159822216048038159001e023c2bb816d02ce2bfa0b6c11103fa17540b684d9036e2c64599813907222cbc30e931282db160c08885d502da06cc01c88ad166506ce2bb816682db15dc2ea81b702cf18a423941598222003c0fe8167160251fc20e8b1b02b22c320b3d529022103b635084fd09f213ec0678839037200c2047c16d0a7607f40768111001e023ca948b1a811f07f40769491109e1ffc088816d01da07f400781b3011e059c57e94bf163d059e08881fd011e2144405884f02da03b4099816716e504ce91781331fc9059e08886c703fa0de41a5858102320a6c1a787a102da03b4a47800f02ce04ec747831d086a0cfc1c182e304221a3c473877d018a19443db8ea312d2162c1cf41b38c9204442c0816d01da07f400786c7285a1b745af8b0906fe0d2c08c945482db07f4076948f0222003c58e8c010c9215dc0d98c0901562ed436e816c83671b6c07681fd180215dc324948f02db150491c416786f20dbc1b88383063641d2047c379292a023a076c0ed02af51fc08840ed8222003c07681572a522c3a0abc0ed02ae1b740b388e910a2150426b89170d9e2e6c6b98b9682cf1b740ab8649001e1ac42bb88e90dca4f9c88c87a30f6618ac21640ed82ae192407686dd285903b60ab8649001e15dc7f7853310b2216c40e87c901da245448881f724ca21ec26e84e31b2e42241e4858b164d03b60ab85770c9204440fe800f01da059c08881391629059e2c086c706fe0d2c08c813b194e4d6a076cfef109e1ffc088861d277e100c0fb94bf01da04944fb95291621055e088858103fa003c36381570c3a059c0b68b63161a0dfc1a581191b3505b69e0884f0f42214430e85bf0d5a04440c4800f02da54a4580416d8f560e147f389472aea0bc4738821109de1d3c0b64167970e2f2c0acc3851375055e088815702722f446508b8c82af04e4627413382c6122c172400f8222003c09993f30272318c2bb815710a22caca3f8bee811f104c27f8179011e20f41b841579fde31da007c1fd02ae003c0ac81670aee2eca0b3c23722021e7c42d82d682b3055c007864b054a1b64a1e8b5e82af003c325815726ba0c2c299859316c9055e00784d70aee169c5b1400f801e044200aca432a92284a007c133002a003c656861d02721b643258c55287a4d6c5cb400f86f213e427f8179001e145c41e415188fa27da099c1fd0542092a096d0ad07c5049e52e81f3180904560678248822737c439a40cf805e174c06740eb8492087c067c299015319043a8864481432b0c0f98a1c80df2b0c50e8afb0db238f2027c5bf0c42098a00ec2f90cfd001e1a480019132000400390bb2b12011c8bd806709e6219c067947d0a1d001e00080070da61b04825806f009e4b6c00e404f800e0004369806f0d82412c033838f243e00760a1804f003a1b5a037c5570a16410c424400780021b4c3bb869b0bd2219a000c06f0eee06fc03785ef01520004889804f0376001c0b383130141001e8c8800681531b5c2ab80eb0002444c02783db108e41048639191087e146a037c6d7022604cc05486d70226049c1ed804f025a106c77a800100de04544a581c1246a444c24781510b1213020a8c535199904b6089812701520544096899b0841054636b81130267142c8f1412d809e070436b4127a3224cd2089c1130da651f436082fb04d2099c423855709e20f82089c113015302a4abf406f80de15f4093406fa6721b5c0008941009e2df428780eb0266155c821921f23c6143c8c8806f04ce146c8a4894b1935049e81886d2803b00741ed8792822721dc0274007800e155c13340a1a64a056c4d5408b823a071c353406f89aa40ba027c0010a6a01bc0338127009e073456a800102b62a6c54b8a9d0c9207bc25485d115221b24551406f809e07340938001041e056c54d8a9703de13842c284ef0b72206c401919121062a7a027c12711320004037808b014204ac027919100ce2a7c107840b26e102860008899024e01bc045813b025637ca045c11d028606cc08982890a2101be093889900020494889855701d62124045812d027639ec037820f23220282037c5571092444c09d8e7b01d6022c8c9806f222604ec2ab919304ce3a1c075812502a217ec2fc8eaf1a4e3afa096c001024e444c44c855701d6022c0928a7b153a073c19a879b104e04b48c98a9f0822) (ReplayFast.packedGroup 6 0x4bcc0188015002202ac05380770d9a14bc319801d077a02ac0678377053603e4179836b0d46183c00640d7815e08ac04480310f561e5c00a808124f624547f68dad0a5e049492b80c5022203b4a7f40af815e02243cb816701ad02be3d5879724f602ba044c757025a0054044800f025e05d492b412f803a48cc455412d825a00c400a812f1fde271a097c015278204e41ad412d802a04a636382230659035e00a815901ad022600e9233110d00c601887ab24f61e5c04480afa7be2452044c7ab24f600c41159257018a08d4460403190161e5c3c280850112020c0438133032a00c41158335065e049434b89f7015e04a415d812d135902be042808911f602bc4804031832a04cc00a885310161e5c3c28083010e495c0088581274200c40b6863111f63354480403186f202044fb817909fe04c4097883d130e00c20cac1330fd61e140448083010e100c0ba9257033618c447d86490329066e3f58089010624144d8864d032b15dc25641758f2e1e1411593df124204a4476413386ee48ac00e801510b61f243cb8133045608ec00886a506361a8c19881750dc104ce3cb801502ce214c405832f27be1a5c0b68195135204cc4d641958c9226f4495416d810a02244d880af13b5059e258822b065e0c6c08b81da825b1b8c2aa41298106021c40240f9803a0ef414d88e7015604a2057c5730aa902a60408618803b02bc00e8015010a235491788ce80ef005435886af124d007607c801d015226d403b80a9002a1d9c3f6835a80ef005403b88bd0d6248da07cc0af003a00540fe89df11ad02be00a801d015203dc3b3835b188a1962054c01d01522144057822b0f2e00540fe80d7a7be24ba062d27b12a502be07b8014815302bc054811710a224e42b792570456202c3cb808501124f7c495939f0aa902a62e28195127202140418087084e54e498e80c50152156c6d140c5aa72495c14e921f07de4772057c8510f5649ec3cb83531229007600e83f9015e25e200ec01d112a0214043923d28fe24fa057c235118d007600a8189002208ac00e853312dd007600a8cf71235005600a812b018a0074463801501ae23d40968085010615e40cd87590eb61d143c480f9015e25e4033854d12cd03e6062801d01ae23d4326896a818b031400a80d70106094c47640c5802a48cc3ac9065018a22f46f08014818b08c418180150106021c15a81ed0f121f148964015818a035c443812d010202240418015114e13e42be80f90d7e059c451861921422274058835b07f6225c32684e1084a12ac64e90f082cf03140dc40f9818a22dc0dc80c5003a225406b8887114622742c486b50c9a422c1c8888c802b007406280d7110e021404486db0ae203e445b9275102620443e4884b0c9a005207cc12d018a020404486bf0c3242841ad8897114616147f284ef0d721094298945a81af031404480d701f2229c4518fe5101a204c83287b324f6224444693df0456012a07cc0d7010603e4129892a81f30074042808301f225bc2c284ef03de254207cc0f9025a15d40428089246607cc3aa875d20e21f1c92f8552825338a424040f981ae031400e80f9112a22dc4538129111903e600e80d7010a022404180f913d226240f9845f09de275a07cc0d7010a02249a3801d02ce48cc3aa907124ea15e407c875920ca035c062804b04564f7c49541678af2035c00e8085011225d493a881310221ecc425927b127e0a6c4b58649078225e206bc16d01ae059c6e2896081af04b435f819f02ce00742bc857d24ba252449f92330eae14d406b419f82ce03146e2889082cf03140b68167037622dc941812524f61eac09686bf24a614bc0dc80d682cf031400e808502ce22520b6d22b018a0ddc0cf81a3112205b445187b31169068e042808724661d543af90e9104249b469c8948833f031400e8085112a059c49f416d818a00740428087112249b444a412d803a260c06288b3010a48cc3aa907102da04b44f1416d818a22cc00e8983246605b44f789b90eaa43a493d895b0eb61fbc3c480c5116602240418087022e1714485864d05764e24206416d818a22cc00e898324661d54874927b12b626e43ae87590af2192442586d90d1a1a4450284f90afa1994268941a825b44bc4e840c5818a24dc062812d121603140b6895b003a260c05589e3025218cc502416d818a0214043923d137208ac2bb92550c92495c4f7412d803a03144c1947f12b60e1448f88e4818b00740624129872202140449275221e521a062d47f025a0314a948085010e05b4094926d07161eac3e09088825302140438129121d05b6a9488f10106021c46081f7060608c4337912c825b54a447a893f010a021c91e8231118d04a6a9a88ea818b1ea435f923f025a54a406281290dfa021c0428ed70c82021404385cb0ba60d6c4668ed30bfe557c7674129a9421afc31d874703ca15744b640c5825a03149b09545025104b6a94812d02da3264a9480850112021c76a82f70cbe067a0b6c1a3034904b635f80890106021c6e3876d025a4d843a3855f0c7224ca096c0830112021c6e3876d05ee04a60ee83b081f3021404390e901f225d44f4926d129d03e68749071010a022404392750aaa49c44b040af8106021c094401d803a03e4044812d1fca020c44c80af114504b604288130ebe1ecc1aa927b025a))))) (q (q (q (ReplayFast.packedGroup 6 0x48e018846681ab2a8450e80d515f6047e1148665015d035606a84608227193c3e540b595fe2884a088b32814b18943178b2e800b001405a80a500020f2c1e786d50d361ba428285e8816f044c1074005816a001485e82292a0a02da05ac0b501870004a9240b58d06030c05a850523b902d605a83431272001411486830eca35fc05240b5800a087411486830cfa1b5434d86e9023e17ac3b280a52a62532490f950b016a3ef208fc63b2a71029605b80058b8a4de400385eb0bd20a04091819b0dce0b24002819f011a068c0528501023e159445886bf05fe016a0d1c683034617aa0cfc0050bd6066c16485e90d061b9c091828126f2067c0d1d0111171067e2b48e44800b00142f5819b05921a0c2f480072a4d066e37485e90a0a001ca924123a4ba15f41d240ef8cfa1c045fb86fe804f009c6a040e58142039206ac58915c9001e1c781230862477423b800680cf0d242184031aa5208a2004c031181a03540048c6f00ce00a492b822b047e2b8c5cb904b068a3a8400591dd04ea0e648e08bda80cf002463780d501de08ac0188c0d189e273403385c701a20a5c7848bdb22021e7440e83fe81df002492b8c6e80130354004952914c9002662786490aee002463b815900521afc0188c0d172e03540f9873921422f6c0d1925c801300c46068b9707221b6462785771cb623a4324900d22de1c7443980ef001103565718b450062303418180d50f8252b206ac0d518de1e5c6d88b9681ab03540188c0d168a2b8c18194ad0f8e207403380d107fe313a06ac19f005100c657181b30062066c63b80010a5e151406881b9168a0dec821922b0b02313c06a8a6513fa09f20dcc0310002151406881b328f61e7438d889914ca04ac2a641b3863a2e5a018c029036631bc5cb83f506a61e7c42d80310d9906ce0ac802883372b8c0d280d1033631bc5cb8361189d066e0cd81a58a8a00020d1c1f303461b6c2be8c6883473b8440c856f01a2313c270952b0b6e0ed42c187a90051067e92b822b172e00c467b40bb846e02ea09ac5cb167219748c88efd026a36ea0cdce91077e08a20cad28b2a61044e089873708a6118c22688bf19b1064e12f8a7b1412056c542417580a60d9a0b6c245002104ce091899f2ac1002600483b680b3002402c413180120fca097c0090b5d04b600486de81f3002439d40c18012030207ac0090e1903b600490dc81bf002427a4081810225da06bcfa11a063ea2062ce290a3d02ee32582e8817307dc58f40a99bfa1452041c88f001d00560078015010606dc44792bb18fa491c1ab80b318ae40440ff90190c9200bc00d81e70df6413424240899e723052041c0892966020c1ab40899326221461d4015862e022405481b7002a2f02054c08f01522f7c057c65f042502a604780a90456495c0088c53288a074463d80af0c4a2ba2057cc7b0d5a1b7488c9529030d02a6880879f10b61e54874808f1fde0c346334015a4ae08ac00a9100811318cc1254083a2b24772007c00f190a02140418c3d00ce31fc5d19191190602245a893e10f36209c99b8aee8113003c6428083187a019c63f8c590c9202148c88c830b7e50d40008c17174654a453781f30e722f942c78aef046a188412a8cb9207102160078c850106151461e400f801e02140888c7e810b020c4ef8c3c801f003c63f86c713d60e02007c085001e2d42042c08515de18940208c82810b021463f8c6d28523fbc299885124ae08ac41f8be50f2e059a042c0f50111020e5778085190a18bc0418c7f046a02267568c5881072bbc0428c850c5e020c36788510f2e0d4c5d14085810a1104147408784aa189c6d98235050502160428c7f15de08d40428c7f1906021c3cd88270bc63162043d10117ca0cd4a3f812b14dd02165778071088212245778c830c4e11046368df91f39020e29c8c6c81034b3c03e80fd02023ec46fe8dd31f5223ccabf8e491f42064c01e4077953e2be4571813b0412162434b8ca48063277c1da40258996037a00ec6491d09005614f8794801b2f1cac68bfc8013009445e8025001a21cc4288015003a0ef436386b10d9600c41c8939d0ca200242f885f900ee034c135834c80130034428801d002a3fb43e087a3001202ec05c8655107643bc12d874d067101de00a800d10a24f0446b4031802a0034428802500ee0d6c9e088d7004a00c492b91dd077600741de8015049623aa03bc025010218644754025801a214400a807701061ac4365862b0c5e00944fa89df1345009600a801d001a214404186b10d9618bc315876706b6172c01888730f824e74012865124b223dc4ef89048107005400688511fde249a03bc015001a21443b380a906b500c600688510f821e8c00a801d006201dc4b08915063a23043b390870f4e0d6a03bc00d10a21e8c00a801d010e01dc358957513ba1b2c13a8301016623aa03bd27b0f5e1e240438085247a08ac00a808324ae24bc00886312a5223b2018c031010a021c00e80150d560d64328800d0f824f3c895403180621ec43ae800d10e6007448a939d0ca200540ac923312a622442e2927f01a60a049c9938f00ed00c6006801d122a21cc9ce86510f8200c406285c524fe034c1409393271e01dca08889080ef003442880151fda14bc040889a806300344288015222218ac460400d815e08ac04480d7027a) (ReplayFast.packedGroup 6 0x347c9ba8c4a82c32964512863d14c102be18f81610456059488087970f821e547f8834f00c202bc00782d32aba16ac68741618022058418f816594da07cc3cc83851741058600882d914da058408f800e82c307cc0af8c6a82bb00145ef4157a9d62f3a042d3eb002901360ab804d00c304445ce82590082337a026c157010a2e8463e806106f631f44f28aed1b621e7ca1c86e9009a384472d8c5680c302145a78ba12872192c57680610dd600541b08c5680c3392c030415782ae0214a1c8ba1000e2d3c0bb82291c96018457641578366003c008822b000e055c67b89df0a7a00320abca3116062e240ab89df0019055e36c84e10c062222042c15d02ae0004447808482bb06940068b9314c237840f7812b0f3a1c6c0b08ade82af1b640d2800d02ae04ac50b800514d62964316847e82af069400680010a5e045c518813b1b5a1e7438d815d00e2285a08bc5890d6a1b642bc81ef02b634e44ac881907061d5c3cb9451033a0cc4881816305660c6c5b392d7160503ae0028c6681c30ee40c3864b166d037e0088665048902d60888011045602d49ef879f10b63fbc60540b5816a0346008816d0cbe4aec33280ef01661a6cac140b581a202d4008822b0be2181c75040d1816a0964068801101be243432e82bf0cf9037e008822b022202d406f8a7518be09640688b570ace0384a04878681c3026c39e40df84b202d40c180d1855604445388c8906ae197c07780b3248e122c34d8301020e131c0318c6f0fea0a1c4ee8be7075e1c142cb8c7b03e64ab205ac391016a50443e18853201502d6088894c81570c741c886b106120eaca5385ab0e3a514a054c28b198a1f0203ad4a7097a1e8c32883a280cb03cc0fa85ba80ab23f4737405380ea4b5201cc7dd01f100761c5916e801b003400e803904fe0cea01cc039041e08d40688053113201540328b8514562d842258d3880cb056c09d8a5508de28da029c0d1001a00e4000852f00aa24e4a3f856f0afa1734029806514562de432483a080cb056c35e813b149a292427786490b3500e600680e1003b00745c08055188e034401c848328fe2f1201cc01d1702056c528401d80ca0cec00e82510c9200e40298835104e244c107401d807200340298005067616fc054822b041e188481c800d003a001419d8649016a308c0e680aa816b1524006800506761924054801d068e02ac6f49043009a0c4c1bd820f045616fc3598053177a262c06780eb063e440445080330f361e5414388270e2e11a410b80de803b0034002833b015202d44ab800d0156007492e80050676083c31080a9045625f44128174803b0034002833b015202d41158039176200745f940a9841e0034002833b0c42045c05580390be2014c054873f17e502a6006800520860dec189866701521c9a08bc20f001a001419d8621015608d4a9483bd04061c5477640b5841e003400292db016a08ac0068005067618842df80ab0072014c3738377058a40e43248bbd045616fc3598cbf10fa2c8c3ca84030ca2562c37b84ed281902d60068005041e0cec31085bf0156015401c9529001a001419d822b00a640e43248a49001a00143748347077a15f40758051040617342cc871502dd02ae006800500720cec029820f0c42111417a40a58dca1e7c41787a31b5a0e44885814722dd0196002800c80ab003400281b6807300e4371800d00aa001419d8065014a083c489823510521e7c19a81e10ea50296006800506760c7c10786e3122608d497d4065801a001419d86e316160c7c10782c325f6244a02ac0390ade497437483790edd00e600680050676083c99b88290f3e08cc2b79541066a00e402a8bb10dd20df43a940558c42015201cc00d000a0cec99b88290f3e08cc19a878b0f9218842b789390dd20de401c8a4100ab0a140a98436807315bc49c857b057a2fca006c0550072003202ac5d5001a047c23383c700aa495c1158065077a0c7424f93df0f861e543cf80b50f42216c04c820d210e083a032c00d24ae08ac02a85d5023e0f1c358849f1d4221d4032800701322ffc10689230425019610787ed01490156006811f08ce175408f83c700a6495c1158cb7093e3a8434a820f0fda309a006c00d00ca0154055899d01f500365c180ab036e31240068c3b17fa083c2c384b880ab02ac19d8b310c962e0c0068c3b00a630a42b9805481572e0c032800d1876014c2b880991662083c08b806080ab018402a4099a6f212c41cc91dc80cb01945988bc7001a30ec130800717fa02ac529816503e6026408f8c488157048c1304065978e0a840068c3b015608a46248467041e294c118954102ca1e543448065247902ae0068c3b0676192c11b8e850ae630a2006c15728fe02ac598817b067608dc5e391010f2e1f040db8c4902ae26d4006805482f7048c0abcb8314a615e40558b3100a630a43269037063a2cc4a3d8054822f193461440ab803e02ac5e3831f14a6045c057800724ae2ff40bd81f30581045e0558c2914a615ec5e38053036e0cec6248e5b034207345fe40ab9852045c19d8649026e00a402980ab14a615ec41a88271226015201cc33b02ae00e20e3cf3f11a234920e0c0f301d906fe1938986837755d43f0823d094506e636d94c683670c1c0038229060d068e96d80f6833f440467b8b688337080c64a40d581aa)) (q (ReplayFast.packedGroup 6 0x56456b857702322bd436c8081064a0632040c159022e236407d8080822f0564097811682330464097c15915ae15dc0408139025e4db40928151001e1b6c94a8a9c827305644e7408182b2044455786dd01022b5c30d812faa520c92040c15902221b1c0978fef010200fa097c15902222864557812f15ea21441af879703d62afa097c111023305640d98117816a2a72088c9df002903ae09280e593ee003a070c565001d037e01b800e817b105c690408f811e02f4a3f8be8817b54a405e40d781ae518ca3540d78dc60ac47c487590eba41943e38335055e0f2205ec7d318ba15dc2758e84817333e42a58d52815f2aec0578135001202e46058c010c9212545b840b9800a02be60780af02b2302a057c0af12e21b1c018c031070102be00a811113be302a055c31f17e1023e5d38c7102b629ca040cae5011e2b82038c5350ba10186006877301ae013626484ce802b01c400a9257045217148ee95390502016c89b816b0afa01344b28939215a54c2026d53900b6542c0ca401580e21b1c0039529068a171408f91dd24ae1fb404c9427045617244df83b30426016c32891c5057e013400a806101010136038800d0a5e122402640979ec6025a038c159007f01c401f8c0b00e200fc5ba800d0a7a1b1c1a58547085d00fe055803f015e2da4a3f80de815f0034038803f01560d3c05786230cd22e92057c00d007e02ac057831f0a7a073c9c340af8a7a345c366952910b61f2442c881d0a7a089c51940ab80e202d405580af0a824dbca948708815f02ac03880b52a5251fc58940ab801a150c67b86b10d9a216c3e488510f561e5ca3887e1155e01c4a3f80b4807f01c400680ab015e02d405c8b5709861604358808919ee3f54428884f10b600fc11887ab0f421f240dd927d17d502e6057800d0a863fb418e839110a2213c42d87970f421f2421a9105078502be0068ba9172a14dc6ae8859103a162475b8b8a815701c40069529016a2e5405a8ba90a6e3574052c84f1fe21bcc4b4838312121be2044d2691c69021e5d481cb1d4101c613d800d2a5214f4008822b036607f40388cf7175101c6008822b03fa49a4428879727be2e2c27081cd16da003a02ac60b00a9018692b822b001a047c23380610c46189c5618afb0142555c5594061a4ae08ac00680290c5e33dc54f404d9a86352422884651a8900563e780e51fe635d2007c00f000a01340308c1100c2013455e8061009a0054006807116e6003c1a180871c1a304a026c8990099020e2a8800c802b003c0d28441002a1bac2cc8061001e01346048b730b1214d4241813b176e0de42c0854502323aea031c6d901490186031808903ee0184041800f046e555c057912d0f820bbc31680aa8113018403181f7010608dcaab8089086e02be026947f15590226026947f17c1018e031808280c3022403080830dd60ef40268b4b017216645a0911b0a6a057c5888379015e50ac1228f54815f01342c08b4b001e1514a158245150e36ac00680711a4502ae8c9800c8107020c00740758716121a031c00f01d6003c02681f702be51fc0ae4061800a003e0268075001e00c40308117173901860268075001e00c495d806300c2186463d406180c6013403a80612a5200543148139169a3a82031c04d00ea003c0308581015e1ba41bc865f2a52005422080310be2188c70c80ab01c205fc34d834b00c60a1c13582ed001626cc05e87ad025e359c7f38407179904be0269529015e533a05ec06100ea005431194370157013403a800f00c2160405786e906f21ac40188c1117be0c7c1c28e712132051c8de4075815e045c0308075054255ec0554075822e01840578075015730445ce839102c101d603a80ab015e013401185c52a324e3c1a2820b16ce2ab405e8e6d001501d60558075025d05863818c66825f045c03080af18222dcc55e820b19e6304a055c1172af62d2a03ac38b00c21aac026807522764e5c38c822b054501d605786eb069e0ecc03a80ab00c2189454d80af0dd60d3c1d98075015601843128117009a2ba418f9519093e0a1c3d6951e8157045c03080af18f62e7c1ec834515d602ac13a8d9880eb0e2c18f811700c217c448682872a3e41ec3d987ab045621e43e092571a1e35e4895955d173a13140e2812f00e9045e0ac8060815f02bc92b80072af102be030808904f501860448060810b192436c9187094a396a030cba100c231f45a782372882315c32493df0f3e02140308c7d169e08dc9ef879b0fde209ca208c570c92101c27085e3094e14840144089aa520132030d57b009a008cabd804d17c6001c08f8c152a32495c168800e809b0184447804d001e0224518831d072208245304089801e02245c9812b0a6a045a044c00f288601360268061026a304c0028c11111e003c36c8abd0c4211fc6014061809a022460a8061009a277c92b800d045614f467b8b72811302240b0811f001e29b40f980af07861efc7f894f8815f047c026943e8113058463e80af17c602245a781650cca003a0b2ca6d174212cc635408982c250e4536804d0c960594a86808882cb08dc32586d90d22392c00a832f03a21e6c014882729a9058603080af023e003c0b08a3b1e1607cc4ef800d0a7a0b2c42c881d26ea2f5a0b0c11f001e277c00682cb10a221643cb881d02ce14f41e2816103e6) (ReplayFast.packedGroup 6 0x7d204ac0a70aee192401281fa80df00840088223012a0044053802500a2057426d84030aee01bc04281890b02076c01d86e8812b0084008822309b6100c033802502ba1b6444c80b28043001c26d84032a1e048c01086d9012a02a403380b281534c04115950f0246014405080a900810256003950f0eca4c048098095267602f430a86790e1502560039301083e019c6a74021800e543c09186532602107c809802502ba04cc05a802100ce04ec121809b0432268405e8cda804300940ae80072a1e1d94a6481232602404c155810502e24cec65486790b461852003c0c30052001c012815d0376089420c8010800f030c0148021012a0d7411280d5000e014206ac35d024600a411286d909b6100c059c0a7010222240b340958db2030c01484030832004431085bf012a069405385770165025620c8021018600a4008862100ce0142049c2130bb1008601080c30052024c11280408127030c36c802909b60aac2018477083610640088621014e15dc324808500de12bc11581db015a024c1bf932c80df19242bb8159077a1bac36c816700de02844448395072612bc47485b7012a1f042c680ed079100860108391018600a426d801503ee044a010c0c3005200841ae822501a90086061841904be0084092831084bf00441de81a100c6176c32481270151030e061815b84be007e1308263003e00240128af90906056c558947f1435098e002802515c22bd4241815b155e51fc50c4261844a088c0048005004a3224241815b17ce51fc538425f800a096c061c4770185096e12d801f044a2a7212dca9f04462e9212cc23b1f6109562c38585025102ee0b781330db202ea129c48b167200a2128c589042652aa126c4410855092e220842882bf11040af400d88860032123c44d001908fe26f800c847b1124006423b889e0032118c45b001908a6231800c844f115400642258c4e0032111c62d0019087e22c800c843b111c006421788ba003210ac4250019084e298800c801f15ac007417d82fa003a108c499001d083e2ad800e82f305e4007420d8afe003a104c57d001d0816002832c840315e47c44031800a00c2098c4090261060e2b8867481af05940d0816b024e060c06b41ffa25a029a0c1c6d9020f009409941038056155c0a18e0a81df05840f9815081c7101c00640d9856e0032059c1db230d009608192470cca041c1d780c701b20334059867901de1c1434f802506e641440714107820e0eb434d86ee820f02cc1ab810713d9040e4478102823f0c7c18e81108207060c01481ff014e05d41008103068a019c0b794710f36209c99b811f002108060c1822483ff047c00886490402076c0ff823500ce033c02080510e720e1415480a0840300443248183005208043cd9065104e25f431080cf0aee208a100c011040a36c41004205802219240c180290b7e08142f08827019e15dc9a24205830600a43109101019d0806880811083ff54a40d040c5921a00a2025c23702dd00de33280672a16031401b947f234e012a01bc66500ce38a414d8377052604f41b586a306ca191401b8099093507f6270800c83f70104028806302b904160828c2d08ce08120fac04102ba033c248808683df105400641eb8a5e53120f3c23502b9045e1bf8116811f07cc06b40118022023a055c0110155035600880d481430044050406f802201ba093c011024d0796008834083c300441004171802205c2014c0110051076e00884f683a300441b141cd802218220e2c0112a9d06ee0088600836f00441ee41b38022222a0d2c0110fa500ee008803a8347004471d41a1802250620cfc01113a50656008897e831b00444c241878022281a0bfc011140105ee0088bdc82ef00445dd417580222e3a0b7c011167905b60088c5082d700446024167802228720b2c01114b905860088a2882bf004431a415d80222bea0acc01111c105460088b24827700445ae41398022307a099c01118c904be0088bf08253004463c411980222f4a08ac011162d04460088b6a81f7004458340f78022291a068c011147d033e0088ab2816b004453c40a780222b6a052c011168d021e0088ae481030044546405180222b0a020c011154100fe0088a66803f187c006401589f2003a008c1110022021c1bf8015003e37a418989b501ee068c06781151142029c028829507d607ec099401f807e02040ac801f001e02942c380410c4a2b0425c8ba48083007c00780a502b2005402086f92701029600f81590082317c292800f0ae601040ac8c1b18e607dc43d401f8022007c04340898b1202ba043c089008200fc0ac80a50c0e021a052c0a50112005401f808102b202d40688be7063e0e5c59f827b1831034605a80a51af6020205ac089002a00fc040815916d2073c5d28625227502960448041002a00fc040815916ae3ac45a9408982520042020c1b3049654a40084015a8fe004600a89df01a200fc0408159002231bc5ca862504b100462998159011221443cb8011045601040528de901f6067a052c159016a01045ca8ba9014a00fc04081590ece2e92020c11102d900fe08c8159007e0204363812f01ee00441a2890d008223f420989d4825f196408c890d025e19743748903109a00442bf8040825f0b141bf80108233172c980890d0502082c89b4117a92a00c2040c01513be))) (q (q (ReplayFast.packedGroup 6 0xe4a3f80250366004402f806f025e05ec11b864b0b02108c08c813d05be0ea4174869d0d4219442fb809480df017c008823700de009432581b71d0901be02f8011046e192c015806d1fc605aa036d1010f2a3fc418f838b26ce2cfc0b1808700c71ad483f85830b22037a02fc02b007251fc01281b30022054408a80a502760c7c14888730f2e23a40704059846e192c36c88350ec2039c32b81b920061e24832848b0ca216f41998647031e1e3a01cc0390056009400d81b30342004402c80f702d605dc32488a880b300e4012801b036606840088059016a059401d80d10c9201d202cc1a100b20094008872b026619240f38e8480b300e4012801b0342004409781190c92018c08840518dca1ecc3b09065031645ba01cc159034a00ac0088173007205441c983950056068436c86e50f921d84832816102de054402f8ef3009e08bc02885b5046a05bc0d0805f00b212bc03784bb0b3d016602f84b50381014636c802b0342048407781310b6d013e36c81a1005621848388761014a12dc06a854f093a03bc0c1403982e61b640ac81a50342004401c803f02ca20d43b088610f124194838823701aa0cbc027854f0b220c8c19084a102063fdc318404f846e021201cc03902e600ac0d08127034a1b6401586e50f9207fc0b5403982e61b640ac81a50056068402f80110136013c20180e3080a20d43728861104e1fbc3e4875f20e2016425584b500a206640ce81c9024a03942a7809f03b20e4c1e483050071016600881a102e61b640d2804f105e2064372875f106a209c20280e30806026c0ac84bb093a01440ce8125204a0392028c02b00be070c05093370466093403683f703e2436440b404f82e61b640ac81a50342017c0088051038620d4027888900e6209c25a80f107da016415c828720be436441680f31ca60312079c4b5048e092c0af85f7075101460b986d902b206940d080110136017c01586e5009e222403987c90ebe12d41f68199033a07240878179047208b407a80f307920142079c2dd01e60c620bcc88900da0fdc8c380f30b8247ba0b9c025016a04ec099809b02ce00ac09c817102e60fdc181815c82e700ac36d8209002a02c40cd4159834a00ac0128109027204cc05a813b0136059c0ac840302e238f41e186db0f8203943ab81250401059e012813b046e00420acc025005604e40088157005207e40ae415781362ce4486848b050e1fcc206410982121b640d2802b034221847f881570de602ba0abc6d903420694a0580870db2068400893b1028f082400a94fc82131b640d2802b02a205bc084816080570094015413d8aee046208fc21307c902060d086d903de079425740678aee029a015c02b00ce0dd4010cb39004204f437440679132068403380810366047ca5481f4824704cc0f7816c80cf019c0158aab03490206033802b02760294040950f2602084c091822b20ee331407d412391320682040c06700221b640b785771cb61e7c0408db101f5035610480150bc900ae033802a81a702040ae8087014e071432681ee808307f40e6402b80824b240154041a4ae0102015c041004a477420c8123083e171c90f8723226e00aca9c80d30cc2016c06a851f01be07740c0402b86ea24e4015820880ab005402a4041802200a4012806702b2051c31081bb01020104053857702ad051e0a3815980ce06920a3c06703b6009401480110b7e22640a381a1207104f60c882088243162405240c38db204a2027c04f04a601ca051d07b136e0a1c18095191141003e0b1848b001d02660b1858301bd00de68c8e7702923882011c023044e091c6a3402384b2353200dc0370132008c1bb829b0d1e239c1b786610036028c061817c8147239c3308d3502421eec05188688037198414d8377059a04f418a86e9041e430c00d89d881470a6c462832906ee0dbc34780c7014625cc108883c829b3e3c11e8f90828f1b6c0d98209127104de76f8fdb0a963f5a059c1c5016500ae015832720aa086c6608972826b076c81d41138442072c0e781bd101104166b1854b1ad1040e36d86e52a0206e2048c091001d04067748d1b029a39e2070c04b065d035626989d8813f3f94057404586f252542c08179002a003c0df85170422237a011c02501aa0de402281630046161c01b81370d1e239c014848b0ca2027c9cc92748047008c06ac17906f2011601b829b06dd008e011801106f21b6c2b8829b0266192401b924d11ce0dbc18d86610cc605cc022816880ff392406a8e3f214a3904113824719ae390c080807e81ab087c10e8e4313c23902061c34713b102fe0e38f5304763d4205ecd711aca33f2056c0ad1e363c8c1138d0a815b02b411d82471a2102b668482291e410256308802880f3373c7c382ad1e91004e74f81471e19001e0098135000d01be0d08835015a1fbc253804a80ab0824070402196722434990805525bd004e2018007004201bc20d80950022404c01280130ca602a403c81a5048a02b436c8c97026602d404d813a815b068425b407980ce01e2054c235002101e61a280790492331c6654079868a080c0814013800e01bc23b841b08d613a42739013004a0aac056802b0c2e22641a28143017e01e41039377002606a40eb836d03461e0a04ac011004a136c0ae80a70db219242bb809500ce0204444816728fe) (ReplayFast.packedGroup 6 0x1b943e4803b016644b40fe8126809702941288160808300e40d086d90dca1e7c01d812500820cd201dc9df001d00e60088209002a00e4018800e8073023404840118022003c012820504aa007401c864d00e500e60b68165096605d200ec0250276193409940118022007401c80250db6003c12a947f007605b401f808f03e61cc409285b70a5e01ac0fe403b8022003ca3f801d007200ac01d804301ae049c0b2840f024a017c297806a8087003c4ef806e8077009400780b5081e277c1094039a8fe068200ec025001e02940b7813b09de15cc2c886b500390046008800f007200940c3812904aa00c42778433016900e6012812e8023003c2b8801102f61ad42778591003b195c1e98651091649fa008c6db001e0e2c67f819f00a200c401f400f80220164007801d0076013ca3f80390ae6012c0b7806d023100e6007801d00c6164427786b5005600ec027947f00861b6401c8025002221849d887ff00ca0782031c03b009e51fc021801d002205b4052817b0ae60a92027c00f00760044021806302de076c0274063803a00440d08043001e018c2c884ef0db221843ff86b50072019629685270dca1e7c0a593da80c70164007803b0022010c36c81a10dca1e2c05281e5091a021a01dc01b008600742b8803a80870164007804300210076007805900220074021c649034a05b400d80a2803b010c0d0801d003600ea021d529003900ee00786d900b200940fb804300e2025200ec00f0db2016400e8cc3013e0484a62401d80760074a3f8059001e004411b806d0279007601d947f00b2003c36c86e50f9207dc02c800f0db2007489680ce8077003c36c81a1105e206401d80a51a72058201dc00f00221b640d08146801f009403180b503420044099864902520164032813b003606cc097886120e21da41048015001e0394286812503d602643f1400f804a00ac032813b003604bc03180b50252068400881330c9206cc43090710ed2005410480591ebe0c04425875d02e200ec0078197024a1814341400f80b2009409980110c92018c05a81a10056019409d801b0366212c3ae87f1025e04a443090710ed2082400a8403001e05c48b7818f06a241e2007c671001e077a032c2a102e6018e02c802528fe04bc0d98581002204cc324812902fe15dc47486e50f8220643cf806307120e1c03383c90a6a4994032852b09ba005465f94fd01d9019e0fb805880c70094a3f81b3002204cc3248577008753d402c403b804a004401d822302ba019c01580630342010c0b681270d6a084c4e4404380c6068403a86d900b2004432480e30142006c372886100de461c3d98ff1008605ea031d47f007600441118025014e018c2bb80d280c70694033816d02321ad44378062814f004401d8223014e004432480a880eb00ec0088223014e01d4a3f8011007617742ed86d900ce15dc0fe80a90dca01bc25787b302f6029415391c2815315dca3f806700b201bc154817a80eb004401d85db04460684037808680cf02a4055802b00ea51fc0d0806702da049c02f40a9815602a403a947f014102ae054807528fe019c01d835d00220094099813b02ce02d4071815680eb02a40338025002200ac0d981e100ea08dc0db80ab02d102a601d801104460094015801b03a101d603a802500b20254033838b027a01ba03ac059004a02a2033c03b0022088c32480a680770164012801100ce006c03a803b0c9202a6099838b023100ee012802b00ce006c03a8011007615c436d82f503a101d603a802500ce00ec12a85710db600e400880a910c23b147f887ff0d0e41fc09482130d2502a6012801b00b20044324816d0266028e238811880eb019c012801b007609542b880590022038c0b6813302321ad42778cff07160c7c2eb852880cf0694012803b0ae21b6c0338010807700940088209002a00ec00d947f034a068405d80e300ea40ec0b380a18022038c0d281fd010101d601581a1034a009400886d90d1a1a44061817102ce506c10981fd103616ea01dc03b004a06cc00a8209002201d409e94fd022901d601d81a5004a06cc00a801100ea527c2018135007600940db857700c701641c581a5002205b40258062813f15dc0b74075834a00940d980110342019e05d80e3026900ee01281b30056016400880670342027c01d838b03a211fc0994067802a527c6fa8403004a06cc0338075013f027c0674075804a0dfc02c801100ea192409980a70152028a03ac059004a004417a807502b9019e00886e3027a019c054826480c7018c42a403b834200940d98059002200ec05a81330c92014201dc1a1004a06cc02c80110e5604240b2803b0c92121a04fc0250366004439f811880c703540b1887500c5016601580af004a04e42c4816b0aee016400d81770022192435a86d91cb6422c3cf9101046a074202cc011005605ac01281390db2054402c947f02ee15dc9658e5a80b300ac008816b004a04e401580f702a2192436c80af0752194402c84db046e4f8c1fb4059805603dc0d081510056192405785890db216dc0f4819503e20ea435a908b05d6026c42587f1095612fc06087b701f21fa4444840526aa13bc1e68059063a0e6a04ac129071605ea042c6b504264dcc1284073805604ec0b0815108c203ea02fc2130ba100e601c952900bd01be0fe81ee80bf)) (q (ReplayFast.packedGroup 6 0xc00086990029000e21d843d005a036c0a04001804e00ac019800300020014003802528fe006401f801b0089001e0128001005651fc2848019007e21aa002c0010022015c0018011199609a413380dd0eca00bc6fa8006800700ac28c8001001200940158919000642ec85a8189000a003402988d101fe002c23a867b00820a84803820d0a3a217441b82711e8a00f46da400d85c200aa002c001000a0032004c0112176011c122917b06fe0a32002c02500564bc401b8043000a00ec0e982690d3e095c01f801d0011003601590bb036242d4019947f1676364403e4001805600cc0098027003e4b3c6fe88d100fa42d4ac4807b1232008c47780c9018e032c00b800312e647e4012801104d20e3401a800b001a017411f8e2f19760b9c1368001054203b200fc027005600cc02485090a0e007a024c0131c15006e00d8d40801b3e3c0068f90808b05346a04005806a0012007c15b001d00060008112808700049bb40418002476201fc0010f9d00ee36a800e807300048a840378002238a01ac0012a1500ce2a2800e80630004507401980020eca009c0010405001600091fe8007000c0028d468007000c78680131f5a053c0aa8e9f21f6390a009c00f0a8a000c479807b00fa390c00b80c70282004a001c00101fa42ec892813f25e245f480f80491c863a7c7a4801900663e7c0a5810d1f5a11d4101937711c63ec47d190c700060fa40058f951ade09c409640058002003c03480371e1a080c9bb81890072373c01a80051c1a09a4005803f1f0e00c401d403f800241b498c900703aa06ac074403b9b9e3e1c16d859d0542091403c40398002080c0d781a7035a06d4074403780d2054c5e491131c8500c6034942f04f24cec7a4402b8dae003a014c001158a2b9c0148a1f006e00ac0188ab519422a8a01bc6db0bda00c60008044805700040078ae70b0a15c40148a1f0b022b140fb8535113e00ac0184029801e00140148af48063001457a402980022b742bd8ac503da04ac3248ae70a6a00a43ce9449109500ae3259007151d00a63ae881d06aa52ac2958098804755fc47980e4804300041a140078872020a000c029001e00042a280310eca003c01b802300021514010802b0062257c30b80972afe001c36885090a0641a430a8039133e1cda01bc03100720512018cdbb005700a400780010a8a008485280232afe1b442848503113200ac0668039006e00ec18083db015a001449a81e3028602fc01880b6807700ac3418039801e00042a294c88057003c01080010a0a24e4015403184c2096a015c00f004600040a2854500424294abf86d10a0a14242818899112602c4015833d006200dc43b80b70326211c4c84037a43e40d4391403180460f54007802126460002015c00f004200042a2957f0a1222640038ded0e6d008e0118029801e000401085052085008e013800f0042008c8098007000a003c0008545048a0084284889900fe35347a681e3029232cc7894023801e008400085452afe383485280148043003c0008545004223441704021801e00042a2889900421a6c35f86c10da210c400f86e70412141c2f483df0a3a091401b8d4b0b0e072a00fc01f00c1008600780010a8a1b5401083d711321b9c1ba80390046013406c837b000a09140f180311259008e015802301b640cc26a8055030a00a2010c00f0daa00042a288991a0a003c37480010a0e00ec00780010a8a53240a28021003e1cda01dc00f041200042a2803b007e008c91a8941011600a420089d8807f082401f80250a3900fe007803b0002151481f825d07fa0cac819820900520da4322403b801e00042a280db028a34ec0114039a226047428940318202085c10e8d1c80570cac011c023005600c47e4402b8056085c10e8d5a8047008c114821f048e3542011c0231ab200346b040319fa208f46b5402b9aaa3c5c7534029805200ac0188039042e041467d40399f82152c76d40318452087c05c402b805608a410f8d56805735a410b8fc6805302f40858231026d007e0078005003e096a011c23104763efa00ac0231a8a008c00a8fa8804f38340074009801214d403b401ba14a278400d8f8e803b002c2f8809d003a23342368ec708ea3e4c7c780271f2900767cd824f04e209d413b8f4122f63e1200dc2311f2900561148fa280230014007c00f1df6003c4ef8011002a006c007803124ae0684105822b005200ac00e803f02ca03440fe838b023d00ae0158011002a006c0b58865011205dc0fe844b0b65007600880150dd6006c00e809502f607cc9c8401d802a085400e8797065e162434b8084803b005440c8250802b0044007802b022e00ec08381a10056004400781fd004a006c0948171025e084c2dd824110310046015801102d600ac0088151015e0634007864d004a04e401881a1008500460088209002a00e40588025005600ec0208133003a04ec0948171016a084c0fe809b03363cd2020c011007200ec00781a10082013c02585c5014a084c04983e50ca20e0c02d863e809f0684012812303421b64372875f03de02040f2803f080603ac10040418076013c0258040809f07f40b7404b8db2004401c803b005619340b680d7024e05941288125104203943e48403225a02ca020c6d9002200e401d81a1105e206402080e50806012c01580390342) (q (ReplayFast.packedGroup 1 0x40a192db0236005c01388f921da444c34c8005246a000c012807f13aa00a4003803904ae04ac50583910061001e0138f9b001e0112002c001004e) (ReplayFast.packedGroup 0 0x8401580330022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31959 : (runProg 6 (evenMask 217) (s31959,get4 s31959 0) p31959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h48 h64 h76 h84 h90 h91 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31959 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z4729,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5599 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7064,Z2635,Z2635⟩⟩,⟨⟨Z194,(R Z4049 u84 84),Z194,Z194⟩,⟨(R Z992 u28 28),(R Z5061 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1866,Z5830,Z1866,Z1866⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7217 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5211 u91 91) u102 102),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7437,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4462,Z646,Z646⟩,⟨(R Z1547 u90 90),(R Z5449 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6890,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3525,Z7627,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R (R Z5654 u102 102) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,(R Z7085 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z270,(R Z4086 u107 107),Z270,Z270⟩,⟨Z1076,(R (R Z5100 u84 84) u91 91),Z1076,Z1076⟩,⟨Z1931,Z6099,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7253 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4327 u91 91) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5241,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2206,Z6802,Z2206,Z2206⟩,⟨Z3351,(R Z7472 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z684,Z4510,Z684,Z684⟩,⟨Z1579,(R Z5486 u91 91),Z1579,Z1579⟩,⟨(R (R Z2452 u107 107) u112 112),Z6919,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3572,(R (R Z7746 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4979,Z909,Z909⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7130 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4135 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R Z5122 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z7290 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4374,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1366 u28 28),(R Z5277 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z6839 u28 28),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z4591 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5524,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6968,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,Z7803,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5021 u107 107),Z943,Z943⟩,⟨Z1836,(R Z5745 u102 102),Z1836,Z1836⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7192 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z334,(R Z4181 u84 84),Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2041 48),(R Z6746 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 Z3182 62),Z7392,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4419,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1481,(R Z5419 u91 91),Z1481,Z1481⟩,⟨Z2336,(R Z6867 u116 116),Z2336,Z2336⟩,⟨Z3477,Z7584,Z3477,Z3477⟩⟩,⟨⟨(R u71 Z748 71),Z4642,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z5561,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2582 u58 58),Z7037,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4904 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1731,(R Z5617 u107 107),Z1731,Z1731⟩,⟨Z2656,Z7071,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5067 u84 84),Z1025,Z1025⟩,⟨(R Z1870 u116 116),Z5856,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,Z4235,Z386,Z386⟩,⟨(R Z1205 u56 56),Z5222,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2177 106),Z6786,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3318,(R Z7445 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4467,Z652,Z652⟩,⟨Z1556,(R (R Z5456 u91 91) u102 102),Z1556,Z1556⟩,⟨(R u48 Z2407 48),Z6894,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3531,(R Z7694 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R Z5661 u102 102),Z1787,Z1787⟩,⟨Z2680,Z7096,Z2680,Z2680⟩⟩,⟨⟨Z294,Z4092,Z294,Z294⟩,⟨Z1083,(R (R Z5104 u84 84) u102 102),Z1083,Z1083⟩,⟨Z1946,Z6199,Z1946,Z1946⟩,⟨Z3018,Z7268,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z446 26),(R Z4338 u91 91),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u121 Z1280 121),(R Z5249 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z6808 u28 28),Z2212,Z2212⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨Z690,(R (R Z4519 u102 102) u107 107),Z690,Z690⟩,⟨Z1588,(R Z5498 u91 91),Z1588,Z1588⟩,⟨(R u48 Z2459 48),Z6928,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3589,(R (R Z7752 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4991 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R u62 Z2789 62),(R (R Z7135 u28 28) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1113,(R (R Z5129 u84 84) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z6729 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7301,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4387 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5284 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z6844 u28 28),Z2295,Z2295⟩,⟨Z3441,(R Z7526 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5531,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6980 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7810 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5028 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1843,(R Z5791 u107 107),Z1843,Z1843⟩,⟨(R u120 Z2858 120),Z7198,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4186 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5166 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),Z6753,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7403,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z618,Z4424,Z618,Z618⟩,⟨Z1490,(R Z5425 u91 91),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z6875,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u48 Z762 48),Z4647,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7041,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4909 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u42 42),Z5626,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2660 u116 116),Z7076,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4067,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5088 u84 84) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z6031,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2944 57),Z7235,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4313 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5227,Z1222,Z1222⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6791 u116 116),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3323,(R Z7450 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z659,Z4482,Z659,Z659⟩,⟨Z1560,(R (R Z5463 u91 91) u102 102),Z1560,Z1560⟩,⟨Z2413,Z6898,Z2413,Z2413⟩,⟨Z3547,(R Z7734 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z875 26),(R Z4958 u91 91),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1791,(R Z5675 u107 107),Z1791,Z1791⟩,⟨(R Z2687 u56 56),Z7102,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4114,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1092,(R Z5110 u84 84),Z1092,Z1092⟩,⟨Z1977,(R Z6311 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4350 u91 91),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5256,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2247 48),Z6815,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3382,Z7496,Z3382,Z3382⟩⟩,⟨⟨Z699,(R Z4531 u102 102),Z699,Z699⟩,⟨(R Z1600 u91 91),Z5509,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2472 48),Z6940,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3595,(R (R Z7761 u28 28) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,Z4997,Z919,Z919⟩,⟨Z1826,(R (R Z5723 u102 102) u107 107),Z1826,Z1826⟩,⟨Z2825,(R Z7156 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4156 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R Z5137 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),Z6734,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z7322 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z555 12),Z4392,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1459,Z5291,Z1459,Z1459⟩,⟨Z2318,Z6856,Z2318,Z2318⟩,⟨Z3447,(R Z7550 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R Z4615 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5537 u102 102),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6998 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7825 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z974,Z5042,Z974,Z974⟩,⟨Z1849,(R Z5805 u107 107),Z1849,Z1849⟩,⟨(R u117 Z2863 117),Z7202,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5178 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z6760,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3233 u64 64),(R Z7413 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z626,(R Z4436 u107 107),Z626,Z626⟩,⟨(R Z1498 u125 125),(R (R Z5434 u91 91) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6881 u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3508,(R Z7594 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u48 Z773 48),Z4688,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u1 Z1678 1),Z5586,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1752 106),Z5638,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2664 u116 116),(R Z7080 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z266,Z4076,Z266,Z266⟩,⟨(R u117 Z1056 117),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6055,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7244,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4318 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z5235,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R Z6796 u28 28),Z2196,Z2196⟩,⟨Z3333,(R Z7466 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z676 u30 30),Z4494,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1569,(R (R Z5479 u91 91) u107 107),Z1569,Z1569⟩,⟨(R (R Z2448 u107 107) u112 112),Z6903,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3566,(R Z7738 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z4970 u107 107),Z883,Z883⟩,⟨Z1814,Z5682,Z1814,Z1814⟩,⟨(R u117 Z2758 117),Z7124,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4120,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1100 u30 30),(R (R Z5116 u84 84) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6443 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R Z7285 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4364 u91 91),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1362 u28 28),(R Z5262 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2251 12),Z6832,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z703,(R Z4547 u102 102),Z703,Z703⟩,⟨(R Z1604 u91 91),Z5515,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6959,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3611,Z7778,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z5004 u102 102),Z938,Z938⟩,⟨Z1830,(R Z5731 u102 102),Z1830,Z1830⟩,⟨(R Z2850 u56 56),(R Z7178 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4403,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1471 u30 30),Z5305,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,(R Z6861 u116 116),Z2323,Z2323⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4620 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,(R Z5553 u107 107),Z1646,Z1646⟩,⟨Z2570,(R Z7020 u116 116),Z2570,Z2570⟩,⟨Z3647,(R Z7844 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3886,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,Z5056,Z982,Z982⟩,⟨Z1857,(R Z5816 u107 107),Z1857,Z1857⟩,⟨(R u120 Z2914 120),Z7207,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4210 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5186 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6771,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3255,Z7420,Z3255,Z3255⟩⟩,⟨⟨Z635,Z4447,Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R Z5443 u91 91) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6886,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩,⟨⟨(R u48 Z778 48),Z4703,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1698 65),Z5592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z7054,Z2620,Z2620⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u112 112),Z4730,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1712,(R Z5600 u102 102),Z1712,Z1712⟩,⟨Z2637,Z7068,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5062 u84 84) u102 102),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1867 u116 116),Z5831,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7220,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R Z5214 u91 91),Z1193,Z1193⟩,⟨(R u106 Z2164 106),Z6782,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7439,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4463,Z647,Z647⟩,⟨Z1553,(R Z5452 u91 91),Z1553,Z1553⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,⟨Z3527,(R Z7649 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4928 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5655 u102 102),Z1765,Z1765⟩,⟨Z2674,Z7086,Z2674,Z2674⟩⟩,⟨⟨Z285,(R Z4087 u107 107),Z285,Z285⟩,⟨Z1077,(R (R Z5101 u84 84) u91 91),Z1077,Z1077⟩,⟨Z1934,Z6175,Z1934,Z1934⟩,⟨(R u121 Z2962 121),(R Z7254 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R (R Z4328 u91 91) u102 102),Z436,Z436⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5242,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2207,Z6803,Z2207,Z2207⟩,⟨Z3352,(R Z7481 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z686,Z4511,Z686,Z686⟩,⟨Z1581,(R Z5487 u91 91),Z1581,Z1581⟩,⟨(R Z2453 u107 107),Z6920,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,(R Z7749 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4980 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7132 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4136 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7294,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4376,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5279 u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2262 12),(R Z6840 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3433,(R Z7523 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),(R Z4592 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5526,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6969 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7806 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5023 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1837,(R Z5746 u102 102),Z1837,Z1837⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7193,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2045 48),Z6749,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u62 Z3191 62),Z7398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨Z1484,(R (R Z5420 u91 91) u102 102),Z1484,Z1484⟩,⟨Z2339,Z6869,Z2339,Z2339⟩,⟨Z3491,(R Z7586 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4643,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),Z5564,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2584 u58 58),Z7038,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4906 u84 84) u91 91),Z811,Z811⟩,⟨(R Z1734 u42 42),(R Z5619 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2657,(R Z7072 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4062 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R Z5068 u84 84),Z1028,Z1028⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7225 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨(R Z1207 u56 56),Z5223,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u106 Z2180 106),Z6788,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4469 u102 102),Z653,Z653⟩,⟨Z1557,(R (R Z5458 u91 91) u102 102),Z1557,Z1557⟩,⟨(R u48 Z2408 48),Z6895,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,(R (R Z7695 u28 28) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z4954 u91 91),Z864,Z864⟩,⟨Z1788,(R Z5662 u102 102),Z1788,Z1788⟩,⟨Z2681,(R Z7097 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u102 102),Z4099,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1086,(R (R Z5106 u84 84) u107 107),Z1086,Z1086⟩,⟨Z1948,Z6219,Z1948,Z1948⟩,⟨(R u57 Z3019 57),(R Z7270 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4339 u91 91),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5250,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2213,Z6811,Z2213,Z2213⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z691,(R Z4522 u102 102),Z691,Z691⟩,⟨Z1589,(R Z5501 u91 91),Z1589,Z1589⟩,⟨(R u48 Z2461 48),Z6933,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R Z4993 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,(R (R Z5717 u102 102) u107 107),Z1823,Z1823⟩,⟨(R u62 Z2790 62),Z7153,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4148 u84 84) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R Z5132 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6731,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7303,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4388 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5286,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2310,(R Z6845 u28 28),Z2310,Z2310⟩,⟨Z3443,(R Z7528 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4603 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,(R (R Z5533 u102 102) u107 107),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6982 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7813 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3878,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z969 u91 91),Z5030,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1845,(R Z5794 u107 107),Z1845,Z1845⟩,⟨(R u120 Z2859 120),Z7199,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4187 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5167 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6754 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3211,Z7407,Z3211,Z3211⟩⟩,⟨⟨Z620,(R Z4427 u102 102),Z620,Z620⟩,⟨(R Z1495 u125 125),(R Z5429 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6876 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u48 Z768 48),Z4648,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u1 Z1666 1),Z5576,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7042,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R (R Z4910 u84 84) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1740 106),Z5627,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2661 u116 116),Z7077,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z1051,(R (R Z5089 u84 84) u91 91),Z1051,Z1051⟩,⟨(R Z1895 u53 53),Z6039,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2945 57),Z7240,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4314 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),Z5229,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6793,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3325,(R (R Z7451 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z663,Z4484,Z663,Z663⟩,⟨Z1562,(R (R Z5473 u91 91) u107 107),Z1562,Z1562⟩,⟨Z2427,(R Z6899 u116 116),Z2427,Z2427⟩,⟨Z3550,(R Z7735 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z877,(R Z4960 u91 91),Z877,Z877⟩,⟨Z1797,(R Z5678 u107 107),Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z7103,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4115,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1095,(R Z5113 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1981 7),Z6323,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z7276 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4351 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5257,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2248 48),(R Z6816 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,Z7497,Z3384,Z3384⟩⟩,⟨⟨Z700,(R Z4532 u102 102),Z700,Z700⟩,⟨(R Z1601 u91 91),(R Z5510 u102 102),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6942,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3596,(R Z7763 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z5000,Z921,Z921⟩,⟨Z1827,(R Z5726 u102 102),Z1827,Z1827⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z7165 u116 116),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4158 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7336,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4399,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨Z2319,Z6857,Z2319,Z2319⟩,⟨Z3449,(R Z7559 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R Z4616 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5540 u102 102),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z7827,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,⟨Z976,Z5045,Z976,Z976⟩,⟨Z1851,(R Z5806 u107 107),Z1851,Z1851⟩,⟨(R u117 Z2865 117),Z7203,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4200,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z6761,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3234 u64 64),Z7416,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z628,Z4438,Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z5435 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2356 62),Z6882,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,(R (R Z7595 u28 28) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u48 Z774 48),Z4690,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1689 65),(R Z5587 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2616,Z7049,Z2616,Z2616⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1753 106),Z5642,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,Z7082,Z2665,Z2665⟩⟩,⟨⟨Z267,(R Z4078 u102 102),Z267,Z267⟩,⟨(R u117 Z1058 117),(R (R Z5094 u84 84) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u102 102),Z6067,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),(R Z7248 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4319 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5236 u102 102),Z1235,Z1235⟩,⟨Z2198,Z6798,Z2198,Z2198⟩,⟨Z3337,Z7469,Z3337,Z3337⟩⟩,⟨⟨(R Z677 u30 30),Z4495,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1574,(R (R Z5480 u91 91) u107 107),Z1574,Z1574⟩,⟨(R (R Z2449 u107 107) u112 112),Z6905,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3568,(R (R Z7739 u28 28) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z884 26),Z4971,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1815 u107 107),Z5685,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2761 117),(R Z7126 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4130 u84 84) u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1101 u30 30),(R (R Z5118 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7287,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4366 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1363 u28 28),(R Z5263 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2252 12),Z6834,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨Z704,(R Z4548 u102 102),Z704,Z704⟩,⟨(R Z1605 u91 91),Z5519,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6960,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3612,(R Z7792 u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z5006 u102 102),Z940,Z940⟩,⟨Z1831,(R Z5738 u102 102),Z1831,Z1831⟩,⟨(R Z2851 u53 53),Z7188,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7372,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4415,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1472 u30 30),Z5306,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,Z6864,Z2330,Z2330⟩,⟨Z3455,(R Z7578 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z5554 u107 107),Z1649,Z1649⟩,⟨Z2573,Z7021,Z2573,Z2573⟩,⟨Z3649,(R Z7846 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3915 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z983,(R (R Z5058 u84 84) u91 91),Z983,Z983⟩,⟨Z1859,Z5823,Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7211,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4211 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5192 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6774,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3256,(R Z7421 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z638,Z4450,Z638,Z638⟩,⟨(R u126 Z1541 126),(R (R Z5445 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2368 62),Z6887,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨(R u65 Z1700 65),Z5593,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u112 112),Z4731,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1718,(R Z5606 u102 102),Z1718,Z1718⟩,⟨Z2651,Z7069,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5064 u84 84) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1868 u116 116),Z5837,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2938 57),Z7222,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1196,(R Z5216 u91 91),Z1196,Z1196⟩,⟨(R u106 Z2173 106),(R Z6783 u28 28),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7440,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z649,Z4464,Z649,Z649⟩,⟨Z1554,(R Z5453 u91 91),Z1554,Z1554⟩,⟨(R u48 Z2402 48),Z6892,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,(R Z7688 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4929,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R Z5657 u102 102),Z1773,Z1773⟩,⟨Z2675,Z7091,Z2675,Z2675⟩⟩,⟨⟨Z287,(R Z4088 u107 107),Z287,Z287⟩,⟨Z1079,(R Z5102 u84 84),Z1079,Z1079⟩,⟨Z1937,Z6183,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R (R Z4334 u91 91) u107 107),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z6804 u116 116),Z2209,Z2209⟩,⟨Z3353,Z7483,Z3353,Z3353⟩⟩,⟨⟨Z687,Z4512,Z687,Z687⟩,⟨Z1582,(R Z5494 u91 91),Z1582,Z1582⟩,⟨(R u48 Z2455 48),(R Z6922 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3575,(R Z7750 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4985,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7133 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z5126 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7295,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4380 u102 102),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5280 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u106 Z2282 106),(R Z6841 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3434,(R Z7524 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z714 7),(R Z4598 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5527,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6975,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,Z7808,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5024 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,(R Z5752 u102 102),Z1838,Z1838⟩,⟨(R u120 Z2856 120),Z7195,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4183 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6750,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7400,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z609,Z4422,Z609,Z609⟩,⟨Z1485,(R (R Z5422 u91 91) u107 107),Z1485,Z1485⟩,⟨(R Z2342 u125 125),(R Z6872 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4644,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),Z5565,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2585 u58 58),Z7039,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4907 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5620 u107 107),Z1735,Z1735⟩,⟨Z2658,Z7073,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4063 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨Z1873,Z5963,Z1873,Z1873⟩,⟨(R u57 Z2942 57),Z7227,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R Z5224 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6789,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3321,(R Z7448 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4478 u107 107),Z654,Z654⟩,⟨Z1558,(R (R Z5459 u91 91) u102 102),Z1558,Z1558⟩,⟨(R u48 Z2409 48),Z6896,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3545,Z7727,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,(R (R Z4955 u91 91) u102 102),Z871,Z871⟩,⟨Z1789,(R Z5672 u107 107),Z1789,Z1789⟩,⟨Z2682,Z7099,Z2682,Z2682⟩⟩,⟨⟨(R Z296 u102 102),Z4100,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1088,(R Z5107 u84 84),Z1088,Z1088⟩,⟨Z1949,Z6231,Z1949,Z1949⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4340 u91 91),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u26 Z1296 26),Z5252,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2215,Z6813,Z2215,Z2215⟩,⟨Z3375,Z7492,Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4523 u102 102),Z692,Z692⟩,⟨Z1594,(R Z5502 u91 91),Z1594,Z1594⟩,⟨(R u48 Z2463 48),Z6934,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3593,(R Z7759 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4994,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,(R (R Z5719 u102 102) u107 107),Z1824,Z1824⟩,⟨(R u62 Z2792 62),Z7154,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4154 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R Z5133 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2013 71),Z6732,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7310 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4390,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5287,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R Z6846 u28 28) u116 116),Z2313,Z2313⟩,⟨Z3445,(R (R Z7529 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4604 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,(R Z5534 u102 102),Z1635,Z1635⟩,⟨(R u121 Z2547 121),(R Z6990 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7815 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3879,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z971,Z5034,Z971,Z971⟩,⟨Z1846,(R Z5795 u107 107),Z1846,Z1846⟩,⟨(R u120 Z2860 120),(R Z7200 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4195 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5170 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨Z3231,(R Z7409 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4434 u107 107),Z621,Z621⟩,⟨(R Z1496 u125 125),(R Z5431 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),Z6878,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z770 12),Z4675,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7043 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z4912 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨(R Z2662 u116 116),Z7078,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z262,Z4071,Z262,Z262⟩,⟨(R u117 Z1053 117),(R (R Z5090 u84 84) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),Z6043,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2946 57),Z7241,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4315 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),Z5230,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6794,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3326,Z7461,Z3326,Z3326⟩⟩,⟨⟨Z667,Z4490,Z667,Z667⟩,⟨Z1563,(R (R Z5475 u91 91) u107 107),Z1563,Z1563⟩,⟨Z2441,Z6900,Z2441,Z2441⟩,⟨Z3563,(R Z7736 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z879 26),(R Z4964 u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1803,(R Z5679 u107 107),Z1803,Z1803⟩,⟨(R Z2691 u56 56),(R Z7105 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5114 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),Z6335,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z7283,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4362 u91 91),Z493,Z493⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5259 u102 102) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6818,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3385,(R Z7499 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z701,(R Z4534 u102 102),Z701,Z701⟩,⟨(R Z1602 u91 91),(R Z5512 u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6949 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3609,(R (R Z7764 u28 28) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z5001,Z926,Z926⟩,⟨Z1828,(R Z5727 u102 102),Z1828,Z1828⟩,⟨(R (R Z2848 u53 53) u56 56),Z7167,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4159 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R Z5140 u84 84) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2021 71),Z6737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7337,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z4400,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1469 u30 30),Z5301,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z6858,Z2320,Z2320⟩,⟨Z3451,Z7561,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z4618 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R Z5541 u102 102),Z1643,Z1643⟩,⟨Z2560,Z7016,Z2560,Z2560⟩,⟨Z3644,(R Z7828 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3883,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z977,Z5046,Z977,Z977⟩,⟨Z1853,(R Z5809 u107 107),Z1853,Z1853⟩,⟨(R u117 Z2866 117),Z7204,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5182 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6762 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3235 u64 64),Z7418,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z631,Z4439,Z631,Z631⟩,⟨(R u126 Z1530 126),(R Z5437 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2358 62),Z6884,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3512,(R Z7596 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u12 Z776 12) 48),Z4691,(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨(R u65 Z1692 65),(R Z5589 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2617,Z7050,Z2617,Z2617⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,Z5645,Z1754,Z1754⟩,⟨Z2668,Z7083,Z2668,Z2668⟩⟩,⟨⟨Z268,(R Z4079 u102 102),Z268,Z268⟩,⟨(R u117 Z1067 117),(R (R Z5096 u84 84) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z6075,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z7250 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4322 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5238 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2200,Z6799,Z2200,Z2200⟩,⟨Z3339,Z7470,Z3339,Z3339⟩⟩,⟨⟨(R Z678 u30 30),Z4508,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1576,(R Z5482 u91 91),Z1576,Z1576⟩,⟨(R (R Z2450 u107 107) u112 112),Z6906,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3569,(R Z7741 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,Z4973,Z887,Z887⟩,⟨(R Z1816 u107 107),Z5686,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2764 117),(R Z7128 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4131 u84 84) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),(R Z5119 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7288 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4370,Z519,Z519⟩,⟨(R Z1364 u28 28),(R Z5266 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2259 48),Z6835,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4550 u102 102),Z705,Z705⟩,⟨Z1606,(R Z5521 u102 102),Z1606,Z1606⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,⟨Z3613,Z7798,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R Z5010 u102 102),Z941,Z941⟩,⟨Z1834,(R Z5741 u102 102),Z1834,Z1834⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7189,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2032 48),Z6744,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7375 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4416,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1475,Z5312,Z1475,Z1475⟩,⟨Z2332,Z6865,Z2332,Z2332⟩,⟨Z3456,Z7581,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4630,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),(R Z5557 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2576,(R Z7025 u116 116),Z2576,Z2576⟩,⟨Z3651,(R Z7849 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3931 u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z986,(R Z5059 u84 84),Z986,Z986⟩,⟨Z1862,Z5826,Z1862,Z1862⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7213 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4212 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5209 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6777 u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3257,(R Z7434 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z641,Z4451,Z641,Z641⟩,⟨(R u126 Z1542 126),(R Z5446 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6888,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3522,Z7623,Z3522,Z3522⟩⟩,⟨⟨Z798,Z4706,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5596,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z7056,Z2629,Z2629⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z4732,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1724,(R Z5607 u102 102),Z1724,Z1724⟩,⟨Z2655,Z7070,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5065 u84 84),Z1023,Z1023⟩,⟨(R Z1869 u116 116),Z5855,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2939 57),Z7223,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1203,(R Z5220 u91 91),Z1203,Z1203⟩,⟨(R u106 Z2175 106),Z6785,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3317,(R Z7442 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z651,Z4466,Z651,Z651⟩,⟨Z1555,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1555,Z1555⟩,⟨(R u48 Z2404 48),Z6893,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3530,(R Z7692 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4931,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R Z5658 u102 102),Z1779,Z1779⟩,⟨Z2676,(R Z7093 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z290,Z4091,Z290,Z290⟩,⟨Z1082,(R Z5103 u84 84),Z1082,Z1082⟩,⟨Z1945,(R Z6195 u28 28),Z1945,Z1945⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7267,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4335 u91 91) u107 107),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u121 Z1279 121),(R Z5247 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6807,Z2210,Z2210⟩,⟨Z3357,(R Z7486 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z4518 u102 102) u107 107),Z689,Z689⟩,⟨Z1583,(R Z5497 u91 91),Z1583,Z1583⟩,⟨(R u48 Z2458 48),Z6926,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7134 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R (R Z5127 u84 84) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z7297 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),(R Z4386 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5283 u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6843 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3437,(R Z7525 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R Z4599 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5530,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7809,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5027 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1839,(R Z5790 u107 107),Z1839,Z1839⟩,⟨(R u120 Z2857 120),Z7197,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4184 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2062 120),Z6751,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3209 126),(R Z7401 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,Z4423,Z615,Z615⟩,⟨Z1487,(R Z5423 u91 91),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6874,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z758,Z4646,Z758,Z758⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R Z2586 u58 58),Z7040,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4908 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u42 42),(R Z5623 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2659,Z7075,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4064 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5072 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1876,(R Z6023 u116 116),Z1876,Z1876⟩,⟨(R u57 Z2943 57),(R Z7228 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4251,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),(R Z5226 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6790,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3322,(R Z7449 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z657,(R Z4480 u107 107),Z657,Z657⟩,⟨Z1559,(R (R Z5462 u91 91) u102 102),Z1559,Z1559⟩,⟨(R u48 Z2411 48),Z6897,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3546,(R Z7733 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z873 26),(R (R Z4957 u91 91) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1790,(R Z5674 u107 107),Z1790,Z1790⟩,⟨Z2686,Z7100,Z2686,Z2686⟩⟩,⟨⟨(R Z297 u102 102),Z4103,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1089,(R Z5109 u84 84),Z1089,Z1089⟩,⟨Z1950,Z6299,Z1950,Z1950⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4347 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5253,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨Z693,(R Z4524 u102 102),Z693,Z693⟩,⟨Z1595,(R Z5508 u91 91),Z1595,Z1595⟩,⟨(R u48 Z2467 48),Z6935,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3594,(R Z7760 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4996,Z917,Z917⟩,⟨Z1825,(R (R Z5720 u102 102) u107 107),Z1825,Z1825⟩,⟨(R (R Z2795 u53 53) u56 56),Z7155,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4155 u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R Z5136 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),Z6733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),Z4391,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨Z2316,(R Z6854 u116 116),Z2316,Z2316⟩,⟨Z3446,(R Z7530 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5536 u102 102),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6996 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7823,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3880,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z973,Z5035,Z973,Z973⟩,⟨Z1848,(R Z5802 u107 107),Z1848,Z1848⟩,⟨(R u117 Z2862 117),Z7201,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4196 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5171 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3232 u64 64),Z7412,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z625,(R Z4435 u107 107),Z625,Z625⟩,⟨(R Z1497 u125 125),(R (R Z5432 u91 91) u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,(R Z6879 u116 116),Z2348,Z2348⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u12 Z771 12) 48),Z4687,(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨(R u1 Z1675 1),Z5580,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7044,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z833,(R Z4913 u84 84),Z833,Z833⟩,⟨(R u106 Z1746 106),Z5631,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2663 u116 116),Z7079,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z263,Z4075,Z263,Z263⟩,⟨Z1054,(R (R (R Z5091 u84 84) u91 91) u102 102),Z1054,Z1054⟩,⟨(R u117 Z1911 117),Z6047,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4316 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),Z5233,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩,⟨⟨(R Z675 u30 30),Z4492,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1566,(R (R Z5476 u91 91) u107 107),Z1566,Z1566⟩,⟨Z2443,Z6902,Z2443,Z2443⟩,⟨Z3564,(R Z7737 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z882 26),Z4967,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u107 107),Z5681,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2757 117),Z7107,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),(R Z5115 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z6347,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7284,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4363 u91 91),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1358,(R Z5260 u102 102),Z1358,Z1358⟩,⟨Z2250,(R Z6829 u28 28),Z2250,Z2250⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z702,(R Z4535 u102 102),Z702,Z702⟩,⟨Z1603,Z5513,Z1603,Z1603⟩,⟨(R (R u48 Z2478 48) u64 64),Z6955,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3610,(R (R Z7766 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨Z935,(R (R Z5003 u102 102) u107 107),Z935,Z935⟩,⟨Z1829,(R Z5730 u102 102),Z1829,Z1829⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7168 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5142 u84 84) u102 102),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7342,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4402,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1470 u30 30),Z5302,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,Z6860,Z2321,Z2321⟩,⟨Z3452,(R Z7562 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),(R Z4619 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,(R Z5551 u107 107),Z1644,Z1644⟩,⟨Z2566,Z7018,Z2566,Z2566⟩,⟨Z3645,(R Z7835 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3885,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z980,Z5049,Z980,Z980⟩,⟨Z1855,(R Z5810 u107 107),Z1855,Z1855⟩,⟨Z2868,(R Z7205 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z362 71),Z4207,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5185 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6764,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3254,Z7419,Z3254,Z3254⟩⟩,⟨⟨Z632,Z4446,Z632,Z632⟩,⟨(R u126 Z1535 126),(R Z5441 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6885,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u12 Z777 12) 48),Z4702,(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨(R u65 Z1695 65),Z5590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z7051 u116 116),Z2619,Z2619⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4920 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1758 106),Z5652,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2669,Z7084,Z2669,Z2669⟩⟩,⟨⟨Z269,(R Z4080 u102 102),Z269,Z269⟩,⟨Z1070,(R (R Z5097 u84 84) u91 91),Z1070,Z1070⟩,⟨Z1928,Z6091,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z7252 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4324 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5239,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,⟨Z3341,Z7471,Z3341,Z3341⟩⟩,⟨⟨Z679,Z4509,Z679,Z679⟩,⟨Z1577,(R Z5483 u91 91),Z1577,Z1577⟩,⟨(R Z2451 u112 112),Z6913,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3570,(R Z7743 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z4977,Z897,Z897⟩,⟨(R Z1817 u107 107),Z5693,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7129 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4132 u84 84) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z7289,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4371,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1365 u28 28),(R Z5267 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 (R u12 Z2260 12) 48),(R Z6837 u116 116),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3427,(R Z7520 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5523 u107 107),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7801 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R Z5011 u102 102),Z942,Z942⟩,⟨Z1835,(R Z5742 u102 102),Z1835,Z1835⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7191,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2035 48),Z6745,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 Z3181 62),(R Z7390 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4418,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1476,(R Z5418 u91 91),Z1476,Z1476⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z5560,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2581 u58 58),(R Z7036 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3966,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z989,(R Z5060 u84 84),Z989,Z989⟩,⟨(R Z1865 u116 116),Z5827,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7216,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4220 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5210 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7436,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4461,Z644,Z644⟩,⟨(R u126 Z1546 126),(R Z5448 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z6889,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7625 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z805 u76 76),Z4707,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),Z5597,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31959 ok31959)
