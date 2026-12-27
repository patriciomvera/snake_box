import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026920777309929483) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 8412697181293080428596) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 125352782102612) (lf 1646789) (lf 1646789)) (node (lf 2023603) (lf 1130525566756962392) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 1035953265466703883) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1080983769550897206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856315822162) (lf 1053967665586847844) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3252619) (lf 7969849213937586257956) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122323) (lf 8265105198911463276568) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 131956428505146) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 1130493676355878932) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244337)) (node (node (lf 119307817394313) (lf 8486484153190006341676) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244535) (lf 1116998269160849472) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024039) (lf 1130507971080994852) (lf 6913024039) (lf 6913024039)) (lf 3252619))) (node (node (node (lf 1204363) (lf 128649974464519) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 1117024661063794740) (lf 12148056227) (lf 12148056227)) (node (lf 14698504387) (lf 8486511197877514797142) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 6124985642184786214924) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 136355549110392) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 9150620988537844842550) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 1103464381204840456) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 972881979022753840) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 1080990364607496216) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 16107159610) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 1130491477466808342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473723)) (node (node (lf 10805797013) (lf 1117024660526923820) (lf 10805797013) (lf 10805797013)) (node (lf 175926223028256) (lf 9150548940839411433544) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 1130522264866586662) (lf 1925227) (lf 1925227)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 1053947875249963072) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 7896071254737473241142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974497) (lf 1080987070501748826) (lf 1974497) (lf 1974497)) (node (lf 136905775325369) (lf 7231844334202947633172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11678122122) (lf 7379517368183718068248) (lf 11678122122) (lf 11678122122)) (node (lf 16040583343) (lf 131954280759354) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 1130514566271811592) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 8781623064364780814404) (lf 3293463) (lf 3293463))) (node (node (lf 117659959222418) (lf 8412535047308448284716) (lf 117659959222418) (lf 117659959222418)) (node (lf 136901614297269) (lf 1116998268757901376) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821471) (lf 1130493676758532122) (lf 17248821471) (lf 17248821471)) (lf 3293515)) (node (node (lf 6375612447) (lf 1053941275965210676) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8634112164368642523208) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 134702925594672) (lf 69826438291535) (lf 69826438291535)) (lf 94563637493771))) (node (node (node (lf 1122313) (lf 1008923970718318603) (lf 1122313) (lf 1122313)) (node (lf 11141415048) (lf 981884780365381686) (lf 11141415048) (lf 11141415048)) (node (lf 14430134467) (lf 1080989269927690336) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 999900282413105174) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 900803493995544600) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 136347495596090) (lf 12282388643) (lf 12282388643)) (node (lf 1117012018962432152) (lf 134699570036748) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211559)) (node (node (lf 84122774184073) (lf 7896107278036934131756) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 138001058627616) (lf 15772475619) (lf 15772475619)) (lf 3457381)) (node (node (lf 12953329817) (lf 1080973873811882036) (lf 12953329817) (lf 12953329817)) (node (lf 125907571875973) (lf 1008926169741606996) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248952559) (lf 134706147819630) (lf 17248952559) (lf 17248952559)) (lf 1026919677798285323)))) (node (node (node (node (lf 548869) (lf 1116992772475125814) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8412724202890844700724) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 1117021358502264916) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 125352782102539) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8486511180285328752694) (lf 1417261) (lf 1417261)) (node (lf 14967054551) (lf 1080992568865276006) (lf 14967054551) (lf 14967054551)) (node (lf 3416479) (lf 909828290939273254) (lf 3416479) (lf 3416479))) (node (node (lf 10182981044251920580612) (lf 8265123213309972791320) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1053967664244621370) (lf 34638307581975) (lf 34638307581975)) (node (lf 191321466421332) (lf 134700106907668) (lf 191321466421332) (lf 191321466421332)) (lf 3391797)) (node (node (lf 7969714099905612644488) (lf 8412724198492798189612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705591) (lf 1026930672914825288) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 1130525563267301412) (lf 15504007335) (lf 15504007335)) (lf 3449251))) (node (node (node (lf 1597587) (lf 136347495383051) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 900819985864540214) (lf 12148121765) (lf 12148121765)) (node (lf 1053962173196812426) (lf 1008923972731666518) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 8043555118842196099096) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1053942376819408950) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 1130491476527284232) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 999903583229689918) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 1117024659184746520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8043681241621995257920) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373654) (lf 134700241125398) (lf 123160269373654) (lf 123160269373654)) (lf 3277119)) (node (node (lf 12684845205) (lf 7084369478396991160372) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171361) (lf 9150566955237920948296) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630361895557480490) (lf 138000118186026) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83572212531224))) (node (node (node (lf 11074084997) (lf 131954817695751) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 8486367065097252634678) (lf 12282290339) (lf 12282290339)) (node (lf 15101141137) (lf 1080989269525037146) (lf 15101141137) (lf 15101141137)) (node (lf 1121531563521802424) (lf 999900282278887444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 819738703521300504) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 963880277192015930) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930391) (lf 1103512759717183496) (lf 136904298930391) (lf 136904298930391)) (lf 3195163)) (node (node (lf 48929945346069) (lf 864785690750566444) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 8486466149786613104704) (lf 12416639129) (lf 12416639129)) (node (lf 17248821409) (lf 138001058578458) (lf 17248821409) (lf 17248821409)) (lf 3359063)) (node (node (lf 4228112407) (lf 864790090139303988) (lf 4228112407) (lf 4228112407)) (node (lf 1859779) (lf 9150639012831959007304) (lf 1859779) (lf 1859779)) (node (lf 13503584176538181550126) (lf 138002265882672) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1053936880133685292))) (node (node (node (lf 9740205143286557491204) (lf 1026940568519524359) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1053942375477051446) (lf 1400875) (lf 1400875)) (node (lf 5973385299) (lf 9150621011627589025888) (lf 5973385299) (lf 5973385299)) (node (lf 17249018097) (lf 828753601236353050) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659219) (lf 8633977029991542095896) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1035945568885194810) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087627) (lf 1130507969470382092) (lf 6376087627) (lf 6376087627)) (lf 3326247)) (node (node (lf 101715631349911) (lf 900814491930394668) (lf 101715631349911) (lf 101715631349911)) (node (lf 32439015923739) (lf 1080989267780206656) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442787) (lf 1130514567882424352) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 15101075617) (lf 981883680853753908) (lf 15101075617) (lf 15101075617)) (node (lf 15503794371) (lf 1117012562409111636) (lf 15503794371) (lf 15503794371)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899)) (lf 1116991672963498036)))) (node (node (node (node (lf 286739) (lf 109955995090955) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1008905281033994292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 136347898544212) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 855785093397463048) (lf 2040053) (lf 2040053))) (node (node (lf 1206988890263601156) (lf 1117019159478976523) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 1008906380545622070) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134423) (lf 1117019159881777254) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 855785095679164458) (lf 3383707) (lf 3383707))) (node (node (lf 10268876933) (lf 8486511163792654336024) (lf 10268876933) (lf 10268876933)) (node (lf 11437512780695877238806) (lf 1053968763756265530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 1103486372243030036) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 7969822190145161560200) (lf 1008900882987483180) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565935550638) (lf 1117002666804412488) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365720846502) (lf 134701314867238) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847))) (node (node (node (lf 872488965) (lf 900825487919087680) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 1008906378532044854) (lf 15369412773) (lf 15369412773)) (node (lf 1613965) (lf 1080990368768245846) (lf 1613965) (lf 1613965)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 253959) (lf 774702707247513624) (lf 253959) (lf 253959)) (node (lf 4228243495) (lf 900825483422728250) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 999917876880851032) (lf 3178773) (lf 3178773))) (node (node (lf 100615582834835) (lf 8264952087519248678956) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 1080973874617188416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967062742) (lf 1130507970141470742) (lf 14967062742) (lf 14967062742)) (lf 3408193)) (node (node (lf 87971266199692) (lf 8633895980591412068404) (lf 87971266199692) (lf 87971266199692)) (node (lf 9445602264933595545760) (lf 8634085142770878251080) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1126030764498763978) (lf 1130507971483648042) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 131951596077063))) (node (node (node (lf 13221601413) (lf 119856096297044) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 900819986669961270) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 1035947769519194202) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 7010456384819777716246) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1053925882802421784) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1117002666804314170) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 1130485979237498892) (lf 136903762043033) (lf 136903762043033)) (lf 3326235)) (node (node (lf 18143619751945) (lf 1053936877918699564) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8412697187890150195264) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181475939) (lf 1130522264061280282) (lf 7181475939) (lf 7181475939)) (lf 3277145)) (node (node (lf 35736342749209) (lf 8633941016587685855284) (lf 35736342749209) (lf 35736342749209)) (node (lf 46734143692867) (lf 1117002667207360584) (lf 46734143692867) (lf 46734143692867)) (node (lf 132507192058031) (lf 138004682096688) (lf 132507192058031) (lf 132507192058031)) (lf 94566456066055))) (node (node (node (lf 10268844169) (lf 1026943867054456839) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 8265105215404137693238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973385285) (lf 1117024664016584800) (lf 5973385285) (lf 5973385285)) (node (lf 17248952513) (lf 8191210137324945391642) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403111059) (lf 963853888913047576) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 1026940568519524410) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909905947) (lf 1103500665357533196) (lf 52232909905947) (lf 52232909905947)) (lf 3260715)) (node (node (lf 119309428007063) (lf 1053936877918912556) (lf 119309428007063) (lf 119309428007063)) (node (lf 1414162721943142426) (lf 1080990367291850816) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778560549) (lf 1130534359092019232) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 1008911880453030032) (lf 131953475616820) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15436677314) (lf 1053965465221333076) (lf 15436677314) (lf 15436677314)) (node (lf 2023669) (lf 1130534361105285182) (lf 2023669) (lf 2023669)) (lf 864791188308672523)))) (node (node (node (node (lf 1138821) (lf 123154631229498) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 1080990366486544436) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 8634058128869695373398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523817079) (lf 5534689831825006821388) (lf 8523817079) (lf 8523817079))) (node (node (lf 11610988677) (lf 1117021358502264843) (lf 11610988677) (lf 11610988677)) (node (lf 95119165653132) (lf 9150611981338590085174) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061571222) (lf 136355549003896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 7969849217236121141290) (lf 3260681) (lf 3260681))) (node (node (lf 810731505810817156) (lf 8486529178191163850776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 131957099675706) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 1103500665894404116) (lf 69825364451407) (lf 69825364451407)) (lf 3522871)) (node (node (lf 10404369013426501148682) (lf 1026915281496997932) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819284142) (lf 8412679177889687191624) (lf 12819284142) (lf 12819284142)) (node (lf 8121000009) (lf 1130507971215212582) (lf 8121000009) (lf 8121000009)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 1026926274868150283) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 131953609621558) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1117024663345496150) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 855785093665898508) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 81605370723245044590002182) (lf 8412526029114077249560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1008911876090232890) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 138001058430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 8781532989073698357310) (lf 3162391) (lf 3162391))) (node (node (lf 100065759912082) (lf 810742499382820908) (lf 100065759912082) (lf 100065759912082)) (node (lf 9076653868811560468630) (lf 1008911876090396736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 1130522263792844822) (lf 53332690018337) (lf 53332690018337)) (lf 3195205)) (node (node (lf 103364831641740) (lf 900818886352912436) (lf 103364831641740) (lf 103364831641740)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999)) (lf 810742494416699403))) (node (node (node (lf 7231862348606289805445) (lf 16106815499) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 8486403093894271664182) (lf 12416508041) (lf 12416508041)) (node (lf 6107619411) (lf 1117024663613931610) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 828753600967917590) (lf 2007229) (lf 2007229))) (node (node (lf 1187977) (lf 8043645190834743672856) (lf 1187977) (lf 1187977)) (node (lf 3959840787) (lf 125351037141050) (lf 3959840787) (lf 3959840787)) (node (lf 136903761928345) (lf 1103473177566429196) (lf 136903761928345) (lf 136903761928345)) (lf 3277089)) (node (node (lf 10330573015638421454868) (lf 8633941012189639344172) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136901614280857) (lf 981890280339488832) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504023779) (lf 1130494776672829472) (lf 15504023779) (lf 15504023779)) (lf 3293535)) (node (node (lf 10625756950164884619280) (lf 900818887158333492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571876035) (lf 1035945568885194836) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080995317913796782) (lf 138002266783818) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98965375107124))) (node (node (node (lf 106507) (lf 1117015860944044039) (lf 106507) (lf 106507)) (node (lf 96218878664867) (lf 963870384271835190) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544182333624451366932) (lf 1080990369707769956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3187075) (lf 7231979448788838760480) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 1053925882802634776) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 119855223881786) (lf 103916265447589) (lf 103916265447589)) (node (lf 120410684874907) (lf 1130488178797658132) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 101715094446217) (lf 8486466138791496826924) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 9150639008433912496192) (lf 12685058221) (lf 12685058221)) (node (lf 1099004218327990436) (lf 134701180649508) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 2886000675) (lf 8412679166894570913844) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 1035953265466703956) (lf 5973286981) (lf 5973286981)) (node (lf 2007219) (lf 1130534361507938372) (lf 2007219) (lf 2007219)) (lf 963870385144250422))))) (node (node (node (node (node (lf 90117) (lf 1035927976698888203) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1080983769416679476) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 131956831207508) (lf 14564270277) (lf 14564270277)) (node (lf 2056419) (lf 1130534362850115672) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 131956696973319) (lf 1269899) (lf 1269899)) (node (lf 1053937981860438154) (lf 9150566945342316298294) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103367511432038939215151126) (lf 1117024664285020260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 101166210220070) (lf 3285391) (lf 3285391))) (node (node (lf 29138736029701) (lf 8486466127796380549144) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857884217955877012) (lf 1117015860944044090) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794715) (lf 1130494775867523092) (lf 794715) (lf 794715)) (lf 3260721)) (node (node (lf 119309428072601) (lf 8634058105779951190060) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956091) (lf 963880277192114248) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927719) (lf 1103489671851704356) (lf 7449927719) (lf 7449927719)) (lf 3375481))) (node (node (node (lf 1335435) (lf 128649974464523) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 131953475960884) (lf 15369281699) (lf 15369281699)) (node (lf 15772246211) (lf 8634085150467459645526) (lf 15772246211) (lf 15772246211)) (node (lf 8523800663) (lf 6272559594774731063308) (lf 8523800663) (lf 8523800663))) (node (node (lf 139271) (lf 136348771008632) (lf 139271) (lf 139271)) (node (lf 3288719403) (lf 1035927978309894198) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 1130485978969063432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260685) (lf 999917870841004080) (lf 3260685) (lf 3260685))) (node (node (lf 47832446984211) (lf 9150620972045170425880) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 136347898544186) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424395685918) (lf 1130493676490096662) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522875)) (node (node (lf 10805797005) (lf 131952939089964) (lf 10805797005) (lf 10805797005)) (node (lf 106115691421857) (lf 963880279876485192) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459)) (lf 774702701744422923))) (node (node (node (lf 4630814725) (lf 131954280759303) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8043645207327418089526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843345) (lf 9150593986731289870426) (lf 1843345) (lf 1843345)) (node (lf 1153058410315284696) (lf 828753600833699860) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 8412535036313332006936) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 1116998268757737530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426767385) (lf 1103500665089097736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 8781650096957661364312) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 8633895976193365557292) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 105561572671552) (lf 12953526455) (lf 12953526455)) (node (lf 15101321377) (lf 1130494776270176282) (lf 15101321377) (lf 15101321377)) (lf 3342667)) (node (node (lf 2080595991) (lf 131953475403828) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1080990367828721736) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291503) (lf 138001460478000) (lf 69826438291503) (lf 69826438291503)) (lf 981879282806915079))) (node (node (node (lf 9739988966106397196292) (lf 1008923973604081750) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166211170440) (lf 1008906378532257846) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134419) (lf 9150612004428334268512) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 7969849206241004863510) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5570207763) (lf 7896107267041817853976) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 8456405050) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454455960) (lf 137998104920076) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227943)) (node (node (lf 101715094462613) (lf 8265042159511796252716) (lf 101715094462613) (lf 101715094462613)) (node (lf 9150449853405433594008) (lf 1008911878103760960) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007363) (lf 1130507970812559392) (lf 15504007363) (lf 15504007363)) (lf 3309929)) (node (node (lf 15100813465) (lf 9150485879449511854132) (lf 15100813465) (lf 15100813465)) (node (lf 15369543813) (lf 1026940568519524436) (lf 15369543813) (lf 15369543813)) (node (lf 17181843694) (lf 138004682702958) (lf 17181843694) (lf 17181843694)) (lf 1035926877187244043)))) (node (node (node (node (lf 286727) (lf 105557411708935) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 8634085131775761973300) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 128651317035092) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 1053968763756265483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 8634085132875273601078) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 1053968765098475622) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 10268876947) (lf 1080983767537631256) (lf 10268876947) (lf 10268876947)) (node (lf 11437260579116744491030) (lf 131956696973370) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 137998641790996) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 7969822190145161576596) (lf 8634085127377715462188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96111964126363120197550110) (lf 1035937872303784008) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577847527) (lf 1103512761596231716) (lf 16577847527) (lf 16577847527)) (lf 3506553))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 100061195747382) (lf 11611185285) (lf 11611185285)) (node (lf 1663173) (lf 1080989269256601686) (lf 1663173) (lf 1663173)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 8412490000317058220056) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1117024661198012470) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 1103472077786349576) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 1071961177267748926) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 131951596912664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 8265042170506912530496) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373654) (lf 137998776008726) (lf 123160269373654) (lf 123160269373654)) (lf 3309887)) (node (node (lf 12684845197) (lf 819754093865517108) (lf 12684845197) (lf 12684845197)) (node (lf 141300197695649) (lf 981894678385999944) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411962059) (lf 134702523826218) (lf 131407411962059) (lf 131407411962059)) (lf 981868290979348504))) (node (node (node (lf 13221568645) (lf 131954817695755) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 8633941017687197483062) (lf 15503515811) (lf 15503515811)) (node (lf 16174882961) (lf 8634112174264247173210) (lf 16174882961) (lf 16174882961)) (node (lf 1153058410180837560) (lf 1071957876316946452) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 864774695634288664) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 1008916274136809530) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709622509721) (lf 1130534357481406472) (lf 123709622509721) (lf 123709622509721)) (lf 3244315)) (node (node (lf 18143619768329) (lf 94563637608492) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 1080981571198697536) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564909216) (lf 1130507970409906202) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408215)) (node (node (lf 6375596055) (lf 8043645206227906461748) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1053952272424058952) (lf 14161633475) (lf 14161633475)) (node (lf 110621361574202983892762670) (lf 134704670638128) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 131952938418183))) (node (node (node (lf 9740205143287027277830) (lf 1035947767908483083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747504683) (lf 131953609834550) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369429) (lf 1080992568462622816) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018081) (lf 855785094605422618) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 1080973871932833816) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 131955757334586) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087579) (lf 1103489670241091596) (lf 6376087579) (lf 6376087579)) (lf 3162411)) (node (node (lf 119307817394327) (lf 981879282807242796) (lf 119307817394327) (lf 119307817394327)) (node (lf 1414164371814629418) (lf 9150611986836148224064) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8634112179769926238370) (lf 1103500666699710496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457387)) (node (node (lf 123705863905425) (lf 1008905279020630068) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503909065) (lf 119855223881812) (lf 15503909065) (lf 15503909065)) (node (lf 811059) (lf 1103500668712976446) (lf 811059) (lf 811059)) (lf 98964502642699)))) (node (node (node (node (lf 548883) (lf 5637619723) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1080989266974900276) (lf 1351717) (lf 1351717)) (node (lf 58829174300739) (lf 8265123247394833252438) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007269) (lf 972878683709308936) (lf 2007269) (lf 2007269))) (node (node (lf 11611021453) (lf 126452293746699) (lf 11611021453) (lf 11611021453)) (node (lf 1351104630041640972) (lf 8486529194683838267446) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16577716439) (lf 1117024664687673450) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 972878685991010346) (lf 3178761) (lf 3178761))) (node (node (lf 12147957909) (lf 1080987066072563736) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503480342) (lf 131956831207482) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 1130507970007253012) (lf 69825498701903) (lf 69825498701903)) (lf 3359031)) (node (node (lf 1269787) (lf 8486529189186280128556) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 109959619182664) (lf 12886466742) (lf 12886466742)) (node (lf 8121016421) (lf 137999849750566) (lf 8121016421) (lf 8121016421)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 105558753935371) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 1026920777309962294) (lf 15369281669) (lf 15369281669)) (node (lf 13557596300) (lf 9150621006130030886998) (lf 13557596300) (lf 13557596300)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 385055) (lf 7379508360984463310872) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 105558753935418) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 1071975470918910040) (lf 3195157) (lf 3195157))) (node (node (lf 118207768879251) (lf 8412526040109193527340) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 9150485886046581620800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 103364831690900) (lf 1080963978207084596) (lf 103364831690900) (lf 103364831690900)) (node (lf 1153027620231151776) (lf 1080987069293789256) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1126030764498763946) (lf 1130514568553513002) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 131951596077067))) (node (node (node (lf 11074183301) (lf 123154631229524) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 7896107283534492270646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839167571) (lf 1080992568059969626) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 8191048005539336503318) (lf 2056381) (lf 2056381))) (node (node (lf 10805715085) (lf 131951596355608) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 109959619084346) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1130488178260787212) (lf 136904298930377) (lf 136904298930377)) (lf 3178785)) (node (node (lf 48930482233365) (lf 94566456180780) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184565) (lf 8634058116775067467840) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806307) (lf 1130525562596212762) (lf 6778806307) (lf 6778806307)) (lf 3293533)) (node (node (lf 35736342700049) (lf 1080969475765305396) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 981902372551442516) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411994799) (lf 134702926594110) (lf 131407411994799) (lf 131407411994799)) (lf 94567329153068))) (node (node (node (lf 13490069641) (lf 1026943867054456843) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 8486466144289054965814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973385237) (lf 131956428750944) (lf 5973385237) (lf 5973385237)) (node (lf 17248821441) (lf 8191327230915257237530) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 1008889885857841176) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1053962166686400570) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 88520954912905) (lf 131952938745900) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559221) (lf 9150620994035402981440) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 1130494776941264932) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 1335331) (lf 1116991671688134708) (lf 1335331) (lf 1335331)) (node (lf 15436792008) (lf 131956428505172) (lf 15436792008) (lf 15436792008)) (node (lf 2056437) (lf 1130514570298343492) (lf 2056437) (lf 2056437)) (lf 900819990360948790)))) (node (node (node (node (lf 1204357) (lf 125351036928007) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 1080992565509832756) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 1080983771698380886) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155205) (lf 1117021359777448042) (lf 1155205) (lf 1155205)) (node (lf 103365704237196) (lf 1026920779055136822) (lf 103365704237196) (lf 103365704237196)) (node (lf 1777753) (lf 1130480481410842632) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8781505956480817807402) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1080989265095852056) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1117021358502264890) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 1130525562193559572) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 85232590957989897410068490) (lf 1080990365949673516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8486466154184659615816) (lf 1581121) (lf 1581121)) (node (lf 197920146899044) (lf 1103489671985922086) (lf 197920146899044) (lf 197920146899044)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1035933474257109003) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 1116992771199549494) (lf 56628540137507) (lf 56628540137507)) (node (lf 1843401) (lf 131955757662294) (lf 1843401) (lf 1843401)) (node (lf 2039929) (lf 972878683977744396) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 1080962876816392216) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1026926274868150330) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 1103486371437723656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 8191327250706466537534) (lf 3211543) (lf 3211543))) (node (node (lf 117657945956498) (lf 819749695819005996) (lf 117657945956498) (lf 117657945956498)) (node (lf 106115288719541) (lf 1026926274868314176) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288929) (lf 1130525562327777302) (lf 6510288929) (lf 6510288929)) (lf 3342661)) (node (node (lf 2214846491) (lf 98961684119604) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1080989268317077576) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324327) (lf 1130534359763107882) (lf 69826438324327) (lf 69826438324327)) (lf 810742500255236140))) (node (node (node (lf 73735) (lf 16107266132) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 1080973873946099766) (lf 12416491657) (lf 12416491657)) (node (lf 5839151171) (lf 131956026097754) (lf 5839151171) (lf 5839151171)) (node (lf 140754267570364) (lf 8191120063133374562326) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 1319057) (lf 8412580072309605793816) (lf 1319057) (lf 1319057)) (node (lf 12282405043) (lf 126450682986554) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570696) (lf 1130494775330652172) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195173)) (node (node (lf 10330573015638421454856) (lf 1080969475228434476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953526425) (lf 8412724209487914467392) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 1130496975696117792) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 10625756967207516225552) (lf 7896107282434980642868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 1053959967663112276) (lf 15369543875) (lf 15369543875)) (node (lf 131957436268718) (lf 134704671424600) (lf 131957436268718) (lf 131957436268718)) (lf 864790088797028363))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8265123229802647207990) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 8191327234213792120864) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 131951596568600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1026943867054456890) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868874) (lf 1103469879568367636) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457325)) (node (node (lf 119307280490633) (lf 9150548925446248644652) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548469) (lf 1053947874377547840) (lf 1548469) (lf 1548469)) (node (lf 134155788124324) (lf 137999715532836) (lf 134155788124324) (lf 134155788124324)) (lf 3391859)) (node (node (lf 3422871587) (lf 8486466143189543338036) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 1053967664244621396) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 155653) (lf 131953609588747) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 9150566944242804670516) (lf 15235063971) (lf 15235063971)) (node (lf 1777865) (lf 1117019159478976596) (lf 1777865) (lf 1777865)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 131956696973323) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 981884782781349942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12618104419557713788950) (lf 131956697186404) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293443) (lf 855785095410728998) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 1080981568514342936) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 123153758814266) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 745557) (lf 1103475377126588436) (lf 745557) (lf 745557)) (lf 3309873)) (node (node (lf 119309428007049) (lf 9150566939844758159404) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356211743) (lf 981894675970031688) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808365607) (lf 1130514568150859812) (lf 61029808365607) (lf 61029808365607)) (lf 3408249))) (node (node (node (lf 1597579) (lf 128652189450298) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 1116991672091082804) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772377291) (lf 1080987070233313366) (lf 15772377291) (lf 15772377291)) (node (lf 8523800631) (lf 666609713886167052) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 7379472332187444281368) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1080992565644050486) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130488177992351752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 1071975465952673840) (lf 3293453) (lf 3293453))) (node (node (lf 47832447049751) (lf 1080992563630784536) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 900825484228100160) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658223678075989245982) (lf 1130494776001740822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211583)) (node (node (lf 12684894363) (lf 1116987274044571692) (lf 12684894363) (lf 12684894363)) (node (lf 106115691389089) (lf 8265123239698251857992) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545429098570) (lf 1130534359494672422) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83572212318232))) (node (node (node (lf 9463472261) (lf 1116998270033264704) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8265006136212335362102) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1974417) (lf 1008926171754922074) (lf 1974417) (lf 1974417)) (node (lf 1153058410315284664) (lf 855785094202769428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 8633895965198249279512) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 105561572507706) (lf 35737416622125) (lf 35737416622125)) (node (lf 103972048106303450790821912) (lf 1130522262853320712) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522841)) (node (node (lf 18143619768341) (lf 1080963977670213676) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 8043744292016778559552) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821465) (lf 1130496975293464602) (lf 17248821465) (lf 17248821465)) (lf 3391829)) (node (node (lf 4228112411) (lf 98964502691892) (lf 4228112411) (lf 4228112411)) (node (lf 1663171) (lf 1035937873914544200) (lf 1663171) (lf 1663171)) (node (lf 13503584176538450182190) (lf 134703328297008) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1035922479140667403))) (node (node (node (lf 79791760533807327459983364) (lf 1035945568885194759) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12349390984) (lf 1026920777310175286) (lf 12349390984) (lf 12349390984)) (node (lf 14698569923) (lf 1026943868799320160) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 8191210135125922136086) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1812127763) (lf 8265042148516679974936) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 1008923970718318650) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 134702523580428) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 119307280507029) (lf 8486403088396713525292) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576115755) (lf 8486529200181396406336) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1103489671583268896) (lf 15504007331) (lf 15504007331)) (lf 3342697)) (node (node (lf 12953329809) (lf 900818889976905780) (lf 12953329809) (lf 12953329809)) (node (lf 1026930679425286276) (lf 1053962166686400596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 1103489673596534846) (lf 974947) (lf 974947)) (lf 131953475354635)))) (node (node (node (node (lf 155659) (lf 105557411708939) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1080987067951611956) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 136355548954708) (lf 119310502109321) (lf 119310502109321)) (node (lf 1728691) (lf 7231844327605877866504) (lf 1728691) (lf 1728691))) (node (node (lf 1206973497100812292) (lf 131956831207431) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941055131661) (lf 1080987068085829686) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384919) (lf 1117024664419237990) (lf 14564384919) (lf 14564384919)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190675) (lf 981868290106933272) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 1117018059967332410) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 134702523645972) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 7969822186296669536392) (lf 1080987067414741036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96114251522628260181950494) (lf 1053952271081701448) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911015) (lf 1130534359360454692) (lf 16040911015) (lf 16040911015)) (lf 3539321))) (node (node (node (lf 873787397950750852) (lf 8456192011) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15369347237) (lf 963870381587251254) (lf 15369347237) (lf 15369347237)) (node (lf 1663117) (lf 9150611998930776129622) (lf 1663117) (lf 1663117)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 1080958478769815576) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 131953610178614) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 1130493675550572552) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 972888582535184458) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279848181766) (lf 1116976278928293912) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 8412616123096857378880) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212570) (lf 134702523662358) (lf 15034212570) (lf 15034212570)) (lf 3350935)) (node (node (lf 10805747853) (lf 8264961099116549947444) (lf 10805747853) (lf 10805747853)) (node (lf 869299194305118368) (lf 8412724213885960978504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407411962027) (lf 138001058709546) (lf 131407411962027) (lf 131407411962027)) (lf 1026904284635267079))) (node (node (node (lf 10000375941) (lf 117653516222475) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1080969475899523126) (lf 12282355879) (lf 12282355879)) (node (lf 16175079569) (lf 1080990369036681306) (lf 16175079569) (lf 16175079569)) (node (lf 2056427) (lf 7231979442191768993812) (lf 2056427) (lf 2056427))) (node (node (lf 3288473609) (lf 981868287690752024) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430800) (lf 1035937872303685690) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 136903762043081) (lf 1103463281961631756) (lf 136903762043081) (lf 136903762043081)) (lf 3277083)) (node (node (lf 48930482233367) (lf 981879282807029804) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297241) (lf 963875881829974080) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 1130511268944838682) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 6375858207) (lf 8265006135112823734324) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1117024662405972040) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090855) (lf 138003205521456) (lf 132507192090855) (lf 132507192090855)) (lf 1116987273641295883))) (node (node (node (lf 10268778629) (lf 131956026204250) (lf 10268778629) (lf 10268778629)) (node (lf 58827831877675) (lf 1116992771199762486) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933445) (lf 9150639026026098540640) (lf 5704933445) (lf 5704933445)) (node (lf 17249018049) (lf 972878684917268506) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 9150485864056349065240) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 117656200593466) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586635) (lf 1130511268005314572) (lf 6107586635) (lf 6107586635)) (lf 3195179)) (node (node (lf 101715094462601) (lf 1008900880974118956) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814629402) (lf 1026926276613275712) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 1130522264463933472) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 123708011454617) (lf 1026919677798547508) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503909059) (lf 1026943867054456916) (lf 15503909059) (lf 15503909059)) (node (lf 679987) (lf 1130522266477199422) (lf 679987) (lf 679987)) (lf 100059450884107)))) (node (node (node (node (lf 548899) (lf 9328820282) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 9150611980239078457396) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 8412697199984778100822) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 7231979435594699227144) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 131957099675655) (lf 1187981) (lf 1187981)) (node (lf 95119232770189) (lf 8634103147273783115830) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967038103) (lf 131957099839594) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 999900283755282474) (lf 3211529) (lf 3211529))) (node (node (lf 99516071190661) (lf 9150593950447406153752) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091763) (lf 1117019159478976570) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 1103489670777962516) (lf 52232909938767) (lf 52232909938767)) (lf 3408183)) (node (node (lf 10404224882845061103626) (lf 1080989266438029356) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12886466734) (lf 8043744296414825070664) (lf 12886466734) (lf 12886466734)) (node (lf 6913040457) (lf 134702523793446) (lf 6913040457) (lf 6913040457)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 105562445086784) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1035927976698921014) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 1035945570495938646) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 828753600296828940) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 810731501447970840) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 963875879145439290) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 137997836484616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 1071978769453793374) (lf 3227925) (lf 3227925))) (node (node (lf 118209782161559) (lf 1080962878158569516) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 900825487046672448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338137) (lf 1130514567211335702) (lf 6510338137) (lf 6510338137)) (lf 3522881)) (node (node (lf 103364831690892) (lf 819754096684089396) (lf 103364831690892) (lf 103364831690892)) (node (lf 1153027620231119008) (lf 9150593976835685220424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1126030764498567338) (lf 1103500667370799146) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 1116976278524854283))) (node (node (node (lf 13221666949) (lf 126450682986507) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 8043681236124437119030) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 9150639022727563657306) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 7231844335302459260950) (lf 2105589) (lf 2105589))) (node (node (lf 1187981) (lf 83571339903000) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 119852807913530) (lf 3959873587) (lf 3959873587)) (node (lf 123709622395033) (lf 1103472078054785036) (lf 123709622395033) (lf 123709622395033)) (lf 3211553)) (node (node (lf 48929945329673) (lf 864785692092792876) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 1080983770221985856) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 1130534358689366042) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 53330676293657) (lf 9150449850652492824628) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868501719538221060) (lf 1008923970718318676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131957436268774) (lf 138001461477438) (lf 131957436268774) (lf 131957436268774)) (lf 819754091852234763))) (node (node (node (lf 13490135177) (lf 1035951066443415563) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267570048622602) (lf 1080981570527608886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1117015861346893920) (lf 48933972254741) (lf 48933972254741)) (node (lf 1157561459784024256) (lf 828753601639006240) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14161207443) (lf 1026904284635758616) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 131956025802810) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 1130534357749841932) (lf 122610245066907) (lf 122610245066907)) (lf 3326251)) (node (node (lf 101715631349909) (lf 1116987273641623596) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 1035933475868033088) (lf 12953559213) (lf 12953559213)) (node (lf 134155788370116) (lf 1103475378200330276) (lf 134155788370116) (lf 134155788370116)) (lf 3342703)) (node (node (lf 2617548835) (lf 98964502904884) (lf 2617548835) (lf 2617548835)) (node (lf 15436792002) (lf 1117015860944044116) (lf 15436792002) (lf 15436792002)) (node (lf 2007267) (lf 1103500669115629636) (lf 2007267) (lf 2007267)) (lf 100061195714571)))) (node (node (node (node (lf 1335429) (lf 125351036928011) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 9150639001836842729524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694858) (lf 9150566962934502342742) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 128652189614186) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 8634112154473037873206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348821) (lf 1103463281693196296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 8191327239711350259754) (lf 3178765) (lf 3178765))) (node (node (lf 30238247673875) (lf 9150611964845915668504) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 128651317035066) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418591) (lf 1130534358286712852) (lf 69825364418591) (lf 69825364418591)) (lf 3391803)) (node (node (lf 14698111123) (lf 1080992564972961836) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 8634040106774604464200) (lf 35738356162593) (lf 35738356162593)) (node (lf 197918938923080) (lf 1130514568285077542) (lf 197918938923080) (lf 197918938923080)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 1053947873035026439) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 7379562420672666271798) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974473) (lf 8412724223781565628506) (lf 1974473) (lf 1974473)) (node (lf 8121147481) (lf 8191327223218675843084) (lf 8121147481) (lf 8121147481))) (node (node (lf 1433745) (lf 819738698957897752) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1035933474257109050) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1130507969201946632) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 8781650082664010203198) (lf 3227927) (lf 3227927))) (node (node (lf 963870386017198226) (lf 8043600165833586163756) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639157) (lf 1053947873035190336) (lf 12416639157) (lf 12416639157)) (node (lf 15101321433) (lf 1130534358420930582) (lf 15101321433) (lf 15101321433)) (lf 3162443)) (node (node (lf 2214846487) (lf 1008905279020417076) (lf 2214846487) (lf 2214846487)) (node (lf 1614019) (lf 9150611991234194735176) (lf 1614019) (lf 1614019)) (node (lf 69826438324303) (lf 16443179056) (lf 69826438324303) (lf 69826438324303)) (lf 94561892663303))) (node (node (node (lf 188423) (lf 136347495596043) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 9150485880549023481910) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 855785094336987158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1080969473886257176) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 128649974677562) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905540248) (lf 1103475376589717516) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227941)) (node (node (lf 10330573015638421438472) (lf 9150449846254446313516) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711688377) (lf 8634085138372831739968) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 137999447097376) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 87046201075363972919787536) (lf 8265042163909842763828) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369576645) (lf 131955757334612) (lf 15369576645) (lf 15369576645)) (node (lf 131957436235950) (lf 138003206307928) (lf 131957436235950) (lf 131957436235950)) (lf 98965375320116))) (node (node (node (lf 352267) (lf 1117015862219309152) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 8412697182392592056374) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 1035953267077333092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 1116976278525345816) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1035951066443415610) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868826) (lf 1130491477332590612) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178801)) (node (node (lf 119309428007061) (lf 8265123224305089069100) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548461) (lf 1117024661869101120) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 6644097059) (lf 1080981570393391156) (lf 6644097059) (lf 6644097059)) (node (lf 4899512329) (lf 131956696973396) (lf 4899512329) (lf 4899512329)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 286725) (lf 1116992771199516683) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 981883683269722164) (lf 11476983971) (lf 11476983971)) (node (lf 1646729) (lf 131957099675732) (lf 1646729) (lf 1646729)) (node (lf 2056371) (lf 5460866824533992112136) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 1117018059967332363) (lf 1663115) (lf 1663115)) (node (lf 1053937981793255562) (lf 8412724203990356328502) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856315822102) (lf 1117018060370149476) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 10182836929063844724740) (lf 9150548914451132366872) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1035953265466703930) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 1130496974890811412) (lf 794709) (lf 794709)) (lf 3375413)) (node (node (lf 6789122479188201341064) (lf 981879285223211052) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956087) (lf 1008916274136907848) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911075) (lf 1103500666968145956) (lf 16040911075) (lf 16040911075)) (lf 3424633))) (node (node (node (lf 1335443) (lf 16106602507) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 864791188308705334) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314768067) (lf 9150593984532266614870) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 828743704692031500) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 774702704428941336) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 9150639002936354357302) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1103469878763061256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 972881985465417790) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 1053925884144992280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 7896107289032050409536) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 1130496975025029142) (lf 123710025195735) (lf 123710025195735)) (lf 3244351)) (node (node (lf 10403094669) (lf 819754092120686644) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 1080983770758856776) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630363545429098538) (lf 134701583302698) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 83568521052171))) (node (node (node (lf 10000343173) (lf 1035937872303685643) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8412580088802280210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16175079625) (lf 8486529214475047567450) (lf 16175079625) (lf 16175079625)) (node (lf 9445854497302812229816) (lf 972878684514615316) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731789) (lf 1080963976328036376) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 109956800512058) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622509769) (lf 1130525561388253192) (lf 123709622509769) (lf 123709622509769)) (lf 3162395)) (node (node (lf 13745439023113) (lf 9150404810258172526636) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 8265105220901695832128) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272225) (lf 137999044444186) (lf 15101272225) (lf 15101272225)) (lf 3490133)) (node (node (lf 6375596059) (lf 7379562419573154644020) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 1080992566852010056) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 138001863180336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035922481624170540))) (node (node (node (lf 9740205138888510980100) (lf 1008926172627337306) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12349374600) (lf 1035927976699134006) (lf 12349374600) (lf 12349374600)) (node (lf 14698569875) (lf 1080990369439334496) (lf 14698569875) (lf 14698569875)) (node (lf 14093884494345342271550) (lf 8781650060673777647638) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5570224147) (lf 8412616101106624823320) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 1026938369496236090) (lf 1482805) (lf 1482805)) (node (lf 6376087635) (lf 138001058463756) (lf 6376087635) (lf 6376087635)) (lf 3309863)) (node (node (lf 88520954929289) (lf 1080973873275011116) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 8634103152771341254720) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 1130511269347491872) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 15100813457) (lf 963869282075836468) (lf 15100813457) (lf 15100813457)) (node (lf 14430052547) (lf 131956025802836) (lf 14430052547) (lf 14430052547)) (node (lf 974931) (lf 1130511271360757822) (lf 974931) (lf 974931)) (lf 1116991671687872523)))) (node (node (node (node (lf 286731) (lf 105562444922938) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150593965840568942644) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 16107159636) (lf 14564270217) (lf 14564270217)) (node (lf 9224480056518695862450) (lf 828753600028393480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 131956831207435) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967038163) (lf 131956831404134) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 7969849215037097885734) (lf 3547567) (lf 3547567))) (node (node (lf 12147925139) (lf 8412724187497681911832) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 125352782102586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 138001058529300) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 7969822190145161576584) (lf 9150593961442522431532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691372719) (lf 131954817794120) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781927) (lf 1130496976098770982) (lf 16577781927) (lf 16577781927)) (lf 3187075))) (node (node (node (lf 1089541) (lf 9329164346) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 981884780365168694) (lf 12148056197) (lf 12148056197)) (node (lf 13624713357) (lf 1026938371241181270) (lf 13624713357) (lf 13624713357)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775))) (node (node (lf 647179) (lf 9150359763266782461976) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 1116992771602710582) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 1103473177297993736) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 999910180299456586) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 810742496564248620) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8486403099391829803072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034212566) (lf 138001058545686) (lf 15034212566) (lf 15034212566)) (lf 3375425)) (node (node (lf 12684796045) (lf 8412535051706494795828) (lf 12684796045) (lf 12684796045)) (node (lf 1153027620231151800) (lf 8486511190180933402696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407411765419) (lf 1103486373719425066) (lf 131407411765419) (lf 131407411765419)) (lf 1026904284635267083))) (node (node (node (lf 11074117765) (lf 117657073008724) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150449851752004452406) (lf 15503581351) (lf 15503581351)) (node (lf 131956429357200) (lf 9150621008329054142554) (lf 131956429357200) (lf 131956429357200)) (node (lf 2056411) (lf 7969849205141493235732) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 1008889885857628184) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 131954817695802) (lf 1466419) (lf 1466419)) (node (lf 119311441666201) (lf 1130484879725854732) (lf 119311441666201) (lf 119311441666201)) (lf 3293467)) (node (node (lf 48929945346057) (lf 1008900880973905964) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 8265123235300205346880) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 1318945) (lf 8412580087702768582708) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 131954818138184) (lf 1613893) (lf 1613893)) (node (lf 132507192090799) (lf 138003608223792) (lf 132507192090799) (lf 132507192090799)) (lf 1116987274916986924))) (node (node (node (lf 13490004101) (lf 119856096591962) (lf 13490004101) (lf 13490004101)) (node (lf 58827831894059) (lf 100064014532662) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933397) (lf 1053965466563592288) (lf 5704933397) (lf 5704933397)) (node (lf 17248952545) (lf 999900282681540634) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161191059) (lf 900803496814116888) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1008926169741606970) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107521051) (lf 1130514566540247052) (lf 6107521051) (lf 6107521051)) (lf 3244331)) (node (node (lf 119307280507017) (lf 1026915279752036396) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814563866) (lf 8634112159970596012096) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806309) (lf 1130525562998865952) (lf 6778806309) (lf 6778806309)) (lf 3244399)) (node (node (lf 123708011454609) (lf 1053941275965423668) (lf 123708011454609) (lf 123708011454609)) (node (lf 14362935490) (lf 1035951066443415636) (lf 14362935490) (lf 14362935490)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064886734902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297018) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1026919679543509044) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979607107) (lf 8486484176279750525014) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 7969849198544423469064) (lf 2023543) (lf 2023543))) (node (node (lf 11611021453) (lf 131957099675659) (lf 11611021453) (lf 11611021453)) (node (lf 103365704237220) (lf 1080989267109118006) (lf 103365704237220) (lf 103365704237220)) (node (lf 16577650839) (lf 1117021358905032810) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 7231979454286396899370) (lf 3227913) (lf 3227913))) (node (node (lf 12147925125) (lf 1008889887871205400) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 126452293746746) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1130514567077117972) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 10404368998033136959498) (lf 9150611975841031946284) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565935550638) (lf 8265105225299742343240) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121016393) (lf 138001058676774) (lf 8121016393) (lf 8121016393)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 1008911878976176192) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1053942375476838454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 9150639020528540401750) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 7010528436916257636364) (lf 16577650871) (lf 16577650871))) (node (node (lf 647215) (lf 8264952076524132401176) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 981890277923356730) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 134702523547656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326229) (lf 7969876249829001691198) (lf 3326229) (lf 3326229))) (node (node (lf 118209782145171) (lf 9150395803058917769260) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 981890277923520576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338081) (lf 1103500666028621846) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 103364428988556) (lf 864790088797077556) (lf 103364428988556) (lf 103364428988556)) (node (lf 1153027620096901280) (lf 1008916276150272072) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1126029114627145898) (lf 1130522265135022122) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 83572212875288))) (node (node (node (lf 13221798021) (lf 16106815495) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 8265042165009354391606) (lf 11208532105) (lf 11208532105)) (node (lf 5704933443) (lf 1053962168028708954) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 7010501420816051503126) (lf 2105533) (lf 2105533))) (node (node (lf 10805715081) (lf 7379562404179991855128) (lf 10805715081) (lf 10805715081)) (node (lf 3959840803) (lf 123151745450042) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930329) (lf 1130493675819008012) (lf 136904298930329) (lf 136904298930329)) (lf 3244321)) (node (node (lf 48930482233353) (lf 8265006130714777223212) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 9150566950839874437184) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 1130493677161185312) (lf 6913024067) (lf 6913024067)) (lf 3277151)) (node (node (lf 10625612834976808763408) (lf 864790092957876276) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495683) (lf 1026938369496236116) (lf 13490495683) (lf 13490495683)) (node (lf 1080995317913796782) (lf 134703329247300) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98959939239947))) (node (node (node (lf 900803498022609028) (lf 131956428505095) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532267569981440010) (lf 9150548930943806783542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704818709) (lf 8634112179761805312100) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 972878685319921696) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 1035911484024717336) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1117012562409111610) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1130485979774369812) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 119307817394325) (lf 94566456393772) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581245) (lf 1080992566315139136) (lf 1581245) (lf 1581245)) (node (lf 134155788370084) (lf 1130496975964553252) (lf 134155788370084) (lf 134155788370084)) (lf 3482023)) (node (node (lf 2885984291) (lf 8265105214304626065460) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 123153758814292) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 1130525565414785092) (lf 2007251) (lf 2007251)) (lf 100064886947894)))) (node (node (node (node (lf 1597573) (lf 126450682773515) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1053941277307781172) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 8412724221582542372950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1417357) (lf 136355548954635) (lf 1417357) (lf 1417357)) (node (lf 103365704188044) (lf 1080990366620762166) (lf 103365704188044) (lf 103365704188044)) (node (lf 48934106603593) (lf 1130484879457419272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 118759604551728) (lf 3195149) (lf 3195149))) (node (node (lf 30238650343447) (lf 1026904286380720152) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 136355548954682) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 1130488178931875862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440955)) (node (node (lf 119857170497674) (lf 1053936879261270060) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 1080981571735568456) (lf 175926223028272) (lf 175926223028272)) (node (lf 197920146899016) (lf 1103500667102363686) (lf 197920146899016) (lf 197920146899016)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 1053947873035026443) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 864791189650931766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646737) (lf 8634085152666482901082) (lf 1646737) (lf 1646737)) (node (lf 206716307161176) (lf 828744804740546580) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 7084369463003828371480) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1053947873035026490) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 1103489669972656136) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 8191327254005001420868) (lf 3277079) (lf 3277079))) (node (node (lf 117659959230615) (lf 8264961094718503436332) (lf 117659959230615) (lf 117659959230615)) (node (lf 101717107974297) (lf 131954280923200) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025179297) (lf 1130491477735243802) (lf 123710025179297) (lf 123710025179297)) (lf 3195211)) (node (node (lf 4228128799) (lf 1026919677798334516) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1026930674659786824) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324271) (lf 16845832240) (lf 69826438324271) (lf 69826438324271)) (lf 94561892663307))) (node (node (node (lf 319495) (lf 136348770959444) (lf 319495) (lf 319495)) (node (lf 12349391012) (lf 900819989488533558) (lf 12349391012) (lf 12349391012)) (node (lf 14698602707) (lf 8634103170363527299168) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 972878684648833046) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 864774699795087384) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 16106815546) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570648) (lf 1130496974353940492) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162407)) (node (node (lf 88520954929301) (lf 900814489111822380) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 1080987068756918336) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789603) (lf 134702523744288) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 10805780625) (lf 8486403092794760036404) (lf 10805780625) (lf 10805780625)) (node (lf 13490495621) (lf 1117010363385823316) (lf 13490495621) (lf 13490495621)) (node (lf 131407344877742) (lf 138003608961118) (lf 131407344877742) (lf 131407344877742)) (lf 1026919677798285319))) (node (node (node (lf 614411) (lf 123154631475296) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8634058111277509328950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641470487) (lf 1080992568731058276) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 29138736029715) (lf 8043744270026546003992) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 1053965465221333050) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331803290) (lf 1103472078591655956) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211569)) (node (node (lf 101715631349897) (lf 8412697176895033917484) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 131954281267264) (lf 1564735) (lf 1564735)) (node (lf 7449927779) (lf 1103486373316771876) (lf 7449927779) (lf 7449927779)) (lf 3539315)) (node (node (lf 11208532131) (lf 8265123228703135580212) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 1117018059967332436) (lf 5973286921) (lf 5973286921)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635)) (lf 1026920777309929479))))))
set_option maxRecDepth 524288 in
private def p32020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e434980629f0b0e941ca40b19f3a36ec058828b1b1a3dac6b8825b1f0a332a7d4c0e501721a9c35486ab0cf219f434086d30d921af40ec81970a1a04a27c2c2a307320e5418e839b1a7a052c7c24f6b81623e746dd82a11ba20a2c6c68f6b07260e6c1d28d711f36096c6654f9b9f0a050c0a8814b1a3a34f47cac0e902713e160678f9503ae1b64341870305993dae7ce8dbb016237441458d8d051a33d415e8da503f20a84183831d1a7a096c6658f771ae2068c0d68f6a9eef017c11f86df0cf21a4c0668f951eee052c00280629eef017c0a581271ee708fc7b6c6bf0ee21b927b5cd5501ca070c02f8d1d04b6332c0a38033019a261e0938063130b1ae4454c78f0d251f4636a87c38f221aca058c7c307263db432787d1130e1f0c1ca82bd072602c47ce8dbb0c0e17ec1bf8d3d066a3dcc1a583490c46261445486611da23b324c1c04502ce22c620380768f870e6c7ce8dbb0c9e1f444a6864d130609bc3e180b100fa3daa3e8c0b11f3a36ec03e864d1f361f444a9899f04de22c41cd8f6b9ba23e1476bcd7112730e946f148b187263db47ce8dbb1f360e5415e83930c9a267c4a980b11eee3dac30385fb1a7a0cd47b9834b067a0d2422c89a5127222c430e8ecd05a63b5c3c187970ef13e9e1db8fa581b603027cec64d1f3302147cc4f9b9f3a0e6c7cd80b10c9e01f47d28e051f520a8415e8da51ba2017c7d34fa987360e6418383291b4a017c0fc82ab047e1b7c33c86fd1ba23ea41644fab8102020c0da4fa580fa3e741cd8f9b01623e047d28399060e0ca46d2805f03f20aac11f86e30d021aac05c8fa9818637440648cf5010203027d2cf81017e0a8415e8f911b4a37446aa805f1f1613cc0648fa51bfd3e767ce8f9a9f4b10b467a4f9b8162193c69e8f9b1c0a3ea41ca82b90a6236ec23d8f739f4a03740728f729f533e6c7028d3d00ba02c4327839b1f520a8415c8dd11b7601f47d3cf851de635c27cdcd3d00ba02c43278f810a2e3dfc03f84f31aaa020c0cf8f9b01ba36ec7d2839b1f4e3ea61cc83431bc53e9e05882a11ba23e147c58d710192068c67a4fa580ba0e4c1ca830705420af40978da51f471b040fc823f0d0e1b9a7bfc64f0c9a3dfa7d0c7990ed31e4c3b44f9f8dce02e434386ae9f3b3db41c94f918c9e3e427cdc64d1f330ae414140b19f2a35c40588d55038634f46f1831d1f2f0e941c940b19f2a35c405580a50342068c68e8cf50072022c34f867d0dfe02cc05280b1072a0e6c1648dd09f2b193c0dd81bd1aaa34f47c9c0831f213e3e0fc823e816302cc058864f017e0af415c8f931b4a36ec70281f90a6214b423d8f9507260c1c11f86e50d061afc7c78d55033e037407880eb1a7a34740de812b1ae2052429f8e029f1f070c7c1cf6d1a793dde3278f7707263e0c05f82a1057a0ae46d28dd11b76017c03e8f8f1f2638142968f959f2a35540dd81e91ae13e56327819f03d203c46b881bd1a793e4e32781cb038e34f46aa8f9181e2067a7c7c39b0c9e180c2f98f851ae23bcc7028f811f16032467a8f8d886215d27c5c2c901723e2637e8f878f1e1a9a7c2c64f019e0b2437e87030cf21a0c35386d901723e04702852d0a66076a7c1cf7707313e06327864d086a3dfe7918dfe9efb02f41cc4f7b817a3de61db83949eeb180c2fd8f749eef180c2fd85f30aea3bd47bac2510b213dce6aa8f718c9e3dbe041819e9edb0c746f14f6b8c9e25fc282896e9e830b041ca49898ca219341c787198bbe178a347c68f0e31082e7a0871a84130824105860e8efb1df44c44f6984720c327b3cf4b0d231a443ca4f65826a0cd27b1c6190cc53cee79d871a9ec30b4c7afc63f05da3d763c28f5b8f261c227abc6151ead1d263a486918d221e0c31f4f5986f6196a7abc2db05fd3d5630886690c893d4e30886690c853d4630c863e9e9f080c0164f4d8d221cba7a5c6250cc53d260ea83a09e8f1a4439783a09e8b0e8418787138e5e1c2e3cb87128d171c2c1d0868b0e653d0e3ca8f418f2e1c1a79fc2d105d93cf6090830e8efb141c4b746c38efa17ba346c68d0d853cee3cb87829e7318443214f378d161c5c1874f358f2e1d22799c7890e153cc631584a91e5f04842414f2d8c0617d476f4f2b857209fa794c2b705013c9e312838706193c9624a848f01f53c8e04383c508513c8630a834f06e60bf2325c66b0c953c7e1658f1d8dbe3c6e3c786fc8a5312542944f1987e218cc1f74f1781ae05cc03b42058ee21afa101c203040a183a78ac63307e13c4e0c184e29e23036c787c1811e1b103c03b4f0b8bfa182424c4f098cda192a783c62d0c913c1606b8181081a01da781c4e51de63bea780c4d30c953bfe308864a9dfb150c2274b1d8c9a2c722a4c5490cb515062a0865a9df733042798cc69df31854118857a9def12643198ef588020ef41f84ef38a8614b2778c40707e13bbe06c8eed881601da775c40707dd3ba6203844e844f08d4113802c9dcf187c772c4c10c7d3b8e1be865a9dc318142fb8edf86ee196a76ec20704fd1d7e3c9875e9db716347624ed981de03e40d94ed78aa217ba76ac44901813b4e3308ed18f063b3e3cb87949d9b1874257863e9d973b2c5f984a118493b2e25384b317b93b2630f863e9d8f0b541c0836a9d8b081c15b825294e33b1452984bd14e13b1625384ab14ad) (ReplayFast.packedGroup 6 0x1e4434f50118c9a193c791476f8162160c3b7500f860e3e3a4c1c9a30ede1f1c05889830b06350a4c1c0b11306168c27786510c9e19342f18c529307268c7e780b10a7e0aa43e3864f0c9a363c6a2805f1e4626744c18db31b7210dc0e384f301721a9c35486ab0cf219f434086fd0e7e1b8c807823f060e0e4c1cd82cca01f19343278f231b6610dc7f8476f934602c429f82a90f8e193c3268f23133a1dbc6258d8f1b7235146d98439200d260e06180cf019a03246ad8cb31306337a803c99d1b7213cc0e3807f00be268c80380b90186033465984071ff1401e03f805f0d521aac33e86810e7e1b8c1208ff1802a1062625c64d010a0ae414182870732087c7f8476f933a268c058853f05521f1c3b790070b4640346a18c4b1b45403603e805f03f21a0c805c2730dc240263c886ec989702c43e3853f0ede401c2d1864f0c9a180c2fd84f30b22312a803c07d133a19343278f231346353c6ce8dfd038e07e421c8f770186033c06680c91ad233044c18ceea007011445847058e0a1b8a44ac1e9076d1dbe4ce89a30552400c21b85a30b8e1dbc34086e3112a368c802c05f0d05225632885e30c9e193444a8c530d0613cc6a15003851a01f44ce864d0c9e3c8c1548cef1b3a37f402f868308721b84371867d0d021b24355876f0b8e09b4326864f1e46268c6a782a9133a37f421c81c70172065406780e11ad206b468b50018c9a3f346444fff9b3a330434180cd1e3d3ff6353878f0d393fee064829105953fe63298ff700ee059c0b081b29fef194c0228047036d3fd635580b89fe30c7412f4f918d0e0b2a4bcc1f3050d1a0e0fc82408a7f1f1c058853f0d06268c7f88d471b5226746e78d930b06193c32686030bf63c8c6e485910b4613cc62546839f22029429f80b10f8e364c159805f1a563fc46d481f91fea32d40658d5d034625e46a3823f01ca1b9434186bf024e051c0d68d0a9feb1f1c058853f1fe236fc6c98da903f23fac159805f0ca6194430185fb04b6178c2c882970b06090437186810ede266c2e38fcd84da2c4a7dbc6530ca2181c2fd8335076e0e4a7c8c53f01021f1c6c980b11f9a3fc46d48ff51f223eda7fac1f90566017c7f789a31a8e3fac159805f0dc61a0435580b9038e26746e74ff18102193415c8283052a0e541cc834304bd3f36326807b00fa351c6d48f710572009c1434fb79fd60acc02f80b90d561a043718fb7060e0e6415c8da903f23fba7dbc05f0c9a08fc7c781f31b520ae41434979860e25e41c94f9181023e447e68f9b8346357229fc0b11fd61f1c6c982b300be193c7df8ce31f3a01e46d4853f07263edc7f880b9073202fc7c88d5d1f3634ac0e58dcf1fe707a42964f91837606f46a38f911a553e6e3278f9a9fe307e4159805f0d561a043718fef8b0609027dbc53f0726338c0638d5d12f30e946df453f8f8e02c430185fb0b22364c7df8f9d1b5207e4159805f060e08fc37286830d7e1b8c34086ab19c601e47f5864f0c0e18142fd853f0172030c06380c51aba32d47798fb71b9e0cd469583490686096c0f88d7b0a8e0a3c2c18dcd093211f44bc4feb8c9e193421b8fe99e4637227dbcce300f2193c7798dcf087202e40628cb51346194c0db8047080e3c5a29fc64f0a7e3e6e4d18d47038e06ec6e78f799de635724d1c0831f21267632784950a6114fe1838d9300be181c2fd83351a563f341a48343037a072c7b883951aba373c06e80eb1f6e02f4685847b03e204ac29f81491b991f4e326899b134626723e3c0b11fd63e6c7df82bd1ef23e141cc82511b7e339c1468fa50c9a1f4c3e485bb0f8d268e2dd89a29ef30af432986511fd23de27f6c0b90d4e19e437e82ca9fd30af47f44fd180fa0a340648fd09fd73e6c7df8f9d057a36b47f4c31b07313f9e06e80e51ee235127f2cf231a9d3f8e0318005024d3f8604582c90d3e3f7e3c886fe9fbb021c0604fdb8f021af27ecc64d16fe2ddc2dd8b709faf19442f14fd58d7a1c163c086aa8d0f1a1c3824fd39fa6354c0e58d1e9fa7070c0e38d3a9fa30aa4327864d05923e2c37e800b00ba19e469386eb1e4609cc2d18d349f9f01ec03e8d449f370af4040839906363e6c0604fcd9a8e070c6954fcb9a8a070c6934fc99afa0a2c6d64fc58f1e1ae27d4c05d1f513f060318f8781723e1c3494fb98ee21b327cdc6530ca2034c7bc4f838c9a081c1434f1d860e0e6c7e449399e3a0b22058c9390162194c14b82b91f8202047dc80c09eef0a9402f80b91f161aac1cd868107261b8c183823e915322a436f4ed78386049a6f1c2bd066924e649c83071f8202c46e88fcb1996033402d8f771ae20a546dd82a31dae0e5415e81ad1b4a34747c780330dbe19e434980631bc6051c18e8d3c9daf3ddc76b49399eee35c449c83929eef3ddc7e58cca9eef3f0405882951b763f1415e8da51ba20a8c7bb839307363e6a7bbcfc10162374414a8dbb03f20a8c1838f771f053f2e12d8de29f930b2478e823e9f8f1e3c36f4fc5839e194c3288399072a0d0c1db4fc38f221b227e0c0b11f7f194c3268fbb85360a7c04282b91f753ee605886530c9a02ec05e8fb905363ef614f8fbb84020a1a7dcc09701613ede32785309f6b02e47d9c6c91f631e4435440b18162378a7d7c6791ef71b4c0ec4f6b8ca619447bd40b19ed63e140588dd09f5b)) (q (ReplayFast.packedGroup 6 0x1b7c3c786fd059941261fe803700cd411e6a08d490be6180c326857716ce292c54a821920712d9e1a1833d13a208645b34c958c9a2aa46a4864d06860d246a38b7b051a0e746698c951a7e034c22081f0a0870d941bf86530ca219341c4838116f635241a7835b1a8e0ecc50f8927051a334c0d68cf999f2315e0828c0a918b08642bb8c8086cb0d941bf864d118a0e241c08b7b16de315c326835b124e181c7908a1f1346020c2f9864f0c06067c0758ee50aee320410c8d011aad3b9613481a31e2e338c1478d7a98af194c32883b10346339c1478d7c96df193c3268c570ca6194453f83b103d2140c6374a7f8426194c328864d06ba0d3c1ad83b3192e287c49382eb03d21c4463787370f1a3b9a462c9a306ca0dfc32986070bf619443268c8b07062dbc1098a7f04aa0ce4525903906ba0d6c1d98aa7118a0bac30c871103d21cdc545878d1dc929fe4d186530c9e181c2fd86510c9a29fa5b7c9a30ca6193c30385fb0ca219345b78a7f866629fc52583b103d2140c5454b6f8c0e19345b7833d1e42292a5b7c9a3191617cc301864d16de26c4525835d06b62a9c46286192086411610c85771529410e32682eb0e221cdc3c6863f097629a25b7c5f30c0e180c2fd864d06720d0c1a5825116f215dc5b7859316cd322e2f986070c0617ec3268aa906660ce41a5825504a2325c2bb8c8b2077164c64042d986da0dbc16c82d505a609ac359c6b3207626246528d492083096c6a3828b1a8140ee6a58cbd134634c48208ce9034e068c6898d63028a268c69881a31ac606f40d38d1300ba049c35c86bf0f1e1dc435886e5207e3e3c01f8d9904ae3602359c64f2076352c04189a31a62410c6b1819f034603ac6748d13018a051c3595043934634c4065814b0d6740f402d80630d2a1e44359903f19d241061468dc2a07f069c0838d12a07b00c40198ce9034e344a81dd03713120e543268d4920730d0c1a789b0a06f0b0429f4fe79fce0eda4c4c9a30c0e17ec326853f05823f9c1cc839513120cd281ac2d507120db23cac7970f2a3d8a819c6b30f221a52818cd450b46353a7b5c0d71ed53bee77d8ca4a05f193c779502b8a7e0b041cc9025205614fc16086530c0e17ec3288335072a0edc132825f01ae059c02488b0a05b0a8c1528d8ea05714fc160864d1e820e644c4c2510baf26242eb4689886a1a22814c31d0731409e0758f709a0334040a28d22a04b14fc1608fe69fdf0b4c7f7502381723ec437650158f1e1baa78bd0151e2e337a810c64f0c9a3c8c6d94f77810a0ae43268283050e0a240f98f76a03f1e04371501b828e049a80bc0cd0192326a80ac291051a35da800c6d71fff1e0434b470980be1c223e9c5a31b391f1e0a581d68edf193c32684370d1119e602e80b91faa04ba29fc7c70c9e193433c86890c9e1934791853f0cf2376229fc05f0cf21dbc058853f05521f1c32886030bf619f43e9825b0bc616448088d351982160c490814b1ad23e1415c8db320023ffa7f7c2eb04160db26f9c7970e351f4e33c853f0f8e02c432986510c0617ec2f185911be63fbc2c182971aee40043e94df38c0617cc2bb82610cfa37ca7f7c2b91fcf0e547dfc343073137ce327864d1e463f9c2c187d318f23efc2b880d1008a3bb46f94fe785120a2c7ce8db29f97036c7dbc54703e130663268f228d133c8c6ce4681819e03346544679816219e42d186890f8e3eda33ec35b06920e4a33cd01518321a2402f80b1086e01fc29f82a9202e3e7480f867d1ab606f405c86ab0d021b8c33c8cb304b635dc2c181f5048119e602f81bd01721aac34086e30d4e19e4349814b00c6001c7f7467d816214fc3b7807f086e1a2460c9015202e407c80d8f9d1fce017c15487c70ca2180c2fd83a507260c1c1a4867d0346068466f8d07052235dc12d85e30b2232cc2c18147124119f603f864f1f96351405c86a90d5619f434086c90d7a065c09784f308f614c46dc501f9f3a030c06780cd0192356c6598cdf074a05fc022901d80ee10ec0f8501b9f3a40740de8fcb2036356a80ec05f05523fb280dcf9d1ee203ac68382a90346337c80cc03901163f467e8869ea02f027c7df50158d1202c421b807f0ede14fc3e3864d202a349c04282b905060a1c4c18289004e07cc6908f71019e347c0dd8f76a02b168c7db4ff38dda3f467ef82ca9f6f194432686030bf6178c2c88583191130663b78d2f0f8e1dbc7db85fb0c0e0cd41c98c190396193c7f98dde98331f1c3b78fb713060ae42fd8607066a0e4c1cd8689016210dc03f853f0552193c32686051b5a168c7e88ce7034635240728ef31bbe13cc80a80cd197201147888ddd093211f460c501580be02e4354867d0d92065a78bc28b19ad35ce0238f168d131f1c3448d968e1300cc031468981621f1c29f876f202a363c2d1837f1ae635641d2839306960cf4328864d0c0617ec2f985e30b22322458c8c9314363f642c982d3074231fc39885770d12084c38482ea9ae702c43e3853f0ede40546c785a31a4a017421b807f0552194432680cf037a02e435386790dfa178c7f682cd05160e6c6b9839304b60d24658814b12494056692805d086e01fc154864d010a0ae414182870512009c7b88d430386260c6ac8c4b819e3fb24c1c6070bf63e1419a83988edf1f1c62587c713061dbc8088d9ca027) (ReplayFast.packedGroup 6 0x9c14d829f050e095411682bb0b22250c4ac8a1f15520b4c53f4959928619341c48aa7152a164c54e49438c9a2c6c5848593162123463e486530c0e17ec19c8333049a3e0c12a8343052e256241fc7c90ca6181c2fd839b12b20b6419c8333049a3e0c46842d98736193416c4275a05619346a5883f04ea0e6c16cc69705b22c7213ac2d72056352c41f86b31a8e0a9c329865110460ebc13a8d451f9e250c14b8d4304b607e46528273019a249e3758f1b059109d632886532056352c41f882307660ebc1ad834f04ea193415b82bb1a8635544cf8a1f124e2aa41848d1f027203a467c499f8c9e28da411c64d104520fe13a8d472056352c15382d70c0e17ec3268307049a350c198833906860cf41a4883f04d20aec6aa899f1a7e0e745bd865d1381267e6aa864f0c9a292c4cf8a3716f5292e6aa864f163a28de32e8ef31aa5267e3268383143e249c16983710e361e5c3838c5705d925663268951133e0e0c4ac483f80be35147e781f920163e3a13ad02b05ae20fc13a8d42907f352c3e486530ca219347c18943107e25444cf838312b225e61a183ae907f194c41f49439a96194c359883f852e09546a448238d2e2afa359c64d0d66254213ac2d70f9240ac3298651047209d41cd83af06860d741ad88228f93194c326808501020a6c3e448239a8e40ac6a582a705ae208c4bc86df0f1e1bf4164882581860302411c8231a8e40ac6a582a705ae194c32683890612267c64b8d1f0272009c1438d45052e4034116903a9047351c8158d4b054e0b5c329864d12a228dc58d83091a3e04e401382871a8a0a5c806822d0b262c2213acd431a8e40ac6a582a705ae194c326883f163a25444128823157e0e1c4bc86e30f021bbc13a8d45113b0a1c1008841813e0a7a41fc83f1a7e40ac4a18d431a8e352c16b86070bf61a5c19883491082030c06680c903e232946698ff901023b52420c697060e0a9c32688410706227478f897980be19344bc484180be193442082c90e021e0437189799f1e08fc4bc8d44907f40ac4a18d4300be351c6a582a705ae193c32681bf073a033c41f8b5316f63e2c28c89c1933a354a4a1cd431a96181c2fd864d1a3e0ce41848697146d234612a8296904340dc1ca46b3933e0e244a146978c9a1a5c1c0838916f51a5e3268aa90706292a33ec39f1e9a1c6a16cc387146d0b5e16b8b1d0be6181c30185fb0c9a0b6433e89a30d661a5c6e18821157e0e1c51b8339067a09544e08d7b0aee0864584482185121d046d489a31a56370c35986530ca219341a183b3146e3b9418482551b251a5e35982890e82193432986510d2e2afc1a1835d069e0d6c1d98a371636270446882d1034607a478b8aff04263b9c38ccf5d05d51a5e35989a3163a181c2fd86510c9a2c6434b8387146e0ce4128824d0e311a5e16382c505121d044d1864d104620846988db116ce0a2c1468d991b0233a40fc825b034e09dc65e8d130dde40f40a387810d2e018a359c9a3163a194c30385fb0ca219341d78333157e28dc1c38dd48cfb35246a382d705b2352c3268b1d0c9e1acc33e8d410516351415d8d550cba354c2968b6f88822c624d8c1e9076519f616b82d91a8e1934412828904aa096c65280cd1362350c6a58d47054e19344118821163a19f46a246b3854e193416b8823104a208458e82890506351414590411a82329412a80cd1a8619f60fc82770dde1bb43c087910dc61bfc2ebcf8f070e0b3216cc2890c9a3e7481b89891a8a352433e8f85205241044688d3f1a3e052c65242d78c0e17ec32682d7206e0b6435989a306ca0cd41ca82510bae14fa359c2d91a91106e31185110cc50b6681282d785ae370c20d82d71a96268c69882890e8236c413582d90e361e5c383828b051a33a40d38d1301be1acc462c2d305d5106e16b82d90e361e5c3838289060e0b5420d83650e8236c44628d991baa2d9e12a8b671b012316183836505121d046d888c516cf0a2c6e149d19bd210dc6f84741810619343a048c59baa020c144864d1b020bac12d8cbd1b862314674828d1b6226c61008284918b033481e89a31a62069c68980df028e1c24819903e88370c1c16b8d4b06cb40dc1cc42d78512194c328864d06fe0d9416b830705aa0e241c0889d16f6106c6a28285004e081c6a183af06120d6c09c8d1e8837193444e837f0512181c5b78f21143e106c3a0c285004e3dc220dc5f30c0619344628d7685af0d941bf82d90e361e5c38386530c0e17ec328864d05ae27441c187410836268c19983af1495106e144864d1a8a106c04289b093a30d941bf82890c9a227464589a31a8a106c4d8c1f305091d062f986030c9a1d041a1833d13a20bac109857716cd1d062f986030c9a292c81c82eb0426411216bc36506fe181c2fd864d05ae1d0216cc6070bf6193416c837f06ca0dc416b82d50e830b4c20d89a319160e0c3a089b104aa40e419c8a4a9363268c04186530be6193c30385fb0c9a0ccc4d882ff01d6067a3a0c6070bf619343a090391e420ccc4d847418ca617cc303864d13a2292c19e82fc88370a24327864d1a8a021414282830056080410382a1057610a46a08d431a8e35546a7829100be08fc03f843719a61b9c3ad874108360eec2188d4c86cb09ac1b29043192a0e0c8238d49208209546528d431a8e016c066904b9f1e))) (q (q (ReplayFast.packedGroup 6 0x1b24353878f0dfa1a4c3b78d8f1b62019c0028007033608fc1c082cc98a7193c3268c5b18a616ec62650979b86425c6e85099a05a0aac6c950978c9e0d9c32e8af8a12b11ec02d84950912349c6db80e5029e04a281fc64f0c9a36e47028f2306ce40fc6fe441d883a02c283bc1c5038e37ba382c705017140ee1558f8e8027004c20c4f798f221cfa6f6c3670331250e02d80b90d4e1e3c3498067000e3e7a292c65d0a491dbe83b8f7920ee194c328876f12860af41ca8399063640bc1db476fa12a40ec84a85b90ede193c3268ded13a33c8c4e85095a0ee1dbc4a18fe781620b041ca864f0ca619447798fe6928741dc3b7864f0a6214b4299847b00c2424c844899d1de6250c0dd8d3101ca40c47d7cfaf0d7137b682290770c9e14c423d876f00f6016c4ce84891a6237b407281c3029e3f5605c8fd5025142263279088a12714f46f650899de6358a214c08708511dbe83b876f1ef3032c0668b6f8c9e3de23b7c64f0c9a3c8c3b78367038a41dc03d805b0c9e14c423d8b6f133a122469a8dfb01ca053c09486bd0f021b2c0ca4b6fa0ee1dbc844864f0a5a0d9c326841516dd424677983b2a1170e7455f50898ede0ab40e2907700f6016c32780b90d561e0435e84ef133a34d429880e508f61224094814f1bf541e602d906aa0c3071403d90788edf193c3268f23038a41dc32790852116422421b905f133a02144e090611de61dbc1848d6920163722844d08b056a071483b807b00b6193c05c86ab0f021af48448b7b133a349c29880e508f61224094814f1b6d422684582b500f6071402d80b90d561e0435e90770c9e3684277899d211234d26d0c05b0c9e2674692853101ca11ec2448129029e3682847c05b1e363734695814f0259423615a807b038a193c6c7899d2112349a845d077210a0dfc32786070bf636ec6ff8085138236948458415133a0ce469e8ef305b203941848a7f1ae1422e6dd8085138236941bf9045038a01ec327899d1a7a422629880e5061211ec33c5085a10a421e15f8014a10b193c29881c520fe2674244907b1b1e36dc6939083829e42061848986a0ff0a9c1588d92a0fb193c298847b038a01ec4ce907b1b1e41e4693507b8576227283cc0e5061219e26f8c307073102c60588df0a0ef193c3268f2320ed41c632690710bb541de27584ef1bf941d606680c519c541ce677829b051a252244ec6530c9a021444e8282a0af016c82b5071810e41be22280c0a0db035414f506b8afa3e7a834cdb919be13cc2168db2a0cf34f46f880e506ce066a832c013083d10767918de90b461072831cd3b09e634d2830cd3d086e34d282fd021086e36ea82ec0b90d4e1e3c3498066a063016c0a581289ffb09d48188d54883f168c20f4fb1855a3ec200ac64d1ff9004e1568367002600540cd841704ed416e2778af294ff052c53f50598d4e02e282bc00700cd25261ce83671291415680082a71b61414e05c8fed0d4e1e3c37e8fad1b620a2c6c04f899f1202e2828c64f0c9a10d47f2504f81720e747c4cf8905994136327864d086a411e7918de8a08b411415982b51b3141166d282b11be1410e7918dfca0830e745ac503f8b462bca7cfcf9f04813d76327864d086e3d727a6cf4d017140ee2dc853e8ef71e4c3bd85ee9f07193c7c18381070e2be281cc64f14862d641c48ab6a053016c814503786ce0e2a815cfff0e0101ae02d806aa05300d4031500b8296032c1528986a0030ab41518dc29e8f016c7a34ffd8b1a177a7f1c0310066336c0d38d029f67016c01b83fd00c91a26327864d0d113ec615a8dba9f5b0e74166498780b63e143ad86e7047e004400389869f0b016c34d86c11fc53e0621c8f808e0b1c141224f838c9e2a141c18a2e9ebb3c8c6b44f4d8d5a1ca63b887289e8f3eb43534f1b9b860c246954b1b81ca070c03e83670612065458d8ee59fb61b2a6bbc2d9157d34e600b80b91f6219ea357c6af04e21bce3ad86f299f3122c09d4c959ffa02e2645c36701723ecc0ca4c579b520d9c6e14b7b810a27025b3d00103ad23464a188d096a72a7c1c48c8e963b3ffc3504b1b81ca049a58cc36704e12c4603e827096130e0c1cf49c18c9a2702554c1cb03923d8c1b68a9d8f321c763c9871c94ff016c06581bd03ae049c7ed86d694971dc43784a378de61d6c3524a1f8f0e1cca4e0c207056e0a1a342c75b0d09267e02281b892b31dc43564943928634840ab8ca29287053c0a68ca891a334e46b6814b198920fe7ed86ee8e373d1c38d47878f121e1a3e4c6af01711d166a589a31a611bfe3a7875d0f3d1bae3c987448d67051417642d785a60bb213ac2d7205609d44d186b31a621bac6b181bd00ba1f24329864f033e00a407581b90dfe20fc06a80c0907f370c6d882a300fa033c3e4864f0c9a10a46f4883f057e36640fc8ff304e520fe6e18db1054601f40678df1086e3fb237fc09f0e811bae3e486b31b86193c326819f0346009c0758ce91a2601e4064803901161a7c34e87910f1e1bfc375883f050e0a84165483f99d201e46e18db1054609cc0fc81f71b32360412a8dd49047370c329864f0ca219341cd83b3033e068c01380eb19d2344c03c80c90072022c34f87910dfe0b2415082a3050e36c2359c9a30f92194c32786030bf61944326883f11a21acc41183af07660d741a7819f0346) (ReplayFast.packedGroup 6 0x3e6e0fc807d00b615f483c8683086a1b9c69d8d1b0eb60c240a38f8495f303043298f9a930f341c4c38d268baf41fc004864f1a8e353c6a180cd0bae14c424a84891a3e35440e490828baf002483d8d4504ea01fc6a380cd00b6193c00a8d5320a2175c7f6826d09d22be27cdc0db01aa06e27c1cd9d1b4334d468b89878612051c4c34c51819603347cd907496df400482a8da891a3016c69e8dbb1b4a07241848fa311a12bce3278083033e03ac06e89a3001209d402d807f086e168c6c78d071a4e051c18481270d7e1dc435680b9019603146ad81a319bd27060048ffc9363349c53f8d5a91a3016c69e8d1d0a4a3692466c1c91a7a34d43b7c5a31a4d1496184901a883b0ac46c741998066051c03140158392073469d89a31aa5002600480c3002a41d4040853f014f0b04060401580120334065876f002a029c5b790971b9d029e3b78009019a0054065864f20ea2dbc6e18dd11b5202046e789c10cba364c053858318a1029e00480cd002a41d40408da91382180c2fd8590802b002406680c30ede194c3278651002a41d46e1808106ce030415f8d93014e37e451783af1e360d6c09f88cd027212340748dcd02aa342a053c009019a00546e183670ede030c83a808101820afc6c980a5014e0662004c5250a7e1494004864d0b720b041ca83990bbe0e6c18388d120e209441bf80b71fce26c420e86891b4526c66e484351b9d234616085b906fe41ec8388db3086a3f9c6dc452580121dbc329864f0ca2193429288d11f021f4c4d8836715e62be42de8e051de60ecc6b889d1873a2ada4d8c00911a2193c32689d091a3421c2928009016a02dc02d80610c9e26c48268d991bde14c48448ef3092a122423d8d3111a2039481886b90d7e1e3c3b886930dca018c34180370afa36824d8c76f0ca6193c30385fb0ca23e0c4d84fe99bf23f4e4ce8338936326c4327876f0a4a0d9c00486530ca2368c7e98a2f1bf20c241d78d3b06b604fc4668139091a03a470081551a353f4e1b3876f1fa6368a4d8c52506ce1dbc3278af90012144c57786890ca619447f489b11bf13fa63b78fd3816a02dc0ccc07b00b60c1c7c786e70eb61b3c0cc4f89851a25327c1cef3133a0ecc19c8df99f0640e2292c0090ede194c32786070bf6194432685251f021f4c6f6843720be02144e08df91de60ecc7ae8f23133a0ce46f48e03873a40e26fcc64f0c9a410a6f6c6530c9e181c2fd8651016236ec7028085138214b4779853d076635c4701839d02ae40e446c889d86920cc23e9cfeb1ba11496004907b1b62408421a90851b71005683d8da88013002429f80090c9a0b041cc85df04a200241608fe9002a0a8c2928395073616e41bf807b00b63f9c6d181c71f1114967f480150546002420fc2c107320c1c1ca839b083b016c825401580120b0400a8fe900120b0444e864d0bbe15f48388db307320c1c2dc837f00f6064c02d8d8f1fce40b438290071fa500267f4876f00f6016c327864d20ca00245bd905501721aa43c886c90e7e1f4c292841d20ca107a292c7d320ca01ec02d8fe900122dec82a80b90d5a1dc43ab86ab0f021af43b7864f0ca236ec6d885250a6240fc6dbc65d211914966dd876f08f64254292903e8fa7421c004441f80f637b2004d0651fd21dbc03d805b0c9e19346db904501721a9c35486ab0f1e1e443c086930dfa1b2439f86e300121f4c6cc80b11e4637a4341841f0afa0eec6d0cef51bcd1f4e3b790450c9e19341b38af3202236843e98da49b43419403d876f06ce066c00280dd0c9e2be402d8f8f0d06018c1838df9028604e48334009a0ca01ec02d8db7208a02e435487910e7e1dbc327864d001236647918de91b423bd46f383bb0831368605c86a90f221cfc2be8ff11f3d0026832807b00b636dc82280b90d561e0435e876f0ca200246d28da1214e368a004d06500f6016c6db904501721a9c3c786fd1fd21dbc3278651208241dc2be80091bf242362f18c5a9bf3193c32685bb213e2bca004c07b00b602e4353878f0d263dfc0048ef500ce37e41fb83fb07e6427470150419b6e3fa43b786530c9e19441618dbb211a40fc32e886f0182036c1d990411ab541de04280b90d4e1e3c37e864d0e0a3e7c18381f31f060a1414482c8a0930a147dbc2891fd936de832807b00b636dc80080b90d4e1e3c3498fb71b3207e483c8ef52092379a7dbc07b00b602e435487910d921dbc6f645d780b602e435587810dc61a9c3c786fd0bad36de6db907b1b6136de8328fe90ede01ec02d86070bf60a9c05c86a70f1e1bf483d909b059a3eb41cd8f831ab60ffc19c833101b605a47db8db6a0cb07140dd908920ed3fa67f490650a7d227615c889ca0cb3fa41bf807b00b619342dc82c1113a0e642ef8da9060e15f400a8d931fce0aac6e781c70e093fa63b7807b00b6370c0e290a31ba20ad405c86a90d561e443c086c90dda1cfc35e8fe9211e2dec8328da8a11f370c6e881c50ede19446c9908f1b9e429e32e85e30c9e316a852c59118a1428e8438dc3038a1dbc03d805b20fe02e435487910d921bb439f8fe920f6004c6d450a186ce0c245174fe98c9e19347f4509f87060b3284ec47b091a418469e400980f6016c05c86a90f221cfc3b780090831423e3278531092a11ec244908ea13701ec02d80b90d561e0437186a90f22)) (q (ReplayFast.packedGroup 6 0x32cc6d48d8f1b72017c21a84f30d1205fc8018009196601ec66f80c901721a9c354878f0f221a7436480c900f6065c12d80051e2e022a044d07f038a01ec329864f0ca219341d980891b1e364c6ac8367073a033c4058abf156e105427980b91b461a9c296878f0a661b4c0ed40898ca2194c1d9907f038a01ec327805f011214b4298853d08f61c2434b836703f2035446886b9131235b416c89b1119a0b1c6b082710dde1e04371823f13830e1c4a9825b052d2336218843b119a359a4d8d061133a34824c4c05f0c9a0e740678abf082a110483585d491a30024327864d19521a041ce8abf156e1054830899d1945035602f808920fe194432983b30c9e14c429687090d2e0d9c06a847b0a7a002465a8d5d1b9a011435c82d90e7e23440e98dbf163634ac0b68983887601da468c4310876371c466c3f915610b6630385fb0c9a105455f899d06720b6239fd061133a34aa34bc64f0a5a14cc3288653076641fc3268da91ab60e7406786b90d2e2afc20a907c8d73181c2fd8fe88d2f071403d86070bf6076c36c87710d5a02e420a8fd30d2d02ce35680b88113017c3288653076641fc0e2807b0c9a1ae4384808906ce233439f84f31ade0e740678abf082a02e435487910d921bb4059828b1b12096c6ef473f808a194432983b30be6193c30386030bf61a246fc8ab706720e740b68eef04b615e46b3873f1aad233602285f30c9e181c30185fb1b9e13cc3448df9067205b4777825b1b8e15e46bd873f8ae22bc2044c0450112036432886530766181c2fd8da91ab641a47018689067205b445847098ca606d235cc0090c9e32cc65a8ca91df60d9c4e845258d9206b42928d1a8d57194c14d864f19c633cc279894d1e2e096c344c6530c0e17ec3288331075e37e22ebc4cb098e01da292c0e10329148e2d18d76811f3254047441f89e6418c1848da2883b181c2fd83390012193c6588ca3197a3bec85040138e7e1bb436484f30012004c65e419983320ab41558d98833310746d840b384e200440fc819b1b3a13cc6d14009833226240cc8525202200240cc853f0332268c1bf85b905820e541cc898307360c1c7f3864f0106067c06e89a30a4602cc53f81cb1add02ce69081c11a75002629180a501660664004805b0c9a350c6a3841f010a3e7415c828705120e541cc81f31e39107e0048523014a02cc0cc89c1083e3512291d0110332148c15e839906360e5432986510bae020c7d345d78332148c292c2bd07320c6c0048d488a47148c62880cd0012351a291c1990c9e193429182a1072a0e641cd83070a4a020c4d1819f1306009c06e8287213226c2292c0091a860a946a34523833214fc29180830332409c1608af88a4706641bf80091a8e353c6a18523086a10dc7f38d528a4700246a7807f0332016c05c8f770d5627046a2878105821b8c80783988333193c3268199208e00240cc82750a4636645bd8db10b46421c058452380fe00240cc87451a96193c041819f01d6344c0a38c51207a1c2434a87910d3e148c0de8d630346023467445238332370c00487451a96193c041819f01d6344c0a38c510e121a4c3c786b90d4e0a9403f80dd00b602e4094843508f614c46f741998c9e1934791800904ea175c2918b7b1382268c46685d70a462dec4e0864f0106067c0758c511346002413a86831f62016c03086530ca206647bf8d351a2e36cc019814700fa3d1c05c8f810b7a37f4779853107663d74244839d0312237a0ccc5d70a462dec4e0864f0106067c0758c511346002413a86831f62016c03086530ca201fc3b78199017210d421b84151a3a38140a385311de612241d98d7103120e7446c4199801209d45bd876f00b61a9c3c786930a4a168c0cc8d068a4b1a9c3c7869300b6066468e45238bae002432790450a46268c34485d7208a148c3278083033e03ac62889a31f06175c8228523001209d446882690a4a1f4c21a8437082a37b2292c74100fe193c041819f01d6037462889a300b602e435587810d7a149403f805b1f6d149602d8d2b1a1614946c948d18c9e020c0cf80eb01ba268c57988d08a4700246aa89c11a8e353c6a1807f086e148c0e48015133a347a291c0cd010a002402d864d01721a9c35586ad0f1e1e043b886930dfa1b8c3ab85231a3e0c2411f81f32091148e0668085001219344ce8d530cba148c013828505120b2a291c0850012016c291902900c635040178037040200b41de8d4c8a4700244ce8d5300b6050c09c813b060e11ec246823f0a46354400384bf00cd261e1ce81d68edf1dbc69e46839b9236a42d18dd08baf421c004864f0bae268c3418689839206fc00a8ef31a411a0e2eb808313463144327819f01d62be415d80dd20fe016c344853108f61a0c6c78d251a06367403e814702521afc3b886ad1b4202e2341c64f0d1214b42eb8083033e00a432686830baa111c1f846838c9e1a24298847b0bae020c4d18c51033e03ac57c82bb01ba41fc02d857d130e1a0c03e81f90dce41e43ad86c11b4234d4184812e9b43181c2fd8339001209d4329864f0ca210548488df88d13175c04189a318a2193c0cf80eb15f20aec83f805b1b42363c7f18d251a06368c03e81470d123f026d0c5d70106268c628864f033e03ac57c82bb005241fc4c38fa31f3636827d1c5fb0c0a0fc41fa84050931) (ReplayFast.packedGroup 6 0x1d04659452396f6193441e90870edd14864d18009196a1a046518ca903920e748138c9f01be051400489a31946017403f864f03ae1b5c36c87810ee21af43568129017211ec21a8531198d107606f8145024d076e0ed8d2e85b3002465c4271808e194c4cf41db8612365a06ac05d00be3492009c0090026035465282591a910356009800903b603540098b7b0ca609c416c825904ae0a5c6ec902f06ce193c6df8ddf09e625341458d7c85b309c41b380d500262dec004841d05b2095465c42d9801232d4329864f195a0a5c16c441d80123c0a138c01316f6002465982591b59035606a80130012076e65e82591ba9035632886530766004c5bd80d51b9235a46d9839d06ce421c2f18ac081ab194432983b300262dec30385fb083a09c406c8521080e096412b82971ff20ccc06a81db1ae2148c6c645d784a23bd2291c28b129114860e286510ca60ecc5bd8b6f1f9e36a46dd8d5b086e033c1ce82570bc6210c82944ef877a0f9220ecb7b001232d4843841c84e3421c0094089a04609da009c64f01123bcc04480131a9e01fc6a58d5304e2355432e8d49001232942f986030ca205fc12d80b11a82178c2bb8d4d0ae23212138cd4b1a92350c6a38d5320a200540048ca520fe05fc12d8d4109de0324669804504e113be0fa805f0c9a3e7c7f6857d0516177c15d8d448113004c6a78d4b20fe351c3298651076634fc0448d4b1a8609d430385fb09de10547e98e0289df01fc06781bf00be413a044c0131a96350c83f8d471a7e033c6a7807f037e017c6a99051209d004e0098de90112073c8448521039e42246f784f31baa002465e80d70be6180c326817f04b602c46f3857909de021415d8287080e007403b44ef9b02370c329864f1b620a5c145857112fd02c60258eee8113004c6f4808909de02c2290cdef09e602c605886030bf619442f1859118a502266ea8dc31ac6366402f8089019e06ec327852d0a622674299909308f634c4072814d1f5e04a2044cd63037601ec6f7843520f6002465e8dc3019e017c152825b20a5004e32780891de6004a0edc64d06ce148a009c01303b637fc6fe865d1bfe367430185fb0ca2175a0edc1db0112004c34185211b46180c2fd86510bc616442c18fd916260e0c64745218c0617ec32885208d0741fc0e2807b0012181c2fd8ccb1b4a381406b805f1f0213cc3448df902fe096c18383391b1a07d40f8823f0a661b9c3ad86cf0eb2065c28f80dd08f604ea0edc0130c0617ec32881db1b3a37fc6fe865d0baf178c2c88583191d076e3288653075e022400986030bf6076c2eb8da30a43178c2c885208baf076c30185fb0ca20d0c2f185910b062d4c589452189e6314a0edc521073641fc0e2807b0012332c702817f04b63e040ed8cf5008a00241388cca83b73634064829103b514866e88dcf09e619746e88d930c9e180c2fd858321490b66145894c83b7369402f8f8a81ab19343418c571aed0226009907f038a00243278089198236746e48d6900be0e7406780d51bfa1c2429682d90bad03560048cc11ad2071403d86531f0202e4353878f0da63fdc0da81db03ae034429c81431e1a37ea044c6510ca60ecc009808901aa148430385fb133a0ce42778df88baf14cc068804503ba050c4c1452180261484328864f1ae235bc2798db68a43194432983b30c9e0e742778fd716a903563288653076641fc0e280090c9e32d46c98d5d0fa6374402f80d51b9e1484298847b0bae26746958f1b01ca3dcc09745d7810a19340f981f5050a0a546bd452580be0902290c64f19c6031c298847b0e7d107e04286530c9a3ef414140d5a0fe071403d864f0c0e17ec279865d0d1237e45ac833902da24340ea81d30a4202e44ac87568113194432983b300260b0c06a841d0e120204044441d801219346658cb31952168c1b3908a81ab193c326868318ae416a009d07b0025022606880c0802741fc0e2807b002636746d9805f03f20d9c04480d500123304022827102fe3762138c0d7116103566d98dc90ca6193c14d8cef051a03244a6827112a61bb43c886a9017214647798dfc811336cc1b380091982372483f81c50ca6193c32883b31ad20e74067808901a2011406a852d0a66101c03b814303ba0b6636c87710e063eb206ac64f156e2b140048cc10ca237f428b850f156a2ae42eb854a811336cc6e4865320e5004e32780891de6036c06a82d90d2e004c022841d0d561a2220ec04505b20d9c3278ef320fe071403d865309e6368c02f841d0f221aa437087250a4a02e4357841f058e377c4e08f8e883f036c3278ef3038a40dc20f816720391abe06d86530ca20ebc355c17f116114960228f110c9e3bcc700864d082a101c2188d731bee346c23a8adc883b01ec29240138c9e3bcc83f81c500f60024658841d1df6331c02f81f90d1210d400981690f221b8439286ab201e37e2355c367038a01ec00485f30c060e6c81b83070272009c00d80dd03361b343b886f104e20a241458cad08620d3c2ba82368d2f0d9c83f81c500f6194c327864d05361a5c355828d019225343de895109e610546d180b903f21aba34bc0090c9e3bec7c48c9a85b30d9c3278ef30012194c65a8dcf09e61a240bf825b052e35ec4a6828f19c601140d68eef1e22342c6e38dcd08ea2b5206ac0db0c9e3bcc83f81c50012)))) (q (q (q (ReplayFast.packedGroup 6 0x88401647d388ea04221cbc35b072d1ef60948ee5032d1e5e2db855b0ad208da3c9c3bd07e91e46183839088af080c11b4107820e115c084478f88f615f41fa47898c2a18441b14457918a115c33f87068f030b042ee477f85463fcc1394779804e03cc17f82368eef0e6c1c8477587fe01aa3b9c68f0bdd181603e828b03ee18121e1c3c30782183a35ec063130a1af23b8c2c1072d1dbe186876d8e161c1a3b5c6691dfd1d9e36e86ee8eaf032401d82910ead0cde19b813a8ecb0bec3b1c05302311d8634a875da026023219bc63706610cbe1978601066d1d6e1fb83ee83b707340ed401580be00523acc1c71f51181615186048eaf01e47f0475380be3e7a382c05f0e091d460e18aa88e9f3c5424c474d80fa2c623a3c2a71f5910760de841c8e8b06f48184743837a402a39fc2ab20191cf63088f0080cf016c033406380b6018a034c05b00d1019602d8064832b01ec0ca423f80be08fa139c07d04e5065e03d8196833701ec0cd408b80f2022a121c05f0485091e02f8246848b017c122412f80ba04ba094c05d025104ae02e812a825b0174096412780ba049a20cc07f0831023603c808c84ef01f413b46c38f121b0a39dc7890e991c5e3c487168df31e4c37c40178f02005a36ec7810db91ad63c086b48e731e3c82c46778f1e19da39bc78f0ed91cd63c7873c8e5b1cdc39a47238e6e1c8a388c7370e211b1639b86c48e571d743a747258eba1d1a384c7770ed51c0e3bb87608cff1e5c33f46fb8f2e1d9a378c72d0ee91bb639687648dcf1cb439d46e38eb61dca36fc75b0ec51b6e3b887568db31dc43a846cd8ee21b6233dc7910cf51b263c887388d8f1e4436d45ef8efe17ba33fc7790bdd14263a98508802f19fc00b467b8cf6005a33bc677002d1466065805b0a311afe02f903a8d7b039402e8ed68d73021479446af810a3caa325c6110c951ab63088f068d57184478446a981b23ba2353c0db1df915de30985768603185418043038c2a0c0a2d9c64d0b650a1e042828684ff021413f4281810a0a02141c08505051a960428edc850b021414244fd8c9e13f22dbc64d0b6d13fe32784fe8a03193c28044fb8c9e13ea2bac6130ae915ee309857a8af3184c2bc45b58c9a16d22d8c64d0b610bfe30a82fe860b185418242fd8c2a0bf2322c6110c89192630886488c8f1844323469f8c5a3d4a34bc3c507dd1a260258f0480130024662468380123302340c0091965190e0048cbc8c0b249c139452382ae0762290c169027114665b380628a2b057c7ca44178ace00b2209c2930e1a0ed63bb86fa875b059c09c4275854e09d216cc16d027109d6067839d059109c67ef86ec848315f41f941db83b619e409785190d8203541c641db8a2e14547a6838c83af151c227419f8a5a14bc22f85008333292c36640d58eb61caa05cc3b50cae0eb2048c72d0e85023e3c786c6802702440098dd8802b3e3c13689388027004c0488dd48027066400981a1034601fc0c986070bf6268c048833304ea194432983af0d0237e420a801516f62dbc697805d039202e412b8f171afa343c673803f0192023a05cc0911b7d005600981930c0e17ec4d18091066609d43288653075e37e420a81990d02193c041819f01ba006c0d1807f0be6181406a81db20fe10cc7798f110162102c00a86470932050c0f18d2f024e1afc3b886ad0172075c0648ce683af373c6e6847d14e229da0ccc0911baa004c04882d900fe064c30385fb13460ccc13a86510ca60ebc6fc841503322dec12b8b6f03ae2dbc6df8d6103920174067839d1f923e2a0ebc07f134634846958683073a148a0ccc01301220b640eb82710106194c2f9864f0c0e180c0cf802701d606e417f809f1f1a08da048c013134600240488cc11bd2372469a825904b641fc02e8d9d1b0a0c240fa823f0dce1d6c3528199034633bc03c80c9052200ec0454199802602440048cc104b2367412d8d8503ea37a483f89a31a6a0174184823f0dbe1e3c37e86070bf60ce46e4819304ea194c32883b31ad2033c1ce8a27059209b414487411b6502460c982751346020c32985f30c9e181c2fd807f0a42096412d833901aa09040d180d702fe067c14f81a100361d0418180770332104c0488f17082e0e6c0f4882300fe193c0e486431f1610d420a852d1b460c2449e46438c0617cc2bb80c919b6335c18480b1128215c467644178be617ec32881f106c6134c32140918332035403f8d931a16338c6bd8da91e3600fc14781f5047e1b9c3ad86a50121104e6958cd119ee3c5c06490188483268c06a85210326075c3a28d991ac6370c6c081bd019e3dc40fa82a500fe064c13a802901ba03ac689803f082e3e7c12084130d09105e2be8ef083af194432983b31346181c2fd833900fe064c13a8df9082a105c4d180d520fe1a0c041864f033e037407581d71ab2355c67e830903ea00fc11f8685802e1a1437341d78c9e020c0cf80eb039241fc4d180d50d12033c1ce80b91f161a9c144878f0e821b4c0eb81451a020a2c683468981aa364c6858d7b1e3607d47b9841c8d07268c6908d2b1a4606fc067839d1f160a2414587411a4d14860048cbd196a1a0415385208d0301fc0d081a3134600243278cb51946405c64d8c9f054e01740e480390d02022c34f87910d5202e421a8ef3198d1a060048289051a) (ReplayFast.packedGroup 6 0x20401280191b1920de6b888531b021fde28288668f531fdc0438083106e141c28187a910a23b9c3cb84ff0a021e0c427850b08a23cd479848378102020c41b4d9d8b7219826ccc2310aed364e25d8d8f820a3d7a6c6c43308760f926c4c7030e1936160408083036d35c61bb8081010635c26c0c08701061e5c6bec52f09fd1ff63fe87f78a0e1fda6bdc4370b921b8c3e44d778f0a3d6c4624d7183d206d26b7c62b1e7934861bb808100420064041835b069e34826b6c7090e411fbe30f87ee99e71c7438a48099e6e1e6a3ecc7d9061d1fbe187863f0fb31a3c3c647bb8c2a33ca3cbc08701060e4622f850082d71f64010813902360204041816b10121e5c1c887bb0cae1fba1c8c021027202fc0408083072220de1bb81e1036920d630f82d505da1db4187483190a212cc43347bb8f760ddc0f083b08fdf1fbc0da47bb810e004c3dd87f38c2a3d623ddc087002635bc3dd837d0fe635c46e9865a8fe7020404181e303691eee6b787f30f7620d425984b7106e10ec41847bb8c3e0b54040808501060e046b68e911c720c3c0e787150e2e06c47ad873301fa0e7c176828d0f751fce3fb84b3096e1ff421d87f29ae335c4259883507021fda6b8c83707021ff26b7c085010639b474983671d4d35b630f82d5105f0e047a24797804204e4404816b0fb2050405f882f0cae0df41bb837b07221e5a404c081010605a40b181b08f2f021c0408019010a35a440488450f9e0e047488e3904da0a3c44d87971cfd20be04080831f561fbe28a81b68fb3008409c81410102020c0b58d6d02c614543ec882b1ad2195c0da47d99ada14540408083036a008409c8d6d02261f643f7861f05a203f408d837705da203c383870b105e0c3a6b6c0210272205404080830362078c28388189ad318bc323416b8102020c0b2816b0361359e361879a9ac70dd41db4d618c5e13443368646905f0e1c4174d5d930a049a106c20d041e183a6adc07d05461f226acc0e51a4d355e3f184289aab01fc21a87389aa70ac40e68ff49aa304541824d4f8c4219826a6c20104fd352e02480769a9319bc2f14d478b322f0a6a2c5970b262eea68dc50518b11e563ca8782975314145d445738aa215ca65accb51d9117a63178d1a862738bc0a78e1886170c2c2f48312962313cc20c4a37851a28da37ac6f10de928de0458a371621350e2c682529a831a8c0464d21823206da68dc4c91a4100ee01d8d1a963b2c7404547d380821f4a69fc0850572030269ec5b31e4534d61fd84751a6a019269dc0df01ca386a69ad033021134c607b8f6e9a5f0e941c84d2b817a0e42693c05d1fa934960e181951dca04a2691c057005934863358f389a3f158c31a860e9a3b02f42ed427185460b241388b109a370a447e8808a9a2f03c40a04d1389120fca685c2db06f60bfa683c2b9072122467998732911f0e247b3488b813e06e21acc35905fd220626b854a90eb0d74355486b82260bfa40fc22905f9200e336865a8fc7117c27e43b590d6223c1da864f100622443e2c61110e90ed603d807f00f201f41be837b0f8a1f8c40f82d306e21c841da87090526084c10c8881196215dc445854d0b5132961e283f090eb19a432d4847839e152a401c8470f0a1c74652880310e9340e1c1836e9a0312f431f4cfd857e177a449c6370665215633885e2908f211c43a88930c3218fc259885499ef19bc32d4cf580ea0642668c2d1070e0c3a423ccd10876211c25b885499e70dcc32d4cef85b60c02676c37305fd200e401881e99d310942804ce78a163d8a671c71f1e660b5a66fc50b09f920ee2ad85b09007224c03d807d06e240d41b782d310060dfc1c187e310760cec1bd867319b707a41d84cd7884a13ea669c55f005933467a88892999719c41db4cc785720e52662c7850c7d3306309865a997b19c432d4cb98abe15740164cb5943e0e82659c1e7018121ae435850510a932c62ad8576995b0b4c1b84ca980fe01f464f4ca58a0e2152651c7870c7d113622680c0993f15442d44c9b85720e6264ac07f086e1ce2645cc950386322a64acc951ca2072c7384c95839207140e68e529917071c0e28e6487170a9c1ce838a98af00dc06683fd00cd314e2b085b095f3032457c4c5181e20eb25bdc45f09f52dbe05e87810ac2176a5b3c39d037e14625acc13b069205025a9c1c90612049a58dc45f0a4e13ea58cc3bd092a0fba57cc03d01151dfe14581f70efd2aa62468405027a2aa41f74af3813e06d22c5c03500cd105e2b484168b0f161c2c5860e958b13942984abf83f20aac1b382770dde407c55f426380a6098a55fc3090d7d2aa618c832314e30f241e3860e949701f41568c8a93a30dec17e408980fa0ab41b38088915322a429249c1880a0fca4d8c307027120fe41f827693470b6c17e499f8e260e7a4cec55b0ae91d9e0fb82730ece0872486c90d0bb926262b085b693071bc43744959827600a41f7495383b2254604690130da9253615285830b8d252624a83f2927b156c2db46778d6a1a822abcf6d0489041e0708031018a07e403d82ab00be018c34986951f8e405433b87c30d7e401413982770c52155c1478369020d24e6169836a924f0bac7ad8731073d24362ed85870b6d234605e8394919b0a942c188b19e3e1492421cfc50d6120f639c8f7a9047009c11b480b821e)) (q (ReplayFast.packedGroup 6 0x34c0f84429885210ca831c2330af11f4608487d103b141860f283b2a0bf18d412885590b21416e2888b449b9b3734330505989a21ab25f2d0590a0e140c5f25059a0762fc282acc7f0b322f1a829c78d1d9141462dc85e2a09f0e1c20d504d8c6a1594307504b8a2e143c613504985a23d7a823c55f044615da6c4cd890ae541160678dd8a0870e1c820853b0a6a0e846e48f4aa0830e1c7648fdf0f0614dc7678f4a9e1b18d47864fa18b7640047d08d4e94c329842818a629faf0864493c387124d2cde7eb8b3697d32fa42818bf4a07f2f8c2818beca07b40047d09038a07714142838c3ea07316ec310865ea06f0b443bd8cc4a067141c2828c4293ff141428389fe988b14142838c44940f1414503503188a619fa817c5110cbd40b616886290cfd334e2bd857707c6334a6c4cd8905e1408e2cc8b86a04318d419a501d8a0e2d82386c50718d91c0e2a882d10c4a36c438687070e0619fc2368572a03708647fbcff71d9140662838b5aa02f18fc3c2875f1eb615cc23b82f0a02b141c50450118cd2402a807c637026a1262806c4b71d91402e318834b0c89401e10c8db185a20baa1e5c3cb1b6140161098deea00712842598c1ea00315542dd85a49ffb16e442a456b85a23ff21e6c3cd0ad53ff610982ea9ff3064c3f14c2d98c612746164ff785a21c627f9c2d705da0b445194ff186ea0a7a6f4cde90c7d3fae2cc89e09fd304843f74fe78e3e328e30c8ca29fcb0d0c1974fe386ea3e3a7f0c38119693f7e1c38cb49fb300a42144fd78a062ce221fc43f01813f560e783a09fa71844335865a9fa318941c386609f9f03f40c981b68f3f1e7c32f4fc9841624e27dec20f040215da5d8c4b3096e2ec27dbc4b3096e2eca7d8cf430cc13ebe1ee885e9f5b036c2274fa98b762f0a7d3c5bb18cd3e8e2dd8c0297a7143c2888bd29ecf12d47b34f9f894e12f45c14de99bd21e127cec4630c1d3156636850f18a93e6e2828c3c9f2b17c432d4f8f8c22200a656ccad041623123cac7950c7d392e39d84809bef37dc764479d8e121e743304e499c8a392c32e8e489f1b165c62e4f8b8e3a3b1a7c4c3831fdd3e0e116857a977b12c42598bbc9f0308b42bb4f7f845a0a7a206c18b081a061a7bdc07503113dde10382b7050d3dce25884b3093a2e827b3c4b1093a238a7aec4a711e13d6654e86609ea70aec2ed4f4d896212cc4f1408b854e022a447c625111d202e117880a955305c45544a4b838a292a044c1c501111de607487789dcf031c77344f580f213d26a9c05f1aa5148e06585229e2f187478b4f1581023c5272dc0e11cb519ee02f867a9b73071c6dc488183c622026a3c5931a8d34960728d248e8f033c3a34f4781b6029a435c37b10d539c601c8e709e8b19c46b14d43857e350a79bc3871e95107602e841c8e7b19ac39e4d6180f61934327807f1fc920de335883690fb044c43e435f86be3582352c2b70d49013e02782369e632074795c07b00fa32b2794c2bb01813c7e10c82929e3b0d8477f4f1b851609d26d6c1f91b593c5e25084530909189e313861d0c4632425dccbbd1a8a2ee258ec0311639065607c81949e2b03440534f1183ea0ac411f4f0d8c1e0f0c784c56500593c1e1de83ee8d73081c35c4b1d818a2c740314f0589ee14b2781c567084616c2780c37d19ed3bf600f8db305b6046277dc1ff04a53bbe25184a9095e2fd2774c4fd08511a46348865e9dcf00e44a94ee58dc2149276ec1bd019e349a76bc47b0e893abe75a8eaf0b463a5273fc4eb032d37b60e48dec8e9318743a484808cf701f40fc867a9ce3031c0464e658c6e0ce272dc0390211394e35a86ca8cef00e406386768a8b151432d4e5186121d0a702c69300c5380e37584789c0309b47634dff8c3a18fa6fec0cd054a1ce46938693000a018a6fdc1f90ea537e615590049bef1e147ad8f3e9bdf15642bb4ded856242026f4cf5b05e1379e30c865e9bbf10942d84dd983ea370a6eac3831ec535660e18d588cef023433b8108868f18c41a38d68924f0b444934dd3a0560b2a6e8c2471eda04ba6e7c3871e9637361cf8dc98e5a1e82445c37d1115371e7ad82ec871706fc1c54dc3854a1d4a6dfc1c3038a3d126ddc0f701da06ca51bc1f5056614923a6c04501a201da379c0bd0bbd1b3e070819689eb0aa40648ff4832b13d47b7408b86ce0a340458195000a004451b408b8d9e3ee437986a30e9a001c0454db989e6066a51bc2a3146d36de0e180e5025d36ce2308db1879a183a0afc15f027536b615582469b5307240974da58b4607e429286e90de2171a690c19306d922a631b860e90fb0cfc6854863884a10ca42fc5590ae90f861be809f05350f661ec83e1005921461c383a0909f021c0428988903318b46b447b784520c123d4c7a90f6e35c440c48159152019a3dbc50710291ea66b887a90f6e21f4283885e8fef0dcc17e47b78f6e1e5c42787f710a5213e3db87970a0e140c42847b78f6e218c283884e90cf219c28388508f6f1edc285886f0ffb021c04184fe8f6f1ff41bb847b1a4219b40b580bf073214bc1d881e10f6d21fe31686448f6f02140418e6f1d520e241b387b70242396a437c87f10ce1444437487f8a1a145c43f4d698cda19123fecd710ff920de2648d688f531ea441b4da383da0eda6d0c075031d36360438085127a) (ReplayFast.packedGroup 6 0x441c1f7514f84da0daa8a6c0570ae9452e1008284a29303c409c4eaf836a409c0dc43bf877e00b2740ce81159612dc56b4e8189663a02542c0df02512876542850514dd283e15c8286940b28145078eaf1439451e09d833494c7298c25e91388d171a2c1754c338e3a1dec278836c8c4f189c619422786f6089a64bc2c10bbd269664b89a499a31894668514596460e04557514387060e82517c387145e140c51851418ab620ec2db820122510cde43e82db066e0cba73dce7b1d760e74751513f9486143c522513d88c603ea89dcdb10eda334289cca5114ae12cc52e47d98c321f647a8513784da445a113c2271d2a44da88dc6351cde183a60ed11b183944de08782fea26b0e0c514501da03a2d02899c6190c7e1a443c1850b1d9e2dec89050679726281e2838bb693eb281c4fa5065a0ce4192740c4bd158d31167508e8105163a625f5cbeb188944c619a912f81ea183a64bcc9704da2c8a896c6371f393abe2878eaea25715dc30582fca25316dc2e7827ea24f15dc305855d0abe0c0c83fc10f00593aa64b184b312bd3a5616e82df005939be170907e9cc339bc74a8e611d520d9c69248a5914a12fa83fc2e3005941c683888e109822e1a838c4bb09662392769c6191da536961598da48d2318643484dfd80be37f260ecac30712293a5e9c511183924265e98908897f41fc83884bf17e944960ce8500a0b718dc23182e30c1d197e330865f0712416a890c661224a197a88fcf6f036d41f6890911f20f944967e883831462143c5174af79606140c57b51238c6e3d92512cb23195a289283dc135065d3d667098b1d1c752d86089830486df0e0c7ac836e945b0e0c1c38a2c967341ec5364b3396722ccc5a084b116c12ce659c84b709662caa890cbd1182212c463a511f896e12cc5db4a3b9fa228ec3304e779d4e3a7c1ce8e769ecf0e0c1b548d587022352484cbd50a2e2f8247fc8ff1212145c48044a59ece129288ecab3071228fa88dc38714770e0c51d466587060dac54e866496af2d5c2878b60a2331c5c3cd40ef8c624462076c0ed01de183a874c61921d14466171833083bf077c0604177836e1d8c0da8177036d445e46283831f9144561c48ea8a22707c40d8505ba0b62ae2888c55b1f0102260fc8088a21f119c27e510d93520e244db510b93e6141c5074da183c604d41a48da0a20b12bc47d48eda20a23b425c84a3174144266068929094630e247cc505174d229647c84b70976229247cc95f0986229a474c8f9096e12ec47448f9971a130c47c48f1896e130c47850ed804243b25edcbdb096e12845ce4bdb971a12ac5ed51078c661642882cbdf11fa12b45c848ed91da127c48351038242251a880c6190c3a30ea87fcd17036543f62c98a189867188461945a58aa2169287dc2651a96097a87cc59519193cbe28b8f2ea1ef0d3c66550f58242397a879c5051405362630e8d88a1e3435417e50ef870e0e7a797c4591e5d43b600c81191b0943ae4d08219144143a6311862514ed439e6e48660a1cb18b4871c66b09a63ce2221c4430181438626088f4a1bf129c5eb49c78b32271a217c42f036d4376319860f1e13158c78450db84323622826d04d0059436637f84828f2b18643ca50d78ce20eba651c41b19461e6a209c2d108254356110822f0059434e16886250d8543461ad8ccaa12b18dc84a50cf88c2347a866cc630a0e2ffa39ac7350d3940de1178302a02f187c81b4d89a02e11c42398d88a19712ec2508900a193418406050c7987a14145f650c581661b6c28f50c3988214145f94c45988a2fda4b6c97d0a0a25b2860c09b03713e9e7d38c7297f7141c5fd50bfa00e25ca85ec2d1020a0bb285dc5071801302e2838c0aa173064c0d950b78a0e27d2411c053104520661ae8818a16b03f41098302899b133432450b386c21922858c50f0a22306a4b5c5030a0e25aa857cf371e8636c2209c219082523fe287851111fd416e287905a8f3b1e74856c5510b4d420e283908297c7141c5f150798a0e41e24f7c50713dd058e0b1816903652f8e2818be2a15729c41fa44a98a5a1262252c4a5170612a447050a5a14a2e5c25188e49da73b4c31f44bf897e2e42854c35510d5429e1a8886aa14b127c25c8900894b129425f88f0a147045c11a8302a143191477f862f09b9427e1ae8ccaa13b0f642ba4beb8a06141c5f5509b8c422e6a84cc2c7058a02ca84bc45f07dd42561a48f64a12715642bc509185a20c3a847c35b0321399609a8e64a11b012c130508b8a1640e2844c2330af541fe83f9070a06712cc25b84bb11c9104e20982ea94f714142838a7a97d340cc5f4508787ba15d2842c5550b76169a841c503170941fe25a84b9176941f65fb84bd172541ee54784b114b941d611c8f4d85a2187c1864b39a0ea2ce24f1cf4d13c6283c25889f29e9b41ec7a684bd13b141ee4ee84b713d541d625e8b2494c7298c25b8a56a0e7141c2828b4ea0e3245447684b111f93e7e05d844e93d341d44ff850313d13dce8398f731f3e41c283cc50317cd41ce83d907920e541ee5ea8bf509562e1a83cc4a1096e2e5a83bcb870a0a2e9283ac9ff13d541ce5da849f184d41c65ef84a5172141ae26084bd116541a61188302a0cf130425384bd11c53eae05d81f11f55419683284af09862e5a832c8e509562402069c1b3036e))) (q (q (ReplayFast.packedGroup 6 0x3f4a8a0c0f1027544fe0238118a2770f141fa4ee58b0628dc37486ed0b390c4602e805f062119ee33d8ee4a2673f6c00b845b150944ae1ad90d6a25303a409e4dc7820a371a890c135031d444e0668dd300cd43de22990170ade3fda868c1e106ee4342876c3ed1cde448a266c62f0999328e2538ca2a1473a54016810d05fd41de2038264a0c7142c6e7505d861a0c440e481289acf359c3314f7f8c9e1f127acc60d0c0212627a7c61522c53c4628f81971f861d5277bc64d1f1d3aee57d8389150d3ab62ba842b22513a8e2b085909cdb0dcc7364e9d86e608c47364427884e13ea379c25104bd177e3388def0bc615dc2bd855b0bbe1bcc15f825f04c20d6c0258eec9d23085c4624e7386763d5a736c33b134539ae02b83be9cc3189489d4e5d96b639262838b3a901318944048f4a9c8f016c82e4e3d8066038406581972096019271dc0d9018138e61e28f231a7a384e2b083f49c23021415b80c09b7f100458c4d3581c206ec0cb420f850609fc10785b08a4714e40e08522874f00cc69a43a3874e0e8c32d4d998ab616ca5b0cb610e6135ee74583091d4d356606680669a4b18747b04d218d320192662c6231012106a5d8cbb10671322e1c08b5697b70b546904bb186fe1e525b0c71d16af0b4c1b64af7832640d2517c71d06d528960a283a0940b156c84349f585a619fa4dbc2d507020c324d4c20d050d1a160fa86851e2121be0a2886e91ff027c21948e986f62d82452c37321ed2206335888082bf03a40af46478c6219ac1a6864683b701740ed48a380fe35ea137c1bb1b7d005613780148eb301ec3ac486f837a2a12422c6e50d32018c0038524906301ec6ac482b80923d3a40fc04700ed205e1bc881e8ff315d482383d88c8f135c32347dd8c3a33123e7c5591b311af65ed85270bad1a2603a8135099e063232fc2e305c215641f483d920c639ba2ebcbb1171a12f45f844a99c8e384c0a38e5e885f143c7a5408b8c26022c1bd8231225615dc1a783550c06182c67b90a31f56449a045c08b05e30df404f8f7e8117110404541758102021c219408b811605d211ac55d07e106c604180870a01041e47f8bea81170f6c083808a82ef420c83b408b811606c4823889b10560f6c4d48176836315dc109808b105606c41789047113620ac04583db02ee138c309842f07de118c31984a9026e03cc1b182348953118c254442f87b60fc21b4c4970c1d0bc64f18b3320fa12fc45288e9226e3a0211acddd0c1d06c62bb9157194a45020bbc02d1886020c04080bb2225022e04581758aea157442f83f082d704c419a408b81160f6c083c55907e1022e8238845050a20ac2bb842f0106021c51381750cae084c3e7808b01fa041c4f18b3320fa3a0441882f107063e243838ecf09d63d8a083c1071bd218645f5410793fe1f72045c0810106084c0d881cf140a14b405f8395010e020c0458349020e3a9c7498eb11d5a39b41b384f3102d041e1a480bf072a136c2eb907a811714b405f8395010e0204041821302d627d430c8f510f063b3c0838177017e0e54041852d02d6322c04085e3011616e443791210cbe1fe20bbd051136d041e0d884db03061a240a1847b1cc2084c4db86191ea216e432e87831c9239ac72e8e111d2238e438582351a4a0da406280310d7a09b4083830c82eb020c0438a2701020084109814302ee447c0da8d7302ea073c04087cf114628164f18b3320fa3a0416983830d15228e71d8f58885f226c82383db005a184c21788a31353119c0ce842b0a01228e1f78657114610c408581331352118c0d88445095203040c1868904ca0afc2f148a388c6194c07b8f190c1d10be44d904707b600b408588a308ce0674217850091470f6c45183ee935317fc30080fa9147226c82383db005a15dc422882b0c2604cc51288a3069239bc44988212259228e016813308c6042c10982850726004c32d8e3d086217840db81b90a5a064c07b81cf1dee183c24d86171146281431f87850f1a1cb451789a8940b2d5c5028af6945f450c51783a09c7b0e4c009865b0216095421881b90bc20b0c0ef4a25908a3c8a451c9f51449226e1f19088908b156c2ba857708564502415c61306ee19c442a8f2d0cb615d4218842b1d5e004c0f090ed1e8d1fa61bb81e91995022e71e8e9d1d4639cc75d80c901151f3e45187e90f9e20ac4229137113528167c48a04936f1a447699133227e0e244db51458c1617f4199421184920842825cfc30d29189e30c8626944b26945124a638a16152a50ec17d02f6099245ec383117927d64fa8ff71439157e5318b38844b157c11285768ec706e40da80eb0ec5310e02a811897a70b8c7b74b81a0962f4c6214b1da28a2e0211ace39163a3842113c235044d458e16d8d1e9f630e0c7d888c49a0709b468141a58a4e45840d2854aa2c3149c3f1515f85160e7a8aec4cb0a4e152a8adc5cd0b65456614589389f3b18cc7ce51578ab637bc2e691410b6645563529152a22b141c4c74ebf8cae06e274fcebf1d6d2d5e5ab8a4f222a2b0a71dce931d3e0a3471d43bf810e0efa760c6570bc5255e32789569afb0e0c1b649579cde22a24aac9550a0e255a513c3911af926a638e8f5b136e40d446289a8936f26dc7fb8a269d7f3afc32e8ec0936b0e044da5153a20e1a5a887c19d221d22a622f88a8a2a3) (ReplayFast.packedGroup 6 0x46f6008823ea37705fc71351b985160b2a8dbc31f1c4d1bd60b780b0855f0abc13986f50b8d46d618d8e269bf701f46fd4e05848a1c147e380031c091cfe145873ea367214c053428389ee3c8a0f9c583054a07cc03e800f1c46233429282b905121ba414186f10b42171a0f9c2a500be1d4c7f681f303f20a243578e229d47160c40a8ea2a363160c69f8e2303f237e44668fc705161a4c70f842b1c56315c70391af84b6389a8d6c1cd038a38c427b8e1a902b000c0078814a357214c7d285d10d4e0fac840c5430a5d41c670c83132101260e4c18524a06709547134f97a066387429080f11c3607147cb8e28a06706ec0e08e1b1c62307624a8d16962f05b4713409386fa024c0dc44bf897e2a8e8389033098612f44794a49897613045f648df94922c5c1c08aa291ab2a6c5b68381161d216e42d8a4707122aea42dc387070628ca249ca49070e216a247c48f09260822464c8bd11aa237a45ec8bd11912c7660e8b1ca3533b2454d47c781961f1a449ce6f11253a8e1598942917f173475148bd917a22fa51ac669146a3ce4322853d06c2122426e51a78a0e3192296c52d1b0203028d2c0d9103d44d61c39134969b29bc571838116852bb65768a7907022d3251ac4411469426e2e785e2946b18bc29748678c46426a42dc3831469214e433885310b5468e10c913690a714142818852a33f0944132485b90b6219a677c1131b0921b619f8cee90cf219c43691a31b01219e8cf8866a347020c0438391004a10ec1f748678882219a8d0cec91e763b1a429c44110a5216e282885a9b93372479b519f888236028cecf9f07ba05d28cdc28b1c49466670f85711c55464e33887baa32302fc1ca47559ef21d528c5c087010a16da7bccf7908314626015802905c9439e11488e8a1c30df4864508f86f208a414b505d8706439c8a14cf5899e33d2816c0d71a9539963098615199343f45094c8b81be072c0944bef83ea07ec1754b398426210250ac1e90a952446152852491ef404c73846d983823b9a344c54f205916065ff8bbd18c5040625b88f680d32eb45de8b888033462c034858102021b6422285810d12244400c86130bf219543088a1508622ce41f680c10bc60afc160907d1cca44e474083891bca11d45c4859317152ce600c8b38942b006450a83bd16712d0638e9034942b00642198a1508422ce632a80c10bc617441f84a15886600641e284330caa10a450a85af0bc528562fa85b30f2f173c06040198c2617d40428019004a020404387970b6e0f9421449118c2612dc2cc88f7897a2fb2080c0690d12040483886d980d211042c041018c2612dc08046898b02184434483ff07f21b6422084be8db3110422286d88f87012c27746d9a326126c07e86550c221b6403687c3122223dc0c58d330692096459c8d9b0bc60c240538de4922305fc6eb48f782da375a3e1c61309dd1b6632a8cbf1dea03042e885e28d1318442398b908b03160423984c48b03184c2398b8f0b322ff2235c4bb11d50406261859911e901a68c586110c2a01a41f5846b087a0404262c611181911ae30984c5087612ec259846b0b26243a262c613087613142c990e117d913165f784c111ed04060808a2088d712cc25d891082c712cc25d8912820318448c44069a3160fac3088069020211cc6024101887a11cc8cb406981fa462c34491910c224664034847314d901a6308861500d211cc4f9406981fa126c03a882f0c5246448c5868902c6153c30882d1142a01a4657858319920b042c08cbb0e0e19fc2358b4107022b82034c0fd093601d4417814307ee00cc03486990db2131423581010f85285632a8611057e178c2398c0c905f078484747c385a218a41fb807501fa462c34481630a9e050c33f877b0e0e1c54417905d0d7608143e186990fa601a42008cbe905f08e42c0c6110c2a15ac8bc416381fa126c30986110c2a2ffc50a8a9908d60b44314882f06b62dac586838102c606240e783a10e621ccc3bd87170b0226da0b1c38105a2196408d8163061e064c38a871d191520be3088613153218a430a8a1505a206340c8811b039e07845b5882f16191a261a48688a333164c8cc843d232d466607e849b00ea184c32a84750966466463084010bc6375c16083491bca3aec63251998caa078c0c484950a95465e309919597fa164c601519381fa464a8c8c0fd2322464e32c8d84a323030404a81df231f19640dc518b8c22462c2398bdea31b0934132518b88e6184c5eb859917ba10f45c15189820a24a28c3c5d11f490ce631a833886e30b4c1368370a30b15842d95183869e435a8c0c35d075d45fe7638269052d45f62448696a2f703b4016517984be098403a836285930b2481451778c9e196a86cc62321b2198a8bac4530c46106c288849d21b11f4606f81bd0fa145ce1c482d506d5456e2b0915aa2e30cf44d14b758b9a314a55ec08505763e92158c2b1048929265ba8abd071229228b7c2bb050d19f676383810cf91bce1a186f28e771c5c39d830f0bda12126e4cdc910a145b61b982fb076d45ae16085daa2d30394094516781ca065a8b2c377036940ae106827e859340ac164516388023c1a881c03100c90db616a836c84e307dc14582708cf70aac33d46059c4a387c3028e2292f722bc881897a957f38a470c8e1b1c422afc711515786fa)) (q (ReplayFast.packedGroup 6 0x1f427280b31c420c240ed8e3103f200a40e283f508f619e46db8415107d07162be8da51b5a38cc37291ab0e520e2c70e40b380fa0ab40448e19039201741348193038a02cc1028d5b0dc600a401381f31c660da42be85891a7a38b42d185c686d3022470c81c900ba0ab47fa8fff00520fc41fb8e2704b20954703858b1c3d07ce15f858d03e507160448029004e07146a1858d05c644f41fa41c59c6610e421b8e311c5a38e469e860b1e4906560448e19039209a403e805d055a00a43658fb91ffe3f6c05981c51c4206541b48ef51de238ac62b8e0686d30afc71986ed011200a42588eeb07de381c196c3f7062601aa0cac0891c32037401480210182036c0ca8e3b1c3a0fbc76b8e0683e7094c1fa830708f636da0e2c6cb203e07e407ac309047d022615680dd0052333c66680f101e603d470d807b011207140f98e3305820aec15f8e251c52388c7108dd106ce017c1968bc91c620da47168db9086a3ed2196c1f3192e38ca0f9ce2503e638841968e0700b603c470d8089057a38a415b8e231ba20374127853114950cb60788e1b011207cc71082bd1c520adc71183671c52166c70e839d1ba209c412b8e1e83e737440e280f11c3601ec0f98e3108720cb470385831ba237648e3432d838a017c0788e1b00f60ab47fa8fff065a46641fb8959091a163e1ff8e2e865b00a40a181330eb601aa0f9cdd1055a00a400d802703e610dc2988e2d0afa12541f78dbf1a460fdc7158e0718ae3ca4349869b1f8e1a1c36f82450596167418382890ada04fc7138355046d07ce02f8dd1038a03c470d807b055a1f2434381f31c520cb4703859b0e8e3872196c1c501e2386c03d82ad005212541fa83ef0afa0fdc4a141f39ba207ca0e2c089017a03c470d8021016a06ec0e28e1d1c52029c2cd8e3303d71ba470340898042030419581eb1c6616ac0788e1b0376163c71081eb1c66160c2c78e2101e2386c03d82ad004203040618089065a38a20f5c0891c5203d40798029199e333441281eb0c1e0e6409b8e1283d702240f58e28992f333466780f301ea161a412c0891c5203d40798ccf199a161c64b432d9be21c120f5c32d073102260f580f501e6333c666858700522f240f585cb01e2386c2c78e21005203cc07a8d57104a3ee406e8027199e333471880891c5a36e41b38e23050e16b4307849707e9022670d8ee900be16842d780891c45355e6678ccd179238c421a8e2d06d30fd46ab8368979312541fa4825805203cc07a81eb0d3200840608ccf199a161c0ca83f08b97008441241eb804220940f58029004210fc1f8453181e603c421c84371c6238b4792913a83d738cc2c78e2100be03c401480210afa44b43198635027e2f240f584391c6214bc76a83ee83d716842be8e331c36071403d82ad0f9202cc3718fb90d9a172c32e8e310286071406e8021018214c429784e50a6607ac0cd8e1d070607725e4c0f11c3607142c78e21055a009c5e4512d8afa38cc0788e1b038a163c71080f501e60ab40138ccf199a183c2b08bc9850e388c6fd85ab81e603c40148021087238c421f8f2507dd163e8db80f501e6009c6678ccd04a60ad62c4858f0c1d0ab68e791cd199e33341568e2d237600a40138d430b1a16ac171912c855b47348e88bc905c6473c8e68029199e333415a82ad1c66388c2c685ad225b44b41fa4e3b804238ea8e8c411239e4734150802704a6350c62951bba37638ca8e7c2a1004e0a1c71182a31c4947368e18e209aaf16ac6ab4519829606f40028518a397032c0ab8064a3770aa471251b1803e01da8cdc14d1c5d46661598ea29ddb15842d785909ba3033c0668e1d0b36381a166c2a905992f268da8e288de3123427046ed887210dc7188e2d080a45f2374c853018234fc15082bd1c46388471281f91792149406686e90de225342d191b11c59176615f85d88b37166c363c2591c4d166e2038e210b36374471181f90dda035c8dd8d4b00ee387c8cc801f005e0fc42be8df90dc21b1c8cd821c8b37166c376d1bb0096035c776459b9c4238cc715859b1c5e0fe48d78f288b3738cc71085830302472c70f91991e5228dc1fb86e90dda151c2cd863b09c5472e0c080d70812352a794ce1f23323b922abc5570259374606b8dc3810a3ca25e4c8530b06029c7194247839201741848bc91fea19e480f8011048d2f26006800f1ba11af603e81f91b8512c671980bd087210dc7188e2d091238bc8c2848907d63c8c293844f0d3e41f42de86bd179231b42588c089b4b10dc6d24329837a06fc70c83291c5144be079912e8eef050c0a581391c310b26151828b0eee0b226e9c3ff019a1a4c03581570657036c70e419587ee030c06d80d9080a38747038e2f02ae01aa039c19505723ddc3528289073234fc0618ccf199a0c94195832914e2183c2c485ad07e242ac71983f700e612241548e070626374c03551c99c4e095470f51c7a35e387a7d9c0110a492c5e58b91c51f6605a471351c582e2389a58bc16f162d470e1528e24962f04d46678ccd02ce2c5c7148327065a29c47754fb383220c747148b17826a050c18380a9199e333458b8e0703220c7c19183191c4242ac538857d07de10047158fb30d263f1c1584d23878a3baa1e1c3c31a4547066678ccd2052018c70f802f03fe00dc01683c31c5546fe713831f1c31) (q (ReplayFast.packedGroup 6 0xaa47fa40159c4a46bc00a8e3310a603640608e1f032a0a846e8859b1c3a160c0fa8525119a407c14587011c461d1c15c8e28802b214c06c80c11ba2166c70e8089057e0aec1608e211c4638a41ce91af1c3e097c3028271002a0c1c18482d91c3106260c48329039e0c1c7128dd1011246d4714839d0336389c18f8321062e38648e085191ab9066e7148e230106386c1b387a5101e0d2405c4189829646fa097c2a51ba202247ff901f00d6066c0a189b10625035670c81c920e102de2008e2b080a381c0448e21238602dc71680d51c6638941328c570d263f1c0978e290312387455e8e230d7e0c1c18485211c3106266e8805b011206fc06e90711c6212545ac412f90a60b0421f40dd8382355206ac0b71c5a38848e18e07080238ac42983f7086e035406080c301b609948cc8e1d037e07040de81bb1c5238c470c8e1b063a307206ace210b0610dc70380bd0dd238a471282651ba2315c8cc869303923f1c70c8245060e3e5a05bce21238610047158411016e38cc06e8e251c42160c7038dd118ae0984349869b04263f1c39b86871bf2149412282cd0596388c0fe82b9052638a437b83870df616a42e240b7878a214c21f8e07080238ac7128c570d263f1c7ff8dd105820aec7148e2300fa37e435f857d061238645e48e311aa602a670380a9080238ac01b83f700ce1a6436686931f8e02d405b8853080a38bc04484391c66389406a90331c42099406e82c1057638a471190710d7e0c1c29081391c3a050c095c539073a077206ec853087d035613082bf087d02ce4298e1d1c0e389405280c10166388406a844d0b1a177206ace1d1c0e029408d8ccf199a14bc2c68489091e094c2ee8e2f0312112c80884be816702943a18e51060e0e6471440a5857e0b047108e511c5102260448e1900ba0ab46678ccd025603542be80b3014a38842c68e3301ba386c03d81c3025e1f2434386e3038a38a471282cd070e17220e2c0d5014a38841278df1025504be06a80a51c42093c2e540dd81ee03e415a40a5825e381c06a857d02560c1c0448e1900520c2406e8e291c4e02940e581bd023e38c470e83a51a0e388c6fc8fc70d2601ac1fb83ef0912163a06ece25011238640958e27061238a40978e07016603542be82ad01ba00a46e881c5074a38740a58845040a04a423d83ef07ee20544a141c581aa0ab4059857d0112386409583091c521e4415c8e251c4637446fd412f8256022470c81c501aa02cc0448e190b3638740de8e3b0afa093c15c8e251c42388c6e886bc816702cc703812b0112386409781c59c520c240cac6c71c4104be0598e0701aa00a401080d9018234fc16084b11dd502ce09583070112386401380b30626052c3768e271c3a38cc6a18e210612065471440b3816602a405a80d50afa022470c82ad01ba00a403583f707de11ec0948205108a38842c68e330dda163a059c02901ba02d40448e190d263f14094847b07de1014717847d1c62389405984490a5d02ce34d86870d263f1c05480d502560084060812f1c42163415e8e111c6638a471182cd070202ca097c0d50afa04ac0448e19061237e47148d3f1c4503560448e1901ba00a41fa83f108f610142038e070626035405a80a9025226140ed40d59c4a00a41f884071c0e022470c80211ba203540de81c91c3a38a406d80a70389035601483f107ee0fd423d80891c320ab406e80d50252349c10280031a41035601483f107ee04ac18380891c320c4c0a584031c4e38747158037025e388418480d51c5238cc0cac3a50ee104be1568ec51c4601f472340d59c320fdc06a91991c0d04ae0448e19055a00a400d819507de0fc423d857d0256381c2cd8e3b01b2387403b81bd049e050c2ab8e2082573894014819507de118c23d83f10112386406e8ccf199a04ac2448e31039604bc10281f30286052c7138e1d1f960ea41d5865a83e737442be80891c320ab46678ccd108a388415a858d01ee38cc70d8439106104ae7128dd1005206541f784631e3202247178499062604ac10286990ee9065604483f7032a081434c84071c0e38940f98313080608fe62b8e2a83e7374403541db880a0cb20cdcd59000e08fa0cac0891c3200a46678ccd033638a40ca80b5039606f40e18e311c3a386c2cd80f701f2381c09583f50b0e036c0e2c6e91c6504ae0448e1901ba11ec2448313025506560448e1901ba06520cdc0891c3203740e48195824e03547038405062503562cd840923363872059ce25011238640e4807d00ba0ab406e80290166386c0cd8e2d01aa388418481950e4e3fd41c584351c3a38c40ce8ef281ab333466780b31c3603dc07c82b5033638b403e8029004e0fd41f8836908f60fdc21b80d51c660c1c6a1419b8166386c07c80f700fa00a40138ccf199a066c71082b507ea0fc41b4847b07ee03541838d431c4e38cc12a84391c3e38c414185a10efd03560448e1903920ab406e8da90d761b04102900901aa1a641c6838b1c3a166c70381c520ae09da0e2c5a10b7a33f4719419b8166386c0448e19039201f402e82ad01ba00a40fc8309032a1bbc3938ff504ee0e342d082830d7e38c4372851b040a36a20cacfdb203e04bc3c78dac8167022470c81c906fe09a406e8193032a066c27280b3038a38b479185a1157d071606e80891c3207240ca819b055a) (ReplayFast.packedGroup 6 0x2ae87f8186815302cc508837b015618cc61480a90c6a2a4430b86010c7e1e0c79a90690226245c5fb81211e2d02ce319863515220b4430b8c29015202ac31f87851eb6401417540ab8c6630a405487dd0c6a2a443198c2918ca02d45088beb0152406c4c88c7306fa2fdc63280b3167202aa05bc2d11b8e1e1476640b58c6630a4054863515223b245f58633185202a43c28c730dd60dec3198c2917ee114c6328601016611e485a80aa816731941e9843d176d02ae3af857318de10945ba40a989422fda052c4250b6d024e30585fd066102261168dee80e70ddc65e406b819e0652017c8bd11920e1c1c488ca802b037c184868480230c2420e8f6d056100361bb83b2800f0dcc73940059772351c5e640039c4a000c1538e290546388c1548e33054a38848da8eda8007029406d8003002a001c7168e1d0256386470380111c4200143498fc51f8e02dc34b8ca508f615f47d98744800f04ac70c8015086e10d400340059c3a0044710812b1c320054703814b014a003406180630336076c0028e2b1dea3c1c2be847b108a08143a24011a39204ac70c80151c0e052c712800d014a030c05e90290d361a1c0088e231e360b2471440118d361a1c712800d014a030c76d8e33059a1d1c1cd8d2b1c5100360018307001a38840958e19014a005470380db1c3a1d0c712400d860e02d40958e19014a030c00a8e072066387c06d8e1d029640a409c8f8503121a4c69d86871f8a04b423d800d1c66163405983f3015238c2006c0a51c4a036c70e84390e8e38c40398e28800f38cc0598e308007001c71080110256386405280bd002a381c001814b1c4e387418d8d2e800704ac70c800302d2036c05240038022001c7108003014a030c00a8e0700b63f040178037006a022471540038256386405280c3017a00547038ccf199a01f40558003001a388c03182070d261abc7e2812701260e8c3c8400780220054703812b1c32001c713814b1c3a0e9407a4007802204ac70c80151c0e04bc1cd80070d32055c3668e1d037a1f1a003c0a501860054703806300d6000c0034157874a389a097c01101eb2344052406b814a04ac70c81bd0655001e712812b1c32029406180151c0e016c39c8ff51f8237f4349901f000e11ec035852507ee0902008ce25014a030c00a8e0700b604ac70c8e290392055c7fa901f1fb61ce4349812f033638ac0c88e2106121c1407a857d002236a423d8792832304bc0958e191c52072400a8e0700b6029406181570e721a4c0cd8e2b032200bc01a80899c3e07fc05280bb011207f20c8c12f0256386471481c9002a381c02d80a50186055c04481911f81066e00a8e07006e029406180151c0e0224031819181b6066a0abc0a51c520cac00a8e07000604ac70c814b16cd04be0978e288273049c4c29028825f3894097800d060e04ac70c80a5002a381c06d8e1d073a29fa097c12b1c32072405280c3002a381c02d87390da604ac70c81c9014a005470380db1c3a38941ce87c6825704ac2468e2f002a381c1ff812b091a00547038e250272388409786d702561254718848d1c5e389400a8e07014a030c06d8e1d02ae070429c81dd1c4e0e6c1ce8e29063a34aa09cc089032246dc09c41919c4a04ac05280bd002a381c6678ccd026a12342488497092a38bc1048e3104a6350c2be8e3308720aa46e987370b92197406d8e29072e0642095c08902764714044814102762c5c0a18307014a030c00a8e07199e333406d8e1d0322389418f831d06460c647108e2921560a940df857d1c0903561fb8696814b0294712823f1c420a9400a8e071ba2016c06a885301820aec711807d02563fd46fd8fff0afa315c77a8e2a8257035442980c1058204aa0b4c1bd1c39035606a8e2d00fe38cc0528e25047e388415280151c0e374402d85830dd238a409588a3192a1c141c386fd059904ae71481c9039a06fc70c8e311c3a125484040d59c660294712823f1c420a9400a8e071ba204ac7148169227632941fb840501aa3a8c24a81cd1c6105a611f8fdd1c4a38cc09582c31c52029471082a5002a381c6e880890afa05a41fb840507d603540a091990c6a46b47768f2282d308fc7128e33025638a40528e21054a00547038dd10d2e11ec1238e19091a12547178e31039a0ffc751412b814a00540f540a59c4a08fc71082a5002a381c6e8812b014a03541898e291a7e388c0b481d71c663bd4715803700c61a4c7e385831bf1075e0b48e33086e38b47ee8e25047e38841528dd1002a381c09580a501aa38a469f8e230afa12c46fc86971f8e1a4c0ed41699c4a08fc71082a51ba20054703812b014a03548d98e28814b04ac70c8e25002a381c3768e3302d238c421a8e2d080a3f7465280a50ba2075c70e41698dda38cc0958e19002a122420280b323560fca095c0151c0e389411f8e210112333c666812b027204ec1838491091a12547178e31087210d47198e2d10a60f147ee83ff0576388c35f8fc70d26356462b802f1c5639bc7868ef4825702d400a8e071c4a08fc7108dd10112050c58b8141091a12547178e31087238cc42983ff014e04bc71486d71c4e05a40958e1c847f07cc15b8e23057e38cc7128dd1002a381c8198e1f0efe07142d187011c5a3ffc215823e83fb0ef401641f390a603020e2c2a32371066e3bb8e1c832b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a161bb906c869b19cc50a41c9869a072233dc36120b117662c685d88cf30d5487346538c9a455a324d197098918160629102840f103c10345e58c9a193c791916b0025036e06d91b28b97193c60c80128b9318dc77e45c586f6449a2d5c2e3226100ee064803a8b4f119484b45a38ca63aba0d2c6570349166e00d87788b1f193c4544397872e23b22c5c4b3219516265ca8bab0a222e922bcc6cf1ca6396a2b9c0c703b1155e0e191688aa705e48d245319fb6407c8de8b52883b082420e915107e10cae8a18a1f065512c61c084b08a4b1c5c18643a987522152290c1930a0114661c482d5198913661be87c4891f123c4f78a0a89630b546b744a981fa42e2252c3430255125e1ee8f82891f110450d44838ec60a7a231c4d706c2192a226c4af21e9112e50f91428893188c22984810e561e7a21bc37521ad10a664685bb1925107614284158ac20fc21fac01f07dd0a1e2b08565050d0a668b7829887530dd486b8f4719950e9e2ad908701150e962db85b1057617721cbc397095623c21cbc397095e12ec5c1439791c21284471438d894a42945c388f3095a2f521c5c05507c90bbe16982ee857b0af412943418682268a0fcc1f90cf50da6389830c86cf0b543bd433f8a9a17946ce85b2865b02943048ce886530e0c7a887950f1a14dc194432b89823d42194c72d22850c966bb8f50862b024c2c84301882e16da131c2c11e820ddc1318fbf1995098e13186550c2a0b041808f4106ee06e4075808308863c1448684331936310c1a283b684c70b04131839886172e2425d88e684c70b041808f4106ee06e481382630a5e19cc32d426385820c047a08377037203ac7b7830b204e020c65e878116de22a4192831507da255c023826286432b8c2838b04863f2b842838b028637303418cc50718e10c5e6398507181d0c4e0de81d886170b040538083060345941ca415382a61f4a16cc1511c790b3633485e285930f742bd42b194e20fba156c0270056334c1f2429387020e2459a4277886a14e428f427381c20e9a138c435162106361a4818c84bb169c6b6836a848f15d44ce855d0851091616d8f4f2099090633781d6831b18cc1288f65026a183430385f90c160fb488d806d031a097211fca2d14810016002823f0b32165c63c423fa1f2320a104c02b04fe0a1415d8f02840f05ec8d241fd8cd23c720f5c35511d1077665c857883b708ac14f41d78c9a196a0e6c7f9208e32e41ec9088839313643188648837f36c47a18fd083370dcc73680531ce5066616d833f022a0c020c6c053009206320cac2db067e448a0c8c379045245c20c4ceef031212ec2608bd483133bbc6138eef096a2f7a0b4c50d1875055e62090b118b504e609c891511fa1274483414f8952053c71f81551c15053e0a781491c1104e609c90cb11e504e62598f5c825b17fc3068332825719cc1bb8cda81eb0aac6fd40b583260d9c28084111f4102a605a80a90c6618d431685ff01ea04e40b4812d15ae055c7a887850e3a04aa096c5ff0c6a18cc05480b501ea04b409c81690c5a12847a887831d9e06240c88f4a831302a42ff86350c6602d407a813902d218b4285818903230e247d7808b1601062609c85ff09fa064c27d80a9025a12847a887830e16180431a8633016a03d40b485fd1da616e40c4819104723d3418589bd024242a446741919f5e454a0c4c4a11ea22d043c2416997da2bec75d90031ea21e543c2850b0e3a2bdc27e413981ea431c319862d0272055e7d78f72827302a47a887831d9e04b405a8617011204e428b8f630712141456b413992fa2bbc3c18ecf0f0a1c741c4866122e616e4134826d1b3230fa096c63301ea307c3168faf0116309207ac0b5015218cc30b86010afa03d438a87310f0a1e6431f8ecb025a21845ea90cb215227dc1688ae507120c3c18686611e961d441598439027243445a341399612450c0678dd91bf6445a096c6170c7e18042508ecd11e642a44f582d102460e2456b4123861e11f47a540f5816a02a431986170e3a03d4096813905aa0e240ab84a108a63d443ec87951da61dec3c181250246145c2a885530e160c341599173206a09cc0cc819682af02d4054813907120b54319812d0e3a17fc2828c1302ae050c81a819309fa05a4285880882d31d4407287bc82af18cc05a80a907120b5486589010fb21e54769811f023a10e4788903482731664565843d160104b67ad8bd5025a2f84484845915ae185c30082d50712049c6b388f30ade231485489ea825b2f5438e85ff15ae0e2409388f3025a27ac5ab8193025f14bc27e412d8c0242a2093c38905aa048425787d881eb1c747ad80b5015218cc80380f513d6049c0598bf101862b5a093cbd50c022f8409684af024d04b630b86011ea21e0c79a8f2f024f42a447940f5816a3d6c803871d0c6603d44fb84a113fe02d405485ff025626f207ac0f5015212847a887831e6a114c3b4871d016a18cc31a862d0c2e17f430085ff024e02cc0958aff2152137c46781210906142c88784fb027a104472f85a5069e19741c98e62825740d41c4819319be1e52093c50515de45cc1c4826904da3b4c81d85b90b6503d605a80a90e3a18cc2828c130166308c57280c384da45ca05ac635016a2a1c2cc8a8d087a295a05ac6350c5a3ebc0458a8c816718cc2ff852f19ad) (ReplayFast.packedGroup 6 0xd323cfc12914ba2ed42838b908e9f173442a46d386e6460a2c4c5270ff111ae337854a82ef08e42dc910682532974094846b14fe04a42358a5d0f3e419c47c90d1111e142c7a887831d9e16243a781768b13187c2c4864f23261f6436988e313b623545c147d991ca049c5cb479f94ba1e4e528850714ad1d3e3f1845f0e9e2dea2c4c5890a1e145c5cb446b8f26187c149839302521f6447c8a5d14c611ac5998b2b111e18fc651850b0a1e1e145938b290e3a2f6c3f1446b8f3e2e1c1958ca308d62e0c464853b1b91232628585390a1e1e947fc8b848f3f2ac424d84b3097e3dcc46489dd12c61e64673879e92c73d6c38e9007118a45cc4b1821304d225f2464cab1022623223cfc2d50c3e1c543cc89b7061e164c330823902361e7c5d748c986aa2322558c2d51d92223c40a844b0fde11ac3c2843903820cac093811d0e3a14147888d7c94c72e245968bad14c60cac2354a5d888204a2235c2d51d92223c40a844b0fde1e143c684390e3a1cb48b98d7d16120a8c2354a3d9eb6401a514c4bb024e223c40a844b140f070421c85bf03a627ae28290c491f304a45638441157d1d3e27191490e9e0fb465247d995a62efc5c98a070cde1f644f2861f11aa23bc0f18505175623e48ae8ba291f31284692901b01fa222c4b448d5897627aa3ecc66f0a0a2eac32787f28f2704a452f8a29147a110489c832914ad1bb6136879c8dc3048428b88088d331e4c49c446b819e1d621b6c67303d20032094c12917990d363398da282532e3c567836d179e2eec52d838911f21d0c6a28699093611ac2508fb703c62e7c0d291610a4e2c6c0c9834d1fde2cc421681b9043203f4094469987120b5430c863f1ebe1f643c28783020a1c7438590f70dda3d321b6cbcd0d322b3c5e78a5b171e0e241b6846b02260d5446483930dc23eda464c4731c890db65e78a5b06da00123a8c38905aa186440a8ec91fc21e143c1878d111e070438e870b0e5a10e48b9830d1612033c07a46e1893622541a683510a4e0e5a34cc751000a2b3c5e78a5b069e2354464836d8c4a0e2416a857d0c7e1fbc44787850f061c74385836d06d60c340728df90dc23f0c34c48c194a212ec46048d586e6126c44a84bf03c2044c52e4831912a157a3a8c7511062232424d837b171e11ac259811315622352418c355119211ae2358b8e8f3f16e44184751979e2b3c3cf8751119129561f68e948ea311ec1498f510f2a3b4c3c284390e3a420c52a82d50fb22e3c81a87510a0a03947884b4784522102558c1e314bb06cc7c9818a94ab29442828a548ba7174c060479f95620a4c1cb8a5d159e0b545a342938f3e0a4c51e4ab186aa2ac47b984db072629741498ea6956342a4089837b03c634c40d942938f3e0a4c5584a5d94be297451e8a2914aa294c28b87128f3f1e7c1c0913514bd2c461c08b1096a70d6c1d44b47979a2e7c7f488ea968302f415f807704c127be4f78ff685634624158452188a210442904b398416401a58bc50716552c46136825c960b141c5d94ae584d20f82568c50717592afe2838aca957b0ddc3e24a7fa1a212fa53cce8115a1298e5de8bac94970ddc77b4a418aa22f1a3dbc34f06e608a43db82671ae60eda50fca5f203625a2213c8a3084e00b250dc22121aa159c4544a159dc2335a505c11720fd27fe897813a83db0d441b9867303da0ec24f7c213108122563398377112927ae0828f60938b052c0a28c9c936b084c65849b183261d124d3cfc70d2635624d1c231196126161c0915f1d8d25f61be829690830df442049439af6397a486cddf0c12335a484c4af1ea1241e2d885b7057640aa296c4450a5923ce10982c889a3134431790b291e300a43f4880b22e123b632a85e291d3415464948e78caa19641db48d598e23edc5f948cb974e14145c748c997522e4245ed00317ad1b3e30e86ce83130e245604139831204e2454c64f0c1e228e23384650059224e2ad85318f1e0e92184cb0b16d237546424275861209d415385310e01018e69a904b00c521862b4827d0b65216e76285b28f6f0de43db48459f4e31aa41fc4a1220920d623380fa90633c2c883482588fa155a40acec91da23f42407c04722f51fe622f849880c700cc065815100c510a62148c988fd30cf468547dd869e1fa23e3c6010c161642108c27d0ad208423dec42518a51b060c986c086d30da41d047a587021c6c3a2479fa26a2b4a360cb6107410a6632b87310f320e843af8dd4844b08b42bd85e3044a32c421882988253187c1c082d5106a0bb43838f5b0e1637cc3988f4d06da0e841cf82a504de03940a680cf02523e44360479384d246123c8cb290b322d423c7c5d318a51dd605f8e6f0ee91de603d84f3086a43123bbc21f045600b23bac6371bc6224a3afc1cf14c51d6e1c38383134d1d1e4da89c48e8b0e041b647439fd6288239cc50718e51cde30582e3213912d663884b518191cae7f386f68897112c7a8472981be19da393c2131f111c4e1c187948dfb216c46a46fb8326337a37bc38316ad1bbe30085f90c0e18344d446ed86da0dac2ab8f6d1bf103ce07981408dd3182c30086070c1a08347bb916f0b21116622c851709011b4e1c4841a8d9f187c30c8a788ae706ec2b9432b83aa0caa16cc1bb05b11b1e311902e8d7f0ddc83046bd86ea460234cc1c71cfd)) (q (ReplayFast.packedGroup 6 0x18241ca863b09c618d424c81371e1222dc08d8f510f1a1cb43c28f5b0df215f41838e9f0f5e05647478ea10f2a3b4c7a483a100be0acc5f78243019e10e40e088cd203e03d438284f51e3e21ca0accf510f161a341c1865d02b2056c08283fd158d1ebe31d84e31ea21e3439687851eb61be44678e8f1d421e5476983a100be0acc5f78243019e10e40e088cd203e03d438284f51e3e1eba467c383119e141c47a8599158d233e5658599121d19760e7839d1cf6197475248bf802e214c2e8906e8e8722443a185070b1522de02b908c91230fac03545c99686141c5b1439584a20d2484a907b0b920e543e34753938e273a379c38301ff26e42cc89be8127094431a80fe80d7005c049844100d5024e128863510a60d0c1d486f3233e01243a985c9012640b445282368b930d0c8cf88530b9201c41c780c08ea701241a182510c6a0fa403a8a5d012608da07fc2db067a03fa38cc9dd0b322822363c9d90b3227b2243c9e50b32285a036cb5b0b322caa035c06d00d6147438c848717ae16645c14487a0ca01ac1288487204601ac5f644879ea21e0c79a8ecf0c32328c363851106fe121a3a1cc650b322eda38cc51d00d6162e5c98599180115be48f859911dd121e2dc87c70672046c24341fb84261c620c6cb350b322db2035c2510c6a005c429856f00d60d0c1d486f3233e01240498b59046d024e01382e1228d01ae035851d2032166458b406b8a3a15bc00b863504a222fc0358093067a123c80a859903f627944ed8b6713b9024e28e856f04a218d404982db01ff0cc446890fa8127024c2cc818c80d715bc035861901fe141c5b7406b80d6469a28ec43d002d07ee128857d0aa218ec26f858b0e8618647a887850f1a1da43968ca90a0e22dc4fb89bd08a60e0c389844b16121dec7478ed3087214740e982a503f61d4a3a1c507142101ae2c58507122e01ac614456f802e214c1a485c900da0e3c2b7406d802e01b42e4409393ba279404989da8b930d24128863510a622743e385d10adf0304038919e80db0d24128863502d6214c8cf806d1e1216441cac5d1072903fe283858b01fe240461486190add03fe30e806b01fe233a263c70105950c265698a08831b285c504809313f1005e31d8309002e063400287430b26300c263859310a62e144908c8f097618642b790fd1cca0b6c19e837b0fd227444788ddd101617242828b1b18991d0e184818d0b262242240c50718cd063600b83090b3212040c683eb179e23ac5c786190c7612ec2b78b590e851206184859911ca2ecc240830891cb0fac00b43158a0e244a00bc63b002e001421d831481ff114c2508dff01fe1e1200bc01716f60c5200bc3090b32005c5cf8a63120a239425d8bdc91cb24145ac89fd22022f742b7c105020718fc6f48f5f0f0a15c42f68e02802f2c8418a801706122d6431d843b0e85005e184883f002d03fe7ad82d3118a15bc3bd4017802e237459f806b88a6041430e8dff0f0a1bac5d440179756005c56f844b181d005e5d5885910ae23ec6078adf03a237fc3c6872d0f063b3c3c28f5b0c3a3d844628dd507062c24472810301fe085428d866100d6116c00b4bab9bfe1e143758f5b0f06187422988e5175204144694ba9975637a2590c3090b3218ec5318b8f16b212843a18a631bfe1e147ad87830612166430e8b8f08a62b3c472c8c50ade27d237fc6ff18cd0c561848593062a224663385930dff141c60144a78a06313218ac3090b320c545d984818b322392049c4530a22129c31a8092862b298c59083151121024e240860b01260cd41bf811b22e9120630c86350b2216e424086ff1bcd0c5642983430c6a09441f48a5d0c322bac18a8a0d17e6244c5d2c8d516012bae5ee89fd120a235457548919642298c5ac82511122286e5c389f09123169c1848ba51ea21e143758635175216e42c88561143630945f9891308a604144488bab8ae211e250dca1b11f60cac56f4ba9974a3b4c3488383160214445754b2194c62d648808a2312562c8446a8c0e974b2e9461284af12252e9626084a71209286e50d8b878a0e283250dc507184a2c04489861d11a922462838c251b1231aa2d3cb3f0a0e2d7a184c30916c218ec448800518f2214c6428b8512362ff425d861b0c6e169c50982db06f61fa419e810f22e2045c50d90f0970b131c6d0489186122d845ac8a1317fa063448d8c850c32169a395c1e3031d063626588530319116630e8f3508b10b8e1a4885302d629c4016416b85c605aa37dc8c511222c22184c3090c76001421d8b6086132d845bd8c2b0612246c5ac8a130c3a2ff42d3c8d516150c266158a63177612ac6ff87831d9e0c242d38c4886133b3c64285170611169e5ac8a130b4e2da46428b0b06121bec3954b7b86862252531c34914c52d865b08c6096df243c46a8afa9437118430d86150c7e14143c18c491d9e193c50d8db318fe422c27d4835833a20d25acc63510fa0dec16d88530fd223c419e917104a22d644054b6786fe328a5b0c50717f92d661f69146862b18d46518a570b720dfc18a4b298a0e2fe2569c50713d92afe28388f49563141c56c4a7f87063b4a531c075233d297616d800712c603a419a4199845e066252bc511094e1a424b1d0d51cd923e65d988e58a0e2e3a471c46121b907be0f783b691930d6c44a47d986b6) (ReplayFast.packedGroup 6 0x63c382859707520f74582418f802e26746588233208e156c32680710752184c429863504a2417c2dc83bd1cde22a4171890b120a23ec4958517094211220b5c1fb0752063c0b58071181e301c7d18bdd14ae12bc5f98ed306fe129459f838315bd07ee0c7816b00e20ea48808017020a12ec0fd82cf062a23cc6f443158b2e0ea439c8bce859f12ec0829101191e30c448484531bd20f043c241fb82d6141c1d4807122022e920c7c16b028601c41d4910105ce005c30988530ab2094482f85e50bb615fc167865f0df22bac0fd8ecc82d70ea40b58071062a063c60185970a4d063e1d491010e6e30ec4958c8f0942114c1a48597179e01d426a8dff0f063cd40f184850236063a39bc3a90e6e165c3a184a108762e7a3a1c73708761ce62cb83a9178e0ea47d480170c2614145d3864f0c362cc47698383159d1cde1d489211862128400b83a90c261414626864f03c6186c5b88737045a222c085841c8e6f266c1948b128c3719cc76f431582d60ea4038831517e6303c6038fa30c350c561d48739062a01c40b587050e6e1d0a3bac8a309f51cde1a4801710a60f748238737039a15d409885fd066a093421f47438b2e0ea45d98b9f178e16ec52b470587521bfa0b5c0710752005c30986350ab2094482f80890bca45ac0b58905125622b44ff8fe511a6237419484a111f505ae31a82510ab2214c1a4816b04be1a34375c3bd0ae9186e52b8bdc844708c48b84071802e0ea411180710e0a186c2cb843b08ae278230dca1908af0cf416d823113a10f0610986eb0f2101c6111801700e20ea438288530eea165c1e084570976149e21d8b8e88af23ec47585051216149c88781cc87830ea400b870500e2088c3ba861b078208b410984570c7e37a43c281051eb6231456f44579256115c456832911a50f061118017078201c41d487050eea165c3c5874309760b245c747438c3618fc3c287830ed23b3c3d78c0f180e400481c841109d21d0a3d7c63f0f0a1bac0828f5f0bda1e4623c83cf0af51e2e16488ea8eeb300c6478921020a186425d8f6116251d0e58d8be688af2dec46e4223802e0ea422b823114360ea400b807102c6115c11182130e861c144298737039a04dc37f861b098237a407e810517e620d483c44c19226141c47d44578e860b2400b416382c62fcc26088fa878318dc30988530c9a156c658899d08ae3e04823868d1cd60f044834071826a0d2400b885300e208cc3c58075099e063c1f387751f491e2e00b83a90e0a08d477a85748e93165c50c8c03191e2c4c25b83248e870ea400b87050dfe165c47c4071802e15dc3059095049a0d2442980c100e2099a382c6130ab2417c1f685e520b61bca37cd093116e2d02379c8530d7f37bc346d047046600b232ec5590c6a184c2bf859086470c8c4ff457f8c6a45ac4ff83388acb3474227451d8c76022a1d4c43d075113d603a834904cd116650587e888af184c326855b20b50f6642983d9197215d2083c14f020e3ac221bc67106fe4144769441d90a615ec1ed8cd2875318ec0458016872b3d1442988551e8e10da194cf510f1a1cb43c2871d07060c948ac8b0882b72d942cb8b2c802f056c00b40498b323e3200bc0490752005c4298395065231945ad8bed183e400c20e890f1d9a1e0c7678459187a186c57d8b6f07061c4c50486610a160cf416d87e913a216ec88781170442109c62f441d87520ca45f68395183e114c8018c65002e2d6c024861b15f60e0c43e8a091bfe0b4c76987830afe19fa194c3a9072a107485d832915b22b9c259851108a61d22194c3830652328c45e441d8752115a1cac0490b2e0ea431d841d149201a41ca890f096623d220ec47b0092165c1d48017083a2bec632887110e62d6c5d68bed07060e54487844b0e263b4c0e881d30b8617044f5441d8752107485d8457157e0cac5584457802e392220ec0490b2e0ea41ca8ad117110e561a48075231a1072024c3a900920e521d4c51d075111162838bd8883b01d41a48853099e077c89043a98092164c2cc8bc5009216642c98baf159a16642c98049002e2cbc19484b31715005e00b83a910a60e3c83743a9802e0d0c1bb90d6872b2ca462e431d8b2e31f2107c20f0b69076e33885b90ba23b4c060837f0d7d01b603683348127437c5f6406d85b60c7409d80e905fd01ae282850715dd012631a801710a6094403583ed072a01b41a18a5d0752097c8cf80491cde0cc419a838f09220fac060902d1ed6239c22b406d802e01ac448809300da076c38c85070d8d076e0ed889100da005c03580930ea6121c30c8f510f063b3c20e85b90de6198220ecd49002d076e00b806b1122024c036839502b6076a049c3950125076e8358718831b12ec25b88b280db005c220806c81eb211c1d0406d80da224400b806b072a2a8a036c0f502b601b20accb250b322cea036c891031a005c03583950c76138c31a825100d6005c1ca8891117e1f1c0ac91070aca18240368853093204dc78485030f22076c222831d21f5076e30484fb085a11147ee85e30586195c0ed841c8487236c2cc88d681eb03d40adc441002d03d603588910c6a094445f87c70e8603d40acc50b092a2ec207ac01700d60e5431d84e304a2441c2fa86091eea0fb431a8853093204dc07a831d233e20ac12f40f5802e214c0358251220e))) (q (q (ReplayFast.packedGroup 6 0x5c31d83550ade136c1e0456f8c2a42a41bd860719ed157605480170cba1b4a054c5ab002e07b431d855d015213841b183c087eb0fd403b43c187261bf475340a98b56157400b83c101520ce65b68c8113322c3c07fc26d234102a600b81ed0d9e15741c9863f0f061c2c3c2871d0b560f0437e857d06723b4c65186e508a616e405480ff091d02a67a69017047215342c88d4901510f061e08a9a8abb16ac0f690d109aa005c7a887851eb6157436386cf0a0e15bc22087188d8f23d45eb812715b115be283844116dd15762ae89ae89ab005c617858b090e15bc05b8a9a85c716fc25741ed89aa0b8c0f6837d0452423c14f874d1eee098226ac1ed06fa0b8c429822906aa0c1417e811514a912be764878d0e5a205421c8fdf21de0704625434d8c2a08a41aa908f0dd20bf2171c34d05c6162c243856f095e005c1858a9a895f005c2cc8a5f0617187c1688d9285c70d341858619069a07b400b85ab05c612bc0ed89ef139e20542dc85e30cde410438c44af802e18644d788c314ca235451944379e7e33440a28fde869b07b400b863b069a162c2438103096e04a2081c017020627bc54d4103802e16645e58a5f0aa2187c081846f202d0d3600b863b09aa0d32206c85316a50d362d581ed081a3d443c6872d0f061c2c76787851eb6050c144847b069a3cdc40a84391fbe43bc0e080cf05520b2c3808fdb086e1f843ef8fec886f3cfc5428cd0869b07b42d5834d081a27bc3a9440d802e299454b83a9802e10321a6c37d06b60ea41a68b608753214c42a86710ba210dc86441ed802e0ea40f686c70b1615bc25d85ab190a26646408a9b0c762c3c13684af069e1b4c4528f991d26151c27146c783da0c2c0f683a908f616ac2be80170646112c1a786d30cbf0e6405e824f21f5112e19180170dfa112c37284410cbd112e52388c310021ffc5328a9514661c4c195844b140e3b4a191c0170c7623a454b899516163b2479d80c283db005c31d81290b3207b454d8c81180226645878c85096e09b432e8323095f46845b641ed802e18ec0948599095e005c31d83a9025216641aa857d03da0e4c32e8bfd0a0e2254630465d87260e642e8885483db005c31d81290b3207b437e865d16d22a5c3a88b0a8cbb07b41aa865d0d8e1b9600b863b0252166456c875102b11b1e00b863b0252166432f84cb1d4d197e80c875120822bea32ec0170c7604a42cc85e594ca10362838441150d07b600b863b0252166436981ed16c10ea61d4858b090e103431e84b7177e2f2c86d8968881b121c2068c850a0e1104632440d802e166450f43a98bca0ea4185c5ab0bb60c2a1d4c40d002e18ec32e812906fe3b4c2dc8f510f0a1c7442a83a88bcb005c31d84d5081a005c31d865d0bca1e7a32ec017072517968688fe7075116ae00b857f8c76115e2cc879e881b005c31d879f08ae11ec2be80170b32176c7a885ab0f063b3c20686c71172123c4d787e10fbe273c40a8fdf1e6e4104503440d802e11ec2bf861905a23d7c7a887830e161e147ad80170dfa3b4c3ca87ef081a1acc0828fdf02b1176e26184b711e916ae00b85990c32076c171ca13152e2ff4171891a81ff24cc06180fe83b7214c0ed88548aff3d443c28f5b0abb230c53281051fe5115e00b863b08ae135626a879e8a4f18ec09444d58b3212be25b84bd17fa11045f64457802e18ec3cf847b0671112606790c4867316640a1857d002e3d443c287831eb61c7438583a906461bf476987950782103419c80fe881b3fdc7a682d11fe628dc3f786e50396081454243c19466291c4d7832912810c8e1ad83228753166400b863b11d22a5c4ca80c316150ce63a889ce8647214c8958ec1230e02e2171c2d11b1d0b3e5898597159d08ce2ae86ea83bb165c4b3419992d625b20c7c1df037104c64e18a2314fe274a086c9e10b2e2862038c19306e1005e1d4801702620664658823113e2043425d801703322674658823102860ea409880711446063c50c859707ba27820c7c017196208cc4ce855b0c9a184c429825120be063c2dc83bd1da639bc1bf83230671066600b8457002e0ea4038813105c628642cb89e10876286a0c7c99d0ab61934309863504a216ac1de86f2821b005c086899d196208c41d48131031e28642cb83dd0819043609883a9002e04344f888fb03320772086c2cf002e0ea409884490b2e043445d82310f15043600b83a902620b3c2248597081a04341ee801683bb214c11883c0821b005c086813107520b3c00b84490b2e103421d8b86821b214c118819910da04340ee440d90a6278420688ea8893214c50c8921081b08c40cc83c190da15dc0868cb885c71564171816a864b141c6104315821620d2167c0710752005c16782e3a0be18d4128916b0bca214c32f889d0cb90b3e00b855900e205ae37583ee826301c41d48017220205ac6588213026207ec6078bdd095e0c9456f41fb820a12ec6f44131802e05ac4ce83a9031e04c4601859707ba2e3a098c01700e20ea442981fb059e126c25084b7173e24140e6834900ea04c439542cf82d6005c4ce83a9059e165c17183dd179d0b8e00b899d07ba005c658821307520c9456742cf83f605ac0c78017133a32c4109807107524404173885312420d246f480fd03c60b3c206813103990b3e1d48749178507ee00b816b133a) (ReplayFast.packedGroup 6 0x15d40e686090c16042c0998f7b062a03ec0d18246892f14ec038861f0abe07ac31f87850592125c38e82130a3a3fdc5c3456ba146009c878451d8a3a301a260c1eb00e215ac2af8163098210345fe85931806162c4f88ff72036084c42089728b170fac0b1863b11f63b243c1870b09be2f742c5834f0b89162e00b885302521134014813c8983157c0f580170bca07ac2af80170646157c0f584c10ad6157c2eb81eb02c63b243c287690b16180c2838c6b10ee2d7c6398a291601180e0388853069e0f9c09445d78abe07ac00b85d70bcb0c8c260830b170d175e2af801703d6130419181eb0abe18ec26f8163002e214c2eb8ec90f061c2c0f58507184a2d7c2588b008baf0d3c0948029027a141c2268c248b8b2cfc2588ade8b570484242458b912e32a4442456f869e22522b5c56b03d6157c0b18071002e14ec16482130ade231c7fb88ba8adf07ac00b8507151a0c2c506456b83d6157c0b18071002e29ac29d89f111e63fda2afc43b00e115760908cd08a7701c411882c88a3b25cc56f80c3181d135641f8bdd09762412261cc610b26319a25ec017152e164c54f449397fa12846154487941a12cc4f844738c3a187c53a446b85a228e2225c91f11860e1c46d440d802e29aa1f1c8c51b6228ca031c4f300c500be0178ea68783124c46f43a982663dea049d00301250de613382651df60afc42a40738c2601ca171c219222d04a60ed822f044204a2167ca8b0a0e29a20f5c43d00e10776548850714dd076e1bd89d1060a045c74a412986f6282c74a82fe81b70fa450540a9a1ae0e64127907680e302a406d80710c760014086c23110a615ec1f185c481b7005c1e08071015204342cb8599002e18ec0458a9301b6112c25e84410091036e45286d301b62152086c01701ff0de484782291d8a0a7c130825f06aa1d32038c0170c7601c407f82f10f3d03fe03882890152005c2cc8597076a03fc63c8a9f1806322444686131f0212dc30186ff0c362dc40ed8c8e81ff110403880a901fe165c2cc82f117f103fe31d808b015207aa038c0a902520b8c038810d0c7a02a4220846b059e2e3c25d88eb119203fc0ee8bc707522cc207fcbc112ca0ea45974071825202a408682e3025210345c780a908d6187c167807101fe412423790170aaa2f1a038c0a908d6187c0f4837708e607740388bc688e72f040388964881b0b8c206446b802e296a07fcbc112ca2b3407f8b2e85c704a4054859705c612dc2208c0285c70b8c09480a9021b110408642e38b2e04a405482e30c3e1104167899b191203fc5b881e906ee01c2225c5970b3202a44c98c77160e03fc0ad42e38b2e166405480170c762a4c0458a9e8253005c31d82e3025218f475489e30abe29e425f85d702860ea459990d11f6e2e3a1d4c26d05a23b1c1c0867d0e3e1c741638f330e2e1cc416b8e91061e0e84239853b0fa104a6171812913b2141c4ee412985c60ea400b863b025237dc7fb8213081a15dc2a6901708de2e3a206c017078318ec04581288753005c3c942e381520b8c2cb80a90a3a1bfa1a6ca670a0e2a22171c5970b322fe40f5c507009101c67b0863f01fa1e140d9871d00e1063611881ea82b328bc3cc41038c321982054c0a9011202a43e78159031a257c4ec801714a20b8c1098db1171a040c5c9415981521f3c0c68159180e25cc00b8a6b10b2215c05489f1069a2cfc1d4853305c6084c6d88ff71eb6130c3988c0f124e42bc0df8851058e0b140e085bd10790ea65f984bd07510d360ac818d13e2005c535861f015237bc1098db10e221e341e0834d1fed0f066808bf2869b130c44a835b11f506360c680a904620b8a0c6c18d015205641e085050976128424d85590c263edc5cf88eb174e18cc2ba83e30c9e162422f8b1b1bde04cc10183be831b05641e089e1015205640c6834c878306341e08017015205640c6855910a626cc4e9900d0f0614147678a030dd637bc346910f0a163cdc51143c1896e0564054834d869a0ea68028ff6869b005c5568945149a0ce61948a388647141c546418d864612dc05485590c760ce41a683a913c623240c643a98ad637ba1a6c4b70e0e37cc1a681e90c2615d421885a30c350d3631d85d720fa3aa40618a788673005c31d88c106b620c2191c159002e0b8c10980a90c260c8c2828a030c9e141c30d8a0c8647184c7fb85051502193c283861b15190b8e6f780a883db1c1c3858f2682b3147405441038e0e37cc0618ac6816f16e476040a983da005c31d80a90f3e23a42cc8103190a30ac5fe8a97110a220c0ac8289016e2da40edc387102a0b8c3ca40b7952e0dd42838c610ce61edc50980b70fb2246a0acc0170c7602a43cf8599190a07b40818322815307b431d80a908823dca081c599095612dc5eb40a98b5602a40f6801703b6040c532858b17ae05641c38815194616e46a48bec820707b405485ab069a040c5a384d48207040c19c8486869b07b405485ab03b60ea414480170d9e18fc3c18ecf0a0e0d3440a8f370b72178c3378c5f10e621c4171434d88822d6a19cc3790699076e0ed8671081a1edc26a40a9802e18ec0548128848716e46a440a98b5607b42be855d0152005c31d84e107821bf419c844b0486328c3ca850b0ea232d40e7846b15f5090e121812715750f0600b85e4815307b42d580a90aba)) (q (ReplayFast.packedGroup 6 0x7ac1108712878346546064373969a44741c1838714550bf61178d50822b193418282fd022a1834300860b06e50e362db86ab0b610dce30a8719120d0d4e2cd813c85ff175417f434f83ae01c215ec2bd12510d1e555812118710cde75b83fd1c2d0cce58e82ff88523aaa15ec599123509fe32682b504c9094e0548292849b02f412941ef89ba138c3178f5480db3a54104806c820f456c2b08b750b9a4552054c3c10b2a1bf2036c60b032a3a52003c00710fa001c05d80750e56001c05d84cf07ba02ea003c56f017610f41a7837300da0bfc3008d69015208a400387a9045e3a543058221020e1abc0ca818780e20c6a0b9c50711f9041e1a7806d000e05cc29d80bb06e60bfc3008d69015208a43d4822f1d2a182c303860d0442185426f813907d20f1448382850baa02e40f280c10a5e0b0c27d8257020d05ce1b9834f00da0bfc05480070f5208bc2eb80ba80db02ec21e80bb02e60d1c05481ef09be04e4429801700da0e3c21f406d869e01b4087834705ee08a4110824d030e1792126c24d066d061e13f81870bfa1c120f7c0bb02e6043c42983e712c5066e2ee83b0832b108c2db41878172057c1994173817610f40c380a90f520884505817305ee08bc30a81950c9e228c09781a106a614bc31c83cb09f506561a7818701521ea41108a0b02e60bdc05d83730c2a065443a863907ae066c3c0853f14e1066e1d7819b0ca20f2a0cdc0b9035a10ca0cac34f030e14ec05487a90442282c0b9837309be19b41d787811e0614ac0ab9079151a244c4228c250242399a0c6c50718d1061e05487a910160f9c05d4173817602a43d483e9101505a625a892881e7346c60640a9869e0dcc73687f705ba03cc369825f01520af2079c8410c2a0d3c1b983050fee181c300860b05ba39b43d480f3101e02ec306817304be05a41f482bd017214bc0d084fc82d30d3c12f86a501761fdc3008d6902e639b4079806f05ba0b7c0c3825302d20afc1d84187869e18541b983050fee181c300860b05ba39b43d4880f07d202ea0b4c13909be1754295816882e702ec1a787f701e618541b983050c0e180430582dd1cda1ea41f3880e82d301c42148c9917023b0a079c34f04cd02ee07980ba8257352c03b8047060903ce303865102560dcc1a78f2105fe35cc8b640bb869e04ac079837302d205cc73680070336095c6b98353032a01dc11180bb026e00120b9c169025603cc3d4812902e607bc0c683da82e71ea4094801f02560dcc1a88077017a0e6405c4169914a04ac1b9817306a104ae1a78187071a04ac1c78168871b061c43e838d068e125a1c6d193030e3a747cf818701e639b409b83470009061e1a78895030d05a66b8837302d203020c3c0f3069e061c30390a7071a125e2718008830f464c1a78fad030d0f6e1f68004871b18bc6b44009897e00221acc64d0ac2076e7ce88e3005903ce1b980f3069e076c0f7835886a340b41a841db869e225407984db03b6044c8d241db869e03cc1b98007060a0bfc16f81db076e3afc0a0818b0e99076e0f0902c81e703cc1c6834f112a125c1ed919d03b5125e1b9838d069e125c277438d871a19cc07980958d2e10cc04a844e8e57044c41746e994da141c547438d8ade03cc1b9834f0dd103ce1c6867101e61f7426e438d8ce20d3c0798895071a00243dd40f383c2044c07941279616321448d8a97024e30aa036c25100d91bce3798bc68e33021c21181ea8e273c0c2b386ab0b6d061e0c380b88e0b17742d946ab857609fa1d8c5b30b6a021c20b435386e60d4c33683b686a335cc182417386a219c41b98173076e0ebc7ab87a91e8e2152079c35106e603cc1d843598cda35a4850860102d2352c17e41ef86a20dcc3558d6902f618041ac41879efa113a036c37305b618d419882db0c6a01b2079c2ff01e6061a0b4c67303dd055e0b481568df33f344cd46f39f522f3a375c26d12e91ba67d683b682af3094639851702ad05a6858816902ad179621485e482e705cc1db46e598d6141c60346cf8c5a0d5c32246c78842067401646bd92822a6c1948a328d1b24ec283893e8cdf262c28389708cbf41cc59b465da07e2f8c7cd463d925e141c49843859376141c4de4125870a0494187461d8a0e2722301ca450a0e28fa2fccadd0a0e2bfa2f2c5d51d65175e1f38e948b8b0e1c6b742358ab208d22c5c37b11e109de2fc86e88047008c13b43278cda1af2079c32701e5048e31181228ad7039c899401580be0052122c6150489157e315873a855b071c7884277803a0ab2139c1c104ed089e0aa827283b7089c0ed453ba25204f416f8cec8a3b2d742838b3c866b32cc0d940a9a1ae02a432f405981360162055c075015504de16d8635067a094419a8615026e433c86a44c1981631ba259d1a71801125e117805506090f7603a811301550c5656a850315ad091e53d8a6083d70d5474a856a839b2a1c2838a6481570ddc1ad81e1015501c60f5801700e2157c099ca8d0a0e29aa07dcecb07d6130c259919480e301c40f5855f01f604cc18a81eb039a01c42af80fb0266187c31f87850f060fac7ad82470a0e27c45fe89ef217d0c561f58eca848f31ac6308bf3141a30942a882d12061073607d855f098207ac038885306aa04a41f481338986141c8ca40fb80e213042af81eb10a6125c24d8ecb07ba) (q (ReplayFast.packedGroup 6 0x3b3c20d8107154e2a644a38a770aa209b468185a90326140c20883911505041e0ea83a10e5e3b3c20d87330e2e1cc438e862505aa1e946e49173136e10bc7e8830f032609bc285811d032e1b2c80f8df90b7631543f18c368203004c1ab8355009201c40b940ff80260d5c02480710a0e2b8206dc00700260d5c0248071203902fe0a683a081132c8c4968aaf03aa1c6c7634049968e014421e801300a2001c1ab804901120d543cf80bf0b2a2c544918b731542324463481d50c4a140c6e4905d00b2313a05fcb1d18f6247454c8c8716d6318c586862903aa0b5482e858306d10126028843d00910256134819306590126024801306ae115a024c051087a004c028800701120d541ab879f0092165c0ad8b0718fa0cac48c4089887a041a028c01306aa0d5c0038051046202540388c9312522df45558c99163e02242148fd10f321c74061837b22fe2682044cb1f155618942ac80891342030c38f87230e2e1e8425889b7147605dc61c409593460142036c42507490146003801306ae0144036807108522c746498c8d19062df45558c99163e15547d086211a9e1e743cc871d06ce1d1422884ed016a3162037c0bd0336083a02cc50b0b722432028cb47000e01b4038805100260d5c0378393012a2c7409580db000e0d5c1aa83f70afa0bec12d825522960164874864309be02fc2dc86610f321e8438e872d01fe0bcc17c861507d2161c86a8fd51db103fe0388b79149e25740618ac2817f0be412a82fb00e20d5c16183e921aa0cd40ce80f280b3016405f40db87d60142037c00700260d5c036812700e201441aa8393012a2c74037814f0496096412783eb1252036c26f837b06060b7c09e8403196604042b880ff1cad036e04a80da829f01bc028840904c104ae0388c9880df0dec003801306ae01b40388b1d012a0e4c028835500de092c35c80db06060b7c1f5813d00b204aa037c00700260d541ab837b00da01c458e8095072601440378303021e0fac09e8059029d01be1f48e9500de09820a7c0ff1cc504ae622897b1cc5049e0388c8280db1854009837b000e01441ab806c822b26342838972822715842d986a50b2102fe7478e4f1d42385c74c8033134e37e2036c1d7087619d202cc4d5221101460098357000a02fc00983550c2a01443a6825b06f6154c0dc81b70606079c62886070c020b7c7b78077003e0fbc2a2858880a32d1c089805906f602fc0098357000e18540288071163a0e4c321806c80a30164089837b0ac20654028903707c9044e02c811709dd01b621885490371014616f82dd0c160dec6c2838d084a014202ccb4706f602fc009835506ae001c30a805900e20e4c3cf8b1d0c860af40958545066d01661bd801306aa0d5c00386150f3e044c6c2839300b2088411782f306b204540938b1c80b30dec1818d8500b201b2089c0130c9a02fc30a82f5029e0fbc1e383c50225053e17a82fb0ac2193430a86330c1e1184130824b1b1a282a095c4b91819049e2cc8126822b13841cb83368227161c62941019c9a38540a88e7881ff0d1c494405186f601b4028911e817f004c1ab80070cea18541bd81d7030d004e1bd801281530654016409580e22282017c5610f1e35342db4025882e02fc04283b08027004c2208007005e01c400980950e7a2c741c9802505fd02560098095106e00941f94095804a00bc2ea800700e20e4c199402f802619347e98013087600bc4e88231004a0012017c013005e19e408a402f8c16462c094801f012a004c01282dd087600ba04ac22900d900be133825f049a04aa012c095004a02a440b89d10f9e21ac1a980070726004c0ba8615005e0f1c1f485cb072e138415a894301fd00be01280a9102e27443e7886b06a6004c0ba80070c2a0f1c1f4827f072e13840174025802602a430682df004a044c0f181b31a2e062c1ed8f6f0a7a13ea012c09505be02a409e801302ea001c012830504620fa43cf839709c20af40a7802f86a200ba012c02505be02a409e801302ea001c17b83e9072e138412f824f196600be1c98e77005e0e4c7538b1d0202113452641758cd61b3a07fc071155502a61f6809590a604a2009c0070846025421e80131e0602a440b908f04ee03fa054c09500263c0c1de802b050a001c03883931df205d43cf8b1d219a082405483ed04a616540c640a99ee6136c75b80a91d3105d63b58f5502ea07ba129cc09180a16ec60842099d723a6c054c3d30969025600980071e06025411980a907ae094c26e40a980263c0c04a800701520824267839307ce0a4c232c42108ca14ea149c1570a563af2104c23316c23c0c5a38209000e0e4c14986f3092e0f4c74b85950df23222149c00707263aaa054c0131e060254267800700263c0c0388b1d012a08cc0548293099a0f6c1e385250a7714bc27d452582ae14ac75a44dd87263aac267c4970a0e211225acc090dd62b8224bcc0f1f46301a04ac3e907da0ef404a41758c0221aa009c00707260f6c00983dd02520ef40ba84970bc21fca24bc5d507d21592211c12907bb33bc7d543db810e0f14094417582ea23fc1e5c12905fb159c0cac2090329066e05e85dc817f175420b85ad017e066a080c10115d908fe31286610a4a1e6a080c23f071228b455a406980d204042c041eb978a2f442c98bbe822b0bf438c8d8d022a) (ReplayFast.packedGroup 6 0x1cb47b38b0904d20a2c4be8960861f0c145cc816b173616e42dd8b9d0ab636641349117042615da182c16b17362e8c4338ac9060a164c5d08b9f0cd20c3c10c90511f610c3e5cf896102d62e6c5d18ac9060a164c5d09011059a294c2dc81bf1fa2084c3cc871d06fa45fa182c16b17362c9c182859317410c165cf830504320c72182c30f15920b4c46287070e160c1218ec96106330d741ca430582d62e8c433835d2022427c86b830506f2294c06b837f1ed243ea187cac905a605ac5d188671736153c1ba8961043223145cf87071d9e37cc33f84512022215452985b9071240d4333819309e2142c27e8b94860b21d484f818106f10c0e00389da82d72e7c18185cd060a0c0c2e8816b06fa027c3e2841f07c105ae0b58ba317320c0c2dc8961000e276c10c817514a606fc593824510322e820bac01717420d2c0ba8b970a0e2e0a181c303173e1a5c5ba430386060c160388ba086070b345cf42ff935a141c4d542f9837206d4075913e85ef005c01741918bd6064419f42f5927a224c6a642f386ee0bbe3398cc085630ac41f7429d84f60a7214dccc705350476297811c85c30df4241420b8856289a05cc20b05dd025e1ba80b91f760e3c04b42df813e1d8c836844e85bb19ac805415982b2198216dc64d0c350b0e823889b046600b215ac55b1d5905ae2ac816a8557156c6ef42998e1a302204bc09701810a4e1f0809f108223fc10081b704561b1a0d1c377065e02e47bb81a305350846170821084ff31d42838c1084ef4504097409b87be026c431422f85fa0ddc212801d01360e344318609045e055c3538cd684a701b4674819d0049093e810832f1e821f1a088c37504a2078408890ec849b1a5c78384328423087c108405380a608da125c9910a0e25da086d0b714210216327810c81030214040829a8493283c7bb833083d7009c1708249228d00be017856d087a15fa0c7c4171bbd055e1f2838b2181042e7ad871d03d500be2b6857f087600ba07dc10b075100be2b685990a4e03ec017809f0ada01c42cc852702ae100443141578ada001c2cc8527005e055c1f584730c7e1e147ad8a1b1082084c12541578b2615b425384c2805f15b42cc852701f615b431d824500e2001c2cc8527031e15840ab8425014a00bc352814e82af001c2b685990a4e063c1f58157048e2fac44780888497071c1754245800e02aa094d10f025102ae05585990ada0912055c0ab00e2214c1258231813e3fc41bb82310ec5092e055824b00e216642c9843d0e9e2a8c4b28a592036277a125c0ab02c602ac50d824b06461032125d01b1bee25cc08288ac815716642b680ab048b10ec29340aba1a2164c2cc856d0a4e02ac76583eb09024652055c35b0ada166429381e1015603f40998df7143502ae67a80aa846307941f0827b018108be3388f2c845317ec7ca411182224302111c4251bbe174c1d24221929e141c4a5420f9ae20f841b682b9088508261cc82b9058216ca08bc37706b6045a0f5c2d709522d5a0f3c67106ea079a0cac1071bbe1c8c2dc819480b33f4402c8f3683cf45dc2fa8ddf0b9e41ba04ec09d07be218a0e3c2d308d5066e767870b024506563d08fd0832309a47b3418f8b26332425e901b1335063631d81eb0b320c720c3c3830531053e0039178827b01742b5413b9b0a063a09bc4410a5904ae0e38778802b00fc00a41298ffa109a093c71d127104761df8774822f07841db410f85561d9a086c8a3048903fe65c88a880430f5c2274013985a2ffa004c99d00e1001e00480210c66001c009833d05b60944198919100120b6c0038633067a09441988821026e04ea010c01310fa0024009863505b603fc12891470042162a054c773096100260048357015218bc41b8013000e0dec1ee812905b61854805865114e102a60048357000e0dec009819120221fa41a08117044205d41ee810d025217540c684cf0a490026003861506f602a4009833d05b621f43f491710c6e045c110810f08820f7422c83e709c6053c0048a70821f04746068319023a043c1bd801322e2088c11082db0152185409e80f2821f004c19e81910256049a054c37b023a001c0098191067a21f43f4822322e2045c08782210152061c22083dd02522fa40c6c8a3084214ea0c3c42919322df458f89a11906324c31383830dd905de3a58484829f095c0a7807682eb18c4335864482e73e2c38a415b996201c20a7c8d1066105362228c20827b163c1e68b1a8257110408640a9825602a209dc2db13a102a620b80a8825746448c5813b2289049e16d89d104421fa408b810f021a3634012819508b1047600b8012821b0dec00383dd0795041e3a280951d8d0406134832c81ff0cf400940db8a0e2bea044cb010a0e2b7a028cab90a0e2aca024d0792185004e086801308820142009c00700260d5c0248071163a0d5406d80ff18ea0224134908f134903fe06d800700260d5c0248071163a0d5407f8c6d16062a3c43c8c63122a21ec31282d50202263c847826922e619f43ce871f0e421c8c38e85bf0b7a1c5c38487a10e6235bc1878c9f1e960e8408f84e90891040616a8625018609b438f87210e4619f43ce87170e121e8416382c50b7a35bc1878c9f1e96047c27490c481ff2d1c07f80db000e004c1ab804900e22c7408081d507421cc4397871d0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x82487040b3884a0ddc6c0813903ce027c43180ed0c9e066405283a504fa02cc0ce8057078604d417283d7017506760f386850445066630585fd0ad216b41e1897c8273027c43180ed0c9e377c430860b0bea17f41e1829e8253027407782f1022a2fa4122865c8173027407782f1022a02e4259824504fd02e608a809d0332091437486250532154418f8389025202e40c990350e461e8433085b910aa0c6a094c1150dd20e2416a86250252064c81a871f0e461b0c3d084691e9614d45fa412981de045404e837715e6078425f813907220fac2088fa1065902e608a86e91b02193c077809f013a0ddc57981b703c203f428a81291f4a067c1f0827910821084134821314160c7c88580b922e5066607782f1022a01c486640db81b62b62094c09d03ca193c077811509fa1f8c2fb8ee109be0e8c1d580c112860adc1f040ef822a02740cc80ef044204a434682450efa092c03882ab0b720252094c115002e03ba08ac115013a18441bb866d06a5045604e8a4b1fc6206418c83270baa14fa04ec09d022a04a480e800706fa442c18f833104fd0656003910a82af0e0419a4135914644940164129802e04a41788e5d0b32169c21e879e8253005c09482f1005e1972094c071002e0bc401781cd0966410c02c8afb0f321c740834115813a03bc0cc822112aa092c08a850b0252005c346412980e2335c3048194822b02740778619033208844aa83830cc61e6438e80170d1a041c03840efa22a25d205ac2d3070618842dd85551a9e09743cc871d0ef61bdc22880b4813b027418a811481db06742338ce8813b0d4418a809c81a70e241c38050813b034c04e80ef1b0210fc1f0884104f203b410583d7033a1dda076c8410456228c178837d0c9e184447f829308420f343bb819d01da18bc09740ef9b020df4077852f221e113c232877720d903be04e864f0c22117c31783e1135202f422740d38c5a0274003837d1b020f847bb80d30ac60a1c05e80ef0a5e0fac33d81f105bd03be88787771081034e7a98590813b03bc30891111b0202743168561014a001c1be864f04f609f406988a9013308ac04c40d385ca03dc6dd80ed03be034a04cc37d01320a7a04ec37d013e109443183a50c12094c04e8fad0ace055a077c0ef0422360409a822b0252228c129834b04a21ab4127848b0a5d04d6077837d1b02027c836829d018103be420837d013e0a6c0778f7707c103be10f822b1b02228c04f834b000e0df419780ef0eee108447f84fb07ae1a9c29781350ec50d460cc8beb0cbe01ac1c1833506ad0c56308866906a20d4c26c864f06aa01ae035831486ab1364327835506af001c4f4435589b2193c5f5865f07060cd21a9d17703310d4676085b906a20df41bd863d12aa0d4c3be90110d1a092c0cc8fd1012a1e643cd866f0e3a1da42a885a50e8a148486943539d8216e41be837b0c7a06644aa86112022411c34680ff042606fc12540ff913615ec2bb842b0c12182c2fe85010362067407f435186fa08821a3c62507121bb204ac625071219843cc871d22e6025481a43419b620cfe109815a867b066432e865f13d2091c7eb8bea866f18b431984e0866b0cd407e82d70e0e37cc5728938866b027c1be888b036e073c3604333a21e0b0a196c32d18d2110464643318706027c19887311eb61c7416b8fcf16ad0cc68a181cf15e621040c9872685b7184c16d432d8a0e3012195c3431ac50c8e065883c863b2c7401786fc861f213c2e942bf8baa0afc7628704856b18744e642638c76005c1228362845b3c54131422581c213cc1564175871e110a07ac0f5179a005c29380711962084c309864d14b6212c42488f90a66186c5988b8f02ea12ec5e78387000e08b44f0896705a206fc85789270d1610e415481c1058e20f20bac0f5179a005c29380711962084c52d861f0c7e1e147ad8db102e905ae136811b9f920b5a07acb8f160a19ac112811b17762f3c56782dd14b6189416a82b502d60c14598830f01ea23ac4408b8f0a16114c2828d67174e15342a88195178d03d60908d6f10121c5c285873301e90c3e08d8bbb159e0b7452d830516620ad40b582d5179e189411284d711d62e3c6b786e108a61c545d3871d0ef6041c52043058cd60ddc0f4835d076d0ad6308866b0992232c32781a50cb508965e7822514b60e24567422585ba23e208dc2b511d6046c32388f8823705d415a88eb023613440b5411b979e296c5678389056a23ac1828acf061e2cc41c98bcf14b60e2416a82b511d60894753819b0e0e1cbc79f914301fa073c0c5811b0a3220245d9850b11010c3e5e78a5b159e0e2415a88eb044a19b41af816b1dfe0c165e786250936135c5c78bb308a6144420d8e4b0f350ad615a81748607189418691191e950ad65678225179e0b4c47c82dd106e296c0b583891ade1c546e38b8e844b0d2c15a822502d50ad615a8bcf14b6001c4f0836111d604841ae8b3119a2398434782130f4232c43798fd0856b37bc112800713c2296c1098db10e0e1c2c1688bcf02d60d8440c88eb0b8a2cc2112c5e911f105d600389e082d70c0c0b58b27060a2e645d18b9f044a21542ef9047042605d45298db10e0e37cc4b08ac901860ad45ce422582d62c9c5cf8671060a08945cc416b97462b240b5886705a60e0c1878fb10cc2084c3cc87a10e3a) (ReplayFast.packedGroup 6 0x254a028c0511cb202cc0238e0e816700f4039808f87f60272028c03d004214cc039805108f611f4746808f034202aa047c03d1cd2070c072808d0d3a023c562819680a300f46a080210a6601cc10286cd0aae0c4c0288e68815739d44a88312813b1814062876080d70a84060404781d2011c0b0806a81370b440f68f3e80ab0154277808301d60ef435f83f0813311ec1f740979236164c494409587760f52045c161016102262ab8e6880e701cc13240858a8e07bc7d640738286012420390fa80db058c0b4406b800e0462028c1a11ce9012606c8264804b10ac744402180d602ac012805100da0e0401080731c021c7439883a1039e01ac02487230f42021416a86690bc616e47e88b110a9a15d421885a30fe60432036c06b00d902160358049010a02aa024c04900e20652042c0070cd20144012802100e609b470087210e1201ac1849051215901ce035804900e22f94372848f0532193c33487f280d701ac0288049004a01cc01080850b92022c72e8b3901850216042806b004a0124038802101122f9414c84c1017a3dfc10c80b7037d0226042806b00a2009402480710042380438f87231e661e84803865d096643347bf80b71fa102160358051009201cc01083170b4e1b948d18b6080d701440108049004a01cc035865f0b92022c6c080d301861c8c3d08f4b0a160cca035c07300420a240248025060e0e4c3098051208e0a140358be509823604161910f0a1642bc10980fe80d70e04700826d0e3e19f479988c504260a442bd84311c6d0146044808501b60094039804900e20c7c119806b1efe0dec1c285f900a20c846c082c3208e226c88781350a16104481e90af200a0272042c02500420124035808900e601c418f8f7f06f60e142fc8051200e08643838f5b1d9e1cc41908f370e06214429b8ad680db001c04b4049804a0084144804900da109404280590966156c49e8fbd071902160368d8101da012416180da80db01245f5806b0cba0d5c012862500e6197c1c0802100da09a46cc85b9037e0a2c6e6406d80e6197c4da9116809301cc012830700420a242b680490cbe2fac03583810c4a0b5403691730e8a01f4135826f000e27a419e900704321a2c1638707215e39840df85370e1610e4275805d0eb212c4862406d804a008438f8f33200e0d5a024c02500e6008402480590b92041c38f8f33200e001c0864059884a0e2404a85b9121a16d428582691e962a748b94049804a01cc0108051064201640038799147a0e12012c025026601b4012800705fe077404d80210132012489b82ce80db009400382ff010a01b40108213043237bc0e64085810a026e01280730c050216012800705fe091c0ee8099016a0124167406d804a0d32024c025000e0bfc1238d8103ba008404c80ed0586073401782190dd2445c13480b2804b01cc0108289010a001c0248d810b4e022418b8a1b00da1bfc05a86e505fa1094076802480db001c50d8021011201cc2d3806d0dca44dc10982191bde2d82036c00714360084144808900e6169c17e80ed0ac21afc0528b6104d20b8a012c111004a18c41a5806f089e026c0e484cd03d600b2012c0ed00da009404d8004811701cc28e4085810a404404540b381da109405283010c12026c51a8cd681170084039801704fe0c7c80e80b3000e022c88590cd04323fbc89b80b8811710f404540b9a22e064c0808298816701cc18f8383203902168088084812f0ad4039c073002e025c6c080b300420a2405c82fd01da1afc04b80b301721ef42dc8073048a073407784b2817301c403940b3812e02e40398d81016502e60398115002e02e208ac09700420a2403980710223109407682f5083902e60398245039a1ea425980ef012e008414480b881df025c01080db071201cc08180950f3202f438e80c2817316e426780ed0172063a059c0b300e101ce0398195012e193c55e80730157001c50d4073812e193c05580730636025c327861306ee200a055c0ab219a025c3278abd16c102f65fd8c5e8157025c32783771f1e02ac18d40b9813608ba055c377012e193c7c7831f05a6025c1bb864f1f1e19c477081b100420c7c055837f01660a642a8826d1ffa0972059c671213641ba055c0970ce202ac50a909b026d02ae1bb80970c9e3e3c338827f10aa008418f829906ee16e41a389790dd1027656d850715f9026651585071461025e1bb809717d219b41ae82291ad1025e00380970cba005c05540978c7601c41d38048804302cc08a8021010b005c5f44021810a02cc04e80ef004219541a1809f06ee3eec1d74021810a02cc04e864f01de027c1bb9177017a0084304860b0bfa2104101824907c1008604e80ef013e02cc1bb9177017a36040428021084202e404b809912ad02f61a2833b07560b8204bcd81012e193c0f083a304ee068c09740b986ee45dc327809f08be13e457981b707460eac0af812c8043360404280b301de027401085ff0c1a119c42080ef11fe193c1e1820107c1008647f837722ee19c46c0864f09f614bc31b858f07c2210410686ef00ae02f40108134810b02cc04e864f01de027c1bb842501da218c6c081e7027202e40cc80a5074a067413e8057010a04741a18111046102e621281e70caa17d42988fa5065502ce077809d025202e42128d8103ce02cc32a85f50a62)) (q (ReplayFast.packedGroup 6 0x9c74480251c8601cc01180331c6a031c7388ee70d421a742868fdb01ba21bc02d8e591c1e02dc0284033806600c401680271d1200947218039086a01fc03980491b2a365c01e847b091a396406f8edd1d05008e0198031004e3a240118e87077600947218039086a015471a80271d1210d40248d951b2e00f405b8f790d7501561dd8e710e6a106201ec1ab0a8a196c227866909b500ce0138e8900463a1c1dd8039004a390c73484f31a6a1b440488270806300b40138e8900463a1c01c8435038201fc0128e431d1600f470780311cd200cc27280551f26021a02ac0271d1201fc0118e87007210d40e0802d007a101c7074033804e3a2403f80231d0e00e421a81c1005a3a2c01e8e0f080e3a2c0128e43004e3a2401c80231d0e00c4734807f086a0704016803d1c1e0eec04380330eaa09ca019c50b004e36546cb847b1a2e0fbc1f983c71a3e13ec5e9403181c213cc0a98e531a6900b6150804903e5008e0118e59010a02ac01840238046383c0168e69010600cc02d80271d1200e421a81c100fe01cc024853900d60c8a019ce8b091a458a016ce0f004a390c0138e8900c600e2011c0271d1200e421a80251c8602c40b78e8b0a72021401182251cd1008e025803307ee36546cb808301e20ef48b18f19005a12444158022806701a4745808b1cd2020c02a80330dea383a019c0271d1200e40128e4300e6012402d803301960194349806b01b901560128e4300e6396402a8e0f0066032c03286931f8a0222045c0691d1600e40138e89004a390c27982d91a6a383c36580b11fb605bc72c808990de021623d916280d300e40e080730a7201a40ec80c7006101a636a9013086200940448e428073073c0128e431d1a00e4745808500d2383c01991cb0d263f140458e8708022c641de8e59013221ba045c1cf1d1a00e40138e89010a3a2c0128e4300d2383c01991cb0d2a1b2423a809480d3073c7468039010a3a2c0128e43080e01a47438475010e12544a483ef0d5a00a45c880170281021e0128e431d1611d40e780731cb2062c06f874d0cee38d2042ce8b004a0fdc1ff8e0f00d20fe4743406980d202c201ec05b07f6032c7c3803c80d32c640c5403980723a3202ac431016638d201cc0490071011624484da8073122429e8405089e344c05a84da804f009c202803922fa3a3201cc0451cea009c01c80b70d76404c046404584ca015471a8027009201147874055818201540128e4308563a1c02080b9004d015606a8025004e10ac72180551c1e3a1c020809c80ab060420780848073104405e8696804f009c2168e34804f3a2c0128e4300e6009c73a80391d1a0154734842b1d0e11d403487291cb101a627b8f9280ab009c73a80550d6a022a02ac6d700a9009e208808f1d16009472180731b2a0f142158e8708ea101c7758069018611ec72c80271cd2396c4218556804f3dbc1e28f19194a1a5c0438027003603e407b849906b20a0a061c1671d1600947218073009236546cb8ca500ee352c0258e7d000e424c3568e87097e11d445a88f50432229c1be85488073009472180391d1601cc06381c10a72254a034c0251c863a2c6cb8d95009210ac7438475078a3c64652869700e6117c0618e8d0ff201a42278533018a1b6473a40c5834a1522034ce8d004a390c7458e8708ea110434f885f097e01a4807802f17222fd41fd85391c1e059c73a40c389ca00947218073092a13dc72c8e69038615e2060c42d1c6a032474140bd880a101c047ce891d16383c0128e43006601cc216842b1c6a023c743409d80e6027205cc4891d1a02dc3ae86ba816f0094721807308f612346458e5881670094721803900e6396406f81bd015611ec05986b502123b9c299849d1d16103c26d86a907e602d6334887e8167009472186a11ce102ae0128e4310de23dc35d408b804a390c07080731d161f4c045408d804a390c21680899ce238d202ace83004a390c07081bb0d96065c27280491fba023403980cf00aa076474282b901123a2c1e284051e46105469e40898a66022429c85291d19023603982c11d0601547424089804a390c0448e0f0196089c045c42b1d0d02260e780250936062c72c8e4301c201cc0588e870fa61ac47e2855708f6348a02ac0cf130d0146204816f12b1013621d8020807b00dc8e54025807a3a1c0128e35035a39d40d38e69037606bc010853300e636546cb804d1c1e00dc06581d90dae3ffc03283fb00a901360128e35034e39a40d7804d004201241038e8b080e01dc0b08e5901ca14cc6ca8d97085a3a242a08e8d09e611f421a82ac807b0094018c4311c69009601e8e690352009473a80511c1e00846ca8d97006201562a28e8a806300c40628d951b2e02342a086a31d1a1b34291403d804a39d40288e0f00620314010853300e625442b9402580a2383c01e8e870042068473480251cb2057c23d916103c6031402d853300e6150c2158e8d1d1204ac27982a10f5632ca012c0730386150c2a38e8d1d16209435d8fc322ce13cc0124051804200f474380510a6601cc205808b1ae6396473a83130dae3f6c1de805501320222028c0c71cea078c058403d804200f406280c71c1e39d421d8d72807b00840288e8b0166396401e853300e6151c05540b380a23a2c01e80210a6601cc074816519f23a342a38e750382) (ReplayFast.packedGroup 6 0x10e0568ce119aa0a2c66e40378022098201ac6110a8e3c4a018c21913a900a601a8cbf008632aa008c053009a015c01b80850c2617cc30883fd000a0fe408682550afa330c6578029194200c41a48a1d03060d6c64e8ca700221dc465d4031810a00dc30986590c22185415e84e30a8e02ac01880a080af00dc04286130be6184465f83ff1bea015c014835b01fe34ca086c6130bea17c4308800504aa164202bc0850c2617cc30883ff1bea09540148d3300ae03fe15e806b0296359202bcdc51b3603340a183491bda0e4c6f24037806e375c029c057009f184c20084ee806f03fc30986590caa18546de8cb71bc20aa401b826503fe0ff488980850512013c0298ce501660a342028dab1bb60adc23a8155027623ea07fc6130cb21954308861504ca16340ff80ff19ca36f465b8c57000a192434a84052026376c23a80b300a60a2457c40ff83fe184c30a804f0bb217d414a8093885a16da01ac037006a360a009c093002502ae05583fd01fd02ae0558cbf02a23452084c2430041041e2ca80848203132c01040ff9942271465340f98c460e2479e40f7870e0b441768f5b01171cc41d083870e2a1cc43cc8f271ade022c1cf8f371fa20acc067851b01d103d623f80ca81e71d3440f81b881e346844c2810f136d03be4c28ade81a73f4479b8439070e0b4439687110d1e0e7c1d08db11e4e033c0e080d280b3016407b890301ea2d2400389fb029a14cc16e8a7301e21c1c7ad8ecf0e6203bc07940f78042118c02c40f597b20c94182805980b20cb2079c865186a3cdc1c388511fa210e41cf80cf03820aa407040f1a17a2f6202ccbd9002e29cc61a8505182e01c402c8ae881df14145ec40ed807a2cfa075c9851b61003e00784ae81d3003c41e40e5801e411200ac00f0029038600790c481bb003c09e40db801e34e206ac00f2131034e0078dd88197003c76e40c9801e349a063c00f0f9103160078fec818706245bf40c1933e3d3205ed11100e102e62318020816f371c0bb40af807a316a056c0ad051e0a446d340ad9aea0a346bc409f8caa19641d98788805305c4202848d013e00a4554861109c102863b282fb1045027e202848d07dd01fe2f690d880fb0fc406c91b080f702c40f483770ce601ec07e81b9085a3b8427d80f280f730340f48377163e01ec16b850515561c1c62c8df300fa2bdc64c407d836a10b427f407b894a22840ba4079807a24a2018c09f0ec5003e03c8017015e20b405e807d006201ec763871f1e6601e433e807f0c3e1c544db80a1001e02b405b8593200e22c205bc07d00f200c403d8ec70e3e0254444407b818601e403d807d000e1f546568213005e32c440040af817202bc03d807d006201e430c836f0b7201fc3cc8dd50f0a1cc47a891430a7220146a487fa815f01ec03e803100f218641b7807f0e2a030c2d0800f015e02b44db80b70cf902e6010807f0f3200c43f68fd10b7201e405c881d0b3210ec40840b9818601e4004c83b0856002203fc00700fe084c05c407f80f2005c38e8f5b006201ec03f40b98172030203fc0c50e8a3cac03f40c58fae36c43f640c18e3a01e400382f70181030e03880788173056c03c407f800e1f52018c0c5000e01fc018807880ff0314061807900fe091403c807b00fa01c44428827017232c2062c07900fe10f404280710b2e1d3c1da40c3802e01e2060cf310fc101fe03c801700fe0b9c3f88079018620e404a871f0181030e017807881831f6c795880c817b001c3f540bb89ae07f205cc213195901e603c80210882227a03cc079004102de4a68583130501fe00387da80f301e400380b908c602dc2f4866b00fd02de05b80b988821f9205bc0b9020a02dc2208826817311043d9407f90661e9c42688131e561c7c38b84b120161fd203cc0210ce601e443a84d309ae02ec05c837703d200cc03f87c10f721e8c08280b70f7d01fe03f8653017a193c6b086831fb23dc205ec6111dc502e643a84d709a602ec144837703d200cc7e9807d1ac21d04340407980f2083c01040798f9a01e444c80210ce6001c3f380b90e0e225408b83430f6a201c85e885c817301ec6f98371105101e63e6802100f201f416d8887000e2dec3f38413100d02de6718f2a816b0af404240b39a1a343c32d40b1800e023204bc097000e00b408283c0812f025c49040ab9caa38340a38e40813b0b443b78f3e813300f446940959e660d02048c54d0aed023e30f9090811b00c4510408b8c560492044c3830321021e19f8926810b00f407a408385ba0082039c71d0d3101ae2a38fac80d332641c18b7c80cb22bc49b810512e9018e2cb80f480b709440174055807a22ea028d14d0aed01263108dcc807b11040104039800e26ca019c74d05f100c64f890f3004201c401c803300620aac2dc8130807300c432782f2806727c425b8487087603d2018c2f7142500ae2998020803f00ac00f8236805b332451040278eda2312012c4b119e63802011c265004639d420380250a8e06040f786a8804b101c0118e751b2a365c01291631dea012c058863302ce13bc11a8591208e214c0ed8f59230e1a9a012c0251c863a2c7438475004e3a241dd8041004639d4039802d02ce396406f81090d6e1b9c1fc83d4805b00947218e8b1d0e11d4203807307f22382011c031080a00c401680390382))) (q (q (ReplayFast.packedGroup 6 0x302008c63b0dfa2da40468b0b152e071c00888830c3201c42d082c5058e005400281031f621e641458126800b08e4038863b0dfa2da40468b0b152e004463c8561065216e4883800518561c1c2558ee507c5005611f8369060610e42e381c10dc6031a008c61900e2168431d806300220b1c00a80190efe009c7a64013952e220c5b480710026018c00fc01f002301241cf85830021007e30c863b002a0a8c00c823f06d20c0c21c801d819e006e0e080c4803308e42c1814f04263ec200ac63b1272445c38f82130e2e41d40a740138c32168463c85610026005449c811b23421c7c391871d0e2e1e843988f4d011e19847b1812307420a940a480df0872032a00ac5a104d216cc2dc8fb10e7e08fa009c6191b9a1bec33e8dcf087207dc15740118e661c5c7a64005811a30ac54b81c70335000e00884070032004c00180110c2617d42f88611000a09642c84013810a004c01183f91bad004e00186550bc6004c00180110c2617d42f88611002a013403a80471bb6346412c8028802b004c0088611002a05bc37840158006004430985f50be2184400d40138006004430985f50be2184400a80130032006e002859104b2376a00cc00311d9005600a8011081214f40224015800600442fa8611002a006400d840f09c20964883807c8037006400880d90be217dc24c840707e9006600a80030caa178c008818502fe152c35440158022006c03a801b0032004400a88e70316000c32a85e30022184c2fa85f10c2200142c8825700a5006e00186550bc6004430986590c22376c696840f040e01ac05a80b3028a357a00cc01102f6376a00ac1811bb5000e0018013880e0042001c01f0022021400d818502f2000c68c83f900463452001c01b003e004400c865900260a7c1ad8349052e09a40c28003002a16e432a86110c2a00744f98a6d01da0b4401680310a96142c608866515c100b6308861317fe361c2b88032803b006c00f801100321964009829f04b20344040828902da06140a18003010a00b46b58dcb1a6e367c13a80a71bd5006612d80108027004400f801b02f2061404280150c26184400e8013132e25d41e98019005a00ce2188df4803310c468a40138006004400f801b02f20d6c1a48015003233fc6848cfb00260a2c1ce8d051a0e344200cc0030022007c00d817906b60d240c28085002a00cc00980350032008201acdcb009e0a2c6838db4806702146c3803700330064220849f09890076008801f003605e4001918e803700cc001c015003e004432c86110c2a035c0bf825b1ae601dc3a6801d00960a7c001806500860aec14085af0865000e32c829f0c26184467f8d091a2a000c2b88291132d005600f80110082073c0bf8015002201843098615002e098c02d8c01123e285c54d810502ba1b148294015802a007c03385b91da60044020817f01ae184c308885300e2005c3c4801b009a00d40d68d190f2e0c3c04b40358736372c67882a70ead006e008825b0812361a00ac5b9003e019c76980110082096c0bf80d7010a35cc03b874d0036012c12c8017075a165c02b8015006a361a00ac03b1b8a34a46848d9107a2005201dc2a700da00ec66c406d83ea244480f87011ff633ac23b800280cf007c008804102fe016e00886130c2a098c2ed84070109013e6f58dcb073a35aa020c04f00b6010428585b90c260214033869100e216640c685cd1909019e255801880b7007c008804f010a00cc0c281791a3212dc02bc61300e216642cb8bfd0b9a2fe2019c0110cb21854019404f809a007c008804f02da05e47bd404f80820044116801f002e027a026c40f00210106010801f0022196432a854b01b2103c0c280f2803f007c01040238022184c3e1401f8876004400f8dd70096013a00fc6110882184c002857d0022036404286590caa18541fc8ddb0b1a081c011825f21f602cc265816f00823bac1268d2d0772007c14a80df03f236aa022c611008900de6c3803119fd004601e8010806318447b9847b003100b624f80188053164404b40138c26184430a803116d500463098611002201ec02b80a10026330c026802907d6124c641402980220284009804d04c2184c308802c802701ec02b80a10022184c30880291b9635e46e2857104c2004c016c0ad1905004e309861107d6004a014c01104c2015c1fb8011014200a406680670d361b7c01b802c802710ec00940378afa0fdc2cf805b0b3900b601b805707ee004405080290c26184430a802d0c9202b403682a91906444c10c80aa80db02b4308803700ae214c0088093056e3b1427a8ed500d9024e3088613190617d432c8615052e268487580431b16024c2ec40ad8bea005c03882bf10b502ae2388d82806f015c1fb8011014200a406680670d361b7c343807b1b0e37d42b880370156184c3088c83038a005c7628db481570fdc2be859c8143100402bc07b0022184c2fa8611010a001413080ab014210ac21880570b1a16c2055c3f907fa330a050ccbf07fe37d202bc659053e184403886b900ad01ee00886130be21844202800504ce0984128858d0142138c3c4853d1082044c038807a814305f41ad805280af010c4d040538c261844002858d04a201ac2fa8053085a16c444580710c26184435c89a1063a0e4c6bf8dc1051636ba029c101049901366558571197d) (ReplayFast.packedGroup 6 0x135c002406f9e720012036c66b000901ae320800480d318b4002403b801a00ea033c00d01d901960068b6880a300345ad4049801a2372023c00d13a5010e00689d6806f00345bb4035801a2932019c00d12b500b60068ac0805300142f4803680470d840024017801a1d6c88640158bd20012009c00d072500460418004801b003401040058042003401e8029007a02c401e8035002e008c0248023002600b416980051ece35f413481930a0a01444c48010800b008c19a8013005a0b4c173871f1e6623142828213008600cc023800480270b4c1738335002644dc8a7826d0426010c39080050e12421400a403380520b9c032805100de00440c980331fde010c002401180a2004430483a480cb01442b08c530b6e16e4134815880c701441d2404b82e612c2023c62100290116168862506d100ce2ad80510b6e370c41d40159bde0112006c895000e0c14006867306ee083c019836d005a0dfc8128015002602340b58022803301fc404400d83d219cc5bd800d06fe0d9407e83050ce6045c0258007041e011c22081e906ee06cc0c982ef000a023410c81051fde0062030c55f0f35016e270866b09c20cdc322405789720212029c4ad01090046280801080a31094008404f8c9e0042026c3870115010631580a8805b0084220802c800b0014020404b800a01e2024c00500d1011e0028064808b00141964043800a43aa01ac00516f900b60028c928053001464c4023800a2c7a00cc00515c1005e0028c0c802700144d0400989fa0042002c009017a0012007c0cf055200b2004c021000a01c416d800500e2003c00484410052005c0ad82130032004c526802314ea128419c402382b6084c30c81fb002e110446381e30ab601442658023010a12dc19c4023a08e03ec1ec401382b6084c0098ff68033256c4a287cb037e021c7308031215e10e415481cb0031004e25b8034801f01c40028017001e084c0148441155a36c4388878d0012403401a4009801211046074009800a002407682db00e1002603880050882103401480950f363f442dc8008801f0b2400940058042005c00784470086005c17b8023000e0012021c01705ee003c0108447190900ce1bb8032808300f464140158ce2005201fc0a5002100be008864f005d00ee01e8b4a806f439402c400380060ac2019c00303ad00be0018ee2802b000c32d401382b6003e0178023010a00540038071001e03b45b684b70dfa1e54769850b0b7214144868010801f050c00787df135e285c4f68387096e403465a87951da61e143c1878d0a16070421c871d1d9e1cb487780cf055203a4827850f13f200443f189b1137d003e001800f028601c437e8013093612dc0108a65180225bc56c81e30066061c1208bfc80673d6c38e810b07c63b1c32b828b20c6152a009c6fd00e2168400987850f061e347ad871d0e161cb41f18ff3007e0ba435e83a1073e033c30f808f1e9a0c440de82a501e22c3c82188150f2a00b621c80e8801f01c4326828906fa1bf401680130f0a1e0c3c68f5b0e3a3b3c38583e304260a5c13489391466206c58780d31e9a1e5411e800e805b000c25b80211e022ff200ac023010a176c00a80298c76001c01084410119005600987830e161e147ad80290c3200b41448033002a299421b80ec8067004c3c6872d0f061c2c76788c30f5a112c46d8f371e9a43bc152800e805b00a4009878d0e5a1e0c767802d11861eb422588f51156236c79b839f1da632d40e082c7058a10e428380e8805b1864009878d0e5a1e0c38587851eb600540768a6519a221440a28f3e80532a6c48f830b1801008e0018377005a008200ac0130f0a3d6c46a90bd1465004e7a891a8802300a400a8b55002200a400a80130176008a009c013002a00a4521800713960b4405788d900662d140768dc70e2a03e455b40338052005400885e9004500a601083050021008e5a7850701d90056003803d1406005405c8010802b00ac01e802117ce004c01180110cd600a408280af217a026c013805f099203dc00a403185a20e1c3454029807a242a00fc0cf01c1004e01082dd002302bc019802900e201041d38011188e165c042801f087630f2008c029008200c401d807100220a2401983a714fa2bc416a8b51070e456c2e68c530ac209a4352836b0026454a00fc033005200c401d8071074e01045a8904314f90046020801115e20bc400f4011803e0104021801105e200da021c04100620bc45a8401f808200a40388033074e25fa008c03b008200441788a7c802300c401d8011008600a42cb808507060b4c0208071222221a400f4043808226041788c4680230e0c1698041005200ec03880330afa456c1348f67222e1c8c38e82130f421cc40ad8dd502062c248a18a7d087207040728010808300a4017803b802e00a201bc007140100ce01480710052005c0198c49005e00a2019c03116aa00a40198017150100d65028084806702bc01480071406025438f879b1fa216e46cc826922e62bd2018c021000600a41bb802d8ce60d3a014c03d18b1009e1c387071eb63b3c3988f370ebe0e82011c03d1501006606780c4802b00f460d401387120b5438f87230f0e1c5c3d08f5102460fac60a40119e9a08fc38a85b900e5001637e863b011a2c2c0e38013152e18ec0468b690dfa18640088dcd000a)) (q (ReplayFast.packedGroup 5 0xe42dd8aa50b72366465882690426445c51c40058002004401e80348003001c0028001008e10f400085bb091e15f42dc8008800b00ac00080070046015400283870afa04244fe80210242014c00c855f0a161ccc1d081cf138201d2002c001000e008c015843d004201cc4f8830700aa27f40908387094604fc0098e628003160c00082d10b8600141c38f27008a1c5438b8f5b0e6636c400d839e800b00042a782d10c42001418687150ef6019c229802c800b16e4002800c801332941f883c90b610006004800100160074016c03b00570054010401d8afa11ec1f9400b887600ac0284009800216ec01e80370b72366413480090e0e37cc8b9802c801326d46d840018b7615f4004802300160b443838f330e160004793400b807a36c41098cb1124a42f424b40018c42170c2e0800100be161411d800b19a20e1c399879b07420e7c79b82c703820b4429b801d1e7e1c1c33f847f09ce038200ec14501d1002e1c382d10e2a1a3c38b8f5b0ef61e843998db11e7e038c79b83a1073e085c0e082c701aa036c36d845b08ba14dc28f400980020b442dc80091e4e002c0194009870e0b442e085c30c421614004871f0e3a3ccc38b873119a20e84359801c801318842e185c10002017c2c280310046017404c917300120a2c6e7405d8c42170c2e0800100be161401883870b72016c79b80090067001458540098a160e1c1689035130a064c398877b18661144004403185a20bac0188e61215e249c38381c1058e37cc33f80e708fe03240ea80e109e2115481a8ad8803b0e1c168871f0e461c7479986c30f421cc479f80e31e6e0e8407a839e80171c5438b8f5b0e3a1ccc07540018b7616e4000800b000a0192005c03d006e4444019400185a2170c3108387003a0174000800b01460c447308717043a1ccc36e84c7073d00761c382d10b82170c310801d0b063c9a00ec68f0e2e1e843998663074200741cf405b85a21e643cd87a11eb61c5c39682ed144a3342021c06b0085008e01180428037153c02d82150436033c0388219070e0b44312801b00be0c4404e87150ef60b2c343853708de139c284401b819e006c02d407183820b4431284390a263f443cc879b1eb61dec38b8f3f19a2051406e86d70625016e2a7838705a218948578f37060620246b38dc9042a086410d8799047a06f40678f5b1e7e1acc06e84c6801f00c48578e61037e249c0e0805d001d010e010805b00ee2704021405b808601dc038807300b501d6036854a808701d40104017802e1d1c021400d801a030a002c2cd000901ee006837280f3438c0024077906e001203ac64b000901ce269800480e3) (q (ReplayFast.packedGroup 4 0x14c4f34005944628644fe8005024201846a74009802226ca000c007000227c401080130002001c4e18001000e24d400880390012002e01589fc80130b5402389f10a0a114c0258025008209a4247854d007d00060088009000200d2004c021001600ac0048001002229d4006801380da1414017400d8c46114c4a28a39038e0e0c16b8dc702361c1c3cc826d1be627d40448aa4801700040088a6a801300040088aac80030b440008067005600ec090862b08a6128c05b40019e7e1c1c7ad870b0e6200040058f3f0e0e000400484a300ae0084234801500f200a434485fd210e30ba005ccd1070e02fa000c00100133cfc383870b004200545ee81210962334457140019e7e1c3c39287070e160b4428280210a0e005400084790bce114c1888c3b1e7e3d6c39887070e163b3c668809b1e6e3f441c3811f08720acc1cf801f0741000601080151e7e1c1c767871105a20f3c23680090086002c006809b0c4a3f4411c85ef0b7200042a6859100b1003601080151875002e3838f35024218ac2424009804201b479f87071e6a009c03780690bfa185c2d58021002a01642ba8689185d000e0038002800b001421e8001002229ac00080110b762a94002857d004201e428285fd00c500160088001007a00140838a96800b00140008011007a) (ReplayFast.packedGroup 3 0x210882008c00088fb0042005448284531256188c3d88533000e015400280030022231c168800f009a084c048877a800b000402440038002001c02a892b0006004446340038092000c0ab80988007246c02488fb115a0864283800e8003001c008800300020414607800300020414033800514d600242ae802b17b900260008003020a019c02d8fd11e9610e416888570e2a1c5c7ad871d0e660bac1d0839f03a2074c15480ef018900160018001020a01ea001c0030022005a001c021087600241838021002a003400581211446001400c80690a2e013c001400d80ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32020 : (runProg 6 (evenMask 217) (s32020,get4 s32020 0) p32020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h79 h84 h88 h93 h99 h102 h104 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s32020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4347,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5391,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R (R Z5778 u106 106) u127 127),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u121 Z2957 121),Z6692,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5485 u56 56),Z1072,Z1072⟩,⟨(R Z2210 u35 35),(R Z5859 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3322,Z7535,Z3322,Z3322⟩⟩,⟨⟨Z450,Z4869,Z450,Z450⟩,⟨Z1338,(R (R Z5569 u56 56) u93 93),Z1338,Z1338⟩,⟨(R Z2346 u110 110),Z6116,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3547⟩,⟨⟨Z590,Z5287,Z590,Z590⟩,⟨Z1554,(R Z5652 u127 127),Z1554,Z1554⟩,⟨(R u52 Z2617 52),Z6368,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4405 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R Z5415 u56 56),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1902 102),Z5797,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3029 57),Z6888,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4724 u56 56),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z5501,Z1129,Z1129⟩,⟨Z2245,Z5962,Z2245,Z2245⟩,⟨Z3375,(R Z7701 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z503,(R Z4895 u56 56),Z503,Z503⟩,⟨Z1376,(R (R (R Z5585 u56 56) u93 93) u127 127),Z1376,Z1376⟩,⟨Z2425,Z6176,Z2425,Z2425⟩,Z3594⟩,⟨⟨(R u78 Z679 78),(R Z5310 u56 56),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5678,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z6436,Z2719,Z2719⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5434,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5820 u56 56),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3107,Z7074,Z3107,Z3107⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),Z4801,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103)⟩,⟨(R u71 Z1175 71),(R (R Z5518 u56 56) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,Z6008,Z2261,Z2261⟩,⟨Z3428,Z7814,Z3428,Z3428⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5216,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1424,(R Z5615 u106 106),Z1424,Z1424⟩,⟨(R u104 Z2488 104),Z6240,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3668⟩,⟨⟨(R u7 Z714 7),(R Z5336 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5698,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z6498 u88 88),Z2842,Z2842⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z141,Z4595,Z141,Z141⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5465 u106 106),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u121 Z2123 121),(R Z5840 u56 56),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7254 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4839 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5549 u93 93) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2292 u106 106),(R Z6058 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3500⟩,⟨⟨Z574,Z5249,Z574,Z574⟩,⟨(R u84 Z1440 84),Z5636,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2544 121),(R Z6312 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3780⟩,⟨⟨(R u78 Z796 78),(R Z5360 u56 56),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1754,(R Z5761 u106 106),Z1754,Z1754⟩,⟨(R u104 Z2912 104),(R Z6566 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5397,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1853 99),(R Z5784 u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R Z4691 u127 127),Z247,Z247⟩,⟨Z1076,Z5489,Z1076,Z1076⟩,⟨(R u99 Z2220 99),(R Z5863 u56 56),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3331,(R Z7591 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z462 u14 14),Z4876,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R Z5573 u93 93),Z1358,Z1358⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z6126 u88 88),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3564⟩,⟨⟨Z594,Z5292,Z594,Z594⟩,⟨Z1566,(R Z5666 u106 106),Z1566,Z1566⟩,⟨(R u99 Z2655 99),Z6392,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4415 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z5419 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1923 u103 103),(R Z5801 u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4776,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5505 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z5972,Z2249,Z2249⟩,⟨Z3384,(R Z7738 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z515,(R Z4901 u56 56),Z515,Z515⟩,⟨Z1384,Z5590,Z1384,Z1384⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6190 u88 88),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3610⟩,⟨⟨(R u78 Z684 78),Z5314,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1644,Z5685,Z1644,Z1644⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6452 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4501 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z5438,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z2074 104),(R Z5825 u56 56),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3121 u116 116),(R Z7134 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4812 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5523 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2274,Z6026,Z2274,Z2274⟩,Z3443⟩,⟨⟨Z550,(R Z5222 u93 93),Z550,Z550⟩,⟨(R u84 Z1428 84),Z5620,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2500 104),(R Z6256 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3716⟩,⟨⟨(R u7 Z722 7),(R Z5342 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5703,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2850 u56 56),(R Z6512 u88 88),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4240⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4625,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R Z5469 u106 106),Z1023,Z1023⟩,⟨(R u46 Z2137 46),Z5845,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 Z3301 126),(R Z7322 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4845,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R Z5554 u93 93),Z1296,Z1296⟩,⟨(R u46 Z2297 46),Z6068,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3506⟩,⟨⟨Z578,(R Z5257 u127 127),Z578,Z578⟩,⟨Z1464,(R Z5640 u56 56),Z1464,Z1464⟩,⟨(R u121 Z2551 121),Z6328,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨(R u78 Z800 78),(R Z5374 u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 Z1794 99),(R Z5766 u106 106),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4375 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5402 u127 127),Z859,Z859⟩,⟨Z1871,(R (R Z5788 u106 106) u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4703,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1088,(R Z5493 u127 127),Z1088,Z1088⟩,⟨(R u99 Z2230 99),(R Z5868 u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3341,(R Z7643 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z477 78),Z4884,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1365 u28 28),(R Z5577 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,Z6134,Z2407,Z2407⟩,Z3570⟩,⟨⟨Z598,(R Z5297 u127 127),Z598,Z598⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5670 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2661 u116 116),(R Z6406 u88 88),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z5424 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5808 u56 56),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4783 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),(R Z5509 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3412,(R Z7763 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z522,Z5201,Z522,Z522⟩,⟨Z1389,(R Z5595 u56 56),Z1389,Z1389⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6200,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3615⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5323,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1655,Z5689,Z1655,Z1655⟩,⟨(R Z2766 u118 118),Z6460,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4037 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5444 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R Z5831 u127 127),Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z7179,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4822 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5530 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,Z6036,Z2278,Z2278⟩,Z3449⟩,⟨⟨Z557,(R Z5231 u93 93),Z557,Z557⟩,⟨Z1432,Z5626,Z1432,Z1432⟩,⟨(R u57 Z2512 57),Z6280,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩,⟨⟨Z764,Z5348,Z764,Z764⟩,⟨Z1714,(R Z5707 u127 127),Z1714,Z1714⟩,⟨Z2858,(R Z6532 u88 88),Z2858,Z2858⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4649,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,Z5474,Z1044,Z1044⟩,⟨(R u46 Z2147 46),(R Z5850 u56 56),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3305 126),Z7367,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4859 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5560 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6086,Z2308,Z2308⟩,Z3522⟩,⟨⟨Z582,(R Z5273 u106 106),Z582,Z582⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5644 u56 56),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2576 52),Z6348,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3823⟩,⟨⟨(R Z809 u79 79),(R (R Z5379 u56 56) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5770 u106 106),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u121 Z2949 121),Z6600,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R Z5409 u56 56),Z882,Z882⟩,⟨(R Z1893 u38 38),Z5792,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3019 57),Z6884,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4715,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5497,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2238,(R (R Z5872 u56 56) u127 127),Z2238,Z2238⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩,⟨⟨(R Z490 u106 106),Z4889,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,(R (R Z5581 u56 56) u93 93),Z1370,Z1370⟩,⟨Z2415,Z6154,Z2415,Z2415⟩,Z3579⟩,⟨⟨(R Z623 u14 14),(R Z5302 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5674,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2680 52),Z6416,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5428 u56 56) u93 93),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5814 u56 56),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),(R Z6992 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4793,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5514 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,(R Z5992 u28 28),Z2257,Z2257⟩,⟨Z3422,Z7775,Z3422,Z3422⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5207 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1393,(R Z5610 u106 106),Z1393,Z1393⟩,⟨Z2461,Z6220,Z2461,Z2461⟩,Z3633⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5328 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨Z2825,Z6484,Z2825,Z2825⟩,Z4191⟩⟩,⟨⟨⟨Z87,(R (R Z4579 u56 56) u106 106),Z87,Z87⟩,⟨(R u84 Z1004 84),Z5449,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2095 57),(R Z5835 u56 56),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7217 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4830,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1254 57),(R (R Z5545 u93 93) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2288,Z6050,Z2288,Z2288⟩,Z3472⟩,⟨⟨(R Z569 u28 28),Z5243,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1436,(R Z5631 u127 127),Z1436,Z1436⟩,⟨(R u121 Z2535 121),Z6300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3755⟩,⟨⟨(R Z780 u14 14),(R Z5353 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1741,(R Z5756 u106 106),Z1741,Z1741⟩,⟨(R Z2874 u103 103),(R Z6548 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,(R Z5480 u127 127),Z1050,Z1050⟩,⟨(R Z2160 u58 58),(R Z5854 u56 56),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R Z4864 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5565 u93 93) u127 127),Z1325,Z1325⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,Z3528⟩,⟨⟨Z586,Z5280,Z586,Z586⟩,⟨(R u126 Z1544 126),Z5648,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2611 u118 118),(R Z6358 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3833⟩,⟨⟨(R u1 Z823 1),Z5384,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1832 52),(R Z5774 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2953 121),Z6628,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5394 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1846 99),(R (R Z5780 u56 56) u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2958 121),Z6700,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4681 u56 56),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),Z5486,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2212,(R Z5860 u56 56),Z2212,Z2212⟩,⟨Z3324,(R (R Z7578 u28 28) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z454,Z4871,Z454,Z454⟩,⟨Z1339,(R Z5570 u93 93),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6120,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3548⟩,⟨⟨Z591,Z5288,Z591,Z591⟩,⟨Z1557,(R Z5663 u106 106),Z1557,Z1557⟩,⟨(R u52 Z2620 52),Z6370,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4407 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z5416 u56 56) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1903 102),Z5798,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3030 57),Z6889,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4732 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R Z5502 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z5964,Z2246,Z2246⟩,⟨Z3376,(R Z7727 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z509,Z4896,Z509,Z509⟩,⟨Z1377,(R (R Z5586 u93 93) u127 127),Z1377,Z1377⟩,⟨Z2426,Z6180,Z2426,Z2426⟩,Z3596⟩,⟨⟨(R u78 Z680 78),(R (R Z5311 u56 56) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1635,(R Z5679 u127 127),Z1635,Z1635⟩,⟨Z2735,Z6440,Z2735,Z2735⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4457 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5435,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5821,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z3118 u116 116),(R Z7097 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z334,Z4807,Z334,Z334⟩,⟨(R Z1177 u88 88),(R Z5519 u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2262,Z6014,Z2262,Z2262⟩,⟨Z3437,Z7850,Z3437,Z3437⟩⟩,⟨⟨Z546,Z5218,Z546,Z546⟩,⟨(R u84 Z1425 84),(R (R Z5616 u106 106) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2489 104),Z6244,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5337 u56 56) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5699 u56 56),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2843,(R Z6500 u88 88),Z2843,Z2843⟩,Z4221⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4596,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5466 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2125 121),Z5841,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7261,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4840,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u106 106),(R Z6060 u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3501⟩,⟨⟨Z575,Z5251,Z575,Z575⟩,⟨Z1443,(R Z5637 u127 127),Z1443,Z1443⟩,⟨(R u121 Z2547 121),Z6316,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3799⟩,⟨⟨(R u78 Z797 78),Z5361,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u102 Z1757 102),(R Z5762 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2926 u88 88) u116 116) u118 118),(R Z6568 u28 28),(R (R (R Z2926 u88 88) u116 116) u118 118),(R (R (R Z2926 u88 88) u116 116) u118 118)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4369 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z5399,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),(R (R Z5785 u106 106) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4695,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,Z5490,Z1077,Z1077⟩,⟨Z2222,(R Z5865 u127 127),Z2222,Z2222⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z467 78),(R Z4880 u56 56),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1362 u28 28),(R (R Z5574 u56 56) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z6128 u88 88),Z2401,Z2401⟩,Z3566⟩,⟨⟨Z595,Z5294,Z595,Z595⟩,⟨Z1574,(R Z5667 u106 106),Z1574,Z1574⟩,⟨(R u99 Z2656 99),Z6398,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R Z5421 u93 93) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5804 u56 56),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4778,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5506 u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,Z5974,Z2250,Z2250⟩,⟨Z3385,(R Z7740 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z517,(R (R Z4902 u56 56) u127 127),Z517,Z517⟩,⟨Z1385,Z5591,Z1385,Z1385⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6192 u88 88),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3611⟩,⟨⟨(R u78 Z686 78),(R Z5317 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1651,(R Z5686 u127 127),Z1651,Z1651⟩,⟨Z2757,(R Z6454 u28 28),Z2757,Z2757⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4503 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z5439,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2075 104),Z5828,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3123 u116 116),(R Z7136 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4813 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5525 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2275,Z6028,Z2275,Z2275⟩,Z3445⟩,⟨⟨Z551,(R (R Z5225 u93 93) u106 106),Z551,Z551⟩,⟨(R u84 Z1429 84),(R Z5622 u56 56),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2503 u110 110),Z6260,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3718⟩,⟨⟨(R u7 Z723 7),Z5344,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5704 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2851,(R Z6518 u88 88),Z2851,Z2851⟩,(R Z4241 u56 56)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4631,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1025,(R (R Z5470 u56 56) u106 106),Z1025,Z1025⟩,⟨Z2140,(R Z5847 u56 56),Z2140,Z2140⟩,⟨(R u126 Z3302 126),(R Z7353 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4846 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5556 u56 56) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),Z6070,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3517⟩,⟨⟨Z579,(R Z5269 u106 106),Z579,Z579⟩,⟨(R (R Z1469 u30 30) u61 61),Z5641,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2556,Z6334,Z2556,Z2556⟩,Z3806⟩,⟨⟨Z802,(R Z5375 u106 106),Z802,Z802⟩,⟨(R u99 Z1799 99),(R (R Z5767 u106 106) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u57 Z2946 57),Z6586,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4383 u93 93) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5405 u56 56),Z864,Z864⟩,⟨Z1883,Z5789,Z1883,Z1883⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4707 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5494,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 Z2232 99),(R Z5869 u56 56),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3351,(R Z7648 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z478 78),(R Z4886 u56 56),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1366 u28 28),(R (R Z5578 u56 56) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,Z6136,Z2409,Z2409⟩,Z3572⟩,⟨⟨Z599,Z5298,Z599,Z599⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5671 u106 106) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2668 52),(R Z6408 u88 88),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4431 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z5425 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5809,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5511 u93 93) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3413,(R Z7765 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z523,Z5202,Z523,Z523⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,Z3616⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5324 u56 56),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1656 u88 88),(R Z5690 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2767 u118 118),Z6472,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4039 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4564 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u67 67),Z5445,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2086 57),(R Z5832 u56 56),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z7185,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4823 u56 56) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5531 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6040,Z2285,Z2285⟩,Z3469⟩,⟨⟨Z559,(R (R Z5234 u93 93) u127 127),Z559,Z559⟩,⟨Z1433,Z5628,Z1433,Z1433⟩,⟨(R u57 Z2516 57),Z6284,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3747⟩,⟨⟨Z775,(R Z5349 u56 56),Z775,Z775⟩,⟨Z1726,(R Z5753 u106 106),Z1726,Z1726⟩,⟨Z2864,(R Z6534 u28 28),Z2864,Z2864⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4651,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,Z5476,Z1046,Z1046⟩,⟨(R u46 Z2149 46),(R (R Z5851 u56 56) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3306 126),Z7392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4861 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5562 u93 93),Z1316,Z1316⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,Z3524⟩,⟨⟨Z583,(R (R Z5274 u56 56) u106 106),Z583,Z583⟩,⟨(R u126 Z1539 126),Z5645,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6352,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z811,(R Z5380 u106 106),Z811,Z811⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R Z5771 u56 56) u106 106),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R u121 Z2950 121),Z6608,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4397 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z5412 u56 56),Z884,Z884⟩,⟨(R Z1894 u38 38),(R Z5793 u56 56),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4716,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5498 u127 127),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨Z3357,Z7659,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z4891 u56 56),Z493,Z493⟩,⟨Z1372,(R Z5582 u93 93),Z1372,Z1372⟩,⟨Z2418,Z6160,Z2418,Z2418⟩,Z3589⟩,⟨⟨Z625,(R Z5304 u56 56),Z625,Z625⟩,⟨Z1606,Z5675,Z1606,Z1606⟩,⟨(R (R u52 (R Z2688 u20 20) 52) u56 56),Z6418,(R (R u52 (R Z2688 u20 20) 52) u56 56),(R (R u52 (R Z2688 u20 20) 52) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5429 u93 93),Z932,Z932⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5815 u56 56) u127 127),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3071,(R Z6997 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R Z4796 u56 56),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5515 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z5994,Z2258,Z2258⟩,⟨Z3424,Z7791,Z3424,Z3424⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5212 u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1421,(R Z5611 u106 106),Z1421,Z1421⟩,⟨(R u46 Z2467 46),Z6224,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R (R Z5330 u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5695 u56 56),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2836,Z6492,Z2836,Z2836⟩,Z4192⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4580 u56 56) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5451 u56 56),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2097 57),(R (R Z5836 u56 56) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z7235,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4832,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1265 121),(R (R Z5546 u93 93) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2289 u106 106),Z6052,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3489⟩,⟨⟨(R Z571 u28 28),(R Z5244 u56 56),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1437 84),Z5632,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2538 121),Z6304,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨(R Z782 u14 14),Z5354,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1744 102),(R Z5757 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6554 u28 28),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5481,Z1053,Z1053⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z3319,Z7483,Z3319,Z3319⟩⟩,⟨⟨Z436,(R (R Z4865 u56 56) u106 106),Z436,Z436⟩,⟨Z1328,(R Z5566 u93 93),Z1328,Z1328⟩,⟨(R Z2342 u110 110),Z6110,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3531⟩,⟨⟨Z587,Z5283,Z587,Z587⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5649 u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6360 u88 88),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3835⟩,⟨⟨(R u1 Z825 1),Z5385,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z5775 u106 106),Z1833,Z1833⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4359 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5395,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u99 Z1849 99) 104),(R Z5781 u106 106),(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4683 u56 56),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5487 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2213 u35 35),(R (R Z5861 u56 56) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3325,(R Z7588 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z456,(R Z4873 u56 56),Z456,Z456⟩,⟨Z1340,(R (R Z5571 u93 93) u127 127),Z1340,Z1340⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6122,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3550⟩,⟨⟨Z592,Z5290,Z592,Z592⟩,⟨Z1559,(R Z5664 u106 106),Z1559,Z1559⟩,⟨Z2626,Z6380,Z2626,Z2626⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R Z5417 u127 127),Z897,Z897⟩,⟨(R u102 Z1905 102),(R Z5799 u56 56),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3031 57),(R Z6890 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4772,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5503 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨Z3378,(R Z7729 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z512,(R Z4898 u56 56),Z512,Z512⟩,⟨Z1378,(R Z5588 u106 106),Z1378,Z1378⟩,⟨Z2427,Z6184,Z2427,Z2427⟩,Z3608⟩,⟨⟨(R u78 Z681 78),(R Z5312 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1638,Z5680,Z1638,Z1638⟩,⟨(R (R Z2740 u54 54) u61 61),Z6448,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5436,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5822 u127 127),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3119 u116 116),(R Z7128 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4809,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z5520 u93 93) u127 127),Z1184,Z1184⟩,⟨Z2266,Z6016,Z2266,Z2266⟩,Z3439⟩,⟨⟨Z547,(R Z5219 u56 56),Z547,Z547⟩,⟨Z1426,Z5617,Z1426,Z1426⟩,⟨(R u104 Z2497 104),Z6248,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3708⟩,⟨⟨(R u7 Z719 7),(R (R Z5339 u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5701 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2847 u56 56),(R Z6502 u88 88),(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z4235⟩⟩,⟨⟨⟨Z163,Z4601,Z163,Z163⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5467 u106 106),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u121 Z2126 121),(R Z5842 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7262,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4842,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),(R Z5552 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,(R Z6062 u28 28),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z576,Z5253,Z576,Z576⟩,⟨Z1458,Z5638,Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6318,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3800⟩,⟨⟨(R u78 Z798 78),(R Z5362 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1762 u106 106),(R Z5764 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2939 57),Z6570,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4303 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4371 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5400 u56 56),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R (R Z5786 u56 56) u106 106),Z1859,Z1859⟩,⟨(R u121 Z2963 121),Z6785,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4697 u56 56),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1079,(R Z5491 u56 56),Z1079,Z1079⟩,⟨(R u99 Z2224 99),(R Z5866 u56 56),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z469,(R Z4882 u127 127),Z469,Z469⟩,⟨(R Z1363 u28 28),(R Z5575 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z6130 u28 28),Z2402,Z2402⟩,Z3568⟩,⟨⟨Z596,(R Z5295 u56 56),Z596,Z596⟩,⟨Z1579,(R Z5668 u106 106),Z1579,Z1579⟩,⟨(R u99 Z2658 99),Z6400,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3864⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4419 u93 93) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z903 84),(R Z5422 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5805,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4781 u56 56),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5507 u56 56) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,Z5976,Z2251,Z2251⟩,⟨Z3386,(R Z7755 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z518,(R Z4903 u127 127),Z518,Z518⟩,⟨Z1386,Z5592,Z1386,Z1386⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6194 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3613⟩,⟨⟨(R u78 Z689 78),Z5320,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1653 u88 88),Z5687,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2758,(R Z6456 u28 28),Z2758,Z2758⟩,Z4025⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4555 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5440 u56 56),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2076 104),(R Z5829 u56 56),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7137,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4818 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5527 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2276,Z6030,Z2276,Z2276⟩,Z3446⟩,⟨⟨Z553,(R Z5227 u93 93),Z553,Z553⟩,⟨Z1430,(R Z5624 u127 127),Z1430,Z1430⟩,⟨Z2507,Z6264,Z2507,Z2507⟩,Z3719⟩,⟨⟨(R u7 Z725 7),Z5345,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5705 u56 56),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2852,(R Z6520 u88 88),Z2852,Z2852⟩,Z4247⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4640 u56 56),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1032,(R Z5471 u106 106),Z1032,Z1032⟩,⟨(R u46 Z2141 46),Z5848,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3303 126),(R Z7358 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4847,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5558 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z6072,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3519⟩,⟨⟨Z580,(R Z5270 u106 106),Z580,Z580⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5642 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,Z6336,Z2560,Z2560⟩,Z3818⟩,⟨⟨Z803,(R Z5376 u106 106),Z803,Z803⟩,⟨(R u99 Z1805 99),(R Z5768 u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4384 u93 93) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z5406,Z873,Z873⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6848,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4709 u56 56),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R u99 Z2233 99),(R (R Z5870 u56 56) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3352,(R Z7649 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z480,Z4887,Z480,Z480⟩,⟨Z1368,(R Z5579 u93 93),Z1368,Z1368⟩,⟨Z2412,Z6138,Z2412,Z2412⟩,Z3574⟩,⟨⟨(R Z620 u14 14),(R Z5300 u56 56),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5672,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2669 52),(R Z6410 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4432 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5426 u93 93),Z910,Z910⟩,⟨(R u7 Z1992 7),(R Z5810 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6961 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4789 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5512 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R Z5988 u88 88),Z2255,Z2255⟩,⟨Z3415,(R Z7767 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z529,(R Z5205 u56 56),Z529,Z529⟩,⟨Z1391,(R Z5597 u127 127),Z1391,Z1391⟩,⟨(R u46 Z2455 46),Z6212,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3619⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5326 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1657 u88 88),Z5691,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2769 u118 118),Z6478,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4571 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z5446,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),Z5833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),Z7194,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4825 u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1248 57),(R (R Z5543 u93 93) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2286,Z6046,Z2286,Z2286⟩,Z3470⟩,⟨⟨Z561,(R Z5237 u106 106),Z561,Z561⟩,⟨(R u84 Z1434 84),(R Z5629 u56 56),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),Z6292,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨Z777,Z5350,Z777,Z777⟩,⟨(R Z1734 u38 38),(R Z5754 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6536 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z4255⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4655,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1047,(R Z5478 u56 56),Z1047,Z1047⟩,⟨Z2151,(R Z5852 u127 127),Z2151,Z2151⟩,⟨(R Z3315 u127 127),(R Z7413 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4862 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5563 u56 56) u93 93),Z1317,Z1317⟩,⟨Z2334,Z6100,Z2334,Z2334⟩,Z3525⟩,⟨⟨Z584,(R Z5275 u106 106),Z584,Z584⟩,⟨(R u126 Z1541 126),(R Z5646 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6354,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3825⟩,⟨⟨(R u1 Z814 1),(R (R Z5381 u106 106) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5772 u106 106),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u121 Z2951 121),Z6614,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4399 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5413,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1895 u38 38),Z5794,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3021 57),Z6886,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4720 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1127 u118 118),Z5499,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2243,Z5958,Z2243,Z2243⟩,⟨Z3372,Z7682,Z3372,Z3372⟩⟩,⟨⟨Z496,Z4892,Z496,Z496⟩,⟨Z1373,(R (R Z5583 u93 93) u127 127),Z1373,Z1373⟩,⟨Z2420,Z6168,Z2420,Z2420⟩,Z3591⟩,⟨⟨(R u78 Z632 78),(R Z5307 u56 56),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1614,Z5676,Z1614,Z1614⟩,⟨(R (R u52 (R Z2689 u20 20) 52) u56 56),Z6428,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R u52 (R Z2689 u20 20) 52) u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4453,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5431,Z935,Z935⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5817,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u52 Z3079 52),Z7031,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4799 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5516 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z5996,Z2259,Z2259⟩,⟨Z3425,Z7795,Z3425,Z3425⟩⟩,⟨⟨(R Z543 u67 67),Z5214,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1422 84),(R Z5613 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2485 104),Z6232,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3661⟩,⟨⟨(R u7 Z710 7),(R Z5333 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5696,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2839,(R (R Z6494 u28 28) u88 88),Z2839,Z2839⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4583 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5452,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,(R Z7248 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4835 u56 56),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5547 u93 93) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u106 106),Z6054,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3491⟩,⟨⟨(R Z572 u28 28),Z5245,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1438 84),Z5634,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),(R Z6308 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨Z783,Z5356,Z783,Z783⟩,⟨(R u102 Z1750 102),(R (R Z5758 u56 56) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6556 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z5482,Z1056,Z1056⟩,⟨Z2196,(R Z5856 u127 127),Z2196,Z2196⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z440,(R Z4866 u106 106),Z440,Z440⟩,⟨Z1336,(R Z5567 u93 93),Z1336,Z1336⟩,⟨(R Z2344 u110 110),Z6112,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3545⟩,⟨⟨Z588,Z5285,Z588,Z588⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5650 u56 56),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩,Z3837⟩,⟨⟨(R u1 Z827 1),(R Z5387 u56 56),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1834 52),(R (R Z5776 u56 56) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4363,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5396 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R (R Z5783 u56 56) u106 106),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u121 Z2960 121),Z6713,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4687,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),Z5488,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2214 u35 35),(R Z5862 u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z461 u14 14),Z4874,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,(R Z5572 u93 93),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6124,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3563⟩,⟨⟨Z593,(R Z5291 u127 127),Z593,Z593⟩,⟨Z1560,(R Z5665 u106 106),Z1560,Z1560⟩,⟨(R u99 Z2651 99),Z6386,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u56 56) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5418 u93 93),Z899,Z899⟩,⟨Z1914,Z5800,Z1914,Z1914⟩,⟨(R u57 Z3032 57),(R Z6891 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4774 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5504,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z5970,Z2248,Z2248⟩,⟨Z3382,(R Z7737 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z514,(R Z4900 u127 127),Z514,Z514⟩,⟨Z1379,Z5589,Z1379,Z1379⟩,⟨Z2428,Z6188,Z2428,Z2428⟩,Z3609⟩,⟨⟨(R u78 Z683 78),(R Z5313 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,(R Z5684 u56 56),Z1642,Z1642⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6450 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5437,Z943,Z943⟩,⟨(R u104 Z2073 104),Z5823,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3120,(R Z7133 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z336 7),(R Z4810 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R (R Z5522 u93 93) u106 106),Z1196,Z1196⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,Z3441⟩,⟨⟨Z548,Z5220,Z548,Z548⟩,⟨Z1427,Z5618,Z1427,Z1427⟩,⟨(R u104 Z2498 104),(R Z6252 u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5340,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5702 u56 56),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2848 u56 56),(R Z6504 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4236⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4624,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5468 u106 106),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u121 Z2128 121),(R Z5844 u56 56),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3237 u61 61),Z7291,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4843,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,(R Z5553 u93 93),Z1288,Z1288⟩,⟨(R u46 Z2296 46),(R Z6064 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3505⟩,⟨⟨Z577,(R Z5255 u56 56),Z577,Z577⟩,⟨Z1461,Z5639,Z1461,Z1461⟩,⟨(R u121 Z2550 121),Z6320,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R u78 Z799 78),(R Z5373 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u99 Z1793 99),(R (R Z5765 u56 56) u106 106),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u57 Z2940 57),Z6572,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4372 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5401,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1862 104),(R (R (R Z5787 u56 56) u106 106) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2964 121),(R Z6808 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4699 u56 56),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,Z5492,Z1082,Z1082⟩,⟨(R u99 Z2226 99),(R (R Z5867 u56 56) u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,Z7601,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z472 78),Z4883,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1364 u28 28),(R (R Z5576 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z6132 u28 28),Z2404,Z2404⟩,Z3569⟩,⟨⟨Z597,Z5296,Z597,Z597⟩,⟨Z1584,(R (R Z5669 u56 56) u106 106),Z1584,Z1584⟩,⟨(R u99 Z2659 99),Z6404,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3866⟩⟩,⟨⟨⟨Z35,(R (R Z4420 u93 93) u127 127),Z35,Z35⟩,⟨(R u84 Z904 84),(R Z5423 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1957 102),(R Z5806 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3047 121),Z6897,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4782,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5508 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z5978,Z2252,Z2252⟩,⟨Z3388,(R Z7756 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z519,(R Z5198 u106 106),Z519,Z519⟩,⟨Z1388,Z5593,Z1388,Z1388⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6196 u28 28),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3614⟩,⟨⟨(R u78 Z695 78),Z5321,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1654 u88 88),Z5688,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2761,Z6458,Z2761,Z2761⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5441,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5830,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7141,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4819 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5529 u56 56) u93 93),Z1235,Z1235⟩,⟨Z2277,Z6032,Z2277,Z2277⟩,Z3447⟩,⟨⟨Z555,(R Z5228 u93 93),Z555,Z555⟩,⟨(R u84 Z1431 84),Z5625,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨Z758,Z5346,Z758,Z758⟩,⟨Z1712,(R (R Z5706 u56 56) u127 127),Z1712,Z1712⟩,⟨Z2855,(R Z6524 u88 88),Z2855,Z2855⟩,Z4248⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4648 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1038,(R (R Z5472 u106 106) u127 127),Z1038,Z1038⟩,⟨(R u46 Z2143 46),(R Z5849 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3304 126),(R Z7359 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4848 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5559 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2304 46),Z6080,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3521⟩,⟨⟨Z581,(R Z5271 u106 106),Z581,Z581⟩,⟨(R (R Z1471 u30 30) u61 61),Z5643,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2564 52),Z6340,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3821⟩,⟨⟨Z804,(R Z5378 u106 106),Z804,Z804⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R Z5769 u106 106),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z5407 u127 127),Z881,Z881⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨Z3018,Z6852,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z289 102),(R Z4711 u56 56),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5496 u56 56),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u99 Z2235 99),(R Z5871 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3353,Z7652,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z483 78),(R Z4888 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1369,(R (R Z5580 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2413,Z6148,Z2413,Z2413⟩,Z3575⟩,⟨⟨(R Z621 u14 14),Z5301,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5673,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2674 52),(R Z6412 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5427 u93 93),Z915,Z915⟩,⟨(R u7 Z1993 7),Z5812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z6973,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4792,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5513 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,(R Z5990 u28 28),Z2256,Z2256⟩,⟨Z3420,Z7772,Z3420,Z3420⟩⟩,⟨⟨Z535,Z5206,Z535,Z535⟩,⟨Z1392,(R Z5609 u106 106),Z1392,Z1392⟩,⟨(R u46 Z2458 46),Z6218,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3620⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5327 u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1658 u88 88),(R Z5692 u127 127),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2770 u118 118),Z6480,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4577 u56 56) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5447,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2091 57),(R Z5834 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z7206,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4826,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1253 57),(R (R Z5544 u93 93) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2287,Z6048,Z2287,Z2287⟩,Z3471⟩,⟨⟨Z564,Z5240,Z564,Z564⟩,⟨(R u84 Z1435 84),Z5630,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),Z6296,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3754⟩,⟨⟨(R Z779 u14 14),(R Z5351 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1739 102),(R Z5755 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2873 u127 127),(R Z6538 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4661 u56 56),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1049,Z5479,Z1049,Z1049⟩,⟨(R u46 Z2154 46),Z5853,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3317,(R Z7449 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R Z4863 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5564 u93 93),Z1322,Z1322⟩,⟨Z2336,Z6104,Z2336,Z2336⟩,Z3527⟩,⟨⟨Z585,(R (R Z5276 u106 106) u127 127),Z585,Z585⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5647 u56 56),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6356,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3830⟩,⟨⟨(R u1 Z817 1),Z5383,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z5773 u106 106) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2952 121),Z6620,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4403 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5414 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,Z5796,Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4723 u56 56),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5500 u56 56),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2244,Z5960,Z2244,Z2244⟩,⟨Z3373,(R (R Z7693 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z499,(R Z4893 u127 127),Z499,Z499⟩,⟨Z1375,(R (R Z5584 u56 56) u93 93),Z1375,Z1375⟩,⟨Z2423,Z6172,Z2423,Z2423⟩,Z3593⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5309 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5677 u56 56),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u52 (R Z2691 u20 20) 52) u56 56),Z6434,(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R u52 (R Z2691 u20 20) 52) u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z5433 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5819,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4800,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5517 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,Z5998,Z2260,Z2260⟩,⟨Z3427,Z7812,Z3427,Z3427⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5215,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1423,(R (R Z5614 u56 56) u106 106),Z1423,Z1423⟩,⟨Z2487,Z6236,Z2487,Z2487⟩,Z3663⟩,⟨⟨(R u7 Z713 7),(R Z5334 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5697 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2840,(R (R Z6496 u28 28) u88 88),Z2840,Z2840⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4584 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5453 u127 127),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u121 Z2121 121),Z5839,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7253 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4837 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5548 u56 56) u93 93) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2291 u106 106),Z6056,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3498⟩,⟨⟨Z573,(R Z5248 u106 106),Z573,Z573⟩,⟨Z1439,(R Z5635 u56 56),Z1439,Z1439⟩,⟨(R u121 Z2542 121),(R Z6310 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨(R u78 Z795 78),Z5358,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u102 Z1751 102),(R Z5759 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6560 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4289⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z5484,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2202,(R Z5857 u56 56),Z2202,Z2202⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z443,Z4868,Z443,Z443⟩,⟨Z1337,(R Z5568 u93 93),Z1337,Z1337⟩,⟨(R Z2345 u110 110),Z6114,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3546⟩,⟨⟨Z589,Z5286,Z589,Z589⟩,⟨Z1553,(R (R Z5651 u56 56) u127 127),Z1553,Z1553⟩,⟨(R u52 Z2614 52),Z6366,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3841⟩,⟨⟨(R u65 Z840 65),Z5390,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1838 52),(R Z5777 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4345⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32020 ok32020)
