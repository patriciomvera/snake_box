import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 900818886621462580) (lf 10805813393) (lf 10805813393)) (node (lf 9371810785588751548590) (lf 1026937270118940756) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101321375) (lf 7674737329858134196246) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 109956263641099) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 900819987877920822) (lf 1515697) (lf 1515697)) (node (lf 56629748359235) (lf 909804095508938760) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 7453376408669798318116) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 9371720694350722990108) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8412670162993851039802) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 972885277557686280) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 972888582535184458) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 7379517379178834346028) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 8855392028460266979400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577667223) (lf 7969885229540465754124) (lf 16577667223) (lf 16577667223)) (lf 3293463))) (node (node (node (lf 1138823) (lf 1116987273641295879) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 8412670159695316156468) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 1026940568653824090) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101272273) (lf 7453277323980437848090) (lf 15101272273) (lf 15101272273))) (node (node (lf 647185) (lf 123159530078219) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 954863183406465078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 1071938082556772360) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 7453367402570055188518) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182836931262867980292) (lf 9150422815860589019164) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174817457) (lf 1144016568390041658) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 6493920523659648335884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 8781587032269226901566) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 9371846803936382615596) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581241) (lf 8855464086054305038408) (lf 1581241) (lf 1581241)) (node (lf 14564368585) (lf 7453223277486374420500) (lf 14564368585) (lf 14564368585)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 900819990360948790) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 8634103146174271488052) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1144039664711090276) (lf 13624729795) (lf 13624729795)) (node (lf 1053967672365564066) (lf 7305676353091263610912) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8855464076158700388406) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 882795691481792520) (lf 1663051) (lf 1663051)) (node (lf 1144046262788145326) (lf 891813893100847152) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1237015) (lf 1144000075715411996) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1116998268757835840) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 2214846491) (lf 123156845871148) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 1053958868151468108) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 7305766418486741418004) (lf 52232909840411) (lf 52232909840411)) (lf 3309887))) (node (node (node (lf 1368199) (lf 1080966174479351866) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 837769593094619190) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 9150666049822886068324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974501) (lf 7674755349754201849888) (lf 1974501) (lf 1974501))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 864793389882146874) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 107764488110088) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 909831590682116158) (lf 811091) (lf 811091))) (node (node (lf 12416458903) (lf 8634103132980131954716) (lf 12416458903) (lf 12416458903)) (node (lf 99517749035156) (lf 9150666030031676768320) (lf 99517749035156) (lf 99517749035156)) (node (lf 48384216547396) (lf 828759097855049740) (lf 48384216547396) (lf 48384216547396)) (lf 3260685)) (node (node (lf 14966579355) (lf 819754093328646196) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 136347495743564) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843419) (lf 8191327227616722354196) (lf 1843419) (lf 1843419)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 981870490002604060) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 8633977045384704884788) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371806279240076607646) (lf 1053958868151615572) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 8781559988681230073878) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000833945388945089052676) (lf 123158725189704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 9371846809433940754486) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 693635708220506120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857655943338) (lf 7969903257133114802212) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013723795) (lf 8633886960198017777692) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 981886980193992762) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 972886377069330440) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 1071975470918910040) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 8412535047308448284716) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719541) (lf 8412697192288196706376) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577716375) (lf 7674521155976508391444) (lf 16577716375) (lf 16577716375)) (lf 3277083))) (node (node (node (lf 1204363) (lf 837768496066019380) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 9371900851529957670964) (lf 15235080355) (lf 15235080355)) (node (lf 106115221553312) (lf 1080983764853375066) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976446263456) (lf 936849887898239002) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 9371900852629469298742) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852101) (lf 909809593067159560) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361578709332299202606) (lf 7674755353052736733222) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295408787) (lf 9371810766343270563868) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 9372062984415078187066) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 7305577262904345001996) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826908110910) (lf 7674755369545411149892) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 17594132414484) (lf 1116987273641558060) (lf 17594132414484) (lf 17594132414484)) (node (lf 1531963) (lf 1080973869248725064) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 7674593213570546450452) (lf 16711950553) (lf 16711950553)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 123157517230134) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 1116991671688282164) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 139653010145382) (lf 15235375299) (lf 15235375299)) (node (lf 6778798116) (lf 7453277327278972731424) (lf 6778798116) (lf 6778798116))) (node (node (lf 1695903) (lf 15033491558) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 1116992771199909942) (lf 95119165653132) (lf 95119165653132)) (node (lf 99739700883462732043010058) (lf 891803990382395400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584202832) (lf 7305793455477668479024) (lf 7584202832) (lf 7584202832))) (node (node (lf 10256632915856606773254) (lf 9150539909450900865052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 9371900858127027437632) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 6272613637970259607564) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 2080595991) (lf 1144037462198173740) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 119853613269068) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 7453367392674450538516) (lf 50033282596890) (lf 50033282596890)) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 1144016569262653498) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 7822284278442500816950) (lf 12282290339) (lf 12282290339)) (node (lf 125908377215173) (lf 1144042956669141094) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040049) (lf 7453250307880231714852) (lf 2040049) (lf 2040049))) (node (node (lf 14026940557) (lf 1117021359777448042) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8043681238323460374586) (lf 16040468655) (lf 16040468655)) (node (lf 43985633099788) (lf 118759604551688) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651))) (node (node (lf 14563942549) (lf 1080949679992913948) (lf 14563942549) (lf 14563942549)) (node (lf 65424633159703) (lf 123158724706376) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 882806691430170636) (lf 14295916741) (lf 14295916741)) (lf 3244303)) (node (node (lf 1318945) (lf 819754095073476660) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 1117024657037197388) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843357) (lf 7453223278585886048278) (lf 1843357) (lf 1843357)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 1116978478823964700) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 954862082686812212) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362584096) (lf 9371999948313946046548) (lf 4362584096) (lf 4362584096)) (node (lf 17114587295) (lf 7010483408616565243930) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 1117002667811340360) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 1026920777310109750) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113812943986883) (lf 101165002031112) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929895) (lf 855785095410728998) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1080987068354396218) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714443) (lf 972891874627551240) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 7969876249829001691198) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 9150422824656682041388) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526455) (lf 1026943873765376072) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568621060246) (lf 7453178241490100633620) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211553))) (node (node (node (lf 1597587) (lf 1116991671687872519) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9150566944242804670516) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 9150639022727563657306) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 7969903251635556663322) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 119855827959898) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 9150566945342316298294) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 855768595756695560) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735759) (lf 909828291207708714) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147990677) (lf 8855337961075482624028) (lf 12147990677) (lf 12147990677)) (node (lf 3557187603) (lf 1008916280579260480) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353681) (lf 8191020978444014092300) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773386943) (lf 8191327254005001420868) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397525) (lf 8634031084182186917932) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293658) (lf 9150639012831959007304) (lf 34088820293658) (lf 34088820293658)) (node (lf 2040025) (lf 7453277320681902964756) (lf 2040025) (lf 2040025)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 1080963975187660854) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 9371999930721760002100) (lf 15369412773) (lf 15369412773)) (node (lf 46734143692867) (lf 1117024664016584816) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369543845) (lf 909828290536620064) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 136354475335800) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9371999931821271629878) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 909820588183601160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 7453376415266868084784) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302679) (lf 9150566931048665137180) (lf 1302679) (lf 1302679)) (node (lf 3557179428) (lf 1117015865776078912) (lf 3557179428) (lf 3557179428)) (node (lf 1728659) (lf 7453205258689818394636) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956079) (lf 128657893703756) (lf 69823350956079) (lf 69823350956079)) (node (lf 14698569931) (lf 7969885233938512265236) (lf 14698569931) (lf 14698569931)) (lf 3342663))) (node (node (node (lf 106507) (lf 123158188351552) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 864791190858891318) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276696404162) (lf 9372063010803357253738) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 972878685588357156) (lf 1925227) (lf 1925227))) (node (node (lf 936845490254913676) (lf 1144050653854679160) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819226791) (lf 8633977048683239768122) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 891817184522125320) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 999906881764573252) (lf 1859763) (lf 1859763))) (node (node (lf 118757994446996) (lf 9150666010240467468316) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015777091751) (lf 1080973869248512072) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295802005) (lf 972878683977744396) (lf 14295802005) (lf 14295802005)) (lf 3178773)) (node (node (lf 1297054836638056464) (lf 7379535397975390371892) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911309487) (lf 8855419056655101018196) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 7305703369191469744150) (lf 69825364451407) (lf 69825364451407)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 900814488306286599) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 1053941275965358132) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 123159932878938) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 7010501423015074758682) (lf 15101321377) (lf 15101321377))) (node (node (lf 774704907278172292) (lf 136347495530503) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129204227498147) (lf 1144014369366573110) (lf 129204227498147) (lf 129204227498147)) (node (lf 927851487757353094) (lf 909808493555515400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826572574799) (lf 972878685722574886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801122323) (lf 8412535038512355262492) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766673) (lf 9150611983537613340730) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (node (lf 991320) (lf 7969885257028256448574) (lf 991320) (lf 991320))) (node (node (lf 8043618172539944263818) (lf 1008916279237083180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1117015866312949832) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 7305631310497920057364) (lf 1777753) (lf 1777753)) (lf 3227941))) (node (node (node (lf 872488965) (lf 837769595309211702) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 1080987067951743028) (lf 55528894275589) (lf 55528894275589)) (node (lf 13356277955) (lf 125359358787684) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7453223284083444187168) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 1080983766665396314) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 1080987068085960758) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027399365) (lf 101165807435784) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788374734) (lf 7674701312056231444522) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295670933) (lf 1026906483658948636) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 8855337980866691924032) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898670224) (lf 7453160222693544607756) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140203706269886)) (node (node (lf 10805813389) (lf 8412697176895033917484) (lf 10805813389) (lf 10805813389)) (node (lf 105015911276699) (lf 9372062992111659581512) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 891813891221798932) (lf 15101272265) (lf 15101272265)) (lf 3260721))) (node (node (node (lf 188423) (lf 1144014370239397942) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 7379535399074901999670) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 1144039658134224996) (lf 46734412161093) (lf 46734412161093)) (node (lf 531485236082262086) (lf 7453340377673756033056) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 2214731785) (lf 139653010251902) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 7379562422871689527354) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173398212746) (lf 909823886718533640) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507124760752) (lf 7969903263730184568880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12282224791) (lf 1080987066341130268) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 9371972915721065496640) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 7453223273088327909388) (lf 48933972369477) (lf 48933972369477)) (lf 3326217)) (node (node (lf 12819112095) (lf 9150638997438796218412) (lf 12819112095) (lf 12819112095)) (node (lf 96114251527134608856825886) (lf 1053967664244621388) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066907) (lf 8191264177221939052564) (lf 122610245066907) (lf 122610245066907)) (lf 3178833))) (node (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 7822320307239519846454) (lf 1515687) (lf 1515687)) (node (lf 1026937276495052932) (lf 720652908340805640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 60480320782378) (lf 7674701308757696561188) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3422724115) (lf 8412490002516081475612) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 954865381221695546) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 1071961172301299720) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 972886383511928902) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 810742497772208172) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1008922878185996360) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716441) (lf 8781505939988143390732) (lf 16577716441) (lf 16577716441)) (lf 3162391)) (node (node (lf 1297071879269613584) (lf 7379562419573154644020) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 140200551866527) (lf 1053965472334954580) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913288357382577569822) (lf 909828289865531414) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 100064618266635))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 1008916279773954100) (lf 12953329821) (lf 12953329821)) (node (lf 9371810785588751548574) (lf 8634103163766457532500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862863) (lf 7969885235038023893014) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42333143932933) (lf 954873081225707592) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166882275492) (lf 8633977046484216512566) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630151028807) (lf 936825693675814920) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 7674737337554715590692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 810733699934355484) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 9150539925943575281722) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 999906875724562440) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 972891881070067792) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 819749695282135084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 9150539933640156676168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005383) (lf 7231799298206673846292) (lf 14967005383) (lf 14967005383)) (lf 3162395))) (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 954862083894837300) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272048) (lf 8855464095949909688410) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101272225) (lf 855785094605422618) (lf 15101272225) (lf 15101272225))) (node (node (lf 253963) (lf 123159530528852) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 8634031089679745056822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 101165136265224) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 7453376409769309945894) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981046450943836164) (lf 9371783744745506291740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686353) (lf 8855491099955487916090) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226540187664) (lf 828743704692031500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826975227999) (lf 7674737355146901635140) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143888236557) (lf 954857684640301100) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 7674584206371291693076) (lf 16711885013) (lf 16711885013)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 100064886882358) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 9150611980239078457396) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 128657893703782) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7453250305681208459296) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 1144034161180262490) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 9150611981338590085174) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50032947060803) (lf 891802890870751240) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144045712696787118) (lf 909828291610361904) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10256632915856606773254) (lf 8412670146501176623132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1008922877649125440) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7305604284502109274124) (lf 6107586627) (lf 6107586627)) (lf 3227907)) (node (node (lf 2214846487) (lf 1053965469650599980) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 1080980466318344268) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 7453340371076686266388) (lf 50033349713947) (lf 50033349713947)) (lf 3350935))) (node (node (node (lf 1630343) (lf 1116994970222804999) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 9372026978707803340900) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040037) (lf 8191264183819008819232) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 136348502524006) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 9150449853951027707962) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 108863999754248) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 936853188446388286) (lf 811059) (lf 811059))) (node (node (lf 14563942551) (lf 9150611967044938924060) (lf 14563942551) (lf 14563942551)) (node (lf 101167217803412) (lf 9372062987713613070400) (lf 101167217803412) (lf 101167217803412)) (node (lf 48384216547348) (lf 7305703363693911605260) (lf 48384216547348) (lf 48384216547348)) (lf 3293453)) (node (node (lf 12819095703) (lf 7822239241346715402292) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 139646433280076) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794261) (lf 7453178242589612261398) (lf 1794261) (lf 1794261)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 1026906486276390940) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8855337974269622157364) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 1117009263874326612) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 7969930271034297679894) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000834017446539126980612) (lf 123158724673547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 954863182198439990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736542807803314182) (lf 720657306387382280) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 129207784521898) (lf 828755801064947750) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 9150566947541339553850) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730831) (lf 936859778536783880) (lf 16040730831) (lf 16040730831)) (node (lf 2089207) (lf 7305793463174249873470) (lf 2089207) (lf 2089207))) (node (node (lf 102814874558611) (lf 8633895976193365557292) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 981894676775387208) (lf 12416639157) (lf 12416639157)) (node (lf 16577519767) (lf 6272586620770541846548) (lf 16577519767) (lf 16577519767)) (lf 3293467))) (node (node (node (lf 1335435) (lf 900818890849321012) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1008926175378751540) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1117012562409209946) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 972878684917268506) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 1117009263874179083) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1008926175512969270) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 936831191234035720) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735787) (lf 7969903258232626429990) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 8412616103305648078876) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 900825483691229248) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 7453151215494289850380) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826907979838) (lf 7969903274725300846660) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 17594132414476) (lf 8043735273822407524396) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 1117002666804559944) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843417) (lf 8781397857995132813332) (lf 1843417) (lf 1843417)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 123157517262902) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 1144013269855158324) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1080992568462671978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531914428452) (lf 855785095008075808) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695919) (lf 15033221131) (lf 1695919) (lf 1695919)) (node (lf 96768634421388) (lf 1144014369366786102) (lf 96768634421388) (lf 96768634421388)) (node (lf 99740291233317385788735498) (lf 909818389160312840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584202800) (lf 7453367408067613327408) (lf 7584202800) (lf 7584202800))) (node (node (lf 12282159251) (lf 9371900838335818137628) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 8412697187890150195264) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 828750301761896460) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 4228112411) (lf 1026915279886385196) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 1117012562409111628) (lf 35738356244535) (lf 35738356244535)) (node (lf 423388398255423514) (lf 7674728321559367811092) (lf 423388398255423514) (lf 423388398255423514)) (lf 3227975))) (node (node (node (lf 1188989884648439812) (lf 900825487650652224) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282355879) (lf 8043645207327418089526) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1117024657037197414) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974473) (lf 7453277329477995986980) (lf 1974473) (lf 1974473))) (node (node (lf 11879587985) (lf 1144042957541720170) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1008916280176607290) (lf 11745452199) (lf 11745452199)) (node (lf 42336164282380) (lf 122058139484168) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023635) (lf 909834889216999492) (lf 2023635) (lf 2023635))) (node (node (lf 14564139157) (lf 1116978477548748828) (lf 14564139157) (lf 14564139157)) (node (lf 531458844581576742) (lf 1026930672914759752) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 117112149942421) (lf 891813890684928012) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 35736342749213) (lf 8633895980591412068404) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117047) (lf 1144050653250650188) (lf 140200686117047) (lf 140200686117047)) (node (lf 1745053) (lf 7305658333195195957270) (lf 1745053) (lf 1745053)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 1144000076319801372) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 123157382529076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738289045536) (lf 9150666041026793046100) (lf 35738289045536) (lf 35738289045536)) (node (lf 9371954918371161129118) (lf 7305631313796454940698) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 6346382602072256233604) (lf 1117002666804314123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 100062403854390) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512067) (lf 855765297221763080) (lf 13490512067) (lf 13490512067)) (node (lf 69826572574827) (lf 882806693175001126) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1117015865373425722) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 999917870841004040) (lf 14966972615) (lf 14966972615)) (node (lf 8121139288) (lf 8781532989073698357310) (lf 8121139288) (lf 8121139288))) (node (node (lf 120409073868947) (lf 7379562415175108132908) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515703) (lf 123158724919368) (lf 1515703) (lf 1515703)) (node (lf 1108004269683425430) (lf 7674539170375017906196) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3244321))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1026943872423198772) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 9371999951612480929882) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 8191264180520473935898) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187975) (lf 119853613269003) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1026943872557416502) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 891797393312530440) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 936849888971980842) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474325) (lf 9150485866255372320796) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 8412616123096857378880) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670280) (lf 8781316788803793485836) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140204243271902) (lf 7674755370644922777670) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223397517) (lf 9150539918246993887276) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820228122) (lf 9371999941716876279880) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101272277) (lf 7674638249566820237332) (lf 15101272277) (lf 15101272277)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 1080963975456096310) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 9150666023434607001652) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128323) (lf 1144046261780856944) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909249589412) (lf 936849888300892192) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 136354475212811) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 101166881308680) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 7674737344151785357360) (lf 16175194289) (lf 16175194289))) (node (node (lf 1499287) (lf 1026943870812586012) (lf 1499287) (lf 1499287)) (node (lf 3557179412) (lf 1144037463540351040) (lf 3557179412) (lf 3557179412)) (node (lf 14698569923) (lf 7674566187574735667212) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 6375858207) (lf 9371972904725949218860) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 131956428636236) (lf 69823350956063) (lf 69823350956063)) (node (lf 14698569883) (lf 8191246162823429537812) (lf 14698569883) (lf 14698569883)) (lf 3195211))) (node (node (node (lf 221195) (lf 105562176798784) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 8633941017687197483062) (lf 1368229) (lf 1368229)) (node (lf 954873085387358340) (lf 9372063014101892137072) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 1071957877390688292) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 1144050654123114616) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8855337977568157040698) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 909831583300042760) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1071964475802632260) (lf 1728691) (lf 1728691))) (node (node (lf 118759605059732) (lf 9372062967922403770396) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015777091735) (lf 1117002666804346952) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 7231979437793722482700) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157)) (node (node (lf 1297071879269629980) (lf 1008908583192444980) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 105015911309471) (lf 9150566961834990714964) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576329145188302926) (lf 7453277321781414592534) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 981879286095626284) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1116991671688069172) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 1080987070501879898) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 7453223280784909303834) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 139275) (lf 136348770959436) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 8043735279319965663286) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 936830091722391560) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1071957877524906022) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190509573) (lf 9150404801462079504412) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607917) (lf 9371972912422530613306) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 6051198665889813790732) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130777) (lf 8781541996272953114686) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618171440365453450) (lf 8412616112101741101100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 1144037464077221960) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 7453205263087864905748) (lf 66526426865737) (lf 66526426865737)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 837769595577647158) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 1117015864970772532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 1053967672163516516) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 828753601639006240) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 1117012562409111559) (lf 1302667) (lf 1302667)) (node (lf 26391299260428) (lf 1117015865104990262) (lf 26391299260428) (lf 26391299260428)) (node (lf 14564270277) (lf 891800691847462920) (lf 14564270277) (lf 14564270277)) (node (lf 1144046262788374702) (lf 8781505956480817807402) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626117) (lf 85768752693276) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 9150485886046581620800) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 6051225687487578062860) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1148553160883421374)) (node (node (lf 10537312397) (lf 981879283612598316) (lf 10537312397) (lf 10537312397)) (node (lf 105015911211163) (lf 123159530078284) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 909828289731313684) (lf 16711950553) (lf 16711950553)) (lf 3309873))) (node (node (node (lf 319495) (lf 864793392365174842) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 7822257256844736544822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 8855491123045232099428) (lf 55530505183301) (lf 55530505183301)) (node (lf 531485236082262054) (lf 7305793446681575456800) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 3288473609) (lf 125353654534244) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7822284280641524072506) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173196812426) (lf 936845484885409800) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974947) (lf 8191264192615101841456) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 1117015863360159772) (lf 10805764245) (lf 10805764245)) (node (lf 101167217918116) (lf 1116998268758048832) (lf 101167217918116) (lf 101167217918116)) (node (lf 48933972369429) (lf 7305658327697637818380) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 14966595743) (lf 9150666019036560490540) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608588390430) (lf 1117018059967332428) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245001371) (lf 7969930269934786052116) (lf 122610245001371) (lf 122610245001371)) (lf 3244369))) (node (node (node (lf 1269899) (lf 1144019867529101376) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 8043681236124437119030) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276696404100) (lf 101164465094664) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 58830449360938) (lf 8781505953182282924068) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5570207763) (lf 774704904660156444) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 123157785182266) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 891820483057057800) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 999907981276201030) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 8633886968994110799916) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 8412670170690432434248) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054487) (lf 7453367388276404027404) (lf 14967054487) (lf 14967054487)) (lf 3211543)) (node (node (lf 10805829789) (lf 864790091347263540) (lf 10805829789) (lf 10805829789)) (node (lf 140200551833775) (lf 1080987070099226708) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321435) (lf 7453340372176197894166) (lf 15101321435) (lf 15101321435)) (lf 109960223064075))))) (node (node (node (node (node (lf 286725) (lf 837755301926486044) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 8412616116499787612212) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588751483038) (lf 9150611997831264501844) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862815) (lf 8191246163922941165590) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 42334217805837) (lf 954873081494143048) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8855337975369133785142) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 972854491231649800) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857656139978) (lf 7969885242734605287460) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161191059) (lf 8412526031313100505116) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 9371900854828492554298) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 909835981346619400) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 999913478834339920) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 7822239236948668891180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 9371900862525073948744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 7305586274501646270484) (lf 16577716423) (lf 16577716423)) (lf 3195163))) (node (node (node (lf 1335431) (lf 1144008872681259052) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8634031088580233429044) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272032) (lf 9150612001129799385178) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101206689) (lf 891813891624452122) (lf 15101206689) (lf 15101206689))) (node (node (lf 385035) (lf 116555078336523) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 8855392018564662329398) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453641) (lf 882787994900283400) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 7674737338654227218470) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312403) (lf 1008911880116764700) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607889) (lf 9150639005135377612858) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 7010429357724455305228) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438225983) (lf 7969885260326791331908) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 981879282807177260) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 9371972920119112007752) (lf 16711688377) (lf 16711688377)) (node (lf 1777877) (lf 7305658332095684329492) (lf 1777877) (lf 1777877)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 954863185889493046) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 9371972909123995729972) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 131956428636262) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 828759099197227040) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695879) (lf 1144034161448697946) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 9371972910223507357750) (lf 96768634470564) (lf 96768634470564)) (node (lf 58829979623499) (lf 909817289648668680) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 7231979457584931782704) (lf 1974385) (lf 1974385))) (node (node (lf 1252017190627065862) (lf 954848889755303964) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282388627) (lf 954868680964603968) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 7453178237092054122508) (lf 6107586579) (lf 6107586579)) (lf 3252619)) (node (node (lf 4228128799) (lf 1080987067414872108) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 1117009263874179148) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083914) (lf 7674701299961603538964) (lf 51683154083914) (lf 51683154083914)) (lf 3227973))) (node (node (node (lf 1188959098322862084) (lf 1116994971498381370) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 7379562420672666271798) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 9372063007504822370404) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876169) (lf 8781559994178788212768) (lf 1876169) (lf 1876169))) (node (node (lf 10805715085) (lf 136348770959462) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 900822185156345914) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 111063023042568) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 972881985465417790) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 9371972895929856196636) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 954873077803089992) (lf 1499191) (lf 1499191)) (node (lf 46734747664404) (lf 7453277316283856453644) (lf 46734747664404) (lf 46734747664404)) (lf 3162383)) (node (node (lf 14966579351) (lf 8043600170231632674868) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117051) (lf 1117021358502264908) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794205) (lf 7305631311597431685142) (lf 1794205) (lf 1794205)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 1053928084040663068) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 9150485879449511854132) (lf 15100813457) (lf 15100813457)) (node (lf 35738356162593) (lf 1144030862041202772) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 8191327228716233981974) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 95117487743109) (lf 1080973871060746312) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 981884780365316150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736546106405347334) (lf 747678904554258440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071985919098699946) (lf 7453250308979743342630) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013756563) (lf 9371756723147742019612) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 1026943872825851962) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 999910174259494920) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 7453367415764194721854) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8634058121173113978952) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621060294) (lf 7010456383720266088468) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3326235))) (node (node (node (lf 1597579) (lf 123157383045172) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 981883681659109428) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 1144034160576086106) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7453340374375221149722) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 1117009265149542484) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8412697182392592056374) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 972859988789870600) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090831) (lf 7453277332776530870314) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 900805694226759708) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 7822320312737077985344) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 7674512144379207122956) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826371108926) (lf 7969930296323065118788) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 15944663597068) (lf 1008922876306948140) (lf 15944663597068) (lf 15944663597068)) (node (lf 32439015923739) (lf 1144024264971436104) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 7305676346494193844244) (lf 16711885001) (lf 16711885001)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 100064618659894) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 8855491096656953032756) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1117021365481701482) (lf 1613893) (lf 1613893)) (node (lf 6778552356) (lf 882806692772347936) (lf 6778552356) (lf 6778552356))) (node (node (lf 7600842271574581133446) (lf 131956428824688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8855491097756464660534) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 972868784883023880) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129789599792) (lf 7674728336952530599984) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1237139) (lf 981870487519576092) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 981890278728876096) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 7010483400919983849484) (lf 1794259) (lf 1794259)) (lf 3326211)) (node (node (lf 6375596059) (lf 8634103141776224976940) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 125359358771276) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070923) (lf 7453376399873705295892) (lf 14967070923) (lf 14967070923)) (lf 3260743))) (node (node (node (lf 1188989885118226438) (lf 900825487919087680) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 819750800901554310) (lf 1008911881861595190) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 1144050653250650214) (lf 125907571875973) (lf 125907571875973)) (node (lf 2040009) (lf 855785095276511268) (lf 2040009) (lf 2040009))) (node (node (lf 14027071633) (lf 1117024658312331376) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8412616119798322495546) (lf 12819226795) (lf 12819226795)) (node (lf 43985633050636) (lf 130854232637448) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023603) (lf 936856486981271620) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 9150638988642703196188) (lf 14564139169) (lf 14564139169)) (node (lf 531458844581576726) (lf 109958008504392) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14564368581) (lf 909828289194442764) (lf 14564368581) (lf 14564368581)) (lf 3293455)) (node (node (lf 35736342732817) (lf 9150404814656219037748) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200686117039) (lf 8412697198885266473044) (lf 140200686117039) (lf 140200686117039)) (node (lf 123159933780124) (lf 7453232285785140805654) (lf 123159933780124) (lf 123159933780124)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000076588236828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1026919677798481972) (lf 1335331) (lf 1335331)) (node (lf 35738289045536) (lf 9372062998708729348180) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321433) (lf 7453205266386399789082) (lf 15101321433) (lf 15101321433))) (node (node (lf 702640716170477700) (lf 1117002668079775816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204361732267) (lf 1053942375476985910) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181639) (lf 882786895388639240) (lf 13893181639) (lf 13893181639)) (node (lf 69826572574823) (lf 891813892429758502) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004465171) (lf 819740899189112860) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 1144037463137697850) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (node (lf 991350) (lf 7453376422963449479230) (lf 991350) (lf 991350))) (node (node (lf 6862900449933387776138) (lf 9150449846254446313516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 1053965471529648200) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568620961942) (lf 6272613642368306118676) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 123157382742068) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570650179) (lf 9150666044325327929434) (lf 5570650179) (lf 5570650179)) (node (lf 7181459523) (lf 8781559990880253329434) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302673) (lf 119856096395354) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 123157516959798) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027399367) (lf 909811792090447880) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485263) (lf 7231979454286396899370) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12147925125) (lf 9371846795140289593372) (lf 12147925125) (lf 12147925125)) (node (lf 3959840803) (lf 900825485436059712) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 5682272791614206427148) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204243271870) (lf 7969930297422576746566) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805813403) (lf 9371900847131911159852) (lf 10805813403) (lf 10805813403)) (node (lf 32438948806682) (lf 9150666034429723279432) (lf 32438948806682) (lf 32438948806682)) (node (lf 14564368585) (lf 855785094202769428) (lf 14564368585) (lf 14564368585)) (lf 3211569))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 9372026952319524274228) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 1144050659827368056) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 1071957877122252832) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473613) (lf 136354475368568) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9372026953419035902006) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 882802288551657480) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507191877809) (lf 7969885249331675054128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 123155772129308) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 1026926275002662976) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569875) (lf 828752500785184780) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 10805829787) (lf 1116987273641771052) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 136354475212876) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698504347) (lf 7674755343157132083220) (lf 14698504347) (lf 14698504347)) (lf 3244363))) (node (node (node (lf 352267) (lf 1080969472745799744) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 9150449851752004452406) (lf 12416589991) (lf 12416589991)) (node (lf 1026930679425286276) (lf 666609712007053320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 60480320979018) (lf 7231979450987862016036) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1543675923) (lf 774704902915325980) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 9150485882748046737466) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 936853181466918920) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 909835988728627270) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118759605141654) (lf 7379508371979579588652) (lf 118759605141654) (lf 118759605141654)) (node (lf 135802505339063) (lf 1144024264971223112) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967054547) (lf 7453340366678639755276) (lf 14967054547) (lf 14967054547)) (lf 3227925)) (node (node (lf 10625612834976808796176) (lf 8633913994989921583156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551866551) (lf 1026943874570682452) (lf 140200551866551) (lf 140200551866551)) (node (lf 1576312102422429726) (lf 882806692101259286) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 123156846174252) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1144013269854945332) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 1117015867520909402) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 7453232287984164061210) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253969) (lf 123159530078215) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 1008922876978036790) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120453701) (lf 972858889278226440) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 7453340380972290916390) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 9371765730346996776988) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 1080966172667330618) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 6124985642184786214924) (lf 62127843418185) (lf 62127843418185)) (node (lf 16711884985) (lf 7674755366246876266558) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043618172539877081226) (lf 900814490319781932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515701) (lf 1026930673049174088) (lf 1515701) (lf 1515701)) (node (lf 189121973354568) (lf 7674566191972782178324) (lf 189121973354568) (lf 189121973354568)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 864791193341919286) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1144037462735044660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 1080989269927788644) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7305658338692754096160) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 1117012563415990362) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 1026920777444524086) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 909815090625380360) (lf 14564335817) (lf 14564335817)) (node (lf 1080995317913600174) (lf 8781541985277836836906) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136283269) (lf 1053928081825824796) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 9371846814931498893376) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898621072) (lf 6272586616372495335436) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3162371)) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 1026937269984591948) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 936849887495585812) (lf 1794139) (lf 1794139)) (lf 3211583))) (node (node (node (lf 581639) (lf 123157785698362) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1008908583326662710) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 9150639028225121796196) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081637) (lf 7453376406470775062560) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957257) (lf 1080989264223535204) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1008911882130030650) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 972874282441244680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 8781560002974881234992) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 1144037461124431900) (lf 12416376981) (lf 12416376981)) (node (lf 101167217918100) (lf 1144019866924924992) (lf 101167217918100) (lf 101167217918100)) (node (lf 46734814781461) (lf 7453232280287582666764) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 10671579287) (lf 9372062976718496792620) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 1144039658134208588) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 8191291198819703324692) (lf 120410684874907) (lf 120410684874907)) (lf 3342673))) (node (node (node (lf 1400971) (lf 1144019867797536832) (lf 1400971) (lf 1400971)) (node (lf 1450149) (lf 1008916279908171830) (lf 1450149) (lf 1450149)) (node (lf 1630279) (lf 882782497342062600) (lf 1630279) (lf 1630279)) (node (lf 495454789460115498) (lf 7453367401470543560740) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 1116994970222952506) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 909834881834975240) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1071965575314260038) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 9150395803058917769260) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 954873079011115080) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577667271) (lf 7453376395475658784780) (lf 16577667271) (lf 16577667271)) (lf 3227927)) (node (node (lf 12953329823) (lf 8633941016587685855284) (lf 12953329823) (lf 12953329823)) (node (lf 140200551833759) (lf 1117015867118256212) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321423) (lf 7305793441184017317910) (lf 15101321423) (lf 15101321423)) (lf 9060319243))))) (node (node (node (node (node (lf 548869) (lf 900805696709787676) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 900818888366293044) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588483047582) (lf 9371972926716181774420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070927) (lf 7674755344256643710998) (lf 14967070927) (lf 14967070927))) (node (node (lf 80999653353768227677749252) (lf 123158724673543) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 9150485880549023481910) (lf 32438613270563) (lf 32438613270563)) (node (lf 12027628456416746422278) (lf 675621309442588680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139946) (lf 7674755351953225105444) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10403111059) (lf 810733701679185948) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 8412697184591615311930) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 936857579513495560) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 1071971072872398928) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1008906383632285740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1008926176720928840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 7453160227091591118868) (lf 14966907031) (lf 14966907031)) (lf 3244315))) (node (node (node (lf 1597575) (lf 819754097556504628) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 106115624206496) (lf 1053962166686498906) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 909828290133966874) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385031) (lf 1117009263874179079) (lf 385031) (lf 385031)) (node (lf 8633913990596238000266) (lf 9150539923744552026166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166964745) (lf 891795194289242120) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361578709332567638062) (lf 7969885243834116915238) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12147925139) (lf 9150449837458353291292) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 9150666026733141884986) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595529) (lf 7231790286609372577804) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826908110942) (lf 8191246189211708604484) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 18143888187405) (lf 1053936877918847020) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 1053952271081848904) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 7453232284685629177876) (lf 15101272265) (lf 15101272265)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 981884783653765174) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 1053941275965571124) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 136354475212902) (lf 14161633475) (lf 14161633475)) (node (lf 6778798148) (lf 7305703374689027883040) (lf 6778798148) (lf 6778798148))) (node (node (lf 1433759) (lf 125359359090788) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 1080963973644075062) (lf 96768634470540) (lf 96768634470540)) (node (lf 58829979607107) (lf 101166210138120) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 7453340386469849055280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1252030385236402182) (lf 8634031075386093895708) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 7674539165976971395084) (lf 1745107) (lf 1745107)) (lf 3260675)) (node (node (lf 6375612447) (lf 1117015864433901612) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 1144030862041055308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51683154083866) (lf 7305793440084505690132) (lf 51683154083866) (lf 51683154083866)) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 1144016568994218042) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 864791189114060854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 1117021358502264934) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081609) (lf 7453232293481722200100) (lf 16712081609) (lf 16712081609))) (node (node (lf 11879456909) (lf 1117021358502264839) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 7822320309438543102010) (lf 12819243183) (lf 12819243183)) (node (lf 43985633099844) (lf 114361557975048) (lf 43985633099844) (lf 43985633099844)) (node (lf 64877763379250) (lf 1071961177267748926) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12416458901) (lf 1053928081826037788) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 981894675969966152) (lf 34638307581975) (lf 34638307581975)) (node (lf 48384216432660) (lf 855785093665898508) (lf 48384216432660) (lf 48384216432660)) (lf 3211535)) (node (node (lf 14966841503) (lf 1008906384169156660) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 1144042956669141068) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843413) (lf 7453205264187376533526) (lf 1843413) (lf 1843413)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 1116978477548142603) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 9371846808334429126708) (lf 15101075617) (lf 15101075617)) (node (lf 4362584112) (lf 9150639019429028773972) (lf 4362584112) (lf 4362584112)) (node (lf 17114587343) (lf 6272613645666841002010) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293082253) (lf 1117002666804314119) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 123157516746806) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736546106338197510) (lf 792714901499052040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 7453277330577507614758) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 6863008536317934354460) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 123157785395258) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 1071967769371164680) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 7674728344649111994430) (lf 2023607) (lf 2023607))) (node (node (lf 120409073885339) (lf 837764095536480300) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 9150566955237920948296) (lf 12953526455) (lf 12953526455)) (node (lf 999917878626533526) (lf 7305604288900155785236) (lf 999917878626533526) (lf 999917878626533526)) (lf 3178785))) (node (node (node (lf 1335443) (lf 1026919680415924276) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8634058110177997701172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 8855491117547673960538) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7674755346455666966554) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 123159933182042) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 981884781170737206) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 720660604922314760) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090799) (lf 882806693443436586) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312389) (lf 8633977032190565351452) (lf 10537312389) (lf 10537312389)) (node (lf 3557187619) (lf 8043681241621995257920) (lf 3557187619) (lf 3557187619)) (node (lf 132505178546321) (lf 7969660049559096819724) (lf 132505178546321) (lf 132505178546321)) (node (lf 140204310388927) (lf 8191291225207982391364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 17594132365324) (lf 954857685848326188) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 8855491107652069310536) (lf 34088820293674) (lf 34088820293674)) (node (lf 1777865) (lf 7453250299084138692628) (lf 1777865) (lf 1777865)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 1053942377691824182) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 9150639001836842729524) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 1144042963245973610) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789637) (lf 891813892027105312) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187857) (lf 131956428857456) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 9150639002936354357302) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 891806189405683720) (lf 129206509461699) (lf 129206509461699)) (node (lf 7583957040) (lf 7969876242132420296752) (lf 7583957040) (lf 7583957040))) (node (node (lf 12282224791) (lf 8855419025868775440412) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 9150566950839874437184) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 7305631306099873546252) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 4228112407) (lf 8855464070661142249516) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 15033221196) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070875) (lf 7674737328758622568468) (lf 14967070875) (lf 14967070875)) (lf 3293511))) (node (node (node (lf 1138699) (lf 123158188318784) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 8412580088802280210486) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182341) (lf 9150666053121420951658) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549839560) (lf 909828290805055524) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14027202705) (lf 1144050653250650119) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 900822186901176378) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 882809985133166600) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 972885284000301124) (lf 1859795) (lf 1859795))) (node (node (lf 101165808402580) (lf 9371999917527620468764) (lf 101165808402580) (lf 101165808402580)) (node (lf 101717107957927) (lf 1053952271081635912) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 936849886958714892) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 10625612834976808796176) (lf 9371765743541136310324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117023) (lf 981901273845153876) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 7453250300183650320406) (lf 1826911) (lf 1826911)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 98962892226612) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 1026943874973335642) (lf 4362469408) (lf 4362469408)) (node (lf 15101321425) (lf 7674566195271317061658) (lf 15101321425) (lf 15101321425))) (node (node (lf 774698310208405636) (lf 1144024265575612488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102815948431523) (lf 1116992771199696950) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893165251) (lf 891794094777597960) (lf 13893165251) (lf 13893165251)) (node (lf 62129856897071) (lf 909828290939273254) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190509587) (lf 7822239228152575868956) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 8855464078357723643962) (lf 16174686381) (lf 16174686381)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (node (lf 8121139288) (lf 7674737351848366751806) (lf 8121139288) (lf 8121139288))) (node (node (lf 8043492070650799079562) (lf 900814488574951468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 1080987069293920328) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 7010483405318030360596) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195173))) (node (node (node (lf 1089541) (lf 1116991672963498036) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1053965470187470900) (lf 55528894341157) (lf 55528894341157)) (node (lf 3615931174303144902723) (lf 9372063002007264231514) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15772459235) (lf 7305649331493499338784) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 1053962168901124186) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 1053965470321688630) (lf 26391299309580) (lf 26391299309580)) (node (lf 14564270279) (lf 972862187813158920) (lf 14564270279) (lf 14564270279)) (node (lf 140203773485231) (lf 7453340383171314171946) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408773) (lf 954848888547278876) (lf 14295408773) (lf 14295408773)) (node (lf 3959840787) (lf 8633977051981774651456) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360086160) (lf 7305586270103599759372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140204243140798) (lf 8191327255104513048646) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223348365) (lf 1008926174841880620) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 9372026963314640552008) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 882806691967041556) (lf 16711885013) (lf 16711885013)) (lf 3244337))) (node (node (node (lf 73735) (lf 1144014369970962486) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 9372062981116543303732) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021443) (lf 1117018059967348836) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 7305766425083811184672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 139653010219134) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9372062982216054931510) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576127045770) (lf 891809487940616200) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16174948529) (lf 7674755358550294872112) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282159251) (lf 1053965468576858140) (lf 12282159251) (lf 12282159251)) (node (lf 3557064724) (lf 9150611986836148224064) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 10805829783) (lf 1144008871808647212) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 139653010145356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 7969903248337021779988) (lf 122610245066955) (lf 122610245066955)) (lf 3342667))) (node (node (node (lf 614411) (lf 1116998269764829248) (lf 614411) (lf 614411)) (node (lf 1450151) (lf 900819986133090358) (lf 1450151) (lf 1450151)) (node (lf 8412670170696942895236) (lf 693631310173929480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320978986) (lf 7453340379872779288612) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9371846811632964010042) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 972881979022753800) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 936857586492899398) (lf 2023543) (lf 2023543))) (node (node (lf 118759605141652) (lf 1008905284120641580) (lf 118759605141652) (lf 118759605141652)) (node (lf 101717107859607) (lf 8043735289215570313288) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 7674701295563557027852) (lf 14967054535) (lf 14967054535)) (lf 3277077)) (node (node (lf 1297071879269629968) (lf 9150422829054728552500) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 140200551866543) (lf 123159530225748) (lf 140200551866543) (lf 140200551866543)) (node (lf 1576329145188204574) (lf 891813891356016662) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 100064886702087)))) (node (node (node (node (lf 1597573) (lf 94567328956460) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1008922876843819060) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 1144037465285181530) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 7453250302382673575962) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 123159530496084) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 8412670160794827784246) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964805) (lf 999880487445102600) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324271) (lf 8781505954281794551846) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122309) (lf 7084387479601361141788) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 1116994970223165498) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 6272559594774731063308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708208312) (lf 7969930293024530235454) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 9150485875051465343020) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8634103157169387765832) (lf 16711622837) (lf 16711622837)) (node (lf 189124053770312) (lf 7305649324896429572116) (lf 189124053770312) (lf 189124053770312)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 1026919677932896308) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 1117018066946818148) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 7453232291282698944544) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 1117012562409111563) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 8634103147273783115830) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819716) (lf 855774093314916360) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9372026984762365821102) (lf 882806693846089776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 1116978477548535836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 954868679756578880) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 828747003226963980) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 1302559) (lf 1026943871886327852) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 116555078336588) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909905947) (lf 972878684514615316) (lf 52232909905947) (lf 52232909905947)) (lf 3244351))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 8412553067204515938358) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9371999957110039068772) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175112393) (lf 8191246169420499304480) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8412580091001303466042) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 104465953177608) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 1026906483793362972) (lf 14563860629) (lf 14563860629)) (node (lf 828761849185206420) (lf 9150639008433912496192) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972254741) (lf 7453250294686092181516) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 12819095707) (lf 7379517383576880857140) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 128649974825036) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 8781587009179482718228) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178841))) (node (node (node (lf 1663115) (lf 109956263641095) (lf 1663115) (lf 1663115)) (node (lf 1515685) (lf 8412616117599299239990) (lf 1515685) (lf 1515685)) (node (lf 43435608825923) (lf 891789696731021320) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411962059) (lf 7969876235535350530084) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1008922877246472250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 936856480001851400) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 936859785516154954) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437673615379) (lf 9371756731943835041836) (lf 32437673615379) (lf 32437673615379)) (node (lf 7010591510958326464662) (lf 8634031099575349706824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564253847) (lf 7674737324360576057356) (lf 14564253847) (lf 14564253847)) (lf 3277079)) (node (node (lf 15100813471) (lf 9150449850652492824628) (lf 15100813471) (lf 15100813471)) (node (lf 7084410014100092207262) (lf 1144037464882528340) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114603743) (lf 7674728322658879438870) (lf 17114603743) (lf 17114603743)) (lf 15033491467))))))
set_option maxRecDepth 524288 in
private def p32658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378c06d81cf0f49022e045814920e63fbc7478e8d199638746ae82d300ea0eac06d8039055e0a3c3d887e70ec6021c0d181a51c7e407e0b38da69fdf0d9c83a8de28293022c7f7808b00e6072c23f8e8f1d1a332c6f68d5d05a60eac02b80fd055e0524147447f839601cc02d82dd08fe3ab46f983ab043603f4148814982921eb223fc2dd00b601cc23f83ab04360a443d687f10f423ea223fc2dd0396407c6f7444f9fb21efa045ce9d1d8e38b475b8cf31bf635d402d82d100e6086c06d81c901fa00e4157828d0f5a1eac3d887f10fea1f9c3a187530ece1ed43b1801500d202bc181808b089e11fc83dc51b1e1a3c542588f1c9fdf38747108d451c3e016c16e8071055e3fba83cc789052141de2a685dea03f334406d87a48f13407c3c4507580e6016c16e83671be632a46f78d3901b60eac10d803905221eb43f8875300c91f063f387c0a0e73a5c1b38df88faf1f0c3eb50718fe61e0a837c0f5028541b603d81e120cd41ae0eb80cca00b40141484fa3815e1b1c7d1426380b6098a3b5c76b015d40ce02d9032a0d303bc28380cca0cf03bc48fc50901991d2e3a5808a921f243c1e7891ea0cb0c34066430f861e03323bbc7ed0eed418e03a8ff8a0c31f1c3a747c99f861f22810d02103ed41162199044a0bf0014032426584ca02ba82ec2d71f51415e3e487d38fea1f4a26cc07f09b11d9602b80af0eca1fcc3a78069000a3eaa3e5c31d01991da605787650ed21fcc3f8874f0f96415c24344dd80fe137282dc06105ca033282cc06d1ffb3ff40fb5053839601cc8295057800e01a282ac3670f49414e07e905186ce3fe2827c291001e060a826cffb0f59412e02b84a509111dbe3b780ae8efb1eb43f8877d208d0f7639283dca09302bc3b287f30e9e01a2823c0570289411633984caa0870eb437350418eca02ba7d1cfa306093eae7d58262a073015c81c4fb99f721eb281fcffb0f6d40f63a787f30ef2051281dc05700d940e601e80649fc3036416887a49f6f103418247a580ae3f443f387a504c2003c0028fb69fa3015c3ab87811fc109967e88264a06f015c0a35035833e07c2819c0fd039201d41d58367030640a4818cfd90f0d3f0600a80af1f821d02817c7e70f611f163f887c48fa31f0c3e8474b8e9602ba816c767015d40ae7fe81eea05303f40a1428b87560a2a813c2e70809409603a828aa0470f3420750219fb21e4a80fc7ed0f5d40763d887e70ec53fce03c80e705823fca3b6c76d015d406e19683529ecf09fc16547a98f523d9c17f4fef84363fbc7d45019871e108a80bc26f070140560ef8408a0270a04213501184fa108a807c33307aa0ec27e7c0e51f9d40362a086e6a017142c06650098a2e184a7cfc0b501763e7a803c32d06a140160578fc10f55400e3f987a8a003186c2c94fff8fe21e827fec7931ff71fc43a94ff580b63fd27fcc0591fa51d16064840882931d143be81489fef09fc1624fdf8f563f7c1814ff5807601923aec7f50eb93e967d283029fe7012c0494ff180ea016c10d8fe51fdf0a347f6c79f1fab1fd43d54fd19faa1e823adc05b1fc91d2e3b287f30eb51cfe3ce87a50e7e1d2c3a787cf1fa13fae3b480ae9fa33f440344fe98fe21f2a7f3c7a50fce1f3a7f2c21b04c53f8e219848e9fc3019400181429fbf1fd43da4fdd80fe3f6e28280cc9faf3f5c0574fd39fa602ba7ecc7f10ef93f5e3be8fd58fe21da27e9c76b1ebe050a3ddc74b0f753f4600384889f9f01e40db8f9e9f9b1fcc3bc4fbd80b23ef27e5c059007a03647d0c065015e3e843a74fc98fda1e227d9cfb30f393f1e0e481429f8b1fcc3ce4fc38fea1e123e3c7f30f8d3f063fa87669f7f1074202419980f606627dec0fd1f7702bc3b48fb98e8a1df40a2477f8efe1fb43d14fb7828601947dac7791f671fcc3a74fb18f221dce3fa87729f5f1d2c3d24fad8c5e19d27d5c7a5015e1d2c3b6419d80f606727d4c21b04c10676083819c9f4f0bfc7d2c0af1f471ecc7d0c7f30ec93e7e02480929f3b02d405b84089f371bfc3944f9980f60672201c6f90e29100620180c708013e5e06484049f2b168c38f4229844e08a437a4f9382a60e127c8c6fb0e253e3e0be81a89f1b1be43954f8b85ee103a7c4c0ed04253e1e19c835c9f0b15042e34f838e021caa7c0c33b02720d727bfc3a30e3d3df63828734864b03b42144311864a0c440664f7b805e00c43204f79845a0bbc1514f7785da0a8229ec2eb054514ce29980b90a793dd638083cf06d53dce00d803108e53dc6110821f07893dbe1e083c500fa087c17682a29edb0f941e04595888216527b5c07f0a1a110426e4f6987320d6a7b3c7f30f653d9605a80b90c261c2c2c94f5b9eb6164a7b1c06309313d863e68f5f8fda1dfa7aec33b06b53d6e0ed870b0c253d6605f80c50069088e11082230de93d5e28b80cc9eab1ba437785908fcb1fcc3f24f538e0a1c7a7a8c0c704253d3e07583269e9b0ba4360459580fe143426a458f8b2a1bac2c74f4980fe10ec7a444b18a0e018c258843909313d2e28486129e93141426a4f478a9e1544379835b048f096412380349e8b13142e24f43844a0a822e5c5f10b9613f43934f41898a1722087c10f032d1c5e37e87168a9715242a580349e7f0bec3674f3d86660f2c1d74f3b844a0bac13642b585f60ad279cc51d17a9) (ReplayFast.packedGroup 6 0x41be8378cbd20f7059c672506fa0de32f27efc2cf1fbe0a323ccc21b059e0ab43f58799051941be665906f19c941e621c84b308ed41be64c80e520de0aac1568cc5009641d60dc8092a0df03dc10d82cf051a1eb47ec8161195207240a24ea98e620bd4203479984361eb43cc8775205e016c03a8ea8a0d33b1c827c77f1d6d3ff617a80cc9d5301143a4823d024618cc22b86469c7f0f242084da78ca211da6aec3a908160ffa665cffd1c7e037c6658da71aba0abc0d180391d47021c733875e9b4f369c74b4ea19ff640ea3cec2cf00ea0bfc3ce87b7000a399e7fd83d89bdb07040d0803b00c9369e8278da702ba37b402480df20d20aac1568e670ef20f6481d803f1d423a8c7548eab81d2025a751c49b095e12947558ea30ade194421c8476a0d3015c06f81c1059e01d48348005051a1eb47ea8ffb0f6a40b481d830309de126c28d86c51d5203a429b506981be417e07e83d920bb1d3c7e687f0a0b3086401e9053851a41341ec504f81be0704825c1a1208f00ec822c3d90eaa1e540f8404380860864820c087203a0a32045c08b051940f6208879ca03f10fc21e86f49ffb3a5c66580db203e05847fe8deca0570ffc20082f520531c2c2ff87329ffb00ec07b81c91feb0f647f8c74f1fdf3f340a24fe784761e643d64387834a0e1a7f2c0ed0a693f8e28e84e69fc3150422c85609f971e8c7af81429cd309fc734438781ee1e121bfc37f0dda0e1a7e3cfe709113ede0e68fbc8f43015c3d0479d859e1e723a5c0710e953eae02d8faa84cb016c132473f80ba1cfa7d4c1c31f951e1616c8784851701d41454f7985a63eda7bbc07720893d0e16e90529e7713ec7f147f5838641ba3f9c06320d11fc60e190468fdf070c7f047ed89e6412a3f5c2d71fe101ae02b806a80cf015c033418380e6060a130c05b04c10a3603a828c830b01cc0c2418780e6061a245c05d0915122602e8488810f01c4043448780ba121a247c05d091d123602e848c84cf016c133414580b205120a3c059028d050e02c8142899301dc264408980e20222148c0750521132e03b84ca8e871fc43a147e18fe21f823ccc7f10f311dd63f887748fd31fcc820473d8fe61cf23f3c7f30fd51f0e3e187e88fbb1f0c3ee47e38fce1fba3cdc7e70f351e5e3f687e28f2b1fb43ca47418fea1d023a6c7f50f2d00563a680148e931d2400a47478e8e00523a1c74300291d063a080148e7b1cf400a406581b2015c03243d78756072c16c83d69e2b015c0e080db007606840324ec780b6417275bc0fd00b23f1a057c1c1015d3a763838f949c5b01f47bc453d80fa14f23d8c07d1eed135603f84d4813301e404c409780f2025a26bc07f09ad136e03f84da84db018413642a980fa0aa2150c07d05410a8e03e82a2854b01f415247a980fa3d0a153c07d054d025603c8094812701e4049410f80f6043a0cbc07b032d065603d8194833701ec0cd406d80c23cea034c06d00d23a747638f151cb238b475b8cf30f06370c0ae8ee08f3b1ea4146478381be070410d807305a2016c07b81a100763fd43a787f30e7a1e0c3ce80150f6202ba78ac1611dc11ec60c28fe51f5218cc2a183ad0f571c0c3734065a05601923a9c7ad0fe21d4c7e8449999320694640406980da01a47108e8f1d5a01cc0e583ab05ba086c14887b10fce1e2c76181611c9202bc0ae8db0815f01cc07b81a1030501a603680691c3e3a3466881cb015e390c20684991b5e057475847a1895e41623b3c63d0069126606d81a120563fd2057c1611d6101a60368f15093201a465a8e15015e36440ae8e2680d3086c03a82d300be072c1d5806905221eac3fa87910f420574728876719c91e860e58c991b361d9e06d840d03ed12661698ccb1c3a38fc06d81cb075610347f78da702ba3a5a057c40d038a036c7fe8ff480d30b4c03a821b07560a443d587f50ece1eb43f887a10ea61d0c0e5805b01ee1e140d08cbd01b600ec0578fe5002a01a4277842b0902126c24c8e5c9fdf06840fa81ee9e2b01d4169806d1e2a086c0b0815b1fde1fc43d682910756389a7f7c75319ca36ec7e8c0db1fe93ee613f8e1a9e2b01b40b08e969c130b4c06f840d05fd1e1603a81cb075641e40c141f580ea1e543c887ed0fea1ebc3c2904e8293072c02d83672051022e02c8fb880db022c0a48e9d1d8e38b475b8cf31bf6072406d821b00e60b4402d81f50d32370c02481c901b6086c03982d100b6067c0db8e590ef240e4032806d1c1239dc01f849b01d23c3478e84a51e2a10e432884748ef303f40e4874f0fe61de48234e0981b61df414687bd8f561fd43c881f08efb01e415580968d3303f423fc1c901b6016c81e8ff483eb07d47f8828d0f5a1eac3f887f50ea61d9c3da806500da02bc181803f090641ea0fac07905560ab473b804b013105260a48e8f1d1a332c70e8ded0756072c07e81f520e61df403a82d30522086413f8e6687b3015c03241f58396036c02b83ab05a640a43bc87f30e9e015c03a8fd10fce1ec482f82908293022c03c805b05ba052483983671bc637cc6548def00e6072c06d83ab04360a443d687ab0fe21fd43a987670f221ed43de80af09de11fc6f3840d1f6e0f6417f86c50d321c8415582ad1c1237a4360804b016e024c0cf81f488ff036c0b38ff51b0d0a3e313853a82930b7423f8cb51c42)) (q (ReplayFast.packedGroup 6 0xfc2528eeb1dea19442b790788fd7037c1688f148f0703f43a9804903821df484c47538f0636ea090c7311ff900de01b81211d1e38847568d65199639240e080d319b200e43a98db102ba1fac6f940438562010a665cead1c42359466c875302ce36c23a9c1a501ee00e4068821b05ae0f643a7875120061dcc1468291056241f2090c03700d211fc168875301be048470f8d4504360abc665412199a2378c6af80390346070406f83c900ca0f643a7875120e21dcc0908daf02ba37bc07e87ef1e7a060a090c0f70241378e168821b1bda00e46f14deda10a09fc6ac4cd199a2086c16880df19020abc0d187bd0519378e06f81a3055e41023a9c47f05a200dc3a98e1f1a8a086c15780d519970a343d68ffb196a00e41ec4753806e1a646af8cd1007203541ec87510eba1d4c6f7815d1b5e069404382b31cd11d4e01c83d90e9e3f3483f447f9c3a332c746403780d211fc7478e211d5a33646f18e490ea63b5c06c81c100e60b5c10d83c9006e0f643a78fc520063b1c3ad829106661c0c1b687eb81fa3fd201bc0e905ae086c02d8037007e3b2c04b82ab051a1fac3d68fd51ff640b4258903b09063b423a9c0d9038201e47358df303c605746d8803b01b2070403982d71bda0f64205874f0ea602dc8494e6b81fa3fd401e827f1cd5378e710816102ce37cc6d8803b1bc5390e7af87469bc7072407e8de31fe201aa6f1c1b91c2a05b40268de29c2b039404a4de39db212b47654dd78a0e14d23a9c0dd05ae016c1ec874f21261fa40618eda88ff01a43a98e8d1c3e334406d847f1b5e05746f781c901fa39a46c8cff1207111fe70f83c901ee00ec23f8e4303423f443a7875120e21dcc090c0af0242361e19683ae88ff387c07b816108fe37ba3ccc0e9037602523bcc3651d6d1d4e3bc80e91dba01a41e490830ea632d484e8d91009205746f181c31b0d1d4e3bc80e921063b743cc8753009207040748d878efa037c074821b00b60b3c03a828d1fbe1eb47ea86c51ff640b481d84ef093614da3bcc7791f7232d23bcc77901ca385406780b5016e3b7416780690f3207048428d8702d6375c7438f158e9e1d548498e898f2a102c0fb4e87a07612bc13f8e889baf421413f8e869b0f3c540e080cf016a02dc16790871b0e05046eb8dcd8f4212bc2058dd92075361e07280cf059e01d40b88d8701fa373427a8fb69e2b02d405b82cf1e2a3f442058dd9a1261d3a6e6cdd920ba033c81d84a50aee3732718c03308e9385634c8e148ef33b7410d805b00d20f2484180df0ef232d4717909d1b2201240ae816b1bc638c40e184af1b4240ec155875501261e5481a4779a1063b743cc875302ba05ac13f908501be37a47438e890ef2427e257903a9baf375c0b28d86a10f1e0c6ea50839dba086c1678699196a3854842816702c205b470d8d911bc6421c025803b1fa203d4155874f0ea2024c8018773033e420a7dcd0851f71427610d82cf1fa21d3c7e2900304c20a4484dc333076136861678075051a3f7c3d68fd51ff640b428d903a8ea709fc84287530342368276ecccb1c393b6e27a8edd03ce3b6a76ec4ef09ee033417a8edc9ffb0bd436047998d32037c0e08ccb0436016c167807500d21e6405b80b501d2342c81e8ffd0eda1fa4817878f052235740fb4ffd89ea13dc6868d0f0e620e84203479999961a643cc81c102ba32a407e80491ffa426610d82cf01153ff615581bb0125341627784f509e613dc6868d051a1e079c0318ffc8f7b07043de4fef9fde1dc283ac4f51a1e1cc4686503d86ca0dcc8348ca88f3b41d41ff47999932068407b879904fe33123b1d01d010d1a66665821b00ea01a41e4876301b61e7434c903ca12f0f6401c8d6ca127086c7e2900320a709841488365209b0ea41ff46998f3a1d8c06d8ccb04360b3c34c81671ada0abc01c90528d331e743b18ccb209a05840b69087055e34ac34c8d38a10f086c167828d0f5a3fec843504d84360b3c6b68dbb055e3f44826828c8f3b1e743b190931ca142567f8903aa127421413f8e388f13060c3c482908f3b1d8c665879d00d14246111825aa11f3fec033508b8a2a422621c8f628f3b076406d821b059e422c8448fcf036e05a4155879d051a102c3d68ffb207642360728f01210212bc77f5089a1164224025908501ca086c1678dbb01ee3f4401d874f0ea2400c3b9828d05220aac049819f20f9422e844804b02ce05840b6908501ca086c16790870e9e1d448018773051a0a441558093033e422c07b803b20f9422e7e6907f1b0d421e06d8fd12076421c6eb84af094e37542588dcca1134214737908502ce05846d086991bd1421e06d8fd107b200fc6e4508581b60b3c15690588ea7086c1678753055a368407b8fd100761d3c3a890030ee6420e148907da00e04823a9c0db04360b3c82c828d0ea6368283dc40107fe1c2c83ac2f50e651d8e3b180d519021d8c65e80cf199641ec025907d055641d283ecccb013a086c167828d0f5a3f6483e8ce4a1031894109507d82ce326407b907ca0f7086c840907b193142061678cc5055a0a343d68fd9013a03dc672907d82c20514654506f8e161cca3b1cccb043601d403483c920de1d8c81ecd51055e40f23b1c21b059e3204157828d0f5a40bc7ec876320fa056c654907f839203f40a2507d9902126464c8041010d) (ReplayFast.packedGroup 6 0x10dc06e809b013e36bc01b8149050236ec07b803b1dc2086c02d83ab05221eb47fd8fff0e8601ac3ad842b0936120477a84798a0e3d8a0a4c21b1e3a0eac14887ad1fb2052470381611dfd10de01b828119c905ee35887328087010c6d08eb0815f085c81c8fb304c1019619c835a808736bc01b804302f601940578d4500720b5c10d83d90e9e400c21b40af80ca389c07382e705ae106413d8e1b207202bc3a781bf212502be17382d700ea016c82c903905561d3c19387e9212602bc0f38e3280cb01940e681c1037e0b9c16b821b08f2120c6798d511cc600e41ec874f1f8a400c763875b05220d941d484090e62399432b85871cb9120e23c828100ca06fc17382d7083a120a23cc28100ca121423c80e700f207340e080ab037e0b9c16b8cf31cc6017c36a86990f06144c7328e611cba195c252873f0eb512160e081bf05ce0b5c81c874f21261074728417f89663d8a032c4850a8605fc1e482f71ada394420780648a8712140bf82e705ae10740ec8483a1261d3c84b417f84360b5c2418291075237bc2a1827b04360b5c241828d0ea618cc3aa87951c7205fc0f84753807a0ac469c905f1aa118ce81c83d9007235622a1cdef08320b9c16b81d921260ffc13d874f06ca40e48348de8890b121416b85430e9e086c801828d05560a441d487550f2a3f14763836505023944319904b1b7518ce17380e70092024c0cf81ef081618cc1ff46d580be078c066463383763e7a2a1d039050209f4737448585ce0b5c20e81d91bb240e414084799b9a39ba0bdc17b03ea00da21bc28d0562386c13d8e2683eb0a0471341858e1617fc39b417f9ab2068c71c417b808636bc16b821b00ea016c01b86d5028206140e58e1d03ea35d401c83d90e9e1d44801875d0ee60a44146817b02fe0ac40ad80890e7a39dc6e1842b0246155c2298f0d00a6194423c41f58396387416b821b03ea3f3c6e1803b090a0f620c2c0371b5e010c36a82d7043601d402d843709060a441d58d7500720f643a787510eaa3f143f4875d0ee61e543ad81851b86056c3a98e58830b41c40c2448385ae01d402d87ad1faa3fec7ff902d07b240ec3ad84ef007e00e424d84831af642246be4437806e36bc02186d5086e3b8421b81410f5e0b5c10d9039090b1d3c7e290031d8e1d6c1488703075a0db221bc2d7043601d402d83ab1b620a440cf87ad1faa3fcc7fd8fff205a40e41ec903b0eb613bc01f849b090639f48448e80830b03dc0d2873d030a02240918633090a150c22984368dab0b5c10d87bd1bf60eac6d88291033e1eb47fd903907b237a401c86d48f7b0b5c70f87a506ce3b8407e8d910f5f09ec73b46d59fe634e20fac2ab0582416473b40439b5e00dc0fa80431969126635a8732815f140c27a8e350daa38ba021c2d70436010c05a80e701d603bc6408cbd1a16068c0e080af195233940ae8def19320ea407b8788815f070417382d7043601d402d80fd0f120ea405783ff080a0d9475b8f5f0ed613dc83a40af88323392045c41907fd010e16b821b008632a4672815d1bde32641d482910f5e3f2405781611979010e67282d70116320424c8cbd0346010c13d8cc489330e1c0b384988117106407e81c905ce0b5c10d80751a0a32f4045878907521ef414682ab064e40f41ff81e71a1a3edc28184f51a1e1b54685408b8832341407e81c905ae086c6f982ab011534160e482e703b20e1c0cf878503b201e468290811a1537be0f182e708320dcc1ff4de78d561a22679c1c10392379a3c2c2d7043601d402d8feb0eda3ffc8179052870f076420e82e705ae086c0e480fd0f120ea41ff836520d107d66d782d7006e0e1c07380eb196a33cc65e8c811c3a0eac0d181f4870f32d46d782d70f0a0e1c70e8e6b034632f21c3c21b1bde33cc1c390331cd137be04082d7043633cc24c83ab05221eb47ec814902b632a23c2cdaf05ae37bc3c28e1d1cd733cc65e83ab03eb07d40f847859bde36bc10d8cf30f0a40cc07b8e699952056c64c4def833e37bc6408cbd03423264724c049012937be6f78daf05ae086c03a805b19e632041d581cb00f20a443d68fd51fb240b40a484ef1952388602f906a9c3f072c0e48dfa9bdf067c6d782d7043637bc6798cbd075606841488c990f5a3f640a48ca902ba339270ec1cb038239626f9c19f012632f402481a1193137be01b82e9018e0b5c10d807500b637cc1098def0c3e33cc6878d0d0756072c28190049bdf00dc17480751a1633cc6f78d0e9be7107c6724def8756072c27b90049bdb18b43254de383ce0ffa6d8cdb10e9e0f6400180050f0936c61d582d920e2400c6d8800f052137360dc8ff29b630eac0e581829b5f3a5c6d0c281006d35962028cd9880e33461a083c499970f8c066478385ce079c833477d83ce1a62034c6ad019900de01b8ec3006e01a475840658072068c03241218a2e048234cc2f51ead11fe31b868a80d300dc713847f04360b4403482af051a1ebc3ca80d50d3207043a9c1a303e101a601b8e27006e35b434c847f006e01a467281c10ea61e0c3be47eb9e524224799477d81be0b446fc81e30efa02dc0748eff1b9a1fac780903b094a15fc77a477d8092086c02d877d0f323bfa3bec04901be1df46d047838ea6012484281c101be0b447378783016e02d40748eff1b9a3c043f583d92076))) (q (q (ReplayFast.packedGroup 6 0x42bc2e18808902b01fc03e88531002420c406868921561a3c394881490a701e403e831b058d206e6df8805017602f48518409215e365c0ae815b02be10a442990ab0636206c0be8871109e42c440b481b908e22dc40d83332105214e21482f7215e214c45788711095214e85790290bfe1a3c31485190d9a214c43888b89b2f02ec05e88051b7e428c2048827215e05041d8817d1b1a211a413c333065a365c1cd8826a1630a241d950af80fe01ec2a686090bbd42b640d85e1103942ae03f807d1bcd42a618982c6a147428c853c15d214b056c21250a39a9a0584843c07900f6421a708c62f0c9136fe41480bd01760ffc6df88031c2220f2850c2490591384603c807b082207a46a6815d1c96388a6dfc80502820ccc6c64d4d80f201ec6a0cd4d1a81365e1948333065a0d744134d8d8dfa0db26a6cdbf1b2e06946a64d419a823842438c33310b705f41d84829900a050442d882910e202ec40280bd00f201ec1ff82030bd206f40898131109620b4199835290e321c46a3c203084921c62f4887110961bf419983cb06d921a643883cb1095216e03c807b02c205740de482990b6201441481e90406058423d885510f20f2c208482990b601e403d81bd022604c40ae847b203620da402c829100a17a442e485b80f201ec0af8163037920a641d88291c56219437e885b0b321c4a430c1a70342351a42dc0bb105221a405e8d8d0812216c6dd886110ba40a42ff868f0c521464214909d85ee1b3284cc5410ac5425e2a08560a11b1aac36c4d8d905221a4212885b905221a4107885c905320a41d3886490530e74414883b0656050437e83a110b60db26a0cd8d034e35026dfc1a10346349242dc85b017602f41ff8dbf107538ae38385b10e3d21a642d883b017602f41ff8e2b033e216c41d80bb017a0ffc058807900f6056c109818510d20f3c843ce231ace06946da4e2b80f2421c7158e4b9ace068c725508780f6388c715c3cb1b7f0f3c42e818510d135c66df8e2b034a35c2842c69b1f35420e14483ae845708ac11686f4a1031bd411683c4a0ff01d4167876ca0af13e4219848f20ae132a83ec0ef0a711cf602d82170e7905fe21c817ea0f313f42198657091d41d632b848ca0e701dc27d87e8a0e3085c11d506b873641a609a8362a0bf077c1dd8194a0b319c4151505381d6412e0ec80cca08303ac81ec1db019940d677784ab1e0540ce17182bd203b087c15050158d2a2ed2802c45d0c993eee02f8fba9feb18bc3254ff39eae033403d83c49fe3138426f8d269fbf0bec2074fd78c66121a7ddc0630b1d3ee628a87329f6f03b40728d2c9b570b4416a8daa9f670ab48124089807213840444f9f855e021c80e90249ec315047a24f5780fa0bb406647778eee048a799c10d07723e6430484009e5303d407e8d169e3b00ec1ec4f1580b23eea780c2af04364092770c05300693b7610c82b120493b6e1678219055a0a3276cc6c7060939862868e609daf070c7eb81469da3077c1dd82ed07fd3b2e1dd87b09d8719dc758c3c9050a0efa756c2890d263aea747c3df1d1b0d041df4e8785ce1022740c62d0c9139f618984289cef04c41ae4e6f84920d6a735c13907360d72734c1010329399634987289cc70bb42034e6188823d8a23dc7070e3d11c6238801f08f5397619583509cb31bc43294e39874e1c7a71ac33b078938ce12a83609c5f0cec1b04e2787360d8a70fc1531c3b1c3c2cb43838e1e0e0a70dc5470ae5381e12883629bf70cac1e7836c9bf30ce41af4df38e1e054c1c14def85360f126f4c6370d09082610484249bb31c3c0a985a50b21373619483529b871be43894dbb864210a26d8c2ed080936be2b18da18dba1c4a6cdc6db0c8d364631d863900691f2e18587ca9afb1acc0664d7b85f60ada465c2f50d79229645288ca9aeb04740d64d598e161cda452c07300ee17842f388a49aa30a6c3434d458c121cda459c29b077d22964528cb5116534e618d86d89a1f0cb41da4d0d843e0a8a682c07700ea32f2679c313084533162848531019932f6317867a996b15042e44ca985da0eec80a4c998e161cea48fc05b0f9e3fa47d78feb0016098a3dec07709fa1fa23d7c07901ca03323c4c04d01291d9e31984888ea7076c076891e8d33016479d8f61028518ce83080668bb317840cb801b0129150e0ee8107032912162ec810e890702e47fe44818e161cd223cc5b90c51110e086833b032910de0e78367028510ae2bd8176870f18fc3b343798c821bd2160c44508861bd20fac7d1090d010e3cd8748806f00dc02182811d61026e0dc8094808700dc0fa8043086e034401b809b050235b204dc043086e036404f8daf006e026c1bc838705ce10740ec8fcf036e059c84982c11cde1d3c0b4803d211a01aa1bcc09b008610dc06c8daf013e00dc1c3821b1f9e0aac14687ad1ffe3b1c0ad816720e63b8204dc043086e36bc01b809b01b20de41c3c2811ca10de606e82811b763bfc17381d900f21fcc04f841d21261d3c01d806b093603dc3b8821b013a11e40cf83870f12048c6fc83a91dea155c1ff84a106fa0de42158eea88f3076420e80cf210110ae0268149a03e11ca04dc043086e037406c8daf0436026c04f805b029239646cd8e61075603dc01d82910f5a3fec7ff8743085601ac3ad849b090211e472e41498086) (ReplayFast.packedGroup 6 0x70c07090eb1dae3ef41b48c9306ca322465087310772102230ec05f0c3a16ac0b84ddf80c2323423d8ca10cae2322647c061191a0b441408c8e86d3195c16f8feb1fd2123c0088ff906d21c4a30ec61d0c3e32742518c9a9b57017c64381c3018a02cc29d8061191a018c64b80550dae11ec6478ca11b56037c28086571bbe123c00680111e29377e3e68fe91ebe3fac004814498f332bc63c4dc58dde1ba42c94da985ba41526d1c27f1b4536260308da905a2036c10b805f1b1203040b68d9d03861fbc81c905506ca1d3c6e28fc51d52098c32b8dde9e6734640e18d149e3b00e47d04e5f9dee384e2508eec9b4f009c00b8da69b834324006848e9b5b031405985349a87350c70981a51a9d350e0d381a11a85367e33084749a270314031805f0b4a151c68981710bc63d6a07ec64300c6397c07e82ab1b5a018c3a787511f9a1d340a28003001e03d411e8d9e81fb018c07e874f1b5b40e478e8d9e81fb018c02a80251f9a05140a3800901ea03f41b387e91b1e370416b8ecb1b59397e0b680c100c6008c01280a9039e07240e18e571c6e384c72f85790aea02bc37a836507723ccc1cd834aa1db1be439350eb86ce0b7476b50c7842e431a86ec1c91f7932be38590dc98f3178c3094c7798ee322c63a81a3191131de63b8c79034a32ba63bc1a7034231da874c2370c991d9e8718ce2800b004c0028766a1cf0cac41650e5863610a264ac063192a12942558dc6992b018c64b849d1929438e25284ab1dd1344e0318d13094a3cda870d0390e9e097c3f450df80c6018425184af19914376031805f0a8e164a86dc6ff0d2a1c9a7e5cfcb04cd43661e78f82a1af0f9421350d584aa434e72c835a88f70314059847aa1a31d543e684a5219f121c0038066a19b1c3c16050cb9f6a051a864c2d1123d431e1688faa8e7f1cfc13150c58552430e1a083c0a18310b424f8486a11f085c3e2c2df04c5132684787da88c313c426f84c908c21f143ea50bf9eb23d8a85ec5151ec542ee05c80b70e621b0a85cc43b09a93e7e38687348ec30f943048f9885170eac157828b0306000c0078f9e85171e2c7e4902f0ec20a2c0028086a16f17040c343dd83a60b841ee4f9f859e3e7a85ac54f08921bd2859c5db0b292c7616b826692d3073c0a1485b8df61bf40c2885b12d12b1e85986f492d32c741fa8ac690b71bec42d85e912d1216e0c286fb0bc230a41e486df10b542ce288867f0892135a858c085035d42b62a390ab8e1e1bd2851c709210f0e5438f4ead8dc2192a74dc45d1d2f18bc3234e8b8dba158a725c38d1f0d390e38683eb0e6d383e22d86469b7f19246cbc6db0e29365636f87149b1718b43234d49810a13b269fc70f0b1934d619f812d06c123ae34886310ce923661e78410919f013404c48c58846212e17b86ca908f3bcc67684a11df921167458e970ce63a6a41dc83b00dd210e03c807d04aa0b2241dc07900fa0c4c12482c2900309241b1406f80de200443285c310752006037811b10b901be1d08801022e20042f4806f0742208c408807900f6226c04285e1118205f469f482d8e0618c4373480386660f54841480180de0a1c46a47f788be19323fac51d0d91130e31686e688f71b4429d4287874238aa08dc3a1022f16a423d406f806e200441685c31006212c2f38847108a1fdc03c806f00fa01ec0be8cb5108602142618d3d1a6a06b40d582870236045c72187f49173083c21448b787aa3ab2457c45f0c8d20b62f4884b066601e403d8203037a044c0988353105920963168658902f1a3c39448019002205a40ec5af0b2120064578801103a20940be90ac915f17a440e48258666403c1d8882510fb0f240c2487986560d4a423c5e1108d21a611b900690ab01f443e8855034606946ca485590fa01e403e8d1f03423522427c4c50ce920f608e83529053131433d48098462401a402c07900fa0b1a2c0c07900fa0b2201bc83d074220f405e80bb100a20a401b8581101210248578e2b1022215443888c090132024715884f102121662f785c6909f01e403d90871c46056c7254809874a2024408483d8b0200dc4148805017602f41ff883d109e20241d38810909f38ac4088333076205f4460807f00f6153485785df11e617bc7c1483d900621542d8847b101305840ae8d4c8b0300dc40285811012206e2d883a708f5202642a83cb10f116061e48037100a206c2bd85b10b021cdc40448278a321b2240dc3c911720c8401b83b5100a21541ea88f30e160f2439a88b905ee1a3c36588ec901321541ea88f2876b0e9423d40379052201401b83c91012206c42c83b502fa22dc8578185115d0ed61e483b5030a21a41da870b07921cd40c288b905ee1a3c36588ce876b0f2405f80bd00fe01f4360883d0d12429c4278827076a0a2440b83d51049216601b83c910b20c8445c48b782fa22da45cc42302c2109a43ec07900fa01ec69e8e0f034e362a42cc805006e0f2441e818510d120f643e8859079a20f243ec3cb07aa21f2427c84f07aa23aa45bc8b7118a0f5442348b78bc2212c1ea88d8903701f403c8815859209f4163480d80fa01e485448099006170e37e8714806f20a44028dbf1036200c37e833300f201f440a80372152200201bc803066602fc05e807f00fa00ac03d9083101a1a2c34483b10c5609b436086e7006e)) (q (ReplayFast.packedGroup 6 0x126c031873d119a3f443a8874d04fe23243af8d7f095e36023afc217004e005c159823d0c8611d239ec0c50166328204dc0b3002e026a28dc16d010d03e60208063010e146c0b680f88bb3166438c45b385f6105a2bcc61f1f75146e24d80c50166189429a40f981f212bc2568f2281f33c942558f34810f018c0438e4f01f20a0472340f981fa018c02f80871bca03d40308e3d1c9e010406080231fa20b443a790031f9a10dc72b80f9033e146c6a78d4320be065472083a91e01146e07e8041010e018c72780f9033e017c6f280f500c238f47e8874f1f9a10dc3ab87bb05a2036c059801701260aac20882fe81f3018c02f8de501ea018471e8fd10e9e1d443b9803b0936048c2ab875f1cb61164228827f1c6e1ff439e408781fa010401d849b00c6018402f851b010e15e42ec80a9038607146fb8deb1c0237c425584af1fa237f4701874f0ea21c747e287730ebe155c091800f01f209846c685b311a11d7e013801708e5176602080fd01b2411a2bcc0870082036407e803b00c6017c14085791bed021e07e81a7033e018c059805f002e021c04a8d36810f067c07e81a700c602cc0308017010e02546ad408781fa03d40cf8041034e018c0438d6b0502358c82e8fd08af3070c822451b8a36070c02f8063038e15e4702451b89360314059851b0a6915d616f82d71d79146e02080fd01b200ec28d8e670f25146e02080d903e203040cf802300c603f428d8d430bc2065a28dc19f010f02cc00b80948083018c07e8ce3008234240438cbb0a3615d43108d068aeb018c02f8ca7038603d40a28fd90f26030405980e103e2067c0d381a118fe1764659451b80c6017c65380fd19c6021c65d81c301ea05147ec8793093636b468380e103e2067c0d38c7f01c2018c02f8ca7038603d40a287810f763d7c0308cc90166015400b809305561d7c6678575057e146c66b87ff05a21daa3afc0e100c6017c65381c301ea05147ec87930ef63f540308cc90182008c16b821b204a0ea40f88195034232ca2bac0b3002e024c155806100c6332415f8cd705a2037c181408780c601040b68d088083018c24d8027002e01042ab855f08e633ea020c063113e010463f80b3002e0254031805f008231fc2cc8113037205c2020c06300be329c07a8041196607247f7857480830104031805f194e03d40308cc90182008c0cb8f99033e048c3b887751f9a1d7c21b814519e202741dd80871986333a44fc59900c6017c2f1858f0bf6227a2bac041034a048a0b5c027002e179c23940fd9b3e15d46c18c9501fa126c0b6816b1b56322a07ec0c51b0602cc24d8c950a7615d475280fd00c6018402f8055002e32446718cc71946338427f81d1085a11ec36b884719a6195c24787d11b821e6463d4c958aea3a940318c9519c6338424e8ce6992b3a942ba8ddd1929370603882d101aa1dba6c1c5751d4a367c0318d8319c6338424e862119cd360e2ba8ea51b06367a661c2af0562335c13d8cc29b0718840b58c949937017c652849d1955325664a8c9a8aeb367c6c186210aea360e6e084ab1b06367c0318ef702d6373a6e3c3670fdd37066c18ea51b3e018c774816b1b8d360e25284a101fa13fc7528d9f09360314059806300c201546c181d11d4e397c74985ab0a7611ec36b88471d7e195c06d8dc1195d3a9e24d8d9f1d4a1284252816b1d4d360e02f8df502d6360a753cdcb0c4236b2752c0170936009c6cf8e858ada11ca741c76f1bc31f0c2fa4ddf842e09826eec16b1b3d376e1448f3c9ba71a5432c4dd18dd2165a6dcc695079e3e6a6d9c6f31b4b1bb42cb4da39b46338c2568ee89b47129c24f8ce09b3f03f4675c5ef1f7532be06d82d1193f1fa478a874f00060f6246bc063195e235c2538c93894a3c0a46bcef90c2b12bc77b40fd893603f446b8615193e33ac25284a1094e324c79886171e59362610d8faa9b0b08dc1ab4ceb81fa185464f849b00c633ac6c284ad095e324c7914d8580c6126c79a84ab19263c92689c2d70eb5342e6cf853699d7327c46b80fd0c2a185c24d80631e6e12b46498f26993f185407e849b00c6327c6758d091a0e12a46498cfa99d7126c6758d11093a324c6804ceb8936128c24f8c9319fd32be0318ce319d2128c6734ca18a6e009c00b8d9e993f235c30a8c9d8c2e3eea649c027002e15c42394615992603f430a816b19d5185630a88d69907342c2718c829927235c07e86151925325e72984a51c9d324e0318c9302d63bea649c4a50c4205ac78248d791ae323e40d8599191b1c6446848d791ae206c468889f1913166c38c4c878dbe0d4a46bc81b11a232bc20188d6919b018c0308ea721be3a92464ce85095e3a0a30ec8c906d31bec38a40fd86d2018c64b861d1b9e36e42578c871a26018c64b84af1ba2037464a805f1b0a01846d2849b004e005c6d384770c9e03f428d86611199321e1b48063192e18746e784af1ba218546e9461d80c60da46e985798c2e15d624d8dac86d30da4252849b0aea36b46ee84a7094a36f46ed8da307420a046c48db28aeb126c1b484a1094e12942ba85ab1bc115d62f38027002e15d42398dca8aeb017c30d861f02e10da640d8c9f0c3a23443ff8061191a017c6438c910936030c0608055004e005c6478ddf1936325427984a31a2632740b684770aea15e4645864f0dea) (q (ReplayFast.packedGroup 6 0x411c4b0456398f219ec3708563023a257a823c11d1b5d411638385b10b19353e2f084c1050a353a72dce5b14a140d6220850d09ad40c65218cbd149d3fbe12682c49fa710ec6c04cd9832e33627decbdf0e6d36966d28fbc9fa31a3c7d64da583be078c6d283c49f7b0efc1e186ed03ba165a7ccc3c51ef30efc0ef81969eef1b0c69c4f3b80e601c46ba4f378e161bd2793c0c9080d3c16118864c9e030094448486b804a21aa77dc2ed03be1012774c54f00693b660a988c89daf32f46324ed582f232d2760c31705953af638083cf0e5107ee0fd80cc9d5f16a4383858c9d53166c6e14ea782fa343a752c11d20353a8e28882ef1d4531fe63f867a9d470aa401984dc9b2f365c33d4e958b5616325cac59b17292e5e2cd8b969d270f241e790c5159d3a1637786e90b19399e1e487289cbf077408381969cb70f3c4f54e578b32158a726c231089a194a6b5c3e51ad5391e6088e458806303a720cc870e2938f608e89669c6f0474716c5410ac938361898d7e9c1718b43d5c32b0f55382638386f49c0316c47004e078d261a6c5d44c458d261a6c6224e05806a0d24701c5510de93806383871f0b1e1634379810f07820dcc2034dff876e1cda6fec5990b1937de81a8ce89be3144436c467d8c621a6c33e4deb8d2643b26eec31305951dc63b88bae9ba704742b14dcf823a21e26e0c2570ca536b637183529b5725c408e8c129b4f1a547cd4d9f80a60b2a6c6ccbd0cf62fd44a986e31079360e08e83569b0309343294d7f849a0b2a441c0251105089611282eb055135ae39f87389ac71c1439b4d618cd61cfa6adc24b0595353e5198cbd146d34de5108cbd1449342e2b18ceb8dca0d4a66ecdc312dd334e37c86fd13dd0a2e169828a8f4303743d046b98a221ae2667c6ff1ba5333606e90d088c310bc2304cc988b6362a661c0e31db132ee27a85f68d33074434c4cb7839a42da659c03d20e132b6280907499570b9c8294ca581be3de2651c4f91eed328602e8f3a8c430784310441583c210521d2c3a51f2932760f38ea899370e647034c9586760efa648c1311c9512160f084848f3301243cc4c8f8d0238b23d4c2eb0f5131ee63d8097191b007400f8c8b8546032c26b4c858cae001263fc6e10b9131ee05b80b9054600cc26b4c798c6219ea5efc6ed077d2c7611b82b891ef0d041c048d787ca1cd2466c3eb1f3d23262d7858e913f1da4000800d1fad21be00d803108e921263798384908f3ed403347ff86760f023fec2ad1c111cfe28882ef0d061af2002c0050e7d1fe628b81e70e62184a3f3c21b16391f16385854d0c1216323cfc04f027d1e4e22f8ff48eeb3a04324862f17bd1dce3b88bad0d222eca3b8c6950d262e9a3b0c3c5057a3dba3adca0516f6047449546a59816117c5f0403980721a9239ec21705ba098238ec8f511f2117c47b46d783c239a235dc3c508111ae634184d68a7b089429e46a581a23a8a313c1df07760bb41b9810707fe32a40b28f990a9a1d84385858c8c43143c2ed86128af3078c203421d843a09b20b5c6b901961aea062c29b05890106818818680770cac37340278cae1f12012c0c50166017c24d80410076009401384a7094a382c29a805f004a00ec0208027094e12947058ceb0c2e3832013c05f195a128c24f8cab194a3274013402582d61664012871d191905ae310849b008200ec0b5805f193612842528dfe8a3706cc04a441f8f3e098201dc03b0b56323c01d44158bb6065a07ec1c30829026e812902f20fd01561b28ed08077126c02a80410076129425384a1013605ac796409b81fa044c02f81710af2015602a881b11a1015601d8041094e1c6201dc04100aa128c24f809b19fe00ec013c49b018a0304031805f004e005c2c78c7908e500ee0208055093e128c04d803b19fd026e07e809b0226017c0b8405581fa044c02f805502e1105606f8f1480ab126c020809b1a221274680816b004a010404d841f01fa03d468884f300aa03040598213082a146c78a80c101fa009407a80410136344427980550166084c0e481b5196d107e0308ccd05a2107a28dc0e3083f0a0466e441580e201cc64281b3196d01560308ccd00aa107c20d8cdd19ee0b440718367039e3f4c1c887f88137126c06280b30af214d201dc49b02d50096012849b082a235c6738041093a146c6704025804a036406d80d10076358404d8e448077126c06280b300761b5c29b403b8082129424d806311ae146c72f402581fa00ec1ec8025082a235c24d851b804e005c7424415882a126c06280b30e7a03f4089847b80be05ca20ac0fd022603e602f816e810f07440a240258e9e3f3402084a50942129c07e805f1dde3bb46fa80f5004a189c3f88e4c804b010425080611d26129477687570f761d3c3f38fc50936031406180b300c6009429d847b0d8a1b5c4238ebf0a02195c16a83030eb61a9415590591d5d010624d80c50166018c020808701f2146c20a90e31dee1cf63138534882b021c28d862301f2018c043805f1bee018474a873d082a0f241b3837f109110560318ec103d23b7c20e841510dd1cf607c849b0a36018417b82830b4a369a28dc0fd00be03e4089817281f3010424d80c50166018c0138017050203e428d873d1daa12bc6858ed28e7b146c07c808701fa010404d873c8ebf178c239473d8076) (ReplayFast.packedGroup 6 0x174617783be86473ac4394430f86460c3a2b1c7050e65020e2b185d10cc2020c82388fd120e26c45518a1d1805241e82384c1120e24547d6868f0e661c145538a1d136524562608c01128a3012483c9071f5a1a3c39986f70e29241e60088f5153d23f62e886610106411c2608a251442288c4f188f5120e289a47ac7030e29020e2b185d10bca020c49d88f5127a23f44b3896108be08dc6f648f58982411c2f28919128e43b448a88f4928f257c4a28962923324648768bd911e924664af89190c621c0c195803b0e26156c1a9493b8bca240c48490ed1209020e2e890470ac6020c49d811d098241d454a88791b4a262a49dc5630ba2020c8239035098224ec08e894721da3eb434787330e0a21e454b4947823a41c44a3808509d6116443c8ac30cce29fa4a3c879131124ee08e90ee810713047bb83a90982020c49d90ed147e290c4a2c6310e0a2506399868f0ce924ee50d8a15120f1c147e8873281071c740418369147d1c761b48a168ba317942e8871d1296251c2608c7b12891c762e8871d1822241c32e8e44920f158c2e8871d13622f040428c110982300c275845b16fe100c3338c0e8e3b19842e8856309821c7448384c118f626bc47c8c00920f26d460388f9846e384238eca2914423eb434d8a228ba317942b185d1120e1c7449e88fd0fee19844b0471d8cc2158c2f285d10e3a13044e684c1128231ec49d471d91f21c7474b4bd99272245648a8a1d846e39724e6c97b12ca31ec4af490d846e361438c855f1fe9241e260890d121231ec483497b88be32f427582b10f25174633085630ba228744bd90350982047429f89a7010a35d40bc887909d6117c6688abe934f36145ec453f823a269c4e6845f10f2262c2b385650b3214fc69f497b898228644bd80851eee13ac22c865f141133761908578991b277463d89d4943b28742e8811d0baa37341e24a1d8cc2287263dc6310d3619d250ec3a9098217845198a1d010732f422f8fad05b613ac3c98085010608647f38edc943b391c50e45d18cc2174463d8c8d0bca251a646c285098232f42f2894298f717442b18661050a337463d82850982323266ec4c1050a19842e88d3698f726c45e08c7b1805323665e8cdc8fef08dc3fb4c8b86820f7c1e045d18cc20a1426086690ba2322c64685e512d9323665e85e512c5322e2e886610bca322c1b48966991713041428cbd0bc2254a2e8c5630ba219a433082850982322c64689d917ca31ec62e4c8d833e0a1426085e11b19322e7bb8cbd1a9d31ee11b82b9810a0ae22e8c4c10ac640d41428c8b0cc232340cf813f18f63e9408e8daf0b3217842e885d51b1a270c5e8858d187608dc04286ed1ede346a7d2c4c1050a3ddc65e85e11465322e017803119153dde4bd8a411432369622f8957810a13aa3e2c04b0129158e33489570ac640d46d28fbd208e40c41e485e117fa287c7bb8b450df61f143894f77881e0bdc54e82c506562b1a6d2c9570bca158c86f90d1206a3ddc7d28c111b4a303a7d2c5e512ae158c7bb90df21a240d47d2894b1b4a25227d2c5e512ae158c7bb90f51f4a17845fe4fa58bca437c86890351f4a2d246d2c6f91b4a1c4a7d2c5e10bca1b1426090191f4a0ca41a0835104620b1417b840f17fe0f3c54e4fa585560efc1e4840f08222ffc44e88a11b1a2fd47c681eb03da0b3c7d685031f4943d62f08a1ea1e708c4878c2f7058943be3e28daea1db18bc45750eb90f22aea6d2c5991a7e2f7a4abc5e10ac6255a5efcda50b1a101c5ef4957a032255a86fc0b701960c2c26b82c7003e02527bbc31b0af20b14163804b012a02dc0748f76a1a31bcc2ee83c4a0330c5c7f749578ac6179426090191876255c5e88a372193117c85bc11d2089406685b8c3f20322f5285bd0b706d2255285bd0b7023a0d5c1a9823106520b241e28081218b05e46ba50b79466284c80cc45f09d640647fa505d81d2025280cc23101020b22723ca15142e1a6c7d645638cc2158a6f8c3c9081d2b1e11883508af314146f845638cd215e482e85632062391c14284c1197915e682e8563158e0c6c14285e5098232f42bc893d023a406454ac879152940661ef9018a0bb158c56385e520ba300c4b0811d216e41d643c8abea0bb0a142608cdd0ac62b1c18d829705260a142f2907520b942de14b829307be175486250758636130433d86790dc61a3c69c851909ce13a422c8081059608c41aa866b0eb5417649c811d20ba41c643c8a90a0bb0f7c862842702f207a40d4503187ca1cdc2ea8e3d8dda3db2563c563050a130418d8d371a9e32f450c857988be13ac0408f050595158e14290350bca13042bc9047158e40c42b18cbd1c7a41666078369181138f665e8e3d12da373c5674e3d8f8a32f46d783691c791f162cc87c48ac740c482c8c030a9a1c2c6fe8562a0b3337463c895f1b9e2af2818d0311a9e32f4829c369148d2b1e3828d630e660edc2e88ac6a08f0fd4757c70d0e6d353e5208c79147d15e61429035098215342bc8d4f197a30442018c0f1d5e2fe26a7cc0319bb31e460045798a9a353c1498285206a179426090530af23372822cceb0ac933768228cbd208e117c2b3811d19ba25b2823cbe5208e24f2829c54d1a9e0a4c14290350bca130482985798b3216342c78d3f0dda15e42ea83c0a0a741142b1c56318ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc2f580d71daa08cc443871713c9222e3858d6a910f221c7f0871713bd221e38b89e08c6b171471e85c8846703dc2f580d71daa1c5c4f140f781ae03da0c1c3a11a8d03de1d4819f0bd603dc4d3411f88b236842b040f79eee29f42cd8b951d862da45c38999110e222c262832b0dfa150465a835306a23d1437380f7023e08cc0e686350305269e2f589a717f939363158e4c8307060c7e4874694fb1c5c5478a7d1fc22aaa06bcf6b0bd6035c568817917aa3b5c60e8f411899035e5ea8c1d189a131406b4fd18a823d027d8c01d006611ca7b5cf6b0a7b27a41fa870d068214f41c9838098ff131463f4f6b9f6217ac7b54fb188062e6c60f8fb10b36425a7d8cbd708b22e6a6cacd9506a13e9637e86fb15413e2e38087289eef2aec6238ed721ce31327b5c40317fd292e37d8a4a9daf30742a08bfc9dab28ec501859b143d3b0e54e859b14f9008603d80211c893aa66f883be9d271be437e86fb159538f60bc8e3c9c8f18c434886769c8b0f041e1807d1be138f62f78dcc9c0301ec03e83c29bfb151c79b4df1868e0d2401a4dcd9c7a35aa6d2c3e50849365e17182a29b1b0bbc39a412382463ec40f84d6b87ca1cda6a7c3470c761bd269fc6310d363b0c7cd4d3784fa194a103c207084d33661948350993342742134c8d8d2a1b22634c2ad0d953046371835097c71a4c33a86db0e512f660bc8ad186820fd41e049e986820fd41df46a99be2326233ec68f0d95139e34a84db85f61b2a1a7cd6b09cd046637c86fd15a1020e04185e70ab6046433084db069e293a26dc1190ab62f6426d844901061c445f186a882332f6426c811917b2156c330867d09b6111c2248c4d138630ec4f489b1846e397455b467d8ab62f6426d803309b2111c01880c91ed6020c4d8867d0bd6065c60b86ed1bfa370c7c88c6893632f6426d803309b2032c15180310192020c2f581971821156e33480830bce2f6426c855b136128fe4de89cd943a2ac24d8c9cd098228fc04185eb17b213642888505191a34e426d80310192032c4e684c113620a1466c8cbd187d33665ec84d90a2214146468d390192136c01880cb136210ec2248cd8991b273433084c11a6e23e46464d3798ca31ec62b4cdd8092039c0494cd98ca60af436c4c17878a0f0417682a2939b2f644e68bd909b2156c5ec80830bd6136c01884d90192032c26089b1050a365a33dc3c3050a19ea608ccdd02f61bb41e24be78de20efa5f1c34121592f662f1808297a3014423a4abf8df21bec5f1498b86820fc41df40d798aa31ec62340838cd2035c0418c0f08063044823898a94530f3c20740838cd2020a4f4c3410e121bd24d3c5c315391ce654f88f913091c8e2e18a688107020c330872301ae1ce460a84c11f5a1a6c605496f880e0efa3fbc68f05ee1b6239cc0d70e711c8e06b87228f170d041e3473986d2100c6064723980e100c60246a9949e291c47a89ea8cfb0f9439c8fbd0a221acc4d384dc81af035c041c08309b2156e385817a869f199c1a740d78cd2035a29fc45f08ba2dba1a7ca411432291c6648a0881af14fc06b834f0ab619f433585e91d5224ba33ec5e912d9156e2f4896e869f035c1a78661146e30ec4e187f717a1035e334808301ae0d3c26c84db019603242bc803300620a8c19085e913610d3e04184d902330c5c2bc40d78cc2035c29f80830982046433e855b0a820d3c61f862f1f5a32f414285c5196a1c8c4f4434f8a821be45ec862f1c820d3c6e1455b8ab626f447c8c3e8ab71be460b862f1c82370c2ad834f8dce157c1a78ff48cfb28ac51d85410df228cc317867b0dce0a141948a288233130451e8c1f023231944ee8ed7046e0a1472e8cb515ae05e466841198a821b141d48c411f5a32f472082db0232171465a8503039a060c3c587e306d21aa206bc08301ae0c6c2bc84d881af14fc55f80d70cf92f7e19483be81af0aac1d484c1080630fc06b8bd48cfb2afc0418f6b0982136426d80cb088e28cc5098a2b0a822a542cc8d3f17be0a1433e8a34957f31048768bd6952b117c2b0453f8cc22f9c54a80830a7e34da4d3c033054514fe66c811d1ed6130426c84db0a7e032c01982a3134e3a3c43c8da5157d34de0418be7033e337626c84db019603240198031054626c266cc4c11eed2f9e3308083033e136c01884d90196032428285111a7226c454a819700663dac5f38cd90af20bdc7008b5f1d26103a66cc083152a100c5f34c33834a13aa5f3cc3318be29445f38541023a300622f856497b331ec61c4a958106136426d80cb0a0a14440198031152a0a8c48a80c90196067c4d84a958106136c21d84490062136428885050192032c0cf8f6b098234e44d88285152a15e417b82bd0ca6380465e8bdb1dae2d5c61286790a823d14392840e952b13040cf84d90a0a144469c84db0062032406589b1050a10ec2248579057a194c2018cbd18f2316251fca5718f62922514ced5078927a6373817906520f124e6ccdd09b126c60cb8cd90785262e6048aa311ea303a3b1c52b08f1139e1f28fbc81af117c7d68cbd0d3e1e4c27584e704723b7406b876293132a9c1b48aa092cf21e4561495f8df627a24a5c3c91f15251e1908422928b08c41ab45dd8bba1bd249ec2371b0524ee2a689198e1e054c2c8491586421b62483c11d1c8123f638781531039) (ReplayFast.packedGroup 6 0xf3441c51bb8bca184a8dcc4c10d0946de11b8e80a36b0cb41d851b3874205d2468c6f70e25187640d861d11a146c6385806300be15343048596a35f1bc43748384a35b441c11890e1850a0b12849cd5105362f9a661c2d519853a8e3418ea29faf016c8704fc785ae424a666c6571f8e009a008c4ab007e019a001cccd094a3d7c3f8801100063f5a184c319061203328d5c5ff0c5146a6382873305ea358a566c18520520fbc1f6850b019a03bc2144a7394e62b343689028959b2b345398519234f444c36451a58d1e1b22539ca73205116ee38285bb0e3d468e028847294e7061453987310b5618a2805c0ed201538fe39a82ef121a0f0c086819688270bec2094d7d8d6235f2539c20f03d229cc71f8184a343108c8cfc2e9208146761f783ed019908461088426a337054c2d78172a333013402881bc9c0744dc70151978dd61bb4088402180f601f405d80bd1aca0082145c03702e9035606a828a93e30f344f851958c76090c134822ea327079c20251918a0a14d28c7c15102e93b0e7618abaa2d345a45b1518d8a9e112a8c5c14d022146261a08f929ed71c3c7b5425985920b2c18582a8848f0964123518783b22e52444c025111131ee2628c7aa30b0ab4207518380f601f41e2517780fe45da8c0c1e7078145fe1e683b0a1571534855517d85c60ba4343517b85c60a8287ac0b521e945e619d835ca2ef10ec01a517595d6166c57f517386360b2a8b8c2ed055145868b0897c888f111c26a50df9d9a380c86f51278de61bc489351478e563e0c8a3516f87920e0a8b6c2f50d8545ae2898f62a2bf457c4ee4dfb8e0237ea8b4cb2907962b5a769c3cd08213b3619c90aa99b7336c76684a11da5325e64b8cb8a2a705340b84247848e455c8b45145a28a454a8b4c12b06b9459e1e68a58a2cb10e48ab410b870a042c37a5163816e02d4202516193ee0a24527515f98e20a245944e038e1e380a8aec68b0d5e0a828adc12b0069455e19e833f006944de1a19156818701840619136a2b302dc05c86c2a2af0d1401a51558a1214d2657c05b195d454e57183d514e934d669a8361067a00d28a8c70f0aa20d1437a514998aa45245ff514f82a624642c7854f1ec545367cd8c469f271c3c7c9437f82a60dfa8a5c13106c52cc65a88b430b362cc28a4c59b1735451e37f8ac8913f017444f4adb95b60f545345145879e0f345315143879a0eba8a0c103020a1bd20fdc20103f544fe0ec8404a27b04242c9513b879a369a89cc51d0d9d44de02f80c1080a0dfa525c7150806292a7e9c5e5053618dc34586870a223f4c26a4ccb87c2332a89ac08f06320b1a899c40314a144c611b8dbea25f17a406b4ad58df21bf456a512d82b6164a895c0b7016a101a894c9d5046e2922893c44b1be144964d482371435448e29485311fe544867498712a23f0b9c203511d9eee0d6a85ac54f216a112a88dc3f50309444e3479028947b117c51e50e787ca0612806c9db046e294a7f3c395022d36361398384947f0fe40c483c0947b11745b949e788be279a515c3f70d661cd24f3c45d16cd270e3489110921b0fdc6c683be8a7b170c55940d78bd6243406b881b187e14f42018c40936318c433b490d947a0cec4868a3713860d044d8490d8bd6243451f862f147a0d0419d832913ce287c37e85e5201a28aa188c3110851313e101897a947b17ac51e8a3f0a7a100c6274a3d947a243651f853d08062ffc48689c8947b439c20185eb0a7a3f9c51e510f871e251a873c5eb147d3dde120824f006928fe06b881b187e206c51f49b7810213aa4c3c32b0e021b9a4bdc3a11b7525de19d8f768e7323e4607453d8e72035c4bb85c30a7a2aca4bbc73901ae206c61f47398e7225ec2f2901921ce270c4bb89b70c5e150429e89870dfa00ea873d0190e7225ec2f2870b2236443c51b8a1d21cd443e317890d145615048879112a23740641fa911b136228da88dc97b0e7240641fa890d2227170c4f3510f95a227a40bc82850b8e444c33b4a3f97fa179440d910e92f71ce480c85e5103625ec4be89d9137a18bc2a0853d131a00ec38189d492f7206c39c9019147e446c4bd88f91435446e5278a1d0a7a2b3a51fc81b0bca406429e8a3f1461446638991178db6192242cc8590e6d44563078732a223384436582ad220d1ce606b9111203214f439c85c315451ce62e1873913c5444e2f7868f0e75026e167809aa223206c4d98c0f203223e4513510f989a30744e3897b17a92dc622f845d16e1311622f845d16d1279662289e518a544362f7872a92f713144bd4c87990e1caa840d081182d442e11b910986a21b8c32451078c5e19da882cf7d0a2e358a881c4910895440630784950b1d43fe2628faca1fb08dc1a850fb9c7e358a87cc45f212d395e0898e56a1ef16442c985130c2543d60648534a1df0f2464a40d7a032035a873c53d156d437e2a78246a1a30bbc240509d84a20e747ae5075819214e2838c54f1e6d40c62a784930895406619d8fe7873a39da7bbc39b1ced3dae2a786f49daf141426c4e6385f61b3271ec6931d7936861948ac6972b0f1473183c094fb1a4426d49e58d22312206bc6630bca035a4d3c7010e4d25062f78940910f08643a187ad2049035e33280d684670e446f940f7874205da06bc0f70bd63b5406b8a1b141a289c7f08a3081af)) (q (ReplayFast.packedGroup 6 0x3adc68a5283a28a349213cc2791a390a3e25e828e9d6f3adc68b5281a072346a13ac2751a4549fe01e9268a4fb0b4c1708d211a6603bc285905aa4f703ac71052799a4249de1408d22a4eb0b047b14fcb85ea42f428a802d0199099e0e7805906ce3f2c7f58ff91ffe003c1334fcb8012002c7e5527385e2415468e504f859a0b941738d1d1a4a086c1b3904f04cd34460778d2d09e613d46888d28a4e313cc27a8d290b0634c2937c419193949b668c85af02e2161c69884f5038e17da6aec2cf055a0bfc6ae9024a4d700bc178914504d9022e0458d22a4d3348c1388d1a8f9f1f343e78f5f1f5e05140078262a4cf1b4c360461b894a129c696861b1a5d3b8680f8ee0a4cb0ab468f51a181ba019a8b4c4a518e945361bb8d22a28b0dc46914d8980ea3622867cd1f1da2345a82acc751fd3038c16f84a519093cb668a8d118b0e34c2680d0551a2933362418d2296b309c46914a5d9a420b5407184a5190a1ede68e863384f2348a0b2cd2302ca31d42538d2e8c4f0bd43988a5d22d9120e24181611a31120e0df81c1038e071468b8d311a4a05942c38c751a5e34a425384831fd23fec86744838b0e189c68f87ad0f6e120c68e82f104e209d41d08d1b1a420ffc10c82ad07524092241c5870c4e347c6948c7502ca34bc253807b00be18cc699877d0e62327420584191a420c1436284828c67333465680070c6510b632b842d0a02123a590c4b3217905ee0668d7d02f6142436c4adf95be34042528f2c95bf12742508d1095bb1ca437c914c9597151c8d04a71862e48ca537ca7116420f2c5654a61958a2d641e58b1a94bf297c53783d515bd297e1e783cd14bd161653883cf079a29822c1c5830b0a08a2536d14522d106560ca8a6d07aa2b720f7c0d903dd498e5a38927023a27fa6e5cff11b9537569318dd509c634b2931c4e509be34aa8edc3ab0521132606e84c923b549863528c56a4bf180c0bd525d80a204fa8edc4df23b5496e271874aa4a34944164525981ba12bc2648522a4af0f140ef83bea4ab07fc31451eb8c4a3f928b3c1e10b9e066252ec6f10d021aea0cac3cd079e2972086c10d03292d261e79166960b2aa458283cb169142862e691ea909f18c44274d7b810a0a246bd4d5f810a04740d7485f8512217a69ec07900fa428242fc07f00f201f403d80851abe34f4262817d10bd494e429918301ae1bc42b75251803200ac18b825aa49f0a24883524d87d6061241dce35107536ee1d09247017e02f403f807d0bd2080c6dd84290626492c03780d71b1f1b043444cd180fa01ec6684d439a86363a923c3a1248d492e1f2831300dd492605e80bb00de0ffa2b7c07f00fa1a2a23bc56f08ed491e7008cf300dd38d603e807b1c691f2665087c9196d491601980310695490e124914aa48304a40a685a502e50afe15f82e7078a077c066523fa47e0a5c754523f806a064c722523d8c6e00c414d83491aa211fc1e285110326135291dc07d00fe11fa6e0c46f1b8148e614d80c5246f0b2491ac0e701290ef61de86f4a467092416252318c1241ba917c331022a0d4a916c5af02ed48a69148a26a457214c037522988be286a913c41b19392496492895ca44b09b4141522381ba0042910c20f12f5487e6be9028a43b183c0bd521b92b604745fe51f9872647e290cc20301ed466e1c9919a9f47038c7d151a18b2e16442d090bca20b1c041ea87289b9b076c0ea8dcc9efb0f948828d6323423df290bc3a319e546868d08da4a427484c6c3521587963cf4909c40f050a43c2908c2f72359483e1f58cf2a41b0a5c1e24e31803a38c2905c0db2071482602480989c07380c01a519f8a2e467a903c70b0c221cda8c0c1e1230148162a6844680bb015c02e4ca7865e0d4a02ec05900ba329a17fc2ff2071480e4aa83eb1f3e10841058d7ca403151c8ffc70f02a6164a091c0f50386048a8fec5e10bd2065a6ecc5471bb147ee1ea8333075d47e60a98172a0171a4c33b45dd8bba0f1220ac29b07860efc378810d082a1a2a1c5c6d30e7d01961c5806496bb01f4177900a94e32d7457083d514e132162808c84a3ef0a2457284c515d147d60b586bd0a2e1cda8f9c2ef055136668ce87369b1f34a46cc81a31b1d333610d8501199947c64708823046e20da3dcc7950f7147be0168474a3db08ac15051eb8a1e42e28f4c5bd032d40fe11587b085ff40fc17f4489886613e424451e78c561a2a29bc0b5019214da7d1c2d51f45479601980310696407a810c1c32042050a7a5c1e51e953eae00680131f55478e1d08cf2a3c30e844a34acd841e17fc5668628a3bf054c0ba51dd82720d8a8edc4f10a4147668ab8035024e0d728eac1390b6a15ca8e9c50f09a9256637986ed0b2115e62bc86ad0d0925560fe83e9084124964aa8924918b1a544628da692ab474c4ac89550d2a212c8ea51d38cd2474a462c3c91189475e2a88592a3ab474c1d1895508460f246d3866912b1474e201895aa3a30e240324fa781c613d47d351ad8c5e46b432451cf8636109a8e6c23105950a7614e829301ad3f6e0ea807b01da3f6a8e5c42f008e1d1a7dfc1d91f7d412602b9048a18313fc86051c980fa0bac06642a589f210cc243422d854a0a841168684a38f07440a151c58c6e1a1a8e1c6ab0d0d470606d8066a37f1d5403351bd80c6017c464883e9073) (q (ReplayFast.packedGroup 6 0x18cc68e80111a52053468a80230052000c1d584ef09e603347db8c750fde34621d5cd21250e1dfa132d287004e34cc3198d1d029a05e48cb8d1503920044694809f01e600c400180cb05ea0bbc6928d1f06ce0eac2f9877f030e13fc27c84f30b7a34c46958d2d09ba1adc80485512001009e3198d1d029a34540e480111a52027c32b8501004e1414690928704ca0d9c2908d248a0b009c0088d290c66347432b814d1a2a0b8c8278d1e804f004469486331a3a195c0a68d1501e6008c01480030f0e009c067825f250e1a640668d2d1a420d9c28485051a4a348c6988d2b083241343e44027802234a428086331a3a195c0a68d15039201cc02c809f0eda1dbc7d787d1004d09960088d290a02053468a81c9013e01cc3198d1d0cae09923c3c0111a5214043198d1d0cae053468a81c900e6027c1b282650d330044694814d1a2a03cc01180290006033c12f80cd1a5a14242828d310d3234aa3bfc14d1a2a01cc0e480f3013e3fe2290c2e705da348468f92871b11141e0a68d15004600a4001878301de349482d83671a39004601885071ec6004425a8d2c802300c42838f630936053468a80230052146412f877f1a6231d43c380ab0386073c0e48d191a4a345c6558d210966349c00887590fba1e3c29090b31ba91e3e36286c7024234ca3c6c03f099242cc69547878062141c0a68c7504be3d8c24d8d1501e642523bfc25f029a34540e884f518ea00c42838f630936053468a809f01e6051478a8f5f000246fa283c14d1a2a027c07984ef0a2614342838d311a5634b40e8807704be3c523bcd28720751dae3bf87e68ecb09d468e47618a26143469885c11a551cbe3bc826c8be71e1c7ff821b0b130d9c130437d82c2348a013c0270026123a169d169190a31d215ec0230052000c067825f019a142c696410b84ee297204fc2cd005e027c136809f04ea34841699282814f0eec68b40a5996e34aa04fc2cd004600a401780031a3a0b7c16882d71a66348468f809f014a0a8c3e586bc814b347416b8d1f05ba349405283bb006200a4011801b1be20b7c699802f0d02029c69885511c0a162408840a79a3a0b5c68f82df1a661a0c69582dd1a4a02941dd8d17075202b405480f30b8232dc6f0878c814b34741688d21000600a4166809f05ba349401180cd05ae347c16f8d33005e0aa43d88681063245441ff409f9a3a0b5c68f82d11a420b7469282df1a66027c16680f3005e000c15e80a508123efc20282a906ca0d1468c840b08321a04085837d20423452052c2df1a66144469585151a5210cc28b8d3100460b5c68f82d11a420b7469280ad014e02940798031003600a41d48df10776345c2e08cb70f0e1e343eb84cb0ce21d8468d82170be50af616f8d330a2234ac28a8d290866145c69882d71a3e0b4469082dd1a4a029c05282cd01e600bc35a82a305520af41d483bb1a36345c10b8cb70f0e17ce3a1803d18e910de39786810de90f6e05481d309060dcc69241bf89ea1f0c2ca84b30b7a349c0df85f481c3398463a84f504be12cc6938011037e1d3c3f280e0837f018c24d825f039a071c0e98d171a32349403d80110eb21f740df850d19563484286803f09ea097c00892590e9e1b1436387e51a663ff439085950b7a17ca170c4f70a0213f46968d291a5601fc3f941f78e4234640e18365019e02c4690800301e2348c1b88d2524fa10341ed87bf1ff609c494041d789ee0b847f540e181c216520dfc25f0a3234ac6ea84f10a3d03862de85f4810f3ebc3f3400398ea03840438d2d000634a406484ab03ad03860438d2d04be038427a8d31251a31d2070cc75010e34b412f86331a3a038403980010012345c0ee81df1a2a3494423843681c31dac68c80871a5a097c07086331a3a06fc3b282dd05a240ec3aa8795081e07da3b5c0871a5a097c07086331a3a06fc0ea81d918ea345c692807305ba1d9212fc0dd18e9038663a80e10c66347416e825f1a4a3ed494240e1800634a406480e103af05fc69340e1807e476a001c00302a23452001c0871a5a075c68c84f301c2000c63a41d7810e34b427986331a3a07540ec8c751a2e349406e8f42810f31d40eb8d2503b2078c0ef8d191a2a3ca40438f5f0fe1021e0eb8d2503ce34c40f18d1503be3ca40ec8d1901b21e3c0438d29195e345c03986331a3a016c0df87552072346c3c8876a995f140c27d8d330d7234aa3c8c6331a3a0b44948408783ae34940ef8d1700e6076468c80d903ce34c40f18d151e5218cc68e81bf09fe021c6578f5f1a421d5481c92968f1f126c25c8d27007e211c04341d783ae49e235cc4412179075e75b8d1503ae346406c81bf081a07dc75b8d1503ae346406c81dd1a2e01cc0f28d310c66347416e805b037e1e443c78fd50fd24a2427f8d330d7234a2652c6c919493ade3198d1d06ce0b7494a8eb71a3203646e380af25254a5e13e8d1aa52b1e047d786331a3a0d9c0df8da90e7a036c949cd1b252309f46904fb59f6a40ea8edc6331a3a016c0df8fa100e6345c0ee81df23b54a3e11582a8a51b18cc68e81bf03ca079c68a928b9b523492944c0a1015a18cc68e81bf0a0634c40f281e723b7340469246b9814202b43198d1d037e032427d8d2b088234040ee8d1709ae1ae43388d1f0436476a943c0db18e93ade0eb81d51d6d4a160f181df1d6f) (ReplayFast.packedGroup 6 0x1e3c2648d2b02831d643a78fcd095e0b44943850d1cc205fc69381bf1a62161c68a810b1a4a1e3c0a0814521663ca20a0c1c90f1a345a085cd15039e3402079c4a7095a34a42588d26814b18dc32940a182fe42f433784450ca5027e691827924ee3484691809f1a324a1c368868f0a32000c02d82d104fe31d468d8217015e40e41b2874f0eae400c3dd80a5194a34940908d5d1a62347c02080a0815b417c68b40a58d1e0bd46528d24813f042c69780ed250e1b4428580a501e6347c3a79003015a3474179809e821703b4368850b051d03ce63a850b207612b42538d2702fe34a2056c0031f8a3b1c0b08d1506ce349417a841b0d7a19c47e340a598ea1b440018b5d00c60094694903b20c20a94050c73f1a55027e0018061239209cc35e8d1f1a3619c476d408b88722c82043c05700da087468f8d1b00ea0b6401e8fa08083071c83940279a3231d405080ab015a009c03080411a3a348469180871a4a49bc1b287a4810f028405580611b523472013c0590006009c174906680b300440158019005a01fc69584f91a5212d485f4041814202ac0308d1d0fde371c01283651a4a40ec64e8e890ea9009e68c8c751a42009c2778003019a021c68e80411a4a01640fb808b198a1b02045c3651a32103463a8027028202ac27780030c26022c38785bd0a9a3ca468b903704521dec3c08fc30f82061c1eb83a91a3e0aa434090ab06de348a02ccd25081a31d405080ad16b2346c17f806d24c9010668c8c75010e347401381410e620164020808b8c4234ac27c8d290aee05c2020c0030e62009c7948d1700820ea48a2840880b3000c02c4087804e000c3f78dc706ca349439884090752021c7948d1700b2010605587f90b7a01043f84087800601642e787f880b33314090402785e60bd468e8dc71a49004601880111a52009c68b805909de13fc27c80a51a6101660138d17029a345404f80f3004600a4001808b1a62021c02c8d330756145c066810b1a5a3edc8368d1901fa3482085c087011634c413280111a5245a463a810b02871f443ac903a82170044694916900b234cc0458d310a2e009c68b8031054a029669585db09a90166043808b1a62008c0138d1700b234848368d2d002234a40528d1d04ca027c1694059802234a40528d1d0cae022c698808704ca053468a809f004600a402c81c31a321d4c63a8fe91a59021e0528d1d002234a40a68d15013e042c04382bd1a66195c1338d2505ce0bb46908d1f24e6344c69687a70fa241e42168d2b1e92349a043c0cb014a34740458d31002234a40a68d1501e6027412f92871a5a348428382e905c6050c6998d1f0f02195c04342bd814a34740a68d15013e03cc17a82ef1a4a347c0e7836720c5042e0528d1d011634c40138d17029a345404f80f30bb634ac03b810b057a34cc17a8d25039e414215ec10b004e345c0458d310bb634ac2de80a51a3a0044694814d1a2a027c32b826720ae349433982ed1a3d042e065808b1a62053468a80f3013a097c9438d2d1a42141c17482e3028634cc68f877b0fa6009c68b80111a5216f42ed8ca31a55029608582e51a424a1c0a68d1505e234940e782eb1a3e01d404f80a48217022c698814d1a2a027c079802f04ca042c69983ab04da0d947fc81cf24d63492085c2bd18ea00440858d28857b022c6988265029a345401180291a5a1d4c68c81c318ea022c69880271a2e0044694814d1a2a027c0798f15113e01dc2508d2b1a4e176c7a44265804600a400180cf04be03342848d2c81171edc0458d19002234a415e8d330cae053468a809f04ca036463a426583a20162045c4871a42004469482bd1a66195c227814d1a2a000c1ee82650d320d941b3808b1a49113e0a68d1501e60b8c1738d1f1a4a0d9c3b591c687bb0af469984871a42053468a80f3075214141738d2506ce0f7422791c68a0b004469482bd1a66195c0a68d1503a2009c68b809f0046099412f8d2d1fb634ac3e78ca0857b121c690814d1a2a074404f80f305d20af478a83ab804e345c018802f00ea01dc68f83ab1a55137632b8058890f4a1c132c14d1a2a07440088d29004e345c04f8031005e016432b8d3304ca01d403b8d1f1a560bbc1d5c5110d060aa40c984dc84cb053468a809f03a202960798f1480b3247c7d5848e804f02940138d33029a345403980111a52027c011802900060ba415e8059019a03bc69684f321b901660138d33029a34540e48073002234a402c809f09de1444285876f1a5634b43e88264814b009c699814d1a2a072403980111a52016404f8d21250e14843b787d1014a14442858d2b1a5a09962199169090d02966909287029a34540e4809f00e60164290876f0f8618cc68e83ab06ce34941b28265004e34cc0bc91970062006c0118029000617cc69880a50a0a053468a81c90e4217da052c14d1a2a000c0bc9197004e34cc690826507560d943198d1d06ce34942f98d310052008c06692870392027c03980590a421dbc3e1902d1f8603cc01880a50e4217e42de85c11a561a0c26e40a5800645642048683075202922f9c029004600c400d802f0e62189c70284088a43053468a86331a3a0eac1b38d2506ca348413280271a6605e40088d290062006c0118029000613bc27f84f9019a34c4695873121761a0c282c4091be21aea1d5cd2104ca)))) (q (q (ReplayFast.packedGroup 6 0x347c002800d063e0164387808701d634640678c7500ae02bc1308d1b001609ec3f488f70382029a043c0051a22003202cc0411a3a004c7e2803f06ca3b1c68f87e5000a00340678c752066346c057873d1a2202a416f8d251a66458c39887210bee34c2020d14d007f00343b2800300261f94002800d01d634640778d2d019e02dc63a803f1a5215fc2c38d2f02ee34c40e38cbb0e420e8413d84070f42346c69283d1079e02ba01fc0130f8e001400680eb1a3203bc69680cf18ea12942798cad054a34cc695838b1a3e0b5c44f81c70906051a009c74f000a00340778d2d019e31d484f8d2f0afe34a4252903a801b31d4690800d1a5215fc2c38d2f1a62004c3a787d9007e34b427a84af244606fc693403f800a033c63a80f32075004e0068d290afe34bc63a803f095e004c696403f801a34a42c38d310afe34bc63a8d21007e347400280cf03ee1f6c0098d2d09ea147c0df8ff11a4e34ac0a092228027003469485871a62348401f8d1d05a231d400280cf00ae03b468c804103010036690803f1a3a0b4402c874f0f8e3f14006808703ea098c009848a810f00141be80f0801b01643a78d21007e34741688c75094a129c6968d2f03ea15ec0068d3080b331d400280cf02ca40ea01fcd21000a033c63a8d2304e2346c0439038801b13fc3e38005019e31d402b848d091e12940068fb7038a1fa2002d279250e00146948059007e0384289825f1a6103860c38d25007e050c69680051a5231d493c86331a3a4a1c0708d1503a234c42bb8d2f095e40ec0bf814481c3050c6968059000a34a493c928718ea15fc2c38d2f1a6212bc07081f71a561f6c28f81bf1fe1061e01f800504ca34a201fc1431a5a01640028d2900c649e43198d1d05a231d4943800304ce347c03e81871a4e00fc255922320921d3c3ab807700163f143f287bb1a563984130850d1eae033469282ef06ce34cc6918d15198605841e7926c830f01640028d2924f218cc68e82d118ea4a1c02b8439030e3fac0028d2900ee34ac286817e830f001469481b51ec63ffc63a805724f24a1c02c86331a3a0b440028d290a1a34ac03b902d1f86144c69890730f66050c69685151a661b1c182840b0196099c68f800304ea349413c8721080e36c41b283a90776098468b800f0ec2061a13cd2790c663474168928718ea015c02c80051a52143469580770ede1f0c0a18d2d0a2632ec6984275a4f218cc68e82d1250e31d402b8059000a34a42868d2b00ee1dbc3e185131a62050c69685151a661c9465d4267828634b402c80051a5249e43198d1d05a231d49438057000601d410d907f1fd640bc3f18ffb2446349c21c81b51cc242f47b18d2b1a66032c33986c71f460a44353840b079a1e1469241b598ea49e424d81f6828706d40028d290286375c1338d31038e189468c42678b0e187c7994143a4f218cc68e82d1250e050c695807718ea015c02c80051a5212c4693803f1f4109960e781d31e5906d600284b51a51050e002809f828634a202cc0051a52027c69680591a6613f40c0cd2b028712d4730409f828634c493c86331a3a0b449438c75013e042c69280051a52018c27b84f11a6634ac03f877c80b3050c69892790c663474168928718ea027c0858d25000a34a403180590ef9050e93c86331a3a0b449438c75013e042c69280051a52018c00184f50a0613ec6968d331a560bd47ee409f800a34a42c38d3109ea140c04f8d2c800b06d43198d1d028634b40fa927905a231d49438005094e34bc0c082651a2a15ec0b181c51a6109960c08c7524f218cc68e82d1028634b40fa9287000a129c69781c31a3205b469141f58cae027a0dac4ff1a62050c696850918ea06d424d861b0a6906d60a18d2d24f218cc68e82d118ea4a1c642809f813e34ca0c0d2790c6634741689287030234cc28084dc8303050c04f8d2c828711f493c86331a3a0b4463a928700063fa40a184a509e634cc0c08d1f00fa0bbc066805f1a2a06d413280770ff6358469541818c66347463a927905a213cc2528fe91a6611f40a1821b03ea349417a8267036a345436a807b00fe345c69581cd086634c4398916d03ee19c43d687d50522060426541b58022000c0e481d10386345c6988d19036a173c0cb42678c66347403a84f318ea129493c82d1250e099602b876883eb18cc68e821b00ea13cc63a84a524f20b4494380570ed213cc63a84a524f218cc68e82d104ca09843d38fc50e9e470400381f484cb073c68a92790c663474168928706ca333212fcd2307b6074468a4229894a4682113c217007a468411e879b0ead085603180cd005a3d8a0ebc2d51fd5050e6948d1d04be415469985111a5645a463a8143054907160e38d1880cf09d42bb8d2f095e144c0308057000634842c385831a2a1de43a78ffb1f9a07143978d1700f6019c06641c584be0bc417582f31a4a347c69981cf00ea075a0a3c42b1a61019e0338d211a46021e1388d1b0eae1eec3a79003042a34940a38d1506ee058404381c51a31051e3a79003042a34941388d1b0eae1eec7e681cf010e0d940a34087819e02dc043826d00da49c468f8fb70ffa346210ac0b704e2346c067800306e209b403682151aba347a033d269007a033c033421d844e0dec13641f7a50e3a820dfc439250e148c3638b211a650516693803f095e) (ReplayFast.packedGroup 6 0x3ee227ec129026e00d220dc0ed083507161d081c48397492c92340d5839603521eec5b507b9027e296809e89f317a492944f7873a490a279c38f241d06de2d2920083630e444aa4021805a00820b2c1b702c906060d8818083bb1c2c90e419d83ba0672278c0e90f1113761fb8e3e89973e348a344c987da4342010c019004112f6338855a896f03943c444ad81ca146a114c3a7022d001e32b908f1f8a1d3c2568007045233a2256c657211e1e9c3e887ed19d112a63758848807f00fc24fcadf094e128c24f8cfe807f00fc25b84ad0952341a25bcf23095e33ea01fc03f1e4912c63b38ef6891f1c5436d86df0c8e0d4c22681130ae5123638986db1c1d0be617c86970d95122e2b086e10c8d121e2db908689070e3c13843db87b628da23bc4b721790f7609b846b0ae50f6e1ed8a4f08ee0e8c4fe839513d60f742f785ff14a2396c7c1447787b6045c527444f874e16ea219c26b0d7910b60be85c687b70f6c1ee440d8a2e1afa1eec42d081a291c1ee8a4d191a2942216c3dd149a10342f48909085a07a40ff820f13fa17843118a19145e1474504843313ea113c1e48e5b12320d0408783c0889f29446d38a46886729441e68f8f02fa426c089919b13d510b628c83dd149a11e4504851d143110362d5840c8837142c004440d881a18a420d8a4f07ba293428c85c313d61c348d2873288370f748d485630a161af2206c1e9041e27f482990fb149d0f761ee840d149d0f7650c83dd141219745208cc9148d10662d5858e881b0f7450485e70bc2289450c8a2f0b363f821eec66720a6293a1edc5ff226500fe01f8f3487b30c4c7f743d7823a06a21d7c3af18d61a6c63743af8d261a5463343ab98da31cc3488c7080e301c402b80d11e390e5e12483630f320b2a1c6c68b0d0a0bbc360438b80a211da1c4d245058108be14f822e86fb063c60b437b85060bc6178826c86ef077c203437186b61bb438f436f8c5a22ba1b3c3eb015509c6138873686c30ce486f435f87be0d046f94305826248b217fc3e504e235aa175c3c921350b9e304893a8523082c14842e58ab21b9a171cd9b0e550b8634d89b085a70e5c71542bd96e22e0422d8bc285230c7c214428f897a14ca13cc5e50bd21fe213ad19d240e35f2138c4250846467c39a426780c64592132ccff09c233f2131c3911a8d097e3ce8736842f0f2c1ea8b3c83ef12d46eb41f583b2084c05b83fe83df02c405d821283af09a47c941cf8512391a082c1051dd10716105817483870e4c13583e706fd06fe14d923d1fa63e620dac101032d061e024905c830304040ea819682cb03947244013802639641b041478d5612020a2c68b0a2242e20a1c39d2295050614d82c882171aac39a40698d5e01a2079c339071a04d41af40e186720e346f940af80b21bec60c4059815e016481440cf86720e347c9405980b202be37c86fb185902b6124806481570ce48e88389202e108a054c20d014f209c314409f841a11e2033c5190c510166033868f0df61bf45578c19184e061417a809f00b21af40518b8b0d9214745e440a38b4e054c880409f8df61bf455785ff208e2c240c283fd05ea0f242f38bef116222d436f86b1243e14c484189bb063a027c6448b8a813f22c42d3865f0c5230843d78087a39a384203ac5a70b1d019e37d86fd0dbe1aac6148aaf183217fc2f381851c86411c5f783c9169a2c241d78285081e1bec36f82f705f626ec2f49233129a20f4516405990b6306a02ac07f0a1e40f2020c31b084500fe56f84ab1a11009e31b866e8027119c23785711a69004634791c4801f1a3c425400d85361a2a005c4f503a61fa2004c2f52095001606f81d6800705ac36085110d1500063db8d2300020b441408d208003003400280cf18ea000400880031f6e13d427b800f1a6234cc68e810b1a46489c69240038002000c00280f1001234ac005809e8013003468a84fd09f60022001c011000202ac0068d15000a033c05b8c75000603bc1708d2d1a6613d40078d311a3a348c937928a802300041b280111a3a02ac0068d15000a033c3d28c7480230d94055800d1a2a00140678c7516b2346c8659038801f002c6948c7509ea019c698400b801a345400284f30a0213fc6968fb7001334cc0138d3080031edc000800d1a2a001406780b718ea0044001800f1a36085c009874f0eaa400c7e2879504c20d9469180091a42357468f800b0816106c68c81c303de3ea40cf80730159002e63a8003001e346c10b8005019e02dc00080130e9e3f141308365200600246908d5d1a3e098c0068d1500163b447eb81c91a2d004e0078d1b18ea00f400280cf07b1003e13f8d228017003468a8005019e31d403a80730146347c68b80550f490026000800d1a2a00140678c7501d634640e187a51a460d9420c800900ea01cc8674009801a345400280eb1a32070c0678c7500ae327a000c005019e31d402b800d1a2a34940e780011fd63ffc7ec80091a3a0d9c2c4800f12d1002663a927f001a345469281cf18ea015c00280cf1f420006692800d1a2a000400580091a36004c3a78fc50b122d6468e4013800a033c1ec8c74801300240068d151a4a18cc68e83670e7a1e8c7af8968801b001400680b9016e00fc0208d1d063e016400982df05ba34cc69283f524cd004e0208d1d00263f1401f83651d8e)) (q (ReplayFast.packedGroup 6 0xfd43104337854a1c64622833702623c1471746b9870e3542173d0350bbd0a96152828705cd0a9617382a505a618246b192310a9a1c1412f81df03c6177c35c859689071c3424147178e2e29e2173c7dd054a2e642e187190b320b9c76147dd8bc20a923edc2a923e60bb439a47d7846e0d52241c01709051f567408baa89070fac24143678e1a0d9a3e7d1750e31157e2af83528f8f484436547c38b5a175e6cd87148b5b39042af8718893317bc21643ad971e0e7e1b48b8a866f3b5472087150abe366a116c2ed045a126481f42a5854a19a41cf43359bce16b48e142a5873e175c5b28b6715ca2dcc2a08b6b110221fc5b6862d0df61f0c5b78e111d2e130c3e783ad008e115c19b83350d1e00542e486590fa20a923e1c6ab0f9d175e1cf85d717122ddc4f387d50d561f0a2ebc5d70f8e1f6422f90ed0fad1f1e3e387d997060da45be47c78bae0e7c355845f1b1640a45c945d78bae0e7c5bd8ba30a821f1c5cf84c51e822e7437d8631208631e23e3c6ab20522e422ebc39f15da2bd45748ae708be175c57884c5212e1f1c7d645d795d22b9c35585d7212d1f5e6c58ba684c70fac13143ad8c5e1f3c373868f075a441a3eace9717191f4e04081bc8f8f1a3c2eb47c3a0522e1a375c17d010a34ea2ebd02922e9126637584470bae12623dfc58f0f57078c12f439f8cde1efc5b28b670a822dac5b6862d1d0208c41cf8a010f560b4c53b439f873e0d8c72b83708f7f19bc3df844f16f11efe3ea845f0fa619bc3ea87bf0f861f1c22f8d8b166a425c32685990462428c90a8a808f8f1f1c2cc90f88f7f117c3df47d58cde113c5c847d39b162e2a3e7d02916d11f262cc90968f87117c3e147c78e0a3dfa3e1c7c31b1626748748a068f87425c2cc839f1ea51f0688984da8f7f362c57747bb8de20d0464e86868f6f0a6c5f3800c80970264467804b01491e963828e388edf2e0c51e8ba2870f005c1c3461d824e176600b911c8b83117c59645b7802e09047bb863d0edd16d630184988b5b18f48e94011850a004223dc3a10841099614282b6840b16c47a941f98c1216420f9c0170276456a0c0c26518f9034616f80d081f30e6c060c20f0849017e12a82ca802f005c30e85ab00bd02ce1018428802f0e8400b409d83f202740f9405f802e017c107817480c716f426a40258796461479e4017802e0e4c00b802500c602cc1d388908167009403185c3107d018e059806301f2005c1d38205002e0e741d3805f0b6a05c408985c310f220ca059c181018202cc10985e700c603e400b83a7040b170c4544181840a018c00b83a70bd622a2031c2050302238c102818101f21c0c2d6806300be23242f78017073a20cc19590d911e246c445e85410986199446f42058b8603e601280f90bde46f20c0c3a7002d03e630e8025040a215c42690db0cd62142030c13122f1005e30e85e700c203e42dc847b002e04c402f817500c616dc46485ad0bde0f240c285fb03021ffc2e090d9107116de0f484110b5908162ff91bc80c3018430e401780be005c0ba40f9840a03e4089881b1e02017c2db888302ea16646d745b7840a017c2d2817489531bcc1ae4205818202cc10285b704250816030881b1e0200942d6883f11121c5c2cc84a8802f081400b45b7840a1872254cfbb0bde17fc2db40c384623a02030c05f00c212a403191891c3e17fc06145ad8b5a21ec2ec85ff0c39176640d88770bb23eea2d6c7a50f6e166443585ad1b8621da3dbcfbb0bde436c43947a590ea19ac43547a3853e0f1217fc3e51c020bfa1d2c5a507491de68ce827085230e8414843a582720e6c7c3847b107604e47138e6b0de615cc029826707360cfc2f386ed074a1e8c3bc803508ce1e9433747b38d0a1a2c17791ec8f4f0bb428247a592f6251c105858d22aa1df448a477987ba476423187788f470cf473544878e12121a3d0c6c70d911e766a78e048f371c2c319859284eb09d48ce84808f2316ac92a478f8f1e06940d18d9c8f1f00040d08d528f1b2e5c5fd4787810a00023c2c7330811175e2eb850f088d1e0605d8e3508091dfe7b58e028ef713f42b947798a9647523b7c6f50aab15542a980348ed72b4c5b083cb164d1da61cd84208ecf1e7c92e86528ecb00342888d508ec318dc6c04759841a03c23abc5310db11d4e10d82d7051907260e081c91bc91cfe14d82c68e63279462545638aaa04421dcc1df07720432068c0d1190914b62b1852d12451cbe31e863f09f91b1e26f86748d7f0f941df45838b063d5235dc59b13311a9e09281bc8d3315342c846979b4e2752346c63d09a61a320cec1bd0bca067229dc0ef0a75001e7848e711e063be40038e9887570ebc1d5466788ba362a319c70b087214047b146278b5e477a310c15307260e0a247c7190b32123a30fc43922d5186e5a48af68bf300648f745f78a2213522f9c17d201d176e26086888b83219c42b8813118616ee1e588708b6f009441f90d9112d04fe03c82c2804735344084017802e008c09f4589815e1c522c1d16b1b89158e296890e827f04fc0b9423f847e092c01a452d8a5a158c494457b9ee649722b1c3d51221158636f917e8ab70f2c84d452d879a0f2c48e45238f120b0a290c06d04da0bcc8e2451f83423b4a28dca5f14c1143635592308a0f0f348da45058dda1bcc94745018c1e) (q (ReplayFast.packedGroup 6 0x21ee0548b848f230e4443d461d86761872300c6010f211406385850096db02a45d247a7876e1e9a0a2c1450d0d028628a80a0857f01e415f44dd818e137216fc2df1909222603b91ca90db16ac43646bb8d76271a43ace011111091e70088748277091c09d46bb8d7626b25b5c39d072e092418982c5044a0a0a5b3c5ab030a17fc81581e312b125be92b896e96cb0b2c1648307860e0aa25aec6f5203e15ac8d14b598b863b0a57cc45d08b62be25a6c60f0f492d262e18ab88f0302f43c04b39849e01441b14b2f825a21041b14b2185f6408a08cc1190e292c5e1ce884b162d21ce240860f10e523de47b80d6962f21ac01785d88f4b1c2c3d24b0983ce3a1a30ec39d0c3a45e2577c24f20d5149629288ca81ef083c07b4aed8626247a465c185119640a2573c5a11c352b960f1873694df184483746fd8dfa1bec55e419180da0b120aac3490aa205540c881108b0b16145374adf82a2460446446d58e16033436a86110b212b660da8f6e952b1c4c36e86fd0df63e9454a8a9292bf1bf44af4a95952a2af256ac3b903be2b36734835c94cb0d742358463109507ce09d824f048207ca182c39d060904ee1ad83630276212a0f9c1f310960d72530c1e703c6163a1bbc33b1eba29841bb8f6e94c30cec7ae8d0d077d047e2cd811e94bf05344f349eb93d60b1252ec0e5058d296623784670069294642d8ad4949f09440a14a4d88ce0cf409643e3858a0b1c2f487c48737200c58b431187360f8c426820b0621291e0738e489483471423f8a378d6a1352108c309042128be01a88831ed510660a98418831b0bbc80e414b829604940c64a2b84a20192512c3411a7d286612982430069282605b80cb0a710c9683e83250a71280e31b915093fb079c30949f5a1ea3e224f5c7c5058d279e31c858290ff02e4064821287fb1c341fe887e93a73dec8a8499d862e03124cdc3df221d26664b289d3010a2f72297c0b50172184a293c5270a5e03324bdc3fb019904f61f883f3019904b609e812c92d311d42b9495583ce03324a6c1010335251e1e491e28ac7390c28b88cc80130834004412d825a00d20c6c18d0ac524ee1f480cc81e7093c0794929908e1dfa491c8470de91fde75e87f71451019e2f78066923f0e8445c48f786760e6473747e991ee2a1c48f8b9915ea02a45dc89330be61fa248fc8f7122b17a45cc49119762200c4cf489391ee224c5cc48d9907a2e0a449c8f701522ee459d8af5150e223c44985e912660f5438085f311b2103c882872b03d607b416a85031d05243e107847a8d3317ec34c490989a61a1247bc403015223c62e18a888c371a4c3e342178c36299430d821715b1186e30d83cb16922a22116c6ab045a042a471c3e523c5237e2e18a7a9187179c5cc43358e163512116c22d066922f60be8a58916b14042c648b18b862a123ecd1f50e691e961488016891f151c24740a991621e943ec8b99116a22c43ec80a90a8e123c38a86db0c8e113470d8139140522d63ec8b909163169405448af860e0c5406648a9816e3d4244fc1890611139630780cc89c7138c27284e109be35a2272ceeb09ca35b20c0c1811906137c2728c8089c735bc77f84e31dd921fe30287368ff7078c2cb47d98bce02a2152c3a3113d09d60ee827481530a943ec80a88fcf0f94700839b0e1609c23ecc70b07420bfa3bcc31f10fd02a605486690fb202a433487e70ff62e6200bc0170ef1155600b855485ff005c17f477f802e1dfa3bdc0170ef51cbe00b872e8f3b005c3ce423f802e08fa27ec01709f9227e00b8f7c8837005c20d4271802e09c2187c017061d015600b8054820b005c0824013802e004a034c01700d109d600b8274912f005c7e54895802e3f72448c0171dc1002600b800882f7005c0bd42bf802e0afa444c017247d220e00b8d909103005c702487f802e419243dc017240521de00b8d9890eb005c7544309802e0c22439c017233921b600b8acc90d7005c8ec4867802e35f20fdc01703f5215e00b912690a3005c8bb4247802e091a1b0c01706c1213600b8cca9097005c8ab4849802e448a423c017226d0c4600b83109083005c7bb483f802e37c241cc0171c8920ce00b9040904f005c7ab4813802e32aa3e5c0170f951ebe00b87ae8efb005c3be4783802e1e0a3fec0171e8d033600b80cc806b005c01a454b802e152a3fdc36917251fce2f28b8e8fdb1aac14d87ec8fe318242f647e78fce19a405447e781520a943f388950f87005c3e147e78bd21f9c3f8890706d2281a3f8c36912591f9e3f380a88fdf09f436c47ed866a1cca3f4c5e1171d1f0e2ff8185205216ac1fc8d7d0a621f0a3f3c2a50fc7005c19d870b03ba17fc0c285ab14560fe48918ff30f87083431440a98152206c3ec40a9903602a219bc63d20e102a60548b91054a0cdc5cc439786760e7473743378e321f0c2e18ed51d860fd407040a9802e40a434782a5030a0fe41fb85ff0b56178419b8b33167221b45958b2f21fe2cdc35a80a901990cde2d58337072e1f765d1876f1b162eaa1cbc18507920a942ff9047072e1f741b48ba88fbb005c814868f0bfe411c0c285c30d92136c53b88411302146445787c70c5218ac539820d0eca00221cbcba1125629fc208840f1fbe07a417b899b1b9e18a4502839d072d0cde2f48b990bd20cdc5c847058682) (ReplayFast.packedGroup 6 0x2f9a61dcad312e230d44388b268aeb01941cc857498331bb437981e70ff52f9e150800297772e9c5d7c56f0efd2e9e31e8a991eb21b025bcc66b000d2ce631e86850d160bbc60c4b1197fa2f5461f836f188d2b665f48c6118d60dbc6094a9188be304a533cc2b2132302a214c42918c927964ed8c6f164e2b4c4018c7293c3119c32949cf8582164a3fecba7175e369c5d940078ffa001c1cc80b2937f1bb437991bb0b2d1ff613e87fc87370e6c4e748b795662c3461d89bf116e31021cdc39b1581269e5fa84591799268e22d845d13451ff61cc914b000d1f0e3fe87c291f3116c22e8bba8ffb279474d89e08737318c1cd8c5a815730f43988b11138a493c62540078732001c45c87fd0e1e23e420e80aa91f31ff40038399108b16ac8ef47fd800e0e6445c827d073215d441d800707320c343fe841d0b5621b48d9815118651ff607c80068daf0a24490467398ae4214632442992c6309458c85f3158510365488ace86232f9c56741c98dd24632003c287000e0c44515866e80bb23a470888e0800f0a1c59c827d000e20ec188839906b61bc421486530cdd001e47c8b3906260c3441d8311073209f433782771eba0d8c1ad87fd0dda0cfc19e91ed026a2de430385ef169a434c2268851000e1be402e8ec3134e452202ed1211731001e41d839906b61bb41b18607169a10347ae86d715b214cc02e8615000d0176089859902be017489083ab14ce211464b86731ce633b406c81c88c0f181c2cb48f986220e6441d88f90cdd2ce61888b39193619ba59ccb39183709443374b3990760e641ad82830de61bb419e866f05e2108409a8b1721a610e456cc1692259181e0af858c86230c8418844299672099a188c3990622474419c815318350c461cc84290416108c0ec8311245609d4204874505ea3f9436c43118852082c21181d91c6a0cec18891791eba04d40b4815b190a181c24b8b168c0f163c6e285170c0e15e469c8ad8990b375c8aa858e98371c3c6c644ab9e3e12ac78844a1990a306c25084ab1e2d32167878cef094a3c2a641cca920ed320673090bd1bd131f685c838c98eb12ac2528ec8988b37546e58dc8986747447ae8408985304c490c4c278bd611c260dccf1093a33d260cd01d0d152fbe59c807f087629a254dc61515352f9e638896d164a17cc6184bdd89621fa25e4c4b101511dce01f80a88df31dcc37c4a69909629a2254c4a90ae524766d1891c96f30294428847e96cf3ce46284a9b9df2324c674400380061a1a54cc6870d1201fc1c347bd88e212c2266c4cd0bbd15d61ad833d06f5072681c84a50e9e3bf47128ef50aea07243de4a9192da2c944388c3094cf159c607405f86c604d47ae805f058a025405b928e93df335424e8cd68ee71dcc533437b86f6108a258c4b113de384c67346739e0e3bfc3398eb28c2b185467384a319c51856253861491f3326c12888f921a529ae378844a94d304b41ae491d923a3bba533ce07176d294614489b293df438c24e8ce08e8b032c3a249e1935a2fd49278afe9307147422c8d48923b33a42508ef891f31944526835a8f87362c621477188ba122a37cc77117651a6638785ab02a61a6228fc883108e42b212ac6fb0df2312208cc5070a3e406a02cc25500b2170c539811884ab170c55b8059923a170c4c18ba91792095438a89e100b2294212ac91d0b86260c47c8ba90b562f243e1871514a209544f0491d8b86260c5d489ef0e2a294402c8e92863b1a3c26d40598db640a42f0868f00b219d4262891d063927be4c188f917521f0c5b3898491f3170c5e48ba913de23e438a90290db61bec2f0868f0cea2a4c2628aae93df17a45d449e18e32100c554859b151126167498714930719843e1431d94ce13145354259863a025412c491d89b6260a179c2f30e690b961728712922f29a448b8a5b15362aa40be917e8f871f0c5e48ba90b861c5436d891d0fc640a42f08a510d1e01645ee90290d1e27bc7d69111098a260a48ec40315322aa23e1c5c317522f243e148f988061c5436f891c8f871f0c4c287150db62a6481485e10d1e016433a84c51522278447c89829533100c5bc8ac508be2a623e1c5e908061c5436d86df123a40a43e185e10d1e294402c89ef17bb19d42628a9093df40a434787c6923b24744f7883d15512f262f38ba8978713146198f409753170c5d2c7150df62ad25cfc66b015107e62a6870b03f12e5e23486530dde15ca566c6470dc21592221c44315991f8e2d587e28f872e5c5d287c2972f01f403c8b9e96cf2e5c23247e38bfe1f8c05d92550a561f0a3f1c70b0bfe1f8c12f47c38e16497c0c285ff0b561f0c83d8b6724ea29825d2c52b0c0216ac814870b0bfe061492f825f0d6618a404f88270f861ebc5cfd251058d095612a90290bfe061434786cb0d920bdc28c805f058a18a43d381651c652e5e2d585ff0a4a232c31481612201170622d85c0971712dc0bb4887873a2e2a16dcd051f5a32f416d888688db1bb48f987a70e6904ce0999183170e13f2232c255108643541ad846508da212a5c6c6930fe92e2e400839704920c5c737813505960c7404a4b89873a20025c3c347052e2dee1e2925703692de62018e9715892dde233884a863b02dc18e85050589278e6048bc119922dfa272c61109c926164f18a9f226226125b8c06d0505)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87433582ef0852193474086a485df18f426987b10d0a0bbc5f3421d90d607bc14540b1802e008c049823104a2224c0588a6d043a0af43398c5c857b1da4159ce811fea319a10ec0b100460acc049824f04a20904118821d049e09041cc856f162e134c2f642b3802e02c4536809304a2224c011840108e2099e2998b671e1e1da461f421d8c5618f432488e110d502c600b809304a2224c1188023080202c410e847116b23c4413389a6843b008c2cc809304a22a52058c51b223206548a44093856619ac1b1835b026a02c4049801708020d9c15e8a6d091a2792049ccdd1f9e024c1418175016e0872246c35b067a0a9c1d5816b1cf63aec6bc915f05621a5a15ec2b306b61bc437686f306c604d415e43678566005c1ad86f10dda1bcc1b1813500b20af6254835b067a1bc437686f306c604d400b856f0fce2c5c2498606856702c41ad833d0de21bb419486f306c604d400b802308020acc3308893091a29b43b882a706ce11c404c88b91cea35cc78882bd1d6922e622c845d17b51dc600b8a6d112604d40938401073212a42ca885108521da47858f11094e33ba3b4c45b08ba2f12246ce9316b21c4a159c0b106b60cf437886ed0de60d8c09a81270226008c00b8401091a29b415987ef13ca0a9c3b487709007208c14488648ee32a1c5dc891115e90ace00b8a6d0802224c15989e5054e1da629980991e7239e478f8d771d720af615886ba8567005c4498a6d080212a42388533013210a45b38e791e3e35dc78786bb05661b3c15e448d802e01643f7889316b21232058c5af016117364018c5c89531ecc03f84d3162d103658c908313a10d9e3b489b28163008c00b836306b61bcc37686f1067a1dc43308893095229b41948135080211c41b3840d117205e41738607094217348aa80b110d50b9e2bb82e691730ec458945cd8c0e1734225440d86b60cf400b840106c61bcc37686f100461dc43308893095229b423883670b32044c62a840d15ba1a6c5334367826a0e642b78e61162e181c1b384d30a5d12a62cc8135024e005c2008059073215bc7308851162e181c269852f09520d9a3b8c02306c60d6c19e86f10dda1bcc09a81270226005c200877114da19bc3f789e50a663b8c425cf3917311dc600b80590ee21fbe05288510f651dc600b8599091a224a254c2670a35123613387131b863a2c6034267891a1dc46e18bc68047005c200813923ba0d74120824f0de61bb419f884b1f2a29b40118b2f0bc6169425482670b2616340a88f4b20121fbc2318c1b23b9008e0f78022909704e48ee8241002e01642d2883b86ba1bc437686f309522fbc3d947e78fce184c29780cb01551f9e06380b501551da6607908316051cc631686471992117457c8a8b07962cfa33fca6d07563b9a305cf1f19ee129478c45c1a2d62562255c4ab19ed15d65998b2b0b82192a266ccc917a90e964788bb88733457434243678c7a112c25084cf0a690c160cb8b9481570c9c912401781560d9c0558399107621b4003801704060c1200bc83b074a02ac3f3829115de2c5c01983990bda15543858271002e2b5430584cc864b0c9425f41218e161ad488a40f98c1248c42aa907709a619fc4258f3681570e6405588b901f20c3400385b9041e05d40f1827d186502ae1cc80ab067604841ef8df282430a1c1cc8007015619ac84e81211eba0e9411887310aea30fa398c399074a048405588f7072e427419d8f5d1ede05e48bc811304621da41e487310aea30e46d3895d133206b2398ce9318a61cc4394476981560e5c84e812106760e647ae8f6f02f245e408982311c6a187401988f7074a102c1df82851b2e1da44e281e90aea2eec0d48e4712c102ae055877580ca09cc06740ab8eea0924055477582422de40038665074a19b40558231130a27942ba89c71632315c0e78c5c8aeb384432687751d02117c60440ab95de20ec58b8007092627f405580330aaa0e641b18f690dda16342c990a705e22c2414140ab96f2001c4fe86651852048420580ab046209242ba83c9124a25dc61c8da71392317c0e78b1a92ef38447408c42924b0e6c55c892518a6384459185f3185d15d60558399202102ae577883b162e00cc003839906c63da405582f118960a0a055c12116d6001c0908b7915de20ec58b89fd1ed21bb4379839906c6199433684930c0e164c2f78f4b02b612fc210844d05ee15d405586cb12ee31246c5869118bd25de6f590db188515d64f283ab0d950486003866b13fa15d471a861d0c7a00cc1cc917915de001c082897709a62ce43d883bb0bbe048434249778aea0cec0038e350c3a124c56f83991eba08c4018909d12ee0e5c1d28197078a0f0414283c908162f3c6248c4117fe0dbc5eb4bcf938a369c5ddc92513820ae45e749c597a6249415c89c496730e648088f5c93fb16bc0034575800e19ac2ba47b18c7a1a2c001844108761a3650484be8aeb0e642ba8f87024e01941208339015a2bbc07081c30f622eea2bacb790aea0e641ae86ed0de60d8c4008aef10762c5c0198007245a124c2d7858d041609f421187b10e8a1df434689fc8aeb15d4577883b162e001c24985af04922bbc41d8b170c7a00cc0038b39087630f425f419183220a0a2bacf6915de20ec58b8007073215d4625c6ed0de6124c2d786070b262c248524c3d9412) (ReplayFast.packedGroup 6 0x4ae04b863d0d0a206c011843b06ce19bc2f584cf0256092440081bb059641f425f859922422c42095c43b06ce19bc00b812b0b5e099a095c63d006630f204bc02302560c1c04b81f3005600640148d3d033a02ec2f29009017a1454360803700560e647b185af1ea9025e011812b060e00cc22285eb06ee0e5c334803323e629c400b849300b229b401991f30872007c28a84010cc2224c04c8f0d1d6a45643618dd7012e0ba47878d731d8a138415789a8872f13dc1cc43778256008c0b58445060e14541c6436784a20292183c07f088207ca0cacb1918ca2b0c2e689d082570654334812a833b07cc7ac80bd0d8504ae0ca866d032a198c0118c27032a0674095802285df02dc05c86c0825705ac183835b06ba0904127812b06ce15bc17781f286cf05ac1c38681017a2e9a183c6f30de20d9a0cac19d002e10040118e77149e13dc378833d032a0e6402c8a6d0cd6005c4498c2706ed0656011819d060e293c73b86f309ee005c37886ed229608c4098817302ee163401b81e90bde07cc225844d032a0e5c32684a8872f3e346298b53082627220caca6d032a01c2183c5af0046293c613830686cf112c2b781f2860f005c18342598c7a0e620cec0231cee1bb40ce871f0b6206760118131149e01fc0f9843b0a22005c0ce826706ce19ac12c43679fca05da0cec0170046452c1188e77026213dc527807f03e610ec2f5801f0a2210042d7889306ce128475590f51fca06744df43778da212821b3c51b200a19ca183c5330962224a182c1bb0591099e25f803f1125096650486c0807b08340ba4023807a008c19d8e350c3a00c400b85ab04b2099c8fe8b9484cf460492a42598bc218948c7830482bf2e745d08b6d14fe36e4599403d807a19a401e866b004638d430e833b007a42747c08471002e45e40898f5d04620e5c1b3830702be11f42228e6105821bdc2be858b02ea22a44fa83770d0a1a3c1338df71d8645242cd8c3f11f20962133cbf5104a30345a287f71541057e089830708e2057c133803e860f0c1c1d2840d1d862e442e187d4860f2df45c188f514f1099e87a85ed172a17542e78e852319057e0198471022616640af8105060e099c25883a5081b370c5d18a3d0acd099e23884b104cd0c1e87a85ed172a17542e78dd12319099e38b8b82807b008c01e80170cda427471a861d0676099c38382c084cf14cc7c084711eba08c419d85b1007e099c31582ef8e0e42d2133c5750c92024e5ce8ba116da36e453f406b96fa2e0443d8b2d1b7229e201ec0231c6a18741cb801700d628241bb863d0a6612e425a8093007901ae00b80231c6a187484e866f1eba0cec11885af092612fc226843b087e407c37b82670d1e01ac34283aa84cf01ac55d82590c9a319212cc64d0e520f3c5ab406b8b8601aa038c369189101ae55a8e81156500f6018833b060a124c56f402386ce008c73788010de61bb4378803d0cc2210c86a8b17087610e402f8de900d60e3202fc367049208ec737833d0dda1bcc183805e80d7145c303403d8046092401e83710b6200f60118e6f067a092401e8317110e29c414a9224807b008c12482ab002e10041a6866f093601ac02c8a6d007901ae035866f004639bc37886ed0de60d9c69e8b170bc201c412c843b18fa1a1428b8e9484b316e425f86171d2901c62208070847748dc162407189220e32035c02304924774737833d0556005c2008367069a01c402c825914da099c24d803d875605ac73d8cf9007a01ac3a8874d047632cc10c8e9f00da3aea133c47104ce224a04cc76911723012038c023049201c418b8b7114e101c61b380231a7a2c5c12491dd1cde1bc437985ed09a61a141c680c90a2e110c2ef402380e219a433080710cd6008c00b80990bce1784449842905de166c8904099802e008c1b380990bce02c44498471080226143b48d8b1ae62f844ea808512d50ac6708864d0c921ff422e862d181101c600b840106ce0264038866304a20d8c1ad81270de61bb4378833d0fde01641538a6d02d60eac6bc8ebb1cf6457c1588f9b13a901c60118117002e01c428d840d09532c646308b5718ca44ec62b440d881a12362e18ac4881b170c55e8da715810bbe5808943180e2fb42f98a9e80e3008c2f38017081a01c40e683710cda08c4172ce110c9a14fc4f141cd80b20eac53682ef1f3631c460a90ed17d501c601185e7002e1cc433680710462178432686491d021b6c37186a50e2607342464071802e008c398866d06ce02642f3836306b6044c19486f1067a12a44a682e50b0a01c456681cd8ab2117c0e684c30d4a170c54941cd957e1a943818a9680e319b4172849b0802245c2a984cb0e021ca42f78503013e02ac16680710b3a362c2e18c0a80e3355c70c8cbf039a01c22cec645008e1b9c2ce87df0f2e1f943aa806b196207342df85f48b0b2a545338ad91b4e305484c8c3685cb29b42c286731d2618b41728d8a8e63008c08b866e8d2f29b42cd8673960a2b6c1e683cf14b512a637986ed0951154e2e18c14891b170c48b440d8b56008a1b3c24f20d102c610b851b0e621612011c81b0045024e26985530895008e058809304a2005c011805914da0874118866b1d020bbe02c83ab18da2d6c75e8ac8843b2c645618c5d06661032011c093004602c4128824f048208c400b89850b5e)) (q (ReplayFast.packedGroup 6 0x14411686690a1a01d41ce83390cc202c42b580a91f2603cc134877f0c560aba058c0130cd20144116850d20521acc0939209061e02c2093c39d1f0e004c058c0170fc501d600b8051002619a411686610ad612e45cf4013873a0814009406b8e1618240ef87ab1ac5004e09d8051002601d4159823100ca014409d8075002e004c035821d05e602c422f81270226159c2cc81f91b161612093c0510276004c03a82b3046204b203ac6650cde28ac009801702760d6c03a90af085207e203ac35b04a2005c02880750276004c1ce850d026a049c4418b170ca614cc5a8811308720e6c24886150aa510a609a81271106044c12880510b320e6c329435b84a204b61ce83628027014409d839d0bc6143400981390b42151c53285728027014409d85e30a1a01d41ce8013067242b4315812d0ad602a4157ce0f17a904b612886390c7604b46fc40138bc6014409d8017002613842b5401380a214341288139002504ee03a839d002e04ec19c8337055e392c09a81271f26189c13481ef00690abe09d8a2b073a10a209dc01700a20abc254866d073a04ec03a85af03f212d41ad85851b1611342be84a10d1e14040ba81510e161ccc39a85870d1a0ffa280c70b03ea1cd2254c39d055e04ec214c2050cdd04ee38582510cca0d9c09d836280eb005c2ff80750952232c280841880eb179c028839d022e061481482f50bfe048403a8a2b07fa10a429f809f019910a603a8339066e04842ff8f63083101d60c2902905ea17fc1ce8017249240ac05a81e30a6e169c03a842912b215442ec4537830a005c81585370c010e6e2268567181e302c0558e471825042e355839b0215161658f896b185616ec564457d95222fa22bac64b0dc218b42b28c0a856701ac1598e8124c101ae62e8c6118ae01ac723456b97b6317458c8963184a01ac0be8c7e861f1c341fe925f061e033429887588ab32d5c62e8b191586376c4e8406b80d631722a9cbab133e29f45d8453f915a239444d836f11c11436474881110ca208c44d885f11810b9e520843b08fd077e38586090a9a07e412f87370b2e077c17344e1897202a226fc9b3178a02144a442f3954e303c4d98ddb16050bc614c823a84db09b417882f289971ba48e144b5896a2d5a25cc0b11c1e33243178c66843b2d845ab821d16b512d66128963163216ec56144a9919606142ff80c920f5128626d89c6893b40fc751873486b72d5c1ad8b5a89231dac61d435b96820dbc5a342e98d0e1a2431e84d4832b00d408280ff0b2101461748491062e12441748249073a0d6c37886ed0de620040288017015a016469e81950e2204d458b847d115e18440a8881d0cdd104e269841289230e7417480ad04922dc4919447d899e112e35a8684888748e40248140887b08ec3458687003e28da214c1850b4e048436a439b9bc61cca028c2e90492005c05680590c6e19941b381bb1a7a06541cd8051073a0d6c37986ed067a0cfc29088511bd21ad420688af0c22181a209c60d0e6e2b542ef440d84920a0a1cdcb8905d30ba451582e9213a0e74174801700b218dc128866506ce48ec0ca870b06c604ec526856b1e6d04ee028863724763ec47b981050fdd038631b923b02760d6c21d843d0dda1eca067c0650482005c07080cf02a609ac89f816f13a60e6a1ccc5ff07310e96222860687371c3c19c801701e603840a9878123261dfc0828035088a165a1ccc5ab229d0e16139824f04820ce400b870f175e0e141c0863d02ae1e04420439780d21a1a1c6ca9900fa0e1c484803485d31dd4174437784ba0dc6316865a860f145c1c642e99752179c15882e58dfa1c52158c5c30e2a1b6c37d8fa50c8e117c54941f98c121c2c0fc8ae504bd0abe1ce81390b4a0d8c120883a845b1aac385850d045a1cca153c6ab20510a8660b81b5018e0a8c92b426797622dcc2628b8e84b30a1433b421d96be270c4ca4075892601d20e6c085056d06ee730908b0d0906762f38470832b0e74011415f88de2dda035cb1905122742011c0230bd201aa058c0b115f901ae035833b1cee008a095c0cb1e4d025e2a78e0880d7008c03581f3002e01f400c8029012e2a6402c881b11a902c65a08a971352376c5f2406b804601ac27b8017012e19ac05886610cd2224c02c85eb032a1da46c58e9718cd02c600f80310066096454c84cf054245ec05b85350db102ae6078a51160501ae0558493004613dc011809701560c1c0958033054e01ac00b84010046025c0ce86630bd60dc411882e5037501ae011809701560c1c21c85eb002e04ac0ce866300660a9c38d82c10bca0ca4058806b080217ac0af81bb916e0e6a0afc7c308ba2be422d89a321062f02095c4450d0902ae00b812b00b2025c20080ab0cda19fa055c023033a198c61380ab037639bc0af41bb8de629aa0afc023012e04ac0ce85eb0cc614cc00b803308020a9c2f280b1094201ae20085330df206ec7908f131d7601ac0af853f09be47dc4cb419d949e19ba055c19d0cda02aa0ddc217037502ae01184f7015506ee20086f900d6057c7d68f1308be2dba055c19d0cc604ac0198533004610ec2f580170802179426c80b1019602e425080ab04620ac40af419d8876008c04b812b033a199400b85eb09ee016453681cd0439067600b805914da100429983ab1e363c84789849d1731) (ReplayFast.packedGroup 6 0xb9e17d8353082e044c0f48170857b17a415042b38fea3f8c34791b8855f1c341a083f51f3e17443ec42a18542005c3328250843b012410e42518b4a0942134c5470b4a1dea117c269045d0a8600b80130e321664332815313ce194c2bd91f88197032c7cb428f8682188212ac2550e29097e23784670a3d09466ec81b702a645ac4f389e0849f083c1c891de84930e44141423386820f7c119422da2821d9a113c15302dd085e28b86d88423151c2d2870f02a643da0fcc3eb119a158c1fe8211019d077e1f5870d04e1005e2e18ba50bd2005a01cd1530069005e01c801707b20c4c03683a10505005e330801680df0e8403340178cca077c388871916b21c640ef801700de166c458406f8b862a92033d0e700de21b200bc719002e077c01c81f9042e166411385c315122a0c4898a7714f226043498d5f1bd61b240f48066844f166c2e18aa915162e3455142178bc2085c2e18a8b0b3629da10bc2170b8629cc53d8a79122613142a08f410c6a22f210bc51d234d07e600981f919a61c520fcc03920521a3c36582f7123d077e33081df0bce2d220efc0170bce178c0ef81f38b862a3a0efc1df03e6131447585c3156907ce2e18aaa83bf170c55b40178e2219940ef81f316b2004c01c86370cca02940f98fb11ee6077c2f691210e16182400b8d6b069507ce2f180a508ce11bc4c285470c6e48ec3858dfd0f3a08b20efc0130072199405285e70af616ac07b414983fa082c09840a787ca404c6d24039842e029c0fc814900b2029412082ab0c6e004c32187110cc219940dd8fb10af63dcc0ef8521007209241658281080207cc2f08532807301641208401055631f40cd80b90f120b2c1408db51ace388c66f81a50071085e02c8637014e3704052823b08d207e40a482410c8619840dd806d0bc631f420082ab01721e2416582810bce14cc30a821703e507e602c8013014e199405282271f6207e431b82411ee60d2c2a688d10de90926026809505de0e32113c5e303f3016405280a70482004c33281f91ee6066c31b857b0292198463e80b90f120b2c14082270b5617b2113c4011dca35c429641f9814e016431b80a50286370491d8467006a05243308c7d01721e2416582812481052633287190b32016405280a7048207e402c80a5014e09041138fb100263dcc1a587190b3218dc91d871105ce0a1414a81bb0e16052402682cb062a13941248b311d863cf48ba42498e161efc0c24241a47201340a04227814e016405286371b8248e438c859903f21664233846900b218dc6e0923b14820a640dd854b006a1c2c89e8f3683ff07fc1068068814f19844c280a7130a016411380a508de48ec233883f0bc608b637986ed0c6e1ecc52084d5019647b2113c985044e029e38c87110cca2d6402c923b014e216c38a40a78b3240a40c285ff02421a3c00480a6844f016431b8dfc843b08ec72480b7055107ce66f8e911dc639b430a822683bf1a5c10b4145816a41d20a1c299028904ee368803e82171b4c0854135805600b43204131a476033a096cec71fda1d4a093c5a51c35043e0878e5f0b21045e256817082171b44078886681f32f6c61284c518b903ce14d84cb0fd903861118378819f1adc35a80cc816308ac3ed40ad850a0266260847e80cb02dc18582ed13d501465fe845f17a9008e66d8c7513dd005e2a68f368027004c80c839d002e1dd4011401780ca004c1ce8017049239bc400833d08da0c1200bc81b0026324400b805100ca02641188251015a0acc5cf82bd0ab102660a1801280cb0e7404c8023070a019204cc013013213dc1164099802613dc0098131073a004c058870b01320d7437986f10bca1ecc067812109aa42e4220866d1ea60a3c5e440cf873a004c1ae833f06c6093c2f2870b0de61bc43d9849d15321adc05880ad00a214fc0f9847d03f648b433740b184a203841b340ad8bd6004a04cc5e900270e7402880131c6a0cec7ae917904620904128824f022602b42aa80cf00461c3c3bf80f30c820b0405891ff0b3216bc2d8805f0ace0262079c013073a033c01183851eb9033e1ce80131eba093c71a8241015a1554128917906763cdc3858609019e0e9432040cf8e16093c120833b1c6a16dc0c980f88163178c056c39d002645e419d8e6f1eba090415080ad070a008a056c39d00263d741208e3522f2093c082833b1cde0a845bd83371e6e29a464790290bd902662ba8c0480eb18ac3244013873a004c0118075019e0e740098023070a004c1ce8065004501d61ce80131456008a035cb7318f62e3a02fc0990edd004e1ce80170e16004c0568e6f067a01d430481f900be16bc058806b08da29c433740b18c121bcc38581210e6e097c2098f631831017e73786f10de6200486a846500be06ec3034075873a004c737833d00ea02c42368a7081630e741028075073a004c058805f015a39bc19e86f31002092438580510a7e19bc09a8b170926181c3078611115e09b414140b18492477203ac39d002639bc37886f310020924056870b002e10f469e806d052a042c8ee80b101e619bc09a8b170506124c03a40f3822e17b2058cd3d073a39bc37886f310021c2c3328367081a06ec03ac31509ca181a009c70b073a005c00981dd045a01d4304854d0e6e2b5483b903509ae11242cb8ecd0f5501d6009866b0026))) (q (q (ReplayFast.packedGroup 6 0x276284895481130e84101818304f2022406e8dbb0aee477a044c3a106420c7c044849b013a1854258850f017617ac0f38019005a11ca0f3c4710cc61c646f4838d0755036625784a71e2d02ee7838ced094a3bf204ec509013a082429d408987420c7c19080890a1202741048538813b1e0c2f485ce811302740448203074232e204ec08907420274671851301ba02ec2f48dbb04c646ea04ec0890742079c04e8ced0cae09dc663409d81b2067c20584890f9a1e5404e41e784f2351a06ec2030742144c3bc81e50aee05d206cc0890a1e0e84672408984060e840cf840b01b240ec3aa8795013a0e84101850f1ca20e8410180dd01b240ec3a8875d033e079c04482df0ba2145c3bc80791a95174610183a11ca90b7e0cf83a10406037406c903b0ea21d740f3808905be393c6a5851300f21de216fc20307420b7c13b8e3a83cf0e841018e5281bb0e840f38d4681b3036406e8e528a1f080c1d0807f0a1e1de40f384248b9f02fc29c42118b9e198491d82f3071e08422e7c63724760e3c11986610386077c0eb8be68b9b0fcc4be45bf87b20c4c1268b708b63004c50585b115e6202440d85bf176e02a400b8bb48b6316fc5db80a910362ed400b85bf176e16c44988013141608c472e8a8513d2087c568818b068202a44468253145d16fe40d8403176916c62d8881b176a067c2ddc06f0b6f08c46ca42419fa6090405245b18026282a2d6d0151755169e38a84030df62eb22cec9f113f1165e12b82450069161607287c485a30b446ef40d19d22337c76f8d6701a23b9a19ec3e5067a0d722bdcdef0de200322bac469014915ae1d08e7c8acf08c432545598d221f1a2aac54708ce11bc3ce4553846e004c4f645518bd61e222a5c6630151128e67884a319e90af60548b6d057a2dd229fd187078114de63b851f094a350a292c80311d114866d89027058d147e3c78e170f1e21846c9450d8f5e0b2a280c41d09ef29744f544e1844610ca1afc64f22a1084638781df07b23834332815303ae070c1af8211055218dc50187610376013423988510a9e0c1c2cb44d7836e124c27e44cfa1c219da265cc5d01f223aa25cc44d0462029225ac637000508460ef85e3042112a64b6811d181d1286605811d12d50fce4d9811d11fd0e5e1a083170e7e22cc6f7829b011e0fcc2488396893b0d0445984291bde0fc419c84918c7a062c1c3823f01220502247c17d146112360be91b488fb133c231910282970d140a5446da2e20dfa232c3411165112631e8582887b212c6284433845608ea214c34107ea22ca092c1251b162752092d0e91b162922027c04f04b504160a9870f233616bc092812f006a0414249859283af0d0c0eb422f868208ba210c54f006908466ec85a50422076c8ef413f80fa04fa0a1c63f02850c1e183868487c71cfc13e8140867b0cf439f4391a26a21321b3c31301670e840594305862620141c842e5865208c412e41478d56051c537806507fd047e14d896e815f0f941ae40a38062065a037c06f002e07cc5e68013002e07cc0378a151272390408e85e7177901be00981f3002e01bc38a86fb187101be2f3806f03e6005c210406f85ca01bc02c81f3002e028c20187150db6047c48383e3015e300a08fc6db00de01640f9801712c202bc4b240a3920a20bc510811f07c628140c2902906ce028c18242e5802e07cc1728421884228cc720811d17e9108600b81f312a50b9600b81f30b560b94201842107c640a42ff87150d6a453c04f86fb11b60ac2210c80b1286259408f85ff0562027c49543e38806301c4838a44860b0024182421d843a2d92182c5ab23550ac61fe870d019e1ccc7cf860312f507ce00981f3060a0ac42478a12860b179c158c01303e6175c158871d1c8204741b48bbe8563240c2d6893684d702a45ba425d916609264a580c483e7004c0f940af8dba1c342f080af098a25047a241f383e6031c2eb8e41089a044c12e82490e31097608985d70806466c15e41f383e61c542f386fb146909262cc8e1a83e7175c38a86fb0609031e12480c703e509262e185d708be11341248e4102260da40938aa08493004c1cd40c78bce0ac2038c0c705da0e5a037c06f002e0f8c0388429087a005c27988cd0d1e0e8438682ff0ac6390c1f58c390df6092417b831f061a1b2c46e84e484931a3c1d082490842097413587a90866082c32d805523cd10f619088c70f2110a600b82e507c701c41f1841389e60642206c70b0a8e02c21c8c12107210f8e03783e322620da44e043e380de004c1d2c3691469064618983a103210e760fe821080e3100c0378070856718ac159406f80de0bce107838f108901be2f3801715da0bcc201806f09190bce00b82f315da0e840339131080639044da811d12010bce57683a10026100c179806f14890bce033840305e625fa1cdc95f0e29072e18f830d0396033215ec64305790e461d087a4871b0e845a64385816a0f8a1bcc01321210d9e295852486c70edc3dd42bf81ce0afa1aec29b082a3ef21adc2850bb50cfe14d92390036007c2f1833f0de23de46f7433f801a1d9426a433d85361edc1e190930a22227a19cc29b00050c3e34987a0860b285c22f8a2285e71c548988cd2857b117c22d887a8543183c45740178cca0a842f58711057a005c00987190b323b54720811323f1) (ReplayFast.packedGroup 6 0xf6c34d8a5687c303744f643df9dca3b7c2538cde875f18e4329436d9436295c1b68a308747189430c80090db10e362a98ac286f7093412042579472100c38a885b14a9091631b800d048a095c91e84d300690db663d83da859b481416643598066007c12d4071870e01c2102c091058d048e1ac8bf70cc62fd4061835902462d0c1d18205135a19a43318bf5069e228c0ef831306da2fe4162829906f50db61ac8123168608144d683130cd2198c5fa8bf70c5a2fec34884ce82472fdc1ac8013143e102c1b6812317f50a964048016840b0d641028b43054a08cc1d78afe854b2a740098a1f07c20a941ef8afe854b08145a1838d17f60a945ff8bf707462312152c2051686228c15243e18b862ff2102c40b06b20e345fd8013143e2fdc091c12304090ebe1d783dfa00e08dc102438d8cd22ff41c683af8026287a1c6d1310cc22fd21b6c66906b32ff438a86fb17ed08163318bf482472d0c8848231046e26b41b48bfd02462a741028aff068209742ac8bf8840b2a741ca913b040a2ffa091d109047208d411b82311b1618b444e88a106561c0c01d8879086203ec3a187ad06b22bfc1e5909b081e10441b682fd0342048a1acc2f9135a0ea48128e4717f2097406286f105ee19f46a8434f97ee2ffc5fd8359135a0d3c2018bfc86b3004c8db8a1e869f2fdc34a86ff1cce485a199c5e900dd0c8e439906e80af1bec02b419d833a14d216fc43b0ebe1652166c5950b1909e628b80cc84ef07cc5cc420986b21e7a0f3c879141906061268016826336ac52941258d8204c435e4075988e04940c0827903ce25ac13b8c0b00ea2c7c25082cd0bc22f84615820910f2319c5648bd91fa10b36636827703ce128413c896b181601d458f8209107a319c1d583290dbe0c8c09d427983ce09dc6058c570026292425086a52089098e8be89ea8413411425c8d82830713145f1407580ea2d6c10480131492401c1189213030631b41e48185188d08368038231242508260098a490412315c8949006841319840c18c6d188e275403a8b5b0f8231aa0c1c125200e01d45ad83cd1b0e08c40c182f7050a0ab416289d4830701d48118b5a8303060c3358bab0bd225ac0098a49023a17846158be108b238b203ac8e50412083458f80750636098c0c08d39188e1d5c294884c8303083458f826303022b241f28c6d0e020f2440b42778bce311a131d1e100e9085614982c680eb082403a91e283ff0a6c84987b7082a0d3c28882ef02cf3d344f54075841a2c7c10483c907c20f94636807518ae059c1d781811f162b220b3c29b096901d61068b1f07ca0f8410481ff0536059c03a800283ff083458f83e518da06045648701079207fa106c209128e004c52481e712d606045648333236a05f461585e3107a302a104cc4703ce004c524818115920cac1048c572252179c2508354841317846158be104122c7c8738c6d03ce004c52481811592179c60584a10a820cac4c383551c9a38b2104c9d503ce25ac0428013149205f42f38d75181507fe1d7872883cf17a46234181988e17a40c041838bce302a0c0c18104662c7c009901b149106060098a49188e179c250416784620c4c1624099850a02642e4413b9b5a19da092c013149103661ef838f19e5035632e80a880af1c0c37f8ad6805b29b4005c60b01b2128a004c013005a0024335800b0d56169a005c00b0c520024335820f229e0162005c057005a002c31485e9001201bc2c2866b0a2a144406a8c4501f3059c27140d580de08c45008e5d083229da02bc5e9001201bc33585e700ad00b633585e9001201bc2f3802d00af1944238402d8c5217a4004866b00de179c09d85e10b2a00b428a8585046209fc2718a111cba453c545402d80de166c13f8df6801719ac2f485e7001620ac442811d100d002e2f385e90cd6002403782310c52002c3308e110eb5002633480088017002c0ff83da8017002c0ff8b7e801704740ff892e801319ac2f085e90bce002c321805f005a002449f8bcb1c6e2f12004c02d0bce19ac005864300be002411885e90c52035402b811d0f2620440ff84a881bb246c08e8aa681ab015c7568c0080af2e0c6648c0a805b002c2f085e71462286c513802d0a823002005c0090bd218a40f4800b1486242c50d802d216209344be402d9436179c513866b141a11642f08a310a8217a448588370c5207fc5e183da8017179c33585e10bd218a4005802d00ae128492a80d5023a24fc22c893281ab08344568bc503fe219c2548c7b1829015e4a28008805b2fcc5e58459171d002e00485e10bd2179c0058bf312a204744a2400b8bce00242f4862903d21a3c4a2820f24aa498c005811d0a8224fc40881ff095213147a08417082219e406a84ea801717a410688ad178a07fc43384a9182a31ec60540098cc21b4c33585e708e203742f085e90c5219a43ee80f9030600fc2f3866b00be11c476780e31cfe17843ee8629217a14542ca8181005a3cac02b807724aa0834004920b042a12ac3a782cd001503e633487dd00be11c424f813b217a14542ca802d003e1fac10681ff012a03e416581248307179c33586690fba11c4257803f030319ac2f48629217a007c70a866b0bc216542f3805f08e20b2c0c08cc1224a2f6a06ec66b0bce1984238866900be3cc479787dd095e340a05dc01307b5)) (q (ReplayFast.packedGroup 6 0x179c09a80e108d211342a383dd086601bc383807502ab362c61f41358bce038402e84630a8e0f742f585a10ae208ec10e814d026e04d443f8170826f2d9415480b70f1104d60a685810a8e0f742d0883902aa045c45782ca81c301742318469089a151c1ee85eb011608c40708135107e21d410f85e707be1c1c8f1805900ea37b461f41358116017407084630a8e0f742d08135044600d40a68194826b17ac2d085e3026a05340949197033207540b84135811601740708463047d03862318469005600a42f18e0101c204d4923805881c3151c07041358e0e1c2c20b889b11c2230487f88e881c30384009834a80bb118c2348547011604d4009870b026e08c4111866d02b200a4070834b07ca016402e4159826a04dc23485470e16088c2f384630bd61684045823f09fa0534920817107420f7c0fa4137896617ac03785a1026a178c385846308d211342a383dd0b26053472f813702b219b403a8d8b11c1056601a883f241904de09a870b0a8e0f742f580b1047504d62f585a1011612cc530813702b21d1409a415988c616842598a61026e05642f5808b04e601f409f831304a109ce231854707ba17ac27e829704750946895911f0a4505662a383dd0bd6022c2c0823b19521e9c1768409052e462c01a41378b4212cc53084630a8e0f742f5808b04a2179c2f18613026e02fc3a2924102b109462d084b30a8e23242c686ed029a118c2a383dd0bd6022c2f1821f006e08fa10fd18302b3087c01a41378c260e8409541359f3a3a1c3c488270585022e0ac808b1bb206dc28990cd1ec5022e0db813504a20564045870f0a8e124c070413584a20564045870f0a8e04dc1698273026a075c26b41378b4a17ac0a981590e1e151c70d81370b0208ec133822b09f90b4e6ec861f036d04d609a86f484e709440ac808b0e1e151c1af90ad0bd609ca10ecae708d6160401a41df83be0872128c665049a0942139c64101c2077e00e843282b30e4c0ac85a523bd05fe1a9836c82b3179c0bf81590682022c2f588a910fe3764282883309ed05fe0ac838f03be178c1ce41598bce2034050c5eb03dd022e0bf8343068a0564045807f006a11040db408b811615c40bf86f10d0a179c6ec85e30ff202841c9827306fd02860bf86f10d1601f40ac8343068a00d481882d3011617ac2f18dd9231a179c34280a1060e14bc7248ec082b304dc045c5e3036e05fc37885950d0a022c0db817f0de205642ca8685003e11dc70d438b8d0e17dc34540a18d5602820acc17f06861bc42b7892902b20d7e2318ae682b3049c0bf8343068a00d42f386f10bc63764387854704be214421c86850ada428c2c9815920121aac337417f82fe42b40a985a5233611220bfd0ad0c7e18f40bf835f026e00d42c0827b04de3e4a1afc80509f905fe0bf802f005200c4134415789761c3c0ab81958966475a0bfc35f02ae00c400d802f00521c3c8eb81950a2605fa1afc0310b5e0d7c1c5431f8c724632103c31f040d10861d1870b10ee0c8c35b84e484f312548eb84210b2508860ed8278843f088410f8f791ee10f7e017801b1ef6220207fc0ff0b064502068c3df01a11286009825686f3406c1b042ef80a60de2131c6370d0e12d4177826289132f6c6128c5d18f6319223ec66f0b5e12fa1d1c0b9017e1ad4191437d859e08647d9436b8c460e8a187c3cf1452104417e84a4848b48ec122422f8a9211f2104c63f045d040e081820883af0e4c0eb425784ae294a133c54f139d019e926806684a719541b542438942024c25186630956090c129848917722ec45b9807518f61fca129c44d0912094c4cf893316e6255c13390b70bc62e0a129c341049a005c5dc8bb11a7e01d2121c093094212ac33184a3048619842d885a717722ec403a8b73126618c463d8b8f0bc62e0c18790b68487024c33086f9068212bc129919504860a1400b8bb1136201d2129c34123060df460b818b145e094c00b806b97722ec40358074895f024c33086f90b6209340c086530d962ec431582f7099d12ae2518663140648ec119863706823dac50c8661048216c400b8bb91676267c2d684da8947198c25185a715ea129c2f48932894f0cb42f388d889472e642018b9a8943024c544866308062a1a049c4a70cd2024c59984a10945129e2508ba289470a1c5d140938126128c5c844a586563af486c8e5d1eea140c0e390c6894712847f38ba28943100c5b642b39c1e116c159449f874a206c51d44898ca2005a185c5eb024508561858214857708dc17d82bb06ae069c2d944858e162b2c19bd245066d0ef624283bc848b0914120436189120d8458680c7093d0d8633283608913122424fcb130cda0d82244c4890226466c1b04489802639044f9436186c212243e78b1286c32c3c2448b131f220d8458984898cc612221b0c59906c2122400b81110486127a088c5e30bd6151c0188129029a044437685c123ad0446018811122ce06642c780c91ec5127e2a3885d02be296442e82690c7241c42018b1482bf0d2c09c815f0ae50d862448017046221740a989e706c242b466c89f28937199c091448989122c4c24d8b0c89132bac57d84891619126e587866d15f63324575448988b6175a239c0cf0d710e361c6898c866708c4199443b92fa26cc2e690448863004c506441791ca23cc34d88e8882b) (q (ReplayFast.packedGroup 6 0x30fa01cc5eb00f2009c01b808b0a8e179c01c85a50bc6049c09b886f1c6213c402680b5225614bc01a81970872163437683c10fd2002c13f806f14d900e62f585a51716049a019c5ad177100a66c58488804f17ac0198027100a022c05180af0bc6038401c814309f9009e04580a3006601b40a3881b002600dc07085e30286009c6fe834b005200cc01b8dfd0376042401f8db280731694058808b0066028c057870b006e151c4b484e1247600e2070c08b006e00cc40d80a3015e01b40a380271bfa02c438580130a8e169409384e101fe0d2a058c0370116028c019806d028e206c2a38013003a006c1a580b080db00cc4068421063201b40468d5a80db022c01980a3015e0e8c01b85e309aa206c0368a411bce19ba057c013066d01b60578033101a178c03683a3014600dc04584d5006a03846f4811681c3179c00985470ff210dc0848484815f00cc40683a30e16120490386b7061209c421387af1ecd028e01980a30bd602ba051c5eb014502c60138f36814716942f1803301160a6c385812106ba0ba41fc8c9d021e0b342bd403982220382019c81b011600cc02c85eb026602c2019c5eb0bce235401c85e300660c542d2870b0a8e028c0a884dd09ca22d406640a38b4a1c2c2a38591007f184415040338b4a00e401985e301d21c2c2a38145007e03ac2c8861101461392075c70b02a2053401a80a309ca033424b858c81470fdc14980a2807f1c2c2a385a501d200e4019814501d6053401a80f10872163401f82cb0ae209fc21540f18b4a00e407485e30172136407580f9006e02a405a803f0bce1c2c093815d01e214cc08587330b0e247207cc033028a053401a870b1106119c18f82c71bfa161c6ff40eb81d200e401981450b4a1c2c01b85470b2603ac21c8583110103ae2a385a50e1600e401980b701d2179c01b877b058e099c14283b700ea1f6439a868f0cc202a409a8cc9187d00fe01c81330b4a179c2a3887f115203e4075803e81f31c2c2728e210b2100fe0748039006605142d281330bce00dc4fa870b1afe02a408b8035058e0b2c07c87a711220b0401f4145803e367c13440f98e161cd43478737016a169401c80330bc604cc2f3887f09b200dc4fa80e90a8e028c1428d7f0152045c01a813501f210e47ad8161153503e607c8126826b2f6c8838be482671c2c44583e50c1218443078e0109ba0c24272820b21ad03a603c85a5007200cc099870b006e03a409a803114be220209ac079006604cc01a888308ce3602074c03900f200cc0998037022e03a2099c079003e01341344117806221bc13440e980f200e4019809501d248d401b80a90026179c385808b006a04cc21c812700ea19bc13681130db21a3c09a82830462045a09ac07504fe08ec1428155026a317409d8a42826b116c316867717c904ce2d2803900f200cc2f385e3012a03a401a80e5006e02a438585470b1a00fc7b2901f0ae230fc215827f04760a141db87350d1e441c62640338b4a1c2c01b8547003a00cc6a7834712d2178c09940398e16151c01c801d09c100e604585a5081a205403c870b002600dc2a38039024e1dec0c381df049a0e243b9403980f21694385801323ca013425b84fd007102c63858547016242a409a8319148e04de2a88126826b13dc2b540e18b4a151c01a815f110641c2051c24701460f0a068c31b09ee439204bc1dd0f960b2a02ec48f13ed00de01b80d1100a168457385e300ba025c0948547011603840c8856b047e056c24981c90b25038601b881b0cca03442d08ae70bc6017404b808b00b201d40708493206212fc315866b0f320b2c118864909963182070c05d006e199440d808b00b2151c2f580d1100a2b9c09485e70bc60f74134823f170e08ec335815881a3017401b85470bce178c1ee85eb01160344249866510360c4c18b805904fa160411d8269052e0562068c2f700ba179c04580d10a32206c189831700b21b3c62840d18b4200dc25f40979dae165425f405d8bc601b4335805c80db00cc070405d806e0174406826900ba0e8401b8ae700ba2034397822f0926179c2d0832480bb179c2d0808b00ba01b403d807f014215ec145406d806e178c2d0854700da03843bd406d806e179c2d0849315ce1cbc818822f00ba025c74e854723aa17ac04584bf0f320514504907d058e1cfc1ff8683248a37f40368665046204d40f9851b01a104d603a81179d0230fa04bc0371d3a2b9c2a385e707ba17ac04580a50b0208ec3978295053209a4249903100da11f41418315028a225202ec03715ce04a42a391d50bc6179c1ee85eb0b42022c0ae805d0e5e09fc052844304760a64134834b092608bc04b858f1eca14e423e405d900a09ec2c040378a8e0f742f585a10116118c02e81170bce178c2b880e1006e04d409b887f09663d6a09bc5a102e100de0a68e5f006a21442bd8036826b168433585e300ba118c7aa88c912b20e2c2ca84951bfa0a54360868481c318fc0704117a3c601742f5808b101a15ac25b81d9083a1404105873f052a108420440e185320e2a02ec4690a8e0f742f585a101160174070806f026a0ed408b85e3026e179c11d815922e612dc8e74159850a08ac3858c3f06220eac8834137826e08ea08bc5a1026a17ac070805d08c6151c1ee8e01107220fc43a8e5f0266045c6ee41358bd6) (ReplayFast.packedGroup 6 0x1c5437d840302ba275c8988c5902bf16dc00b415d80d6028e0098a4a80d7004c051806f0e32166438a86fb0dbe1c44035815d146a19940a9878d0d760b9c598415d81461c5437d806f10b60614814911b07921a3c0af815d135e263c75285e911f505763658fdf1b2a0ab46c38ae080d7004c05187150df601bc38c86df0db601ac42d8185079205745aa8fdf1395057e00987150df625e47ef89fa82bb0ccc6df406b987228d403581258abe191a051c06f0e32166438a86fb0146054c0ae815f00260fac4668563240e070c0e28483074a049461c9131103d057e051825482bb028c38a86fb080613cc62440a38e321664127406f80de17a40ae86610e2a1bec20180a318b1057603787150dee497c335839880df095438c866100de048c2cd8b9e80d730e403589ae80df004c0458661009f1c5437b87190b32151c02785eb00dd013e11182ef009e15ca0adc123030a0f240ad8b470026289c7ef8c130cc20a9c39c8c0482b70aac09180678742019a099c133083d01ce039830e800b01cc002415980e63f020aac0731f4d053e03990c681fb01cc07e414580e61d1a00ac073002904ce0398740824301cc3b6411780e61d22088c0730e85043e0398ff881ab103c59d409982fa0264687407d889e042a021c0430b1201f461a866d0b6101f60858589173e197c06a8b8e8087162403e810b021e010c08888e3161504460878111171e04cc618832d1182401c1a98231008a0d9c2418ab1022e0484612413391821b1407c8b0b200e08c420940f987ca03e40ff40438216043c5c7807d0222010c0998231028a2c2c1968353026608c45a781451616044c0aa828502b60b2c14a9215156205644a8811d17e60e4c2d085e702ee05cc43f814f0f5d0566460808f02b1056e46083151e7a2ac40acc2b1183905560a28b0b11820b1418a8c1d0562485455841458cca309403a8bcb06de03bc5f94133a00e04cc14d8b0a8087042c0878b8f00fa04440a280428267401c72e8b0b13d22ac2021c043026630920a2c10f186205140a8c2851c8e01d20a2c10f046230c403a8691028743c4365412180ea362c34888eb105a1b242ae8460808701cc61888bb0556190c03a8e47050a048458588eb13d22ac41958e5d10f220b40228219047a03ec21a804282430cb48038353046202a408bc11312a23a945f985a1172d02a62f48c1c80fb042c08780a9022e2e3c332810f137a2d3c03e8111184a27341fa8f9f063a26f208bc10b015201f4088811722620e7c090868f0cca136c5a5412182420fd47cf4121a26219940a1407d821e04440908665028a01f411881511b7e26e20a8d131200e2c1a0a2c665137a04d4612407d82220484332807d2262051203ec9b9134a01bc03e85d68243043c1d640a9821604440878121171e02a40a882a515d105460878b8f0466237a0a3c83d17e50486332810b024230940a2c3691841050e2e18aac824304840638137937a04d611b81339d0201d2090c38f0e1a0bfc09089bd10d22c2a090d131022f0da44dd4111821e004c51881110df628b2088c013021e1c54518410f8cda152a085c10b06d230b2085cc370452307a084c5e1187d03fe2268e2c81f30f9419e829b1f7a424c04783c303c2033a078d00b1d623992077c5eb067d03ae41e82e51b0503a650d890b010a25f2039c0730e2a1bec45240b1848a06fa057c29b04c501de1d38e9c80e7206c05788bf11a601cc03b8cb5016103866f7829b06920f0c1fc8472817f1d9414d83908163179c45540af815e179440740af815e004c41a40af9e76178c45540a380de08c488b407d88be17ac4d5406b802644c424f405387ce24ea01fc379093d00e603e807f017a02fc6c7403584862832016d23b0b2e0bc401a4029a1d6127a005c00b0bd600dc2f38029007e04e42f381130bd607cc0378945146500a613b8092801716942f380390bd6009c01b808b1c36178c437802d00d6065c005858f00520162005c0371c3621bc2f585e30a8e022c01c85e7005a01ac0cb8e31004e028c43f80291d0a16343768b9502ee1fa443f80b900164644285868504fe2d92014c12b10fe113421c859508ea014c0378075015e29b43db8028815f35044ad40a3806e386c4378547011617ac01c85e3005a01ac0cb8e310bf2009c0518161015e10e423a88af028902be2c686ed172a1fa4005819d01de3d9a005c4010a6e14b400540a39c36178c01b886f0a8e022c2f580390bce00b403581971c6217e4013817713ea22a493d814512d210e42c68a9b0dda14fc3f4406b8192054402cd0890b1d00b601681e503b605c2016c5e3004e179c3098513011604ac804852f0bd6084c01b8e1b10de065c8aa90a10bde113401c805908ea014c037806b0de22e5401687e880d71a14051806a80b3113421f868500b2028c5438b3b21b22ee2051c0590a6e30fc74b896c807300e405185eb030e044c01b808b0b4a04e40578bd108722a6c04981f303ce2a1a057c08b0bd600e409c80a302ca16940ba8129004e392489580b9016a061c024811300f200dc2a385e70bc606d429780af0b1a1384166803507121114058800d00b102c603a8f6305820e242228329001a05fa057c6ed0b160f045ee40a3804e022c2f58e49225602d401b815d0b4a179c2f181b50a5e25641e087e904fe01bc01fc075099a))))) (q (q (q (ReplayFast.packedGroup 6 0xca036c5e717e5005e00b858900d903ee89c800681df117400340e38bce013a06ac0fb0249026e40d8a30809f206c0278aab0b863072027c04f10363072036c81b169d005e1438017013601b40098a3112a20354585832d0116051a06ac23300d9026e036809b186a266c04d8c35161603543308c2481ab26f400988691461026e04d810b00da493460e409b937a004c518806d026a30941088c3100ea073c5128b0a80db004c143801714622ac40718c2501fa01b4003803701dd01b606a8017050e038c612806d0216048404d80d5050e005c0718c2505662f2a090c287002e038c6128013026e28c2036c017050e038c6128ab1002628c403680fd943a26f2036c06d01df005c143801301de28c2071c017050e2f2c00b8287183a0a1c00b895101aa038c4de85e717e6260c332800681c70e842df40d5850e03540718c3503e6308a077c9511562373c5f940e3802e03541438c25050e2f2c1438075199200ca06ac287002e198461a4017802e100c085409b8c3630c2047c45f0c95016e1168000806719ac003c013000e026c019805b1fce2a0202dc007011e2df406a805b0bd2026a06ac007140d023e0198487011d028e1e6820c8137001c5c9409387920a3a047c007150203f459a817f175a004c0928a0680b7373c49640078146016c04786ff000e05fc0198669242e1be4733405b800e05fc04d85b10df2024c14289b100b6023c0038a831b722cda049c0a302fe001c37c85b10066198c0498e8121e61b2a02dc08f000e026c2d880d500b62cdc89d8af1068205fc00386f9011e1bfc39483c902fe001c37c80330e120d9404786ff072a090c1bb838080b703540bf800701361be42d88365011e1bfc31886770e4e1ca416c81d304860dc47088c8d0d96016c39e8faf01c503560bf800701361be4009808f0dfe0f6c512859d0e51030e2998f06811f05fc0478a890e06030c0038bb30c62004c507803b0bd62e142a085e50085030e0bf80c30026283a061c17f011e2a2449a832b107a0482047c17f06ca004c507824302fe001c5d980a3006619a42ac85b0800f028c0bf80d5000e2cf407781510682097404780c30125054606a817f01de004c507808f01262bdc1968d8b02a217ac15e41518026283c0198935107a121c5c240ef81aa05fc54480d502fe004c507832b000e2cf4381808f0126028c7408d8b098621e4118855d242a2e140778af6800f03540bf8033076a16640478007126a17942f58043170a0af484b4007811e024c06a817f04d6001c50790c902432e142f38b9a815f3f4c05740fd850e00ca06ac0d501fa026c2d886950dfe028c00989f91b721ca44ef83c908ca167206ac09b01aa16c434a86ff01460aac7408c8d0e521c9c11a81d306e21b2c02d82dd0312038c01a8faf04c103f606a8033076a026c2d4817f16d200cc1da85a306de0d3a051c08f012605fc0c580a3236e2682051c093032220640c58181006603ec33485b102a21a543658da705f20bf405183d31f5e048207dc6ff0c5a00ec75e8879079e37ec2088a2901f61a8c35080fc8323024c8db818b8302004c0bf8a0f12ea00cc33484e70b61060601982870301062634a86ff0e521b2439381d306e21b2c16e81548303264c0478093002646dc4fc417f8a9600ca0a8c62d0d2a1bfc32c84ff21b503560478092813719a4019408f8cc600ca039c08f012211941a0813d1bde1d940c583868067053c0198430806b36e403940338066245449940339732129c0bf85b115ea06445438195133e00cc21489e902a22ec2019c17f00662bd45cc8195133e062459d8035176203ac0c0403582fe062459d8af5006a024c5dc819503222a1c1a085b1111e441c7d68285077e0f2406a872d0e52104417e84fb0dbe07ac04d823506a100d60c8834d0c8600d20cac189167605fc2d882bb17320644543834d223600d20c8c32b107a230c5c14189800e283448a893311862e0c08e818920362bd20c4c007141a08cc43c8a86830f073c03a41818bce2e0a0bfcb990bd22e642f38b830cc2004c506893300be42da087c1d1021d03861a387a280ff0a6c0c082c90e7e0c54125817f0af601fc070417f85360604164824b0e7e0c5403d817e830301e4047809101c205fe0c5818908e5053e027814f175105de24f8d8706c1053e2f480130b76053a017d0d707ca0cd41f2820b0406373406381770dda1afc7b684c9032e00bc8f182a282ef0f947008d6b0e6a137411040c79036082c063801700261084182883711c247c48844149963208dc4fb40c7a47605241058322802f031c00b8013046236540a741758e6e145c39a40c7809e031a0b2c30906320592063c0c70a7a05ce576806682cb181443b4089811202ca0afc207019d05760ec911e829f013c1cd41259d7a436428183cf0656103c2088e5d1eea037c0e3814e81c7038c27a812081471bfc34a862d1d020b4432d409f813e048c051804f168d028e7f3809f8e46206c5a3406f8c221fec903406b88ce0eba027c06b0bce004c24f815f00d6022c009804e80d7028c03787190b3201ac81485ff030a17841fe8153083224647aa85150a9e232c1cc838b013e209a035c06b00261c5437d86df0db61c6451a8c39024a048a035c18100d5028e38a86fb0dbe1b6c38c8403181a028c2cd8bad024a199462c406b80d6) (ReplayFast.packedGroup 6 0x14c1d091e30522313c020866b10a6464406885ed04ea320a0acc291189e478c429877d1a72019404e40538522478c429831b00a60564284821682b30e8442991e30522014c4cd8c4f063603440c881810af207dc0dd40418116179c02085eb0cd60e842b581951a7247ac0688159018e0a6c3a241958ad607f410586610212214c18d868f00d246b40024041874201020acc0050cc20424183862f006e383c003414f8cc2065205dc0d5063100160f2905901760b94002814f0565001600280170d32077205dc0e3000b077405d81e10446073c16090590a82001401d82b302b20f34049826282b3073c16082991fbe0af4092c6612216042201dc3cf0e0200ea002d0590a8207840e782c10446001415983cf0e02004c1ed803b8076049419582530e51053e6e780ba81a7369c03a400580260f6c0a78263055617a482c81cf058207841a0854104460ac417281df072e20f485b86df008e00141e483d307a20f040bc8cb51aea0f5c2e580d324b5001641e86df194e48bc85b85411ba6103c2088c870e52037c16a81eb0be200140ac87e108a20cd20a7c14f0bd20b920a7c1e10446073c16083cd02fa46d405d40ab829e02aa1d7c14f243504260a78108833b053c0ce4043829e010a09bc14f026d05260a7814882b7053c0ad4187829e061a074c14f01d10eb60a784de8757053c1f04029829e00a202ec14f00b90e360a7838c874f053c20a43a5829e10ea1d1c14f0b9903760a780dc8263053c0984075829e01d21cfc14f0a490e760a791608737053c8064399829e0fca1cbc14f09510e560a78daa8723053c9144051829e01421c5c14f08790e260a7857c80bf053c02f4381829e0eaa1bfc14f14d90de60a7926286ef053c8f8436d829e226a1b4c14f106d0d7e0a78830869f053c4084347829e20821a2c14f11a90d0e0a788ec867b053c4794337829e23ba19ac14f0b3d0cce0a78ae2864b053c5a8431f829e2d8218ec14f17890c660a78a968623053c4d4430f829e286a186c14f16810c260a78be8860f053c5ea42ff829e226217ec14f127d0bc60a7895a85d3053c4b842e7829e23fa172c14f12d90b4e0a789fe85a3053c4fb42cd829e27b2161c14f144d0b060a78b5e857b053c63742b3829e2b3a158c14f11cd0abe0a78a748553053c4d942a5829e276a151c14f138d0a860a789948533053c4ec4295829e2772149c14f10450a2e0a78c50850f053c55d4283829e2d8a13ec14f18e509de0a78bea84e7053c5944271829e3152136c14f15ad09ae0a78c1484c7053c5924261829e2bf212ec14f132109560a78b2684a3053c531424f829e2c0a123c14f10c909160a788628487053c52b423f829e263211ec14f15a508be0a789268457053c4904229829e25ca112c14f12f9088e0a78c708443053c485421f829e246a10ec14f1291081e0a78c1283ff053c45341df829e303c6c1896c839f077c0a781cf00260f6c0f284a920362c920e7c14f189a08cc567814f03c231c40f381cf123d079e3808729079203020f0c14f189a079c88d81e083e70fd42f0870d09ba1f620f3c14f00260f6c0ef896d159e07946e78c0e83cb053c2f38c4c83c3053c5928c4d0bce053c00983db03be25b47528c0e83bf17a40eec14f189907460a789db13b21a4c4ee41cf829e0c841d5416ba1d21aea03ec14f14ae01f412b40c38cca053c108838f06420c3438787d9075605ac0a7843d018507261dd8efa838f182400b41c586821bd20e1c397093903de2dc80f6837f0a5435782e883771bbc70f41b58dea1d940068447001a0a6c2ee4197a0ee005a0cac40b00150646112839303ae11b20c0c6d9036201a20bfc5e3002d05163bb814482a30764409850c820b075c082414788b2001a055c5cd0156458408e86d70951042661f85e912c6051c0c08c05023a0544009817f12c630fc52185e7180a0474084819516ad04260a38181180a05fc4b1819d021106062f38c3e8213065c632810913a206d4630803503223f7a084c1b5021205fc4b18c3f01d60602084c1970212122403a41b5987e2c642f4819718ca04644b14197987e17a44b185e7032d067685b866b00bd065e0098a43032e2c64602811d10f2446c56141978026290c7528c04832b08cc4b3419181262b0a0c5c3c90c4106062f38c04819f0e846a3808905221c2c1f783ed019e1e120bfc5e9187d054680d8b18828f004c52141438bc2005a09bc38d1d022b0a09ac3410161048681182ad2285038e2f2801681830e8406040a980e61cfa04dc46708de211a03ec69307b5005e40d814f002d01b6608864a8067116c019404f93620a140a140178152005a021c69500e9005e027858900fa254404d801715620cac41e806c802f04842c4807d186a22ec4a8809b002e010c3908bcb023248bc0718bf3023a42dc41e8d832192329c226804708a61b8c36f8231184a045c052902f18620eac80586c71cca0b647319024821714740034043809e162403e89510136010c5858ea500d9010e090858900fa010c61a8bcb0a3a042c00b82af08523cfc4de407d809e3f9c03e8663155a19b40038aaf19922a3203ec04f01360484195807d129e20f42f38bf080fb005c03e8035013501f603e804e8137004c2c4809a8243162400986691462013c33085890cd230944a885e717e6047482280fd88ba)) (q (ReplayFast.packedGroup 6 0x3042f4811d0456179c0098aed01ee001405582e100e903de2f480130bce2bb41d180f705e60eac1ea91fb0e020a14394868f238a042407790e88367090c08e82288183004c2f385e9123e0bdc06083c9244204c411983ab035603dc380872b0bde04b408e80fb05f906ae2f385e90026247c190813105ee03dc07d831c81ef044c07b419b84ae042c1874199858628744c441659a920a8a019c30f0cc200cc084412d819a0b4c0b280c7025a066412b80d30485066628c8225044219842958109061e01cc6a4412d819a0b4c2f3830f058604b40a3820f08f104b6107812c82cb390c1668143044235641f2887105a103360638225019a095c7ef80c7044a033412b82fb01d20adc14283c91ab2090c1e683cf05a23a3416640cd818e03a41108007048605940d5841102f20f241e683cf019a0b420b2c0c7093e198408480e9061e07a43b185e700e60b0c2768519025b18a43e4814281b7362c03a40c784420aac057805d05a2031c16980db02ca127c338814302fa01d42ad82cd0e1a3abc39983c90d1e0ec41d9812d0dc61b7c32d416580ba03d62ff849e81b7088406382d3061e0f6c06d80af05a205f42ad8fd101e9031e06d805d061e02bc168822102fa06642f382c30e163f441ed85b506d201740fc82cd015e0b44063870b02ca0bac213419980ba009c0cac5bd0bd9064e2de8612832316f40cc418f8b7a066a00bc5df002d0606268801682f7134c00b416d8ba6005a0b4c5fb002d058e0c9801682bb063c00b41598a9a005a0aac42903e5054600387d880df1c2c03740f9800e03e20a5ccd1038504fe20e815c81a318dc69b40bd80f61242057c075061e127c02e800704ae02bc00286910bc2213c00b40af86f6027603a81091b1604fc1c8405d817a095c057868f00ba0274004909280bb127c06880bd04ae008c169824305a20f34057868f0bd208842f385e10586005c02e854107660d6c2e440d1815e0e9c03a40af817a095c01182d30486034424f80af0bd20b441e682210e5201742b040af817a095c0578109013a179c03a899d072218b42b340bd815e042436280bd000a01f43e340bd848602bc08482ab06be01d437f862d0d2a323432d90db1f3602f436540f58586022c16640bd85ba074c05e8154815f198412b80f504861b14057800500ea0c3c0688c7b002d04fe2f3849e81eb198407a410f8dfe01d207ac2570486127c1688aed05a644ec03a40f3873a0014338807d136201d2072d0db00e9033686182cc813b001433081090c5e0334142809d002e20a4187409d80461984084800505a602740a790ed0585033600381090c5e090c00483bf06520d0416687010dce033406dc01701a3178424f40cd8a82032e24f85e7058502f61e483cd1d7a0b4423282cc815300a41d7849e813b1784183409790f20c3a048c0130485021e051822a810703f46c5405f8622287418c40078cd21984335800700ea042402f8cc9060d01ce22d800680e30cb4195825080cb21e411f405f854e113c00286610212384400282310026178481480170d1e017c87f8061861e08dc188405fa0521a3c0029107050a1b4c16240098012008c330800a80ab1f1419f405387920d041e2840f02f208bc1bc81ac801319ac00480418cc20422004c0070012126c03a40098cd60c5c02a88050bd201942f385e10cc20104011847100a627ac16382c50eae14c4046805f06760d040818407193a09fc0798083001205bc2bf885680bf0f145bd8e5f04fe05ba029c31700aa17a4032866102120a1414d83b7000a21240294055862e198408485e7070a0a1414d80550a56017c74b800480ab001408480538db21a3c8834041862e0dac0298041004601541c981f480832014100805503b2008c06881d9008101560298f6700c20fc41fa805306e60dd40118055100a19840ec87af00e606cc04880050bd635940b6829704f2042402f8e9680c3008c029805503b208040ac840705da3fda02ac80506d60764011806080a71984084802303b2014c02a809d06d601c400c8097211a1c2c1fd800502f60394043409783b210146d88205115101c61b58109004607640298055013a025c2028db122c6032c05e88a9058a08c4708800500e2052c0df40978212008c0ec805300aa027484683fb0db2001435887af1c2208c409f8096813b10041ff86b30db101561b581d90046201402a80619152084c43f806080ab033402a406181ca054439f8231000a1984708810880ab20140ec8023040207ec0ac812b0152014c402806103b208040ac8661004607ec09580050bd6015404e85e5002e036c076c4951db1036e084800700be11c477584c51d360c7204ec5130cd61ef4003405580aa12f2029c1d900460dac076821300a60274066c1b9042902760ec836b01da008c109805302b21984402841b0a4e0274066840709de0d942f580ed1bae001c02f84711d7e3bcc778891d19c20b540b1816901b637d46db80f5021d056640283f70e1605ea029c1d900460dac0768213100a014c068c1b90e160b1c176817a80a7008c0ec836b01da084c020c1b90a41008e576866b000e198408488530636478c627856b0522076403a805300821b6434782f5112e01a4433800500ae10241d48371220e0c6c20586c505560a1410d82d7058e40943c48fd500461ed4180404182b2) (q (ReplayFast.packedGroup 6 0x1fc200bc809004a0cb431b923b005e0294178883d024605fc035846f0ad2123401f83cb050d00360128637247600bc0138195002e48f4120800d02f6165a00bc02f004a009c0ca870b0c6e024c0ac81c71e6e1ccc00b83290d062b1c01d40258bce050c38580250132041405680fb009d04160098637005e1c2c116822f06f20c34199837b00961e1c15040ad813200942f3870b028602b407dc02f01a203ec07fc22b023a093a07dc637036a03866d0824081a318dc1a98357065208c40da80a501fe093a056c099004a004c31b802f0bce1c2c116804b015a02f618482e9072a1e1c15240ad805e004c2f386370e1608b4056873707923f7c01782e7055209746e79047047d02b6017804b0286179c2f786170b8a13046f4868f09b60c4417382a90732375485b40998286004c2f3802f018e095c16980cd009e089407485ef05f60adc05685c4804b004c2f38143005e0094063822105a603340278498804b179c01780bd013208bc80380d105ce3f7c26d802507921a3c7cf821e81a321f410640998286179c017817d1a1e401c04c8285046200ec02740bd85d23a941034093a2ce05b439b83b90de900fe38689228077029416482c5062a1e22017c5e90bd6048c06880e30bd2008401d8013017a00bc38580071ec200141a28325012600fc1e483cb02261cd40ba82870d6e07ec1c9822681a317a404ec02106c100be2f4802106c2038c2f485eb002602f4010809d067a0a0c0178243020a19941bf826d0212083450e8294813b17a401d809d079a0c9205ec5e9060d0276087872a8077004c2f4809d007600841b08325079a127c0bb840f041a401c15682a2813b17bc38587370792004c00380938bd200841928361093e0a2c7ef820d054500ee2f48270805f09ac8a48147212d008606980210bd20272010c0210bd20c92010c0e30bd602f401780d300421504049823d00761282049c0e701a100be069802f01260344141827d05f6199407d827681a719840494021805e0d040a583c10792034404980451916034c7ef827d082207a438780210dde18dc84040218682052c1e083c9008a00bc010809322a23dac50c80750ca642148cc800501c22eba069c28301a60c7a0aec005070226c20a5c17901c617ac05e802f0126052c1198cb5098211fc0e4828e8297011489740938bd6004c04980bc828b3a0403a40938bd2051408480d1064a024c24f41458bd2313c04e40e789ce01d206bc01305a5018e0318d8e81a317a402282a28127034404982371cba0c6422f806c81a3102c01780d10bd205ca068c0e3046e01141a0828f082201b41ab81e901de044c89780d1078a05e47c28cb50bde130434586ef11f9034614283bb0fa62c7205ec5e902450276017827105160e8410184250792034a03fc72904f9008601085e909f200e406b402f81c6011400385e901ae02f4260809d0de200bc0738684805f01142f480d709821bc434286b50e1601fc6b5802f0c22072a04ec0d1013a00bc02285e901ae02f42608007028a039e34780e6828b01d40098de9028904be15091b705a5039e14582a309b60c92068c0bd0982011403a85e90026035c23f8144813b460c05e84c1008a17ac02785e90e1601fc06b8007053a052c1938f4f01ce03440de809d0d0a1a9c0978386813b0a14340809c81a301142f485eb01ae0a7c027870b02f23b2c42c409d813a03443328b5c829728fc8c1870b008a17a406b83e502be235a0a2c109017f0a8c8db849e817b17a42f58045009e17142f7870b1ad61ccc34782a3064a001c26d828a813b01d4003801302120274705823f071a08f415a82ae809f1504027407f808a2b440ae81790bd6411c2f78f85009f056c15440458bd2013c02285eb0212014474b404f809e01fc00240bb930e0c62027c5e901c6013c05e80bb05360f0c004828a8177013c13880450212001405f802300121ffc86180af028a131405d830c828b18bc33d40bf851602f61388045021202f4002869321fe0c1a05ec04502121b14027829b1bde00e41e186f106760d0405f8173015d013e03d8179009e0c4c1838145000a0a6c05e873f040a02fc256847a809f013c1838045021205e40b98145029600120a2cfd10615013e00980ae808b3f4c330804501c605142f58271000a01d41c0863118f60964027414581c601143308fd3000a01d41c0884f0289013e13b86ff009d051631882770dfe19dc14285e7009f0c74027854107922f7c373404f9f3609da022c04501c61c2c0278d6a808b038c02790471fa6004c3308005015e038c126804f033e01d43188189098e131418482ff06321a441958e5d105a21e433b82190a8215140228144831301d40c488eb0611062603a8c79050a213c16282f70311013e2f580750cc217bc7e98005009e13144758f61040d013e7e980050cc20c24348804e83131a3c34886a9063d013e3308309049a013c03a417384e20c9406a8286826f2bb40098109015605cc1798aed002601d409b8225015604240d5836f0bce066209bc0ab02122bb42058d85068e04dc9268189052904de57680ab10f204da0d5c3111b0a0c3a0b9c2a51b0a095a08dc0db021103de11080e9035d030612e808504c102ae08d8173035617a400981b3018202ac16885e90026179c17983ab07aa1c04886812c815717a400981ab0366) (ReplayFast.packedGroup 6 0xa5401a82a080d7009c00e834d001601ac01f807a80d7007400f806b01ce0aba035c34d001600d41bc8878806708a410f8035045d009e00f8033050e00740058027003a0cac00f803305e2002c41e815a80671b1400581850792003411f8fdf055d007e035801d003e439c43c8286803f01ac00e800b00f2007c0418033000a0d5c1188237021202942268e2d00ea1a5409181e7131100ce0358032810709ac13685411c5a0cac2268355046208dc08480a500ea20b4002401f803a01ac00f807b90f209b200fc14300f201ac00e83570d8a08dc08486650716007a03cc06b003a002c11f829506561c04014807902860a8a014c6c503a200a203cc2a90a821b9c7168355089a08c43228077814a0422037c31d023a0bf2035c01d0016016605583ae807f06cc1354033803a00cc016c6e306521b7c016403386a60072016c32b01e209b2014c005003a002c154839900ea01941738347075220f4822835713620cbc1988047050a23ac747842f054204443d6902506fa0b642074027873221e200ec013003a002c16180750cc2020c084401d803a009c0f480a7093e002c1218257004e07a400e82c30156050c84c80290b3217bc096862907921c9428c8c98805302ac16180331c59009e00e849f015603da00fcc8d00e9007616980cd01ea002c16980cd0bde0b0c1108225048643641668341003a095c17d8fdf0b66127c1e481691f0a05e40d182650f15007600580cd0bde0b0c110801d093e19840b481091f0a150418781a1180100760c5841080334424084400b801608c403b8019028a0422005c0770032007c00e8127022604e401385eb003201dc005831305960a447244027821206ac039811a803b113403b811b003300a400c8651024d0066014801d004e0064093402780ee007c2f3866107160db418486c90d1e01d41488c8d064609da00cc027003a006403b801f0cc2179c016803f1bba0a9201fc0850742043a016c44d00ee007c2f38661071600fc36782f70595009e03b85eb0bce0bc200cc029024e01dc2f58661003211bc46784b70f1248d4013823b084e0a147ce833f01f5007603b802900d617ac2f386610b4a049c23782f1003a233c25b8027047605c4142814d005a03ea00ec01d00b201dc01485e7003e19841c585330bd605fc6b78dbd034e394c0ea924123d1016603b80290bce007c3308533071601e42f581270c9e151c1408075059601643858dfd0c6601bc2aa810c80b301dc330801f0bce0e2c08a8c8d0d9e0a0c17d8294803b00a403b85e7003e19841c585330bd6049c2d2817f0a8e147c43f807b02c21e6c00e805880f735bc71481a51b7901e62f5807b00f20d3c050851e806f0a1407d402980ee00642f38113027200a2015cd850211007e2f38665002601dc01b8109017e01d200ec1db0325006601586631bb206dc28980190056179c0bf801d03260fa406181b0803b0e3c1f580c308450066015808b003a006400f846f04d1022e04581290191022e38785470b4a0304015815313ce07140db85eb0116179c09390ad05be026c3d9834f073e07bc42a40c98bce1694060802b02a6279c2a3870f0dea0ca408980130192097c329823106ae127a064c35306d10306332802b8026121c0eb808b00561c3c2a380c106b20bbc13440c18bd605fc06080c906823764097918123d104be015803104d2055c43740c982fe17ac387854722ce063c2a181911c3a164401880c90b423d8a060c08b0bd603044679209024d03062f581090bce0544060822105fa08dc09740c18bce054408480c1046e127a0a8c08b0545030604585eb021205fc2f380c1044a0c44097c35700da044c09740c182a203041a083c5050a0ae418340c181820e4c6aa415182fa34ec80380e8805705fc2f5808b00f600ac00c807919a2096c2438293048e0db41bb86eb069d052e1518109093e21a41b0412f889a2b9c03941158bce0a2a087c38b0a6635ba082c869021103ee0ae807481970c3c03a836f0195010e0219104807700ec2f4812c815b0b8c084403b879200ec1698321121d00ee2f480cc8067090c01980e504ad0036009802f02860034110830f05a6031c0668225009e17bc17d85c7085a3d140e6817905a2001414283c306c60f12006c14300760034084403b865600bc01d80ad107a0bf2056c03b1cba08dc00b90ed000900ee1958143002600bc10e809f03fe0c7415d8e5d06a6005c1d182310472045400292150c5e131441482db050a11544db82c8801b00ec0068005015a0c7405ec4c511d601d2056c32b0a8220b403a403b8e16004c01782070262004c12b802f05d20c2485b901b08be0954084800d06a621e4194823d121a0fd40a84017802e0034084802f007602661ca82070712411201dc02f00760bf418e83111d4a03ac130403b805e024c01d814481270b9c86482a8807708d411c8231005e19c403a8d8b06de0be422a8051043a07fc0a1922f02221eb41468ea7049e09241ae4017802600340848017025e01d200bc30d005e08bc0068109004e432404f400d804a0c940128013093e009431b802f002e00341b08287208e2b444f4870d077900360178025001a0bc401d8e5d046202942ba844d071600fe0b28306807700bc0098025001a0bc402586370e1608b405e803b0e661a3c36582fb1b9e0aa201dc02f004a)))) (q (q (ReplayFast.packedGroup 6 0x4c003826b043a0b0c08c802b8002093a012c013000e0024063801f04d6093c08c821c803f198407e8108802f401c07f8356801b001c00b828b030a0f240a1801304ae00342f4848d05d1005e00b8025001a004c2f4801f061e406c005806e803f007c0024025802e001400380251d2e002c0284025821201d43488665004900760c382a2802f004c00e8017093d00961c586c8803b00742f48013018e005e00e80250556001c00b4025860a0076006801d004a019c1518105003a00940338345054600341d4800b02b63a941788211019d00960098007093e04dc05580130bd203a4005802c803b0074009800705a6032c084822505f619940cd86ce803b00bc0068013003a0094084900700c208dc2f38092804b001c012401d87520c1c151832505e2406c15d8085075e0424332802b02fd00360068001003900b638580130c6e012c02d401d86c2179c00e402b82163524274844d00e613042628109000a11fc052818d1bd1007600685e9003a098400982d1049e03fc027802b028e1592015c00d0bd2004c127822b05a209746c18665029100760a18360801b00740068261000a0d840038255003f02f40a1400d91c6002c0228013000a001c006801f13d20a1401581311c8e01d2015c9e9050a0fd400980af0e1604ec34781c70e75007e022800d0286007a006c00d008a065200fc01301510036003804502aa001400690290d1e213c03a400d800e0c240068318803b0aac0038013003a02bc00f80178016005a00ec00b04c2004c168801d0e16093c2a083610bd203fc0688c0102110076009802b0c6e19943b0837b003a42240058159038e3dcc7d88f371c3e0d2a015c1090056098403a817f06de093a015c14301c6004c21480af02124424118833f004d007e40680f8803b060422540098026007c08480450012050c057800b05e2048c8648306803721e415740098006002400e8341077e0a140158179003e042400d8005008a0aac63f8277061a441c34e869f002602bc0a782ff05fa01bc18e8e2d035206b41ab804703d607b43a5401d802600ac0bc801f0212006c0028045015e002c00e862f00f633ac7a080ba8057002c0018045003e042400487ff218602bc1e0832906a600761d5837901aa00fa00dc0030012011414d801b016a0c5c4f5401ba1261ab470080690f9600f439f4003805a006c39f814104f600b400d873f053600744c5814100060ce413791ae800700b400d8141003a0d046f781070496000a00dc02d003a0a6c23280450102006c0158f870062023402a89eb05ee014a018c02d003a00ac00d83411bde000c08384ad02dd000e14d898b0072000a015c3411bde0a6c4c5803902020124001c3870005006e016801d068237bc14d898b00720114015801b0062058c04a80b900c500ae0228341053611941ba81b5070e023414089ea803b007402b8074803b007c0168109003a03141188144803b017c026812b0792011401680330536004c15f80af0de21a1c347801d0e5200ac135405f809a011401680330536050439f813f223e495c0f1827b020605ba026c045005a0f8c01c803d0536424c3db851102cd00f614d83bf06920f0c02687b680670a6c01c80330de20d24345803d07860f8c02a804d816a02348f4817b107d00f6895805507c500ce14d811f1166495c05b911f13d500b6016801f000a04242ac8074805b007c0848045002602bc0058098803f007c010c01300b9007e00f8557009a00ca00fc045005a001400f8021007a08a2010c661005a001400f802100be0d041b2811d107a360c85b922f194e1b8c36f804701e20a0c19b8075070223ac32d82f9085e04ca02fc03d04f9008600f802d000a00f4135401f805a00141a68661003e0082016c34d0cc204d4016404d8cc20d341bd8005005a00f61a08d3f00e900ce13585e704e100b600f80af005a0384058402d800a002c010402b823a01ea010c207013e09ac71e8988803f0114063801d023a21e41a9823d055e00b40758004803b00cc1744001804200043308109000e005400e834d0016007c02f802b075626241c6845f06aa1b8c325402b869a0cac01580d5052a00fc3eb402b869a0a841bc87d6803f000400f8015003a0d34055802b012e0c62015c661001600ac17382a91b9e08fa015c109001608dc01586e30656023c4c4402b821208dc0558354805308dc1514027850e0ebc43c401f802a0a1c000801d00160cac00f839921fa010200fc879003900060008015047a002c00e839510f10056000801d069a002c00a8399024a04c200ac00b003a000400a82a905ce0a94330819c802b0054000801d004e007c0058343040e0ba413e893d02120d043878153072616ac01e838300ea099c09e83c90bfa4214076841919020012013c28b003f198401540158002001c88d828a8003007c3828027002a007c1a0801d069a00a4035801d06ae005400f83410e1e00741a6800b046208dc1048109247618dc052822d0efe11340269045075a0002035c027002a007c1a086c5003a0d34002802907020d5c634813a8053002c1bc8153072645bc7ef40278466007a00ac01f002a446c1514015801600741cc82a9068e0d3414a8029074a0d4c1ab8d0b089a011c371832f066208c4052810908ae005403a87d121b64304667401f803a007c013806b047e) (ReplayFast.packedGroup 5 0x1c0048395203609540068002802f001c017800909420e5480d801580020952004c009002a00cc0178024802b00cc1a6802f00120de400f800720360ccc0018429003500260178033001a00e400a8009002d005601c800d006200cc01780151b0608a200ac02f007200cc8038031006a360c1ab80dd002a08aa01cc00d006200bc019801f046200e40008231069a00ec75290b704ba11340528148807708a41158b2105cd00e60068033005e002401c8087045100e6019800d0012007c018811d107a3a9482286e504c21134600807680630034018800704d6000c07382a8806300cc1a6824f00620034135403381ae004c01780cd0bde00340728242803f003400f402d81de122a00fc02f003e004c16983790076406c199401f800e00bc0168033007600e400f801300f9007e048801f005e0f3439685ef0026033201cc00505fa00f43498038807b3a941394039823a0d5c01c83cd07a2091441e90b7245e329c09d86e3008e19d42178889022e3f248178edd0dbe35d465b872680731ca436f883c806709ac0038032805b001c016826b006700cc12780130063027c017821d02320b0a016c007000a00bc0168693006200ec122822b00260b4441e80ff1b0642dc91786e5065e00e409d804708a6044436687ad06f900ee0038032807315941a986e30d8d00ce00180008063001c017802d006208bc75280d68063001434983cd1cca2f8c0c1872d0dbe13042f7917f02f2065a016c005050608a401682731af60a547528020805b0a0c001829505f602140e68285005a09b46e78fdf21de090a016c3411fbe0f2464a83c7218a090a00fc01305a1001e009802d093e004c016801f000e0ea4330814a803f00b400f80d306c1007e0038001003e00cc1274007805a00c40034033a16e08aa003c00700120d82018c031005a001c0518270805b00c40098007005a0b0c01c82a9001200cc1274039805a004c16186610212007c874402d8062007c0098007005a090c01c82d1079a001c1218661007617bc0564039800e0174000402d803e001c01690b70bd208a2016c03100720ea400f86c5007e010408e802d007901067168142807f198408486c5033e401c11b803d865a3b4c81185072286037c0e082cf06061ee40f840398cc20424017801f0026001c85b806d045608dc00483a4806300e4018833300260b4c04f8ea50bd208ba01cc09f003e1984084866b1662122a018c0070012000200fc01f013e00c41864025813e08bc75280010665007e009802501a6007c12782c300660aa433081048067001c051826a8063117c020402d800e08a41158017065a0482012c01f004a)) (q (ReplayFast.packedGroup 3 0x3c3994005800a0d9c00140058bd20024002809d003a001a004c09d000e0024001821104e2010c1434009803217a40148108800f001c001866b0cc200440049221021203bc0098003000e008c0b58ed48023001c001802300260424161910b05510026003866b0cc200b408440078006001c576828a800f004c12b800104aa0cb4003810907360d42003c00d000e000412a8003042208f413e870107aa47ec008807e800f0c241038005001204243c9800700260e6a003c00d04fa000c4a38006801300140068003001200dc1ec4009801a09f403a82a505c20a2400a400780ea0e047cd4003800e00242508017005e) (q (ReplayFast.packedGroup 2 0xb32004c005001a0082002c0090022000c00080d9001e0014013401186c2003e0018aed001a003c1798002801f000c05580650012003c0008272801f0024015834d000602ac0048001028601c412885411c5a0d544c3844d04620524315865280130cb41a9800500b2000a002c0070006001438580890166) (ReplayFast.packedGroup 1 0x40d800b001a004c00280090002000c084839101b5000e0048013000a0b4400386c501e6090c00182110086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32658 : (runProg 6 (evenMask 217) (s32658,get4 s32658 0) p32658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h68 h76 h84 h94 h102 h107 h110 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R Z5352 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1601,(R Z5774 u115 115),Z1601,Z1601⟩,⟨(R u107 Z2434 107),Z7273,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z247,(R Z4471 u102 102),Z247,Z247⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5449 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1768,(R Z6725 u68 68),Z1768,Z1768⟩,⟨Z2758,Z7546,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),Z4936,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u20 20),Z5545,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6859 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z7755 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z615,Z5210,Z615,Z615⟩,⟨Z1389,Z5669,Z1389,Z1389⟩,⟨(R u107 Z2225 107),Z7018,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4245,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z5376,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1653 u94 94),(R Z5823 u115 115),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u110 Z2491 110),Z7347,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4563 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5468 u115 115),Z1070,Z1070⟩,⟨Z1822,(R Z6747 u68 68),Z1822,Z1822⟩,⟨Z2842,Z7606,Z2842,Z2842⟩⟩,⟨⟨(R Z461 u12 12),Z4977,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5580 u115 115),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2053,Z6890,Z2053,Z2053⟩,⟨Z3211,Z7790,Z3211,Z3211⟩⟩,⟨⟨Z653,Z5257,Z653,Z653⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5695,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 Z2270 107),Z7089,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5404,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),(R Z5842 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u115 115),Z7427,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u71 Z327 71),Z4644,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5496,Z1114,Z1114⟩,⟨Z1871,(R Z6798 u68 68),Z1871,Z1871⟩,⟨(R Z2876 u115 115),(R Z7690 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z493,(R Z5011 u102 102),Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z5606 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u7 Z707 7),(R (R Z5293 u48 48) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5713 u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,Z7138,Z2310,Z2310⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R Z5426 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,Z5860,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7474,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5516 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,(R (R Z6840 u28 28) u68 68),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7735 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z578 76),Z5043,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5650,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6982 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R u71 Z746 71),(R Z5316 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,(R (R Z5745 u102 102) u115 115),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7167,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5359,Z800,Z800⟩,⟨Z1605,(R Z5779 u115 115),Z1605,Z1605⟩,⟨(R u107 Z2439 107),Z7282,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z269,(R Z4486 u48 48),Z269,Z269⟩,⟨Z1032,Z5453,Z1032,Z1032⟩,⟨Z1788,(R Z6732 u68 68),Z1788,Z1788⟩,⟨(R (R Z2769 u118 118) u125 125),Z7553,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4948,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R Z5561 u115 115),Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z6865 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z7765 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,Z5216,Z628,Z628⟩,⟨Z1421,Z5681,Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z7048,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5381,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5829 u115 115),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2505 u128 128),(R Z7357 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,Z5472,Z1075,Z1075⟩,⟨Z1829,(R Z6758 u68 68),Z1829,Z1829⟩,⟨Z2850,Z7618,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z470 76),Z4990,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨Z2064,Z6894,Z2064,Z2064⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7803,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5266 u102 102),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5699 u115 115),Z1447,Z1447⟩,⟨(R u107 Z2274 107),Z7102,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4342 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z5410 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R (R Z5846 u48 48) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7438,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4654 u48 48) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5501 u115 115),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1893,(R Z6811 u68 68),Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7705,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z519 u43 43),Z5019,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),Z5616,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6934,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨(R u7 Z716 7),(R Z5297 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5727 u102 102) u115 115),Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7146,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4420,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z5433,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1752,(R Z5865 u115 115),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7506,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4716,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5524,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6844 u28 28) u68 68),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5048 u115 115),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1361,(R (R Z5656 u48 48) u102 102),Z1361,Z1361⟩,⟨(R u110 Z2167 110),(R Z6993 u28 28),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3385⟩,⟨⟨Z758,(R Z5322 u115 115),Z758,Z758⟩,⟨Z1585,(R Z5750 u102 102),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7209,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R Z5363 u102 102),Z804,Z804⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5785,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2446 107),Z7298,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z290,Z4506,Z290,Z290⟩,⟨Z1049,(R Z5458 u102 102),Z1049,Z1049⟩,⟨Z1792,(R (R Z6738 u28 28) u68 68),Z1792,Z1792⟩,⟨Z2826,(R Z7588 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z436,Z4953,Z436,Z436⟩,⟨Z1217,(R Z5569 u48 48),Z1217,Z1217⟩,⟨(R u71 Z2019 71),(R Z6874 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7772,Z3071,Z3071⟩⟩,⟨⟨Z637,Z5233,Z637,Z637⟩,⟨(R u76 Z1426 76),(R Z5687 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2238 107),Z7062,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5395,Z864,Z864⟩,⟨(R u1 Z1668 1),Z5833,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z7384,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4630 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5486,Z1082,Z1082⟩,⟨Z1845,(R Z6770 u68 68),Z1845,Z1845⟩,⟨Z2859,(R Z7646 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z478 76),Z4999,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1245 57),(R Z5591 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2076,Z6898,Z2076,Z2076⟩,⟨Z3257,Z7812,Z3257,Z3257⟩⟩,⟨⟨Z679,Z5273,Z679,Z679⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5703,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7122,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4358,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5414,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1714,(R Z5850 u48 48),Z1714,Z1714⟩,⟨(R u116 Z2602 116),(R Z7447 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4666 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5505,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,(R Z6823 u68 68),Z1911,Z1911⟩,⟨(R u116 Z2910 116),Z7712,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5034,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5636 u48 48),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6940,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3352⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1562,(R (R Z5734 u48 48) u102 102),Z1562,Z1562⟩,⟨(R u110 Z2326 110),Z7154,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4444 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z5438 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1759 u102 102),Z5871,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2719,(R Z7527 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z386 u68 68),Z4730,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),Z5528,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z6849 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7745 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5054,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1372,(R Z5660 u102 102),Z1372,Z1372⟩,⟨(R u110 Z2180 110),(R Z6997 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3412⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5328,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1590,Z5765,Z1590,Z1590⟩,⟨Z2415,Z7241,Z2415,Z2415⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4205,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5369 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,(R (R Z5818 u48 48) u115 115),Z1637,Z1637⟩,⟨(R u110 Z2484 110),Z7311,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4545 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1056,(R Z5463 u102 102),Z1056,Z1056⟩,⟨(R Z1814 u115 115),(R Z6742 u68 68),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2833,(R Z7593 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z450,Z4960,Z450,Z450⟩,⟨Z1222,Z5575,Z1222,Z1222⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7778,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z649,(R Z5251 u48 48),Z649,Z649⟩,⟨(R u84 Z1431 84),(R Z5691 u48 48),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2242,Z7075,Z2242,Z2242⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5400 u48 48),Z884,Z884⟩,⟨(R u65 Z1689 65),(R (R Z5838 u48 48) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7405,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4640,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5491 u48 48),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1856 116),(R (R Z6783 u28 28) u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2872 u115 115),Z7655,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5006 u102 102),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1265 121),Z5595,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u102 102),Z6911,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u110 Z693 110),Z5286,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1485,Z5707,Z1485,Z1485⟩,⟨(R u76 Z2286 76),(R Z7130 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4368,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z5419,Z910,Z910⟩,⟨Z1723,(R Z5856 u115 115),Z1723,Z1723⟩,⟨(R (R Z2634 u52 52) u179 179),Z7455,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4672 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5509,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1921 u102 102),(R Z6833 u68 68),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7719,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z5039 u48 48),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1322,Z5642,Z1322,Z1322⟩,⟨Z2138,Z6953,Z2138,Z2138⟩,Z3359⟩,⟨⟨(R u71 Z739 71),Z5308,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1577,(R Z5739 u102 102),Z1577,Z1577⟩,⟨Z2334,Z7160,Z2334,Z2334⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5444,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1763 u102 102),(R Z6716 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7534,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z395 1),Z4931,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1191,(R Z5532 u102 102),Z1191,Z1191⟩,⟨(R u7 Z1990 7),(R Z6855 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7750 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,(R Z5203 u115 115),Z599,Z599⟩,⟨Z1379,(R Z5665 u48 48),Z1379,Z1379⟩,⟨(R u107 Z2221 107),Z7008,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3422⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5340,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1595,(R Z5770 u48 48),Z1595,Z1595⟩,⟨(R Z2427 u43 43),(R Z7251 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R Z5356 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1602,Z5775,Z1602,Z1602⟩,⟨Z2435,Z7274,Z2435,Z2435⟩⟩,⟨⟨Z265,Z4474,Z265,Z265⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5450,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1771,(R Z6726 u68 68),Z1771,Z1771⟩,⟨Z2761,Z7547,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R Z4941 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5549,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6860 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7759 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R Z5211 u102 102),Z620,Z620⟩,⟨Z1390,Z5670,Z1390,Z1390⟩,⟨(R u107 Z2226 107),Z7045,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5377 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5825,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2493 110),(R Z7353 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4564 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z5469,Z1072,Z1072⟩,⟨Z1823,(R (R Z6754 u28 28) u68 68),Z1823,Z1823⟩,⟨Z2843,Z7612,Z2843,Z2843⟩⟩,⟨⟨(R Z462 u12 12),Z4978,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1227 84),Z5581,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2055 u48 48),(R Z6891 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3228,Z7798,Z3228,Z3228⟩⟩,⟨⟨Z654,(R Z5258 u102 102),Z654,Z654⟩,⟨(R u84 Z1438 84),Z5696,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2271 107),Z7090,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4328 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5406,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),(R (R Z5843 u48 48) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7428,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z4646,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5497,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1876,(R Z6799 u68 68),Z1876,Z1876⟩,⟨(R Z2877 u115 115),(R Z7691 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R Z514 u12 12),Z5015,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5610 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6925,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3321⟩,⟨⟨(R u7 Z710 7),(R Z5294 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5714 u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,Z7139,Z2313,Z2313⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4413,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z5429,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z5861,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7476,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4702 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5519,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,(R (R Z6841 u28 28) u68 68),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7736 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z579 76),Z5045,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5652,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6985,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3378⟩,⟨⟨(R u71 Z748 71),Z5317,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,(R (R Z5746 u102 102) u115 115),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7182,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z5360,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1606,(R Z5781 u115 115),Z1606,Z1606⟩,⟨Z2441,Z7283,Z2441,Z2441⟩⟩,⟨⟨Z270,(R Z4487 u48 48),Z270,Z270⟩,⟨Z1044,(R Z5454 u102 102),Z1044,Z1044⟩,⟨(R Z1789 u43 43),(R Z6733 u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7568 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5564,Z1212,Z1212⟩,⟨(R u71 Z2013 71),(R Z6869 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7769,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z631,Z5218,Z631,Z631⟩,⟨(R u84 Z1422 84),(R Z5682 u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2235 107),Z7056,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4268,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5390 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5830 u115 115),Z1659,Z1659⟩,⟨Z2507,(R Z7358 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z4583,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5481 u48 48),Z1076,Z1076⟩,⟨Z1831,(R Z6759 u68 68),Z1831,Z1831⟩,⟨Z2853,Z7619,Z2853,Z2853⟩⟩,⟨⟨Z472,Z4996,Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5587 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2073,Z6895,Z2073,Z2073⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7804,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5269,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5700 u115 115),Z1461,Z1461⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7106,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4344 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z5411 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,(R Z5847 u48 48),Z1706,Z1706⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7444 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4655 u48 48) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5502 u115 115),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1897,(R Z6812 u68 68),Z1897,Z1897⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7706,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z522 76),Z5020,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1282,Z5626,Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z6936 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R Z5298 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5730 u102 102),Z1554,Z1554⟩,⟨(R (R Z2321 u61 61) u173 173),Z7147,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4422,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z948 84),Z5435,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1753,(R Z5866 u115 115),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7516,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4720,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5525 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6845 u28 28) u68 68),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7742 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5049 u115 115),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5657 u102 102),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2171,(R Z6994 u28 28),Z2171,Z2171⟩,Z3386⟩,⟨⟨Z761,Z5323,Z761,Z761⟩,⟨Z1586,(R Z5752 u102 102),Z1586,Z1586⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7220,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4118,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R (R Z5366 u48 48) u102 102),Z808,Z808⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5786,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2451,Z7300,Z2451,Z2451⟩⟩,⟨⟨Z294,Z4507,Z294,Z294⟩,⟨Z1051,(R (R Z5459 u102 102) u115 115),Z1051,Z1051⟩,⟨(R u107 Z1793 107),(R Z6739 u68 68),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2827,(R Z7589 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5570 u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),(R Z6878 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7775,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z644,Z5235,Z644,Z644⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5688 u48 48) u115 115),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u107 Z2239 107),Z7063,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z5397 u48 48),Z869,Z869⟩,⟨(R u1 Z1672 1),Z5834,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7385,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4631 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5488 u48 48),Z1088,Z1088⟩,⟨(R u116 Z1847 116),(R Z6772 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2860,(R Z7647 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z479 76),Z5000,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),Z5592,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u102 102),Z6900,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7818,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z680,Z5275,Z680,Z680⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5704,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2281 76),Z7123,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5415,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1717,(R Z5851 u48 48),Z1717,Z1717⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7448 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4667 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,(R (R Z6829 u28 28) u68 68),Z1914,Z1914⟩,⟨(R u116 Z2911 116),Z7713,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5036 u48 48),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5637 u48 48),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6941,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u7 Z725 7),Z5302,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1563,(R (R Z5735 u48 48) u102 102),Z1563,Z1563⟩,⟨(R u110 Z2328 110),Z7155,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4450 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5439,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1760 u102 102),Z5872,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2735,(R Z7530 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5529,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z6850 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7747 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5056,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1373,(R Z5661 u102 102),Z1373,Z1373⟩,⟨(R Z2186 u122 122),Z7001,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z5333 u48 48),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1591,Z5766,Z1591,Z1591⟩,⟨(R (R Z2422 u43 43) u48 48),Z7242,(R (R Z2422 u43 43) u48 48),(R (R Z2422 u43 43) u48 48)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5371 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,(R Z5820 u48 48),Z1638,Z1638⟩,⟨Z2485,Z7314,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z302 7),(R Z4548 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,Z5465,Z1058,Z1058⟩,⟨Z1818,(R Z6743 u68 68),Z1818,Z1818⟩,⟨Z2836,(R Z7596 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z458,Z4964,Z458,Z458⟩,⟨Z1223,Z5576,Z1223,Z1223⟩,⟨Z2036,Z6887,Z2036,Z2036⟩,⟨(R u116 Z3105 116),Z7781,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z650,Z5252,Z650,Z650⟩,⟨(R u76 Z1432 76),(R Z5692 u48 48),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2256,Z7076,Z2256,Z2256⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z5401 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5839 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z7413 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4641,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5492 u48 48),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1858 116),(R Z6786 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2873 u115 115),Z7659,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z483,(R (R Z5007 u102 102) u115 115),Z483,Z483⟩,⟨(R u121 Z1268 121),Z5596,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z6918,Z2081,Z2081⟩,(R Z3263 u125 125)⟩,⟨⟨(R u110 Z696 110),(R Z5287 u115 115),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1487,(R (R Z5710 u48 48) u102 102),Z1487,Z1487⟩,⟨(R u76 Z2287 76),(R Z7131 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z5421,Z915,Z915⟩,⟨Z1724,Z5857,Z1724,Z1724⟩,⟨(R (R Z2635 u52 52) u179 179),Z7461,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4676 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5511,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1922 u102 102),(R Z6834 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2939 57),Z7720,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5040 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5645 u115 115),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2140,Z6964,Z2140,Z2140⟩,Z3372⟩,⟨⟨(R u71 Z740 71),Z5310,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1578,(R Z5741 u102 102),Z1578,Z1578⟩,⟨Z2336,Z7163,Z2336,Z2336⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4466,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5446,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1764 u102 102),(R (R Z6721 u28 28) u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7538,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4932 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R (R Z5535 u48 48) u102 102),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z6856 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7751 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,Z5204,Z602,Z602⟩,⟨Z1381,Z5666,Z1381,Z1381⟩,⟨(R u107 Z2222 107),Z7010,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3424⟩,⟨⟨(R u76 Z785 76),(R Z5347 u115 115),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1597,(R Z5771 u48 48),Z1597,Z1597⟩,⟨(R u107 Z2428 107),Z7259,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z5357,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1603,Z5777,Z1603,Z1603⟩,⟨Z2437,Z7275,Z2437,Z2437⟩⟩,⟨⟨Z267,Z4476,Z267,Z267⟩,⟨Z1023,Z5451,Z1023,Z1023⟩,⟨Z1777,(R Z6727 u68 68),Z1777,Z1777⟩,⟨(R (R Z2766 u118 118) u125 125),Z7548,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4946,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),Z5550,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),(R Z6863 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),(R Z7760 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z621,Z5212,Z621,Z621⟩,⟨Z1391,Z5671,Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7046,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4252,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5378,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5826,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),(R Z7355 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4571 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z5470,Z1073,Z1073⟩,⟨Z1825,(R Z6756 u68 68),Z1825,Z1825⟩,⟨Z2848,Z7613,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z467 76),(R Z4984 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1228,Z5582,Z1228,Z1228⟩,⟨Z2061,Z6892,Z2061,Z2061⟩,⟨Z3231,Z7799,Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z5260 u102 102),Z657,Z657⟩,⟨(R u76 Z1439 76),Z5697,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7100,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4332,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z5407,Z897,Z897⟩,⟨(R u65 Z1701 65),(R (R Z5844 u48 48) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R Z7434 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z329 71),Z4648,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5498,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1879,(R Z6800 u68 68),Z1879,Z1879⟩,⟨Z2878,Z7697,Z2878,Z2878⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5016 u115 115),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),(R Z5612 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6926,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3322⟩,⟨⟨(R u7 Z713 7),(R Z5295 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5715 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7140,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4416,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z5431,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,Z5862,Z1741,Z1741⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7478,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5521 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,(R (R Z6842 u28 28) u68 68),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7737 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),Z5046,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,(R Z5653 u102 102),Z1341,Z1341⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6986,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u71 Z749 71),Z5319,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1583,(R Z5748 u102 102),Z1583,Z1583⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7195,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4108,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z5361,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1614,(R Z5782 u115 115),Z1614,Z1614⟩,⟨Z2443,Z7287,Z2443,Z2443⟩⟩,⟨⟨Z285,Z4504,Z285,Z285⟩,⟨Z1046,(R Z5456 u102 102),Z1046,Z1046⟩,⟨(R Z1790 u43 43),(R Z6735 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2771 u125 125),Z7572,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4951,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z5566 u48 48),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),(R Z6871 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),Z7770,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨(R u76 Z1423 76),Z5683,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u107 Z2236 107),Z7059,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5392 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z5831 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7364,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4584,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5482,Z1077,Z1077⟩,⟨Z1833,(R Z6760 u68 68),Z1833,Z1833⟩,⟨Z2854,Z7637,Z2854,Z2854⟩⟩,⟨⟨Z476,(R Z4997 u115 115),Z476,Z476⟩,⟨(R u57 Z1242 57),Z5588,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,Z6896,Z2074,Z2074⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7808,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5270 u48 48),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z5701 u115 115),Z1464,Z1464⟩,⟨(R u107 Z2276 107),Z7111,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4350 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z5412,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,(R Z5848 u48 48),Z1712,Z1712⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7445 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4662 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5503,Z1129,Z1129⟩,⟨Z1908,(R Z6814 u68 68),Z1908,Z1908⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7707,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5031 u115 115),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1288,(R Z5627 u115 115),Z1288,Z1288⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6937,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3327⟩,⟨⟨(R u7 Z720 7),Z5299,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,(R (R Z5732 u48 48) u102 102),Z1557,Z1557⟩,⟨(R u110 Z2323 110),Z7152,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4424,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z969 u115 115),(R Z5436 u48 48),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1754,(R Z5868 u115 115),Z1754,Z1754⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7522 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4724,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5526,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6847 u28 28) u68 68),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7743 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z5052,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5658 u102 102) u115 115),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u110 Z2173 110),(R Z6995 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3388⟩,⟨⟨Z772,Z5325,Z772,Z772⟩,⟨Z1588,Z5762,Z1588,Z1588⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7221,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5367 u102 102),Z811,Z811⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5788,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u110 Z2481 110),Z7301,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R Z295 u102 102),Z4508,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1053,(R Z5460 u102 102),Z1053,Z1053⟩,⟨(R u107 Z1796 107),(R Z6740 u68 68),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2830,(R Z7590 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z446,(R Z4955 u102 102),Z446,Z446⟩,⟨(R u84 Z1220 84),(R Z5571 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7776,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z646,Z5245,Z646,Z646⟩,⟨(R u84 Z1429 84),(R Z5689 u48 48),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2240 107),Z7070,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4307,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R (R Z5398 u48 48) u115 115),Z873,Z873⟩,⟨(R u1 Z1677 1),Z5835,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2524 57),Z7387,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4632 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5489 u48 48) u115 115),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1850 116),(R Z6773 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2865,Z7652,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z480 76),Z5001,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1253 57),(R Z5593 u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2078 u102 102),Z6901,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7823,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z682 110),Z5276,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5705,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2283 76),(R Z7128 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨Z908,Z5416,Z908,Z908⟩,⟨Z1718,(R Z5852 u48 48),Z1718,Z1718⟩,⟨Z2626,(R Z7452 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z337 7),(R Z4668 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5507,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u102 102),(R Z6831 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2914,Z7714,Z2914,Z2914⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5037 u48 48) u115 115),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5638 u115 115),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z6949 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨(R u71 Z733 71),(R Z5305 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R (R Z5736 u48 48) u102 102),Z1566,Z1566⟩,⟨(R u110 Z2330 110),Z7158,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4458,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z5441,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1761 u102 102),(R Z6713 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7531,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4926 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5530,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z6851 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7748 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5196,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1374,(R Z5662 u102 102),Z1374,Z1374⟩,⟨(R u107 Z2216 107),Z7003,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3415⟩,⟨⟨(R Z782 u48 48),Z5336,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1592,(R Z5768 u48 48),Z1592,Z1592⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7249 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5372 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,(R Z5821 u48 48),Z1640,Z1640⟩,⟨Z2487,Z7326,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z304 7),(R Z4561 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R Z5466 u48 48),Z1064,Z1064⟩,⟨Z1819,(R Z6744 u68 68),Z1819,Z1819⟩,⟨Z2839,Z7599,Z2839,Z2839⟩⟩,⟨⟨Z459,Z4965,Z459,Z459⟩,⟨Z1224,(R Z5578 u115 115),Z1224,Z1224⟩,⟨Z2042,Z6888,Z2042,Z2042⟩,⟨(R u116 Z3117 116),Z7782,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z651,(R Z5253 u115 115),Z651,Z651⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5693 u115 115),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2264 u12 12) u43 43) u48 48),Z7077,(R (R (R Z2264 u12 12) u43 43) u48 48),(R (R (R Z2264 u12 12) u43 43) u48 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5402 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5840 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7416,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5494 u115 115),Z1103,Z1103⟩,⟨(R u116 Z1861 116),(R Z6787 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2874 u115 115),Z7672,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z486,(R Z5008 u102 102),Z486,Z486⟩,⟨(R u121 Z1270 121),Z5597,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u102 102),Z6920,(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3317⟩,⟨⟨(R Z699 u94 94),Z5290,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,(R Z5711 u102 102),Z1490,Z1490⟩,⟨Z2295,(R Z7132 u28 28),Z2295,Z2295⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4396 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5424 u48 48),Z917,Z917⟩,⟨Z1726,Z5858,Z1726,Z1726⟩,⟨(R u116 Z2703 116),Z7468,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4684,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5514 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,(R Z6835 u68 68),Z1923,Z1923⟩,⟨(R u57 Z2940 57),Z7722,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5041 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5646 u115 115),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2145,Z6965,Z2145,Z2145⟩,Z3373⟩,⟨⟨(R u71 Z742 71),Z5312,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,(R Z5742 u102 102),Z1579,Z1579⟩,⟨Z2339,Z7164,Z2339,Z2339⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4468,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5447 u48 48),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1765,(R Z6723 u68 68),Z1765,Z1765⟩,⟨(R (R Z2745 u61 61) u181 181),Z7540,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5540 u102 102),Z1202,Z1202⟩,⟨(R u7 Z1993 7),(R Z6857 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7753 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,Z5206,Z609,Z609⟩,⟨Z1386,(R Z5667 u115 115),Z1386,Z1386⟩,⟨(R u107 Z2223 107),Z7016,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3425⟩,⟨⟨(R u76 Z790 76),Z5348,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1598,(R Z5772 u48 48),Z1598,Z1598⟩,⟨(R u107 Z2432 107),Z7265,(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z3931 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4076,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R Z5358 u115 115),Z798,Z798⟩,⟨Z1604,Z5778,Z1604,Z1604⟩,⟨(R u107 Z2438 107),Z7278,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z268,(R Z4485 u48 48),Z268,Z268⟩,⟨Z1028,Z5452,Z1028,Z1028⟩,⟨(R Z1787 u43 43),(R Z6731 u68 68),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7552,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4947 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z5560,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),(R Z6864 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7762 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z625,(R Z5215 u48 48),Z625,Z625⟩,⟨Z1392,(R Z5680 u48 48),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7047,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4256,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5828 u115 115),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2498,(R Z7356 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z312 7),Z4581,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1074,Z5471,Z1074,Z1074⟩,⟨Z1827,(R Z6757 u68 68),Z1827,Z1827⟩,⟨Z2849,Z7614,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z469 76),Z4989,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1232,Z5584,Z1232,Z1232⟩,⟨Z2062,Z6893,Z2062,Z2062⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7800,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z663,(R Z5264 u102 102),Z663,Z663⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5698 u115 115),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u107 Z2273 107),Z7101,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R Z5408 u115 115),Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R Z5845 u48 48) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7437,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4652 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5500 u115 115),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1888,(R (R Z6808 u28 28) u68 68),Z1888,Z1888⟩,⟨Z2888,Z7699,Z2888,Z2888⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5017,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6927,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3323⟩,⟨⟨(R u7 Z714 7),(R Z5296 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z5716 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7145,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3642⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4418,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5432 u102 102),Z943,Z943⟩,⟨Z1746,(R Z5864 u115 115),Z1746,Z1746⟩,⟨(R u116 Z2709 116),Z7495,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4713,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5522,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6843 u28 28) u68 68),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7740 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5047 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R Z5655 u102 102),Z1358,Z1358⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6992 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u71 Z751 71),(R Z5320 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z5749 u102 102),Z1584,Z1584⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7196,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z5362,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5784,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2444 107),Z7295,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z287,Z4505,Z287,Z287⟩,⟨Z1047,(R (R Z5457 u48 48) u102 102),Z1047,Z1047⟩,⟨(R Z1791 u43 43),(R Z6737 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,Z7582,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4952,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R (R Z5567 u48 48) u115 115),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2018 71),(R Z6873 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7771,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z635,(R Z5230 u115 115),Z635,Z635⟩,⟨(R u84 Z1425 84),Z5685,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2237 107),Z7061,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5393,Z859,Z859⟩,⟨(R u1 Z1666 1),Z5832,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z7383,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4624 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5483 u115 115),Z1079,Z1079⟩,⟨Z1836,(R Z6764 u68 68),Z1836,Z1836⟩,⟨Z2855,(R Z7644 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z477 76),Z4998,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1244 57),Z5590,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2075,Z6897,Z2075,Z2075⟩,⟨Z3255,Z7809,Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5272 u115 115),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5702,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7112,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4356,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5413,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,(R Z5849 u48 48),Z1713,Z1713⟩,⟨(R u116 Z2589 116),(R Z7446 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z334,(R Z4664 u48 48),Z334,Z334⟩,⟨(R u7 Z1132 7),Z5504,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z6822 u68 68),Z1909,Z1909⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7708,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z525 76),Z5033,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1296,Z5630,Z1296,Z1296⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6939,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3351⟩,⟨⟨(R u7 Z722 7),Z5300,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R (R (R Z5733 u48 48) u102 102) u115 115),Z1560,Z1560⟩,⟨(R u110 Z2325 110),Z7153,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3649⟩⟩,⟨⟨⟨Z194,(R Z4442 u48 48),Z194,Z194⟩,⟨(R u84 Z997 84),Z5437,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1758,Z5869,Z1758,Z1758⟩,⟨(R u116 (R Z2713 u115 115) 116),(R Z7525 u28 28),(R u116 (R Z2713 u115 115) 116),(R u116 (R Z2713 u115 115) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4729,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5527 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6848 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7744 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5053,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1369,(R Z5659 u102 102),Z1369,Z1369⟩,⟨Z2177,(R Z6996 u28 28),Z2177,Z2177⟩,Z3390⟩,⟨⟨(R Z779 u12 12),Z5326,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1589,(R Z5763 u115 115),Z1589,Z1589⟩,⟨Z2401,Z7232,Z2401,Z2401⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5368 u102 102) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5817 u48 48),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2482 110),Z7302,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R Z296 u102 102),Z4510,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1054,(R Z5462 u102 102),Z1054,Z1054⟩,⟨(R u107 Z1802 107),(R Z6741 u68 68),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2832,(R Z7591 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z447,Z4956,Z447,Z447⟩,⟨(R u84 Z1221 84),Z5574,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7777,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z647,(R Z5247 u102 102),Z647,Z647⟩,⟨(R u76 Z1430 76),(R Z5690 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2241 107),Z7073,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z4308,Z35,Z35⟩,⟨Z882,(R Z5399 u48 48),Z882,Z882⟩,⟨(R Z1680 u161 161),Z5837,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2538 121),Z7404,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4636,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5490 u48 48),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1852 116),(R Z6775 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2866,Z7654,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z481 76),(R Z5002 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1254 57),Z5594,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2079 u102 102),Z6910,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7827,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z689,(R Z5285 u48 48),Z689,Z689⟩,⟨Z1484,Z5706,Z1484,Z1484⟩,⟨(R u76 Z2284 76),(R Z7129 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4366,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5417,Z909,Z909⟩,⟨Z1720,(R Z5855 u115 115),Z1720,Z1720⟩,⟨Z2632,Z7454,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),(R Z4670 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5508,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1920 u102 102),(R Z6832 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2923 116),Z7718,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5038 u48 48),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5641,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u71 Z736 71),(R Z5306 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,(R (R Z5737 u48 48) u102 102),Z1574,Z1574⟩,⟨Z2332,Z7159,Z2332,Z2332⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5443 u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1762,(R Z6715 u68 68),Z1762,Z1762⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7533,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5531,Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z6852 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7749 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5201 u48 48),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1375,Z5664,Z1375,Z1375⟩,⟨(R u107 Z2220 107),Z7004,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3417⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5338,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1594,(R (R Z5769 u48 48) u115 115),Z1594,Z1594⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z7250 u28 28),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4236 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5375 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,(R Z5822 u48 48),Z1649,Z1649⟩,⟨Z2489,Z7337,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),(R Z4562 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z5467,Z1067,Z1067⟩,⟨Z1820,(R Z6745 u68 68),Z1820,Z1820⟩,⟨Z2840,Z7604,Z2840,Z2840⟩⟩,⟨⟨Z460,Z4966,Z460,Z460⟩,⟨(R u84 Z1225 84),(R Z5579 u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2052 u48 48),Z6889,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7787,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z652,Z5256,Z652,Z652⟩,⟨(R u84 Z1435 84),Z5694,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2267 u12 12) u43 43) u48 48),Z7088,(R (R (R Z2267 u12 12) u43 43) u48 48),(R (R (R Z2267 u12 12) u43 43) u48 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z5403 u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R Z5841 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7417,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4643,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5495,Z1105,Z1105⟩,⟨(R Z1866 u68 68),(R Z6797 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2875,(R Z7689 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z491,(R Z5010 u102 102),Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5598 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z6922 u28 28),Z2083,Z2083⟩,Z3318⟩,⟨⟨Z705,(R Z5292 u48 48),Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5712 u102 102) u115 115),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2308,(R Z7133 u28 28),Z2308,Z2308⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z5425,Z935,Z935⟩,⟨Z1729,Z5859,Z1729,Z1729⟩,⟨(R u116 Z2704 116),Z7471,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5515,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,(R (R Z6839 u28 28) u68 68),Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5042 u115 115),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1338 u122 122),Z5648,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2151,Z6976,Z2151,Z2151⟩,Z3375⟩,⟨⟨(R u71 Z745 71),Z5315,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,(R (R Z5743 u102 102) u115 115),Z1580,Z1580⟩,⟨(R Z2347 u125 125),Z7166,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4469 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5448,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1766,(R Z6724 u68 68),Z1766,Z1766⟩,⟨Z2757,Z7542,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5544 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6858 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z7754 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z611,Z5207,Z611,Z611⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨(R u107 Z2224 107),Z7017,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3427⟩,⟨⟨(R u76 Z791 76),Z5350,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1600,(R Z5773 u48 48),Z1600,Z1600⟩,⟨(R u107 Z2433 107),Z7267,(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z3947 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32658 ok32658)
