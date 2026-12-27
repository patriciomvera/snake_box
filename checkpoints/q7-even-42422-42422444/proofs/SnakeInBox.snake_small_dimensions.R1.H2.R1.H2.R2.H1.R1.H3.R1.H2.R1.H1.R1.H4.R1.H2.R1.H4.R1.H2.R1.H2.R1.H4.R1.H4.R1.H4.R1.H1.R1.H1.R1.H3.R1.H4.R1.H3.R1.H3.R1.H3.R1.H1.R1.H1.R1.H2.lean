import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18406 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064014434358) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 7453160220494521352200) (lf 783720904639398026) (lf 783720904639398026)) (lf 8634112179769926238370) (lf 3219847)) (node (node (lf 80999653353768227677749252) (lf 126452293746752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 828744804740546580) (lf 12148170899) (lf 12148170899)) (lf 69826438324327) (lf 9060679752)) (node (node (lf 810733704834072708) (lf 1080990362862747750) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1876165) (lf 104465013719082) (lf 1876165) (lf 1876165)) (lf 2105533) (lf 125352782102552)) (node (node (lf 11208532131) (lf 1130517866820010022) (lf 11208532131) (lf 11208532131)) (lf 16174948497) (lf 3375413) (lf 8855464070661142249516))) (node (node (node (lf 1204363) (lf 128649974513722) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 7674566185375712411656) (lf 97318390243469) (lf 97318390243469)) (lf 61029808136231) (lf 8053260295)) (node (node (lf 1695883) (lf 1053967664244621384) (lf 1695883) (lf 1695883)) (node (lf 846777897163571364) (lf 828750302432985110) (lf 846777897163571364) (lf 846777897163571364)) (lf 1080995317913600174) (lf 1080989262411497483)) (node (node (lf 50031738724379) (lf 1130525561388253192) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436416069) (lf 114361557975110) (lf 5436416069) (lf 5436416069)) (lf 3318163) (lf 85766739329052)) (node (node (lf 12148056227) (lf 1130517867491098672) (lf 12148056227) (lf 12148056227)) (lf 52232641372183) (lf 3375425) (lf 98964100038708))) (node (node (node (lf 11074084997) (lf 125352379449402) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 101164197134344) (lf 7449468967) (lf 7449468967)) (lf 7584129097) (lf 1026919677798285323)) (node (node (lf 9731940489) (lf 1080989262411497558) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 738675005982015514) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 974899) (lf 8456699915)) (node (node (lf 1946329101) (lf 1130534358286712852) (lf 1946329101) (lf 1946329101)) (lf 14027415693) (lf 3293455) (lf 1026906485403975708)) (node (node (lf 15503515811) (lf 138003608223814) (lf 15503515811) (lf 15503515811)) (lf 745501) (lf 3178833) (lf 8855419039062914973748))) (node (node (node (lf 9739988966106397196292) (lf 8456306752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702701) (lf 8191264170624869285896) (lf 11879702701) (lf 11879702701)) (lf 9224435015574619766954) (lf 131950724382778)) (node (node (lf 10403111059) (lf 1080983765390327898) (lf 10403111059) (lf 10403111059)) (node (lf 12819284142) (lf 882793492593016864) (lf 12819284142) (lf 12819284142)) (lf 8121147447) (lf 4832362520)) (node (node (lf 2214846487) (lf 1130500274231050272) (lf 2214846487) (lf 2214846487)) (lf 7449731147) (lf 3227941) (lf 1053936877918699564)) (node (node (lf 101166882275492) (lf 6124985639985762959368) (lf 101166882275492) (lf 101166882275492)) (lf 17248690337) (lf 3244399) (lf 100060390441014)))) (node (node (node (node (lf 548875) (lf 8486529194683838267446) (lf 548875) (lf 548875)) (node (lf 1053937981793255562) (lf 5903651732698609958920) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1603336999258325028) (lf 3408255)) (node (node (lf 10537279629) (lf 131949851967552) (lf 10537279629) (lf 10537279629)) (node (lf 169328347856932) (lf 693635711173345300) (lf 169328347856932) (lf 169328347856932)) (lf 69826438291503) (lf 125353386082390)) (node (node (lf 47832447000599) (lf 131949852033136) (lf 47832447000599) (lf 47832447000599)) (node (lf 47833655337027) (lf 936842186350706730) (lf 47833655337027) (lf 47833655337027)) (lf 210015244697710) (lf 1080992560946429976)) (node (node (lf 11476983971) (lf 138001461362730) (lf 11476983971) (lf 11476983971)) (lf 1794259) (lf 3522869) (lf 8855473077860397006892))) (node (node (node (lf 1597603) (lf 131948912115770) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 6272640657369000624136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1108016365720846502) (lf 9060728856)) (node (node (lf 927837190414745734) (lf 1053968763756265544) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 846777897163456660) (lf 855780696290361366) (lf 846777897163456660) (lf 846777897163456660)) (lf 7584211025) (lf 125353654681700)) (node (node (lf 85772310036618) (lf 1130494775330652172) (lf 85772310036618) (lf 85772310036618)) (node (lf 12101424440460528091144) (lf 122058542137414) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 3383707) (lf 1035913683047874588)) (node (node (lf 11611185285) (lf 16845832262) (lf 11611185285) (lf 11611185285)) (lf 1794139) (lf 3522881) (lf 1053941275965259828))) (node (node (node (lf 13221601413) (lf 126451891093562) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 104462732017672) (lf 16040468655) (lf 16040468655)) (lf 61030076604459) (lf 100064618414134)) (node (node (lf 10805715081) (lf 128650914381910) (lf 10805715081) (lf 10805715081)) (node (lf 32439015923739) (lf 104465953931290) (lf 32439015923739) (lf 32439015923739)) (lf 2023651) (lf 94566053412888)) (node (node (lf 86322065875085) (lf 138001461198870) (lf 86322065875085) (lf 86322065875085)) (lf 15906513037) (lf 3162391) (lf 1053928082765594652)) (node (node (lf 8486322024707295297670) (lf 1130534361910591562) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69825364418639) (lf 3178845) (lf 8634103146174271488052))) (node (node (node (lf 9731907717) (lf 1026940568519524416) (lf 9731907717) (lf 9731907717)) (node (lf 16174686381) (lf 675616914617319436) (lf 16174686381) (lf 16174686381)) (lf 1941739) (lf 8053587979)) (node (node (lf 1220629) (lf 8855473108646722584676) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 855780697229885476) (lf 1597507) (lf 1597507)) (lf 7986798679) (lf 125351037042712)) (node (node (lf 6375596055) (lf 1130534359092019232) (lf 6375596055) (lf 6375596055)) (lf 14027448523) (lf 3260711) (lf 94566053576748)) (node (node (lf 101166882259080) (lf 7453151213295266594824) (lf 101166882259080) (lf 101166882259080)) (lf 7181475939) (lf 3482023) (lf 100060390490166)))) (node (node (node (node (lf 1106053) (lf 8855473083357955145782) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8191047997842755108872) (lf 24741897609229) (lf 24741897609229)) (lf 1062975421309026468) (lf 9060401163)) (node (node (lf 6346382602072256233604) (lf 131948912230472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 7674566191972782178324) (lf 101716973740197) (lf 101716973740197)) (lf 132507192090799) (lf 8053768203)) (node (node (lf 100065692762246) (lf 1130494775062216712) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217785703672605851654) (lf 936845484885590064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162371) (lf 8486276978811053899804)) (node (node (lf 15235113123) (lf 1130517867088445482) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3506487) (lf 1053936878858616876))) (node (node (node (lf 2483101701) (lf 1026940568519524410) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 7674593206973476683784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1108016365720846502) (lf 85770967646236)) (node (node (lf 3288473613) (lf 1080992560946430024) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289702) (lf 936849887629803542) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 132507192107217) (lf 126452897874022)) (node (node (lf 1286173) (lf 137998105100300) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 999913472794427462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293449) (lf 85769960734748)) (node (node (lf 15369281669) (lf 16845881414) (lf 15369281669) (lf 15369281669)) (lf 52232909840411) (lf 3227975) (lf 1080962874132201524))) (node (node (node (lf 73735) (lf 131949449314362) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1071961174046523400) (lf 12819226791) (lf 12819226791)) (lf 1630361895557480490) (lf 9060286522)) (node (node (lf 14027202705) (lf 8486529214475047567450) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 936833390257684506) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2056371) (lf 1035926877187244056)) (node (node (lf 103914654638221) (lf 1130494776270176282) (lf 103914654638221) (lf 103914654638221)) (lf 129756332327052) (lf 3162395) (lf 8412526040109193527340)) (node (node (lf 12416589991) (lf 5682227753418909384712) (lf 12416589991) (lf 12416589991)) (lf 14967062734) (lf 3514795) (lf 8855473082258443518004))) (node (node (node (lf 221195) (lf 1035953265466703936) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 720652910891106316) (lf 3691421747) (lf 3691421747)) (lf 16175177901) (lf 125353654517832)) (node (node (lf 83417800140907063963435012) (lf 1053967665184194660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13624713411) (lf 909831589339938852) (lf 13624713411) (lf 13624713411)) (lf 16577773750) (lf 8053653528)) (node (node (lf 10625473221738958618640) (lf 138001461313572) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16040714443) (lf 3244331) (lf 1026915279752052780)) (node (node (lf 58827831877675) (lf 5903633718300100444168) (lf 58827831877675) (lf 58827831877675)) (lf 15772459235) (lf 3539315) (lf 100063611715638)))) (node (node (node (node (lf 1597573) (lf 100064014827574) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 855771899257683976) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 7449927751) (lf 9060401176)) (node (node (lf 1187975) (lf 1080983764853276744) (lf 1187975) (lf 1187975)) (node (lf 103916265447589) (lf 104463537324052) (lf 103916265447589) (lf 103916265447589)) (lf 131407411994799) (lf 119854821228555)) (node (node (lf 13745439023113) (lf 1130511267736879112) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 122058542874718) (lf 40136939708425) (lf 40136939708425)) (lf 3227907) (lf 8412535038512355262492)) (node (node (lf 55528894275589) (lf 138001461411888) (lf 55528894275589) (lf 55528894275589)) (lf 1613973) (lf 3440955) (lf 94566456688684))) (node (node (node (lf 4630618117) (lf 119855223881786) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 855780695350837256) (lf 3288719399) (lf 3288719399)) (lf 8121098343) (lf 94566053412875)) (node (node (lf 5435957257) (lf 131949851967560) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 855771900465643546) (lf 105015777091735) (lf 105015777091735)) (lf 1153054011731837104) (lf 128650914381835)) (node (node (lf 15944730714125) (lf 1130496974890811412) (lf 15944730714125) (lf 15944730714125)) (lf 15772377291) (lf 3162383) (lf 981870488727535644)) (node (node (lf 10846928735012479320070) (lf 138004682752110) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1126021967331868874) (lf 3195211) (lf 1080962874132316212))) (node (node (node (lf 1122439) (lf 125351037042752) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 909801896486158344) (lf 35737416622125) (lf 35737416622125)) (lf 131407411765419) (lf 125351036928011)) (node (node (lf 1812127763) (lf 8634112174264247173210) (lf 1812127763) (lf 1812127763)) (node (lf 103915929829532) (lf 8781442900588476366880) (lf 103915929829532) (lf 103915929829532)) (lf 1126035161941164210) (lf 100063611633688)) (node (node (lf 846764701413228684) (lf 1130514567479771162) (lf 846764701413228684) (lf 846764701413228684)) (lf 6376005711) (lf 3178785) (lf 8412535047308448284716)) (node (node (lf 11879620745) (lf 7231754255613330292744) (lf 11879620745) (lf 11879620745)) (lf 14966988961) (lf 3359083) (lf 1053941277307781172))) (node (node (node (lf 1269899) (lf 125352782102592) (lf 1269899) (lf 1269899)) (node (lf 3691405347) (lf 104465953816588) (lf 3691405347) (lf 3691405347)) (lf 1957999) (lf 131948912115719)) (node (node (lf 12147925139) (lf 125352782266468) (lf 12147925139) (lf 12147925139)) (node (lf 1613893) (lf 855780697632538666) (lf 1613893) (lf 1613893)) (lf 2105595) (lf 119854821228568)) (node (node (lf 2617548835) (lf 138001058676774) (lf 2617548835) (lf 2617548835)) (lf 12396716465226540187664) (lf 3457325) (lf 981879284820557868)) (node (node (lf 90068884478223274941366282) (lf 828744803935240200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15504007363) (lf 3424633) (lf 1035927976699035702))))) (node (node (node (node (node (lf 286725) (lf 100063611895862) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 7674521149379438624776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1876069) (lf 3416479)) (node (node (lf 9887580933094851559428) (lf 1080992560946430016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388643) (lf 675621312663830548) (lf 12282388643) (lf 12282388643)) (lf 69826438324303) (lf 9329115208)) (node (node (lf 30238247673875) (lf 126452293894246) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613957) (lf 909831589742592042) (lf 1613957) (lf 1613957)) (lf 1941693) (lf 1080990361923141656)) (node (node (lf 11476967587) (lf 1130525563401519142) (lf 11476967587) (lf 11476967587)) (lf 1728595) (lf 3391797) (lf 1026915281094344748))) (node (node (node (lf 1335435) (lf 8053588026) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 8191075019440519381000) (lf 103915728511117) (lf 103915728511117)) (lf 131407143526567) (lf 9060679704)) (node (node (lf 1433735) (lf 1080989262411497544) (lf 1433735) (lf 1433735)) (node (lf 846777897163571348) (lf 720658408449245206) (lf 846777897163571348) (lf 846777897163571348)) (lf 1080995317645164718) (lf 1080989264223535204)) (node (node (lf 50031738740763) (lf 1130534357481406472) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120437257) (lf 107764890779716) (lf 44535120437257) (lf 44535120437257)) (lf 3416479) (lf 1026906483658850332)) (node (node (lf 15369281699) (lf 1130525564072607792) (lf 15369281699) (lf 15369281699)) (lf 65427317907479) (lf 3408193) (lf 98960878862388))) (node (node (node (lf 13221568645) (lf 125352782102586) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 936849886690279432) (lf 11879702699) (lf 11879702699)) (lf 8121000009) (lf 98964099989515)) (node (node (lf 10805715085) (lf 125352379449430) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 747682205236772890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 811059) (lf 9329164408)) (node (node (lf 88521223397525) (lf 1130494776001740822) (lf 88521223397525) (lf 88521223397525)) (lf 13624713357) (lf 3326223) (lf 8855473069064303984668)) (node (node (lf 15503581351) (lf 138004682096710) (lf 15503581351) (lf 15503581351)) (lf 23354621980) (lf 3359063) (lf 981883682867068980))) (node (node (node (lf 79791760533807327459983364) (lf 119852807929920) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132503030849709) (lf 8191291192222633558024) (lf 132503030849709) (lf 132503030849709)) (lf 9224444022773874507946) (lf 8053538827)) (node (node (lf 12013756563) (lf 1080983765792981082) (lf 12013756563) (lf 12013756563)) (node (lf 21475369008) (lf 936836688792567840) (lf 21475369008) (lf 21475369008)) (lf 8523800679) (lf 125351036977176)) (node (node (lf 6375612447) (lf 138001461280800) (lf 6375612447) (lf 6375612447)) (lf 6375989319) (lf 3162407) (lf 94566053527596)) (node (node (lf 96768164659336) (lf 828743704423596040) (lf 96768164659336) (lf 96768164659336)) (lf 140752388227232) (lf 3285391) (lf 1026920777309962294)))) (node (node (node (node (lf 286739) (lf 8634103147273783115830) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 855768600722751496) (lf 1417261) (lf 1417261)) (lf 129757741859012) (lf 3441023)) (node (node (lf 11611021453) (lf 8456699968) (lf 11611021453) (lf 11611021453)) (node (lf 169328347856916) (lf 828750302298767380) (lf 169328347856916) (lf 169328347856916)) (lf 110620845065368920025317422) (lf 126452897726550)) (node (node (lf 84022336846697872777953286) (lf 1130480481410842632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 47834058006599) (lf 104465954111536) (lf 47834058006599) (lf 47834058006599)) (lf 210015244697694) (lf 128650914381848)) (node (node (lf 12013854883) (lf 1130511270018580522) (lf 12013854883) (lf 12013854883)) (lf 1728707) (lf 3359031) (lf 1035922480349102124))) (node (node (node (lf 7158066364012550996100) (lf 8053653562) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 855775197792616456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 130857387704486) (lf 85770967253020)) (node (node (lf 1187857) (lf 1080990361923141704) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 104465953898518) (lf 1499191) (lf 1499191)) (lf 7584210993) (lf 1053968765970890854)) (node (node (lf 119857237680266) (lf 1130496974353940492) (lf 119857237680266) (lf 119857237680266)) (node (lf 1663051) (lf 999913479236993104) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 1080949679992668188)) (node (node (lf 15369347237) (lf 138003608961118) (lf 15369347237) (lf 15369347237)) (lf 6376087627) (lf 3547567) (lf 1080962874132135988))) (node (node (node (lf 11074183301) (lf 126452293746746) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 909831587460890632) (lf 11745452199) (lf 11745452199)) (lf 1630363545429098570) (lf 100064886849590)) (node (node (lf 11879456905) (lf 131949449314390) (lf 11879456905) (lf 11879456905)) (node (lf 172627285393450) (lf 101165405093914) (lf 172627285393450) (lf 172627285393450)) (lf 2023635) (lf 819754091852234776)) (node (node (lf 103914386186381) (lf 1130517865746268182) (lf 103914386186381) (lf 103914386186381)) (lf 129756332376260) (lf 3227927) (lf 1080949680529866780)) (node (node (lf 11879637157) (lf 1130525566220091472) (lf 11879637157) (lf 11879637157)) (lf 69825364418591) (lf 3244383) (lf 8855464075059188760628))) (node (node (node (lf 79174032212100) (lf 1080983764853276736) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174686353) (lf 855768600991186956) (lf 16174686353) (lf 16174686353)) (lf 15906726061) (lf 9329115200)) (node (node (lf 29138736029715) (lf 1035953266674679908) (lf 29138736029715) (lf 29138736029715)) (node (lf 4765294659) (lf 104465954013220) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 126450682888216)) (node (node (lf 1318945) (lf 1130494776941264932) (lf 1318945) (lf 1318945)) (lf 14966989007) (lf 3309863) (lf 1026915279751938092)) (node (node (lf 1400875) (lf 7674512142180183867400) (lf 1400875) (lf 1400875)) (lf 7181492323) (lf 3359091) (lf 1026920777310011446)))) (node (node (node (node (lf 1138821) (lf 1035927978309894198) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 6125039683181291503624) (lf 26941055082509) (lf 26941055082509)) (lf 129757741613220) (lf 85771235328024)) (node (node (lf 253969) (lf 8053768264) (lf 253969) (lf 253969)) (node (lf 101716973740181) (lf 855774099086278676) (lf 101716973740181) (lf 101716973740181)) (lf 132507192058063) (lf 9329115222)) (node (node (lf 10134634630) (lf 1130496974085505032) (lf 10134634630) (lf 10134634630)) (node (lf 98531217821735768159698950) (lf 12752191558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3187075) (lf 774704905868115996)) (node (node (lf 1351717) (lf 1130525563669954602) (lf 1351717) (lf 1351717)) (lf 1728709) (lf 3522871) (lf 1053936879261270060))) (node (node (node (lf 4630585349) (lf 1035947767908483130) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 855777396815904776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7584145509) (lf 85769960259595)) (node (node (lf 5435957261) (lf 128650914381896) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362289686) (lf 999900282413105174) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 132507192107185) (lf 126451891093515)) (node (node (lf 18143888236565) (lf 1130517865075179532) (lf 18143888236565) (lf 18143888236565)) (lf 14698537163) (lf 3178765) (lf 8412697168098940895260)) (node (node (lf 125906229502117) (lf 138002266832970) (lf 125906229502117) (lf 125906229502117)) (lf 50033349713947) (lf 3293511) (lf 98964100153396))) (node (node (node (lf 188423) (lf 8456699962) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 882780298453483528) (lf 16040452263) (lf 16040452263)) (lf 131407546245323) (lf 4832313355)) (node (node (lf 1204243) (lf 8855464095949909688410) (lf 1204243) (lf 1204243)) (node (lf 12685058221) (lf 6494019613846566944800) (lf 12685058221) (lf 12685058221)) (lf 1859795) (lf 1080962874132037656)) (node (node (lf 103914386137229) (lf 1130496975293464602) (lf 103914386137229) (lf 103914386137229)) (lf 1695823) (lf 3195163) (lf 810742498980167724)) (node (node (lf 11879637129) (lf 5903588682303826657288) (lf 11879637129) (lf 11879637129)) (lf 1827025) (lf 3424613) (lf 1035926878395613236))) (node (node (node (lf 352267) (lf 1053967664244621376) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 855774098549407756) (lf 3959857203) (lf 3959857203)) (lf 1941733) (lf 126450682888199)) (node (node (lf 10182728842672787832836) (lf 1053967665586847844) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14161633475) (lf 936838887815823396) (lf 14161633475) (lf 14161633475)) (lf 25233924214) (lf 8456306712)) (node (node (lf 10805813393) (lf 1130534359360454692) (lf 10805813393) (lf 10805813393)) (lf 16040845519) (lf 3375405) (lf 94566053756972)) (node (node (lf 58827831894059) (lf 6051207670890045292552) (lf 58827831894059) (lf 58827831894059)) (lf 15369789635) (lf 3252619) (lf 100061330079798)))) (node (node (node (node (lf 1204359) (lf 4832362554) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 7231844327605877866504) (lf 97318390292621) (lf 97318390292621)) (lf 7449927719) (lf 125353386082328)) (node (node (lf 1433745) (lf 119854821228616) (lf 1433745) (lf 1433745)) (node (lf 103916265447573) (lf 936830091722801172) (lf 103916265447573) (lf 103916265447573)) (lf 1080995317913796814) (lf 119856096542810)) (node (node (lf 18143619768329) (lf 137997836664840) (lf 18143619768329) (lf 18143619768329)) (node (lf 5436416071) (lf 130854635896942) (lf 5436416071) (lf 5436416071)) (lf 3252619) (lf 819740902141902876)) (node (node (lf 10773132750418740527108) (lf 1130511270421233712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14094467220) (lf 3473723) (lf 819754093060210740))) (node (node (node (lf 2483200005) (lf 1035953265466703930) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 792708305905909768) (lf 7449485359) (lf 7449485359)) (lf 7584145481) (lf 94567329103916)) (node (node (lf 3288604689) (lf 8456699976) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 720660607472500762) (lf 105015642742935) (lf 105015642742935)) (lf 9445818464107209818288) (lf 128652189565034)) (node (node (lf 18143888187405) (lf 1130500273425743892) (lf 18143888187405) (lf 18143888187405)) (lf 8634058124478159274122) (lf 3211535) (lf 981870489130188828)) (node (node (lf 10847144907794593103878) (lf 1130525565414785092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1126021967331868826) (lf 3244363) (lf 98964100268084))) (node (node (node (lf 1237127) (lf 126450682888256) (lf 1237127) (lf 1237127)) (node (lf 35737416605713) (lf 936823494653034504) (lf 35737416605713) (lf 35737416605713)) (lf 9224444023324234498250) (lf 126450682773515)) (node (node (lf 5570256915) (lf 8855473103149164445786) (lf 5570256915) (lf 5570256915)) (node (lf 12819284142) (lf 104465953980448) (lf 12819284142) (lf 12819284142)) (lf 8523817079) (lf 4832313368)) (node (node (lf 846763051944411276) (lf 1130517866014703642) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449747535) (lf 3211553) (lf 8633895976193365557292)) (node (node (lf 12416491657) (lf 630578719320277000) (lf 12416491657) (lf 12416491657)) (lf 2105553) (lf 3391851) (lf 1080962874669400116))) (node (node (node (lf 1400971) (lf 1053968763756265536) (lf 1400971) (lf 1400971)) (node (lf 3959840787) (lf 101164465569804) (lf 3959840787) (lf 3959840787)) (lf 62129856929895) (lf 131950455947336)) (node (node (lf 10537312389) (lf 8855491124144743727206) (lf 10537312389) (lf 10537312389)) (node (lf 1614019) (lf 8781442906086034505770) (lf 1614019) (lf 1614019)) (lf 2056429) (lf 119855223881752)) (node (node (lf 2885984291) (lf 138001461329958) (lf 2885984291) (lf 2885984291)) (lf 12396716465226540187664) (lf 3178801) (lf 981879285223211052)) (node (node (lf 90068884532267569981440010) (lf 855766401699463176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15504007331) (lf 3449251) (lf 1053942375476953142))))) (node (node (node (node (node (lf 548869) (lf 8412697182392592056374) (lf 548869) (lf 548869)) (node (lf 1053937981860438154) (lf 8191029983444245594120) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 6778806309) (lf 3359103)) (node (node (lf 9887652990688889487364) (lf 128650914381888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 7674521155976508391444) (lf 12282388627) (lf 12282388627)) (lf 69826438324271) (lf 9060728904)) (node (node (lf 30238650343447) (lf 1080992561483350122) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369543813) (lf 936853187506864170) (lf 15369543813) (lf 15369543813)) (lf 140754267504828) (lf 126451891093528)) (node (node (lf 12013838499) (lf 1130534359494672422) (lf 12013838499) (lf 12013838499)) (lf 6107619411) (lf 3424565) (lf 1026915281496997932))) (node (node (node (lf 1335443) (lf 125351037042746) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 855774098280972296) (lf 130304007577741) (lf 130304007577741)) (lf 135805726941351) (lf 8053260299)) (node (node (lf 1695879) (lf 125352379449416) (lf 1695879) (lf 1695879)) (node (lf 828761849185206420) (lf 7674566193072293806102) (lf 828761849185206420) (lf 828761849185206420)) (lf 1076488969238724782) (lf 125352379449351)) (node (node (lf 85232590831888008332066826) (lf 1130488178260787212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899512329) (lf 936856487383924804) (lf 4899512329) (lf 4899512329)) (lf 3449251) (lf 1035913683047809052)) (node (node (lf 125905692565667) (lf 1130534360165761072) (lf 125905692565667) (lf 125905692565667)) (lf 12618104422856248672326) (lf 3440961) (lf 981883680853590068))) (node (node (node (lf 10000375941) (lf 1053968763756265530) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 999900281473581064) (lf 11879702695) (lf 11879702695)) (lf 8121098313) (lf 98965375615028)) (node (node (lf 11879456909) (lf 125352782102614) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 765696603746287642) (lf 12416639157) (lf 12416639157)) (lf 1666396739890462770) (lf 85769960259608)) (node (node (lf 88521223397517) (lf 1130496975025029142) (lf 88521223397517) (lf 88521223397517)) (lf 15906513093) (lf 3178773) (lf 1035913684256079900)) (node (node (lf 15503646887) (lf 1130517869235929162) (lf 15503646887) (lf 15503646887)) (lf 1826911) (lf 3408215) (lf 981883683269722164))) (node (node (node (lf 9740205138888510980100) (lf 125351037157440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686383) (lf 855765302456254476) (lf 16174686383) (lf 16174686383)) (lf 16175177963) (lf 9329115194)) (node (node (lf 14161240211) (lf 119855224127578) (lf 14161240211) (lf 14161240211)) (node (lf 21475368992) (lf 855777398694952996) (lf 21475368992) (lf 21475368992)) (lf 8523800663) (lf 126450682822680)) (node (node (lf 2080595991) (lf 1130514567882424352) (lf 2080595991) (lf 2080595991)) (lf 7449731143) (lf 3211559) (lf 94566456180780)) (node (node (lf 101166211170440) (lf 7231790284410349322248) (lf 101166211170440) (lf 101166211170440)) (lf 1859683) (lf 3309935) (lf 1053942375476838454)))) (node (node (node (node (lf 548899) (lf 8855464076158700388406) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 693629114103578632) (lf 26941055131685) (lf 26941055131685)) (lf 129757741858980) (lf 3473791)) (node (node (lf 10537246853) (lf 125351037157448) (lf 10537246853) (lf 10537246853)) (node (lf 169328347742228) (lf 855771900062990356) (lf 169328347742228) (lf 169328347742228)) (lf 132507192090855) (lf 131950455947350)) (node (node (lf 84023517438318590189256710) (lf 1130485978969063432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687899719) (lf 104465416372272) (lf 56630687899719) (lf 56630687899719)) (lf 210015244632158) (lf 131949449314328)) (node (node (lf 15235080355) (lf 138000118366250) (lf 15235080355) (lf 15235080355)) (lf 1728659) (lf 3408183) (lf 1035922480751755308))) (node (node (node (lf 872488965) (lf 8456306746) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 7231871349203642138632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135255434215590) (lf 1080949681536499740)) (node (node (lf 1140957193) (lf 126451891093576) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 882806692101259286) (lf 30239992635415) (lf 30239992635415)) (lf 62129856716849) (lf 1080990361923141643)) (node (node (lf 981870491076804746) (lf 1130500272888872972) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 58829174300739) (lf 936856480001867844) (lf 58829174300739) (lf 58829174300739)) (lf 3211529) (lf 85769960620060)) (node (node (lf 12148056197) (lf 138004682702958) (lf 12148056197) (lf 12148056197)) (lf 6376087579) (lf 3162439) (lf 1035926877187407924))) (node (node (node (lf 13221666949) (lf 1080992560946430010) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 936853185225162760) (lf 12819226795) (lf 12819226795)) (lf 1630363545429098538) (lf 100064887242806)) (node (node (lf 14026940553) (lf 131949851967574) (lf 14026940553) (lf 14026940553)) (node (lf 172627285393434) (lf 882790194058133530) (lf 172627285393434) (lf 172627285393434)) (lf 2023603) (lf 98959939239960)) (node (node (lf 88521223348365) (lf 1130525562327777302) (lf 88521223348365) (lf 88521223348365)) (lf 129756332376204) (lf 3277079) (lf 85770363666460)) (node (node (lf 12416508069) (lf 1130534363252768862) (lf 12416508069) (lf 12416508069)) (lf 12913148743045081579550) (lf 3277151) (lf 1026919679140855860))) (node (node (node (lf 1138699) (lf 119854821228608) (lf 1138699) (lf 1138699)) (node (lf 1080961229026328720) (lf 693631313126834188) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16175177957) (lf 9060401224)) (node (node (lf 29139004497941) (lf 1035953267077333092) (lf 29139004497941) (lf 29139004497941)) (node (lf 5033730115) (lf 882809991575666724) (lf 5033730115) (lf 5033730115)) (lf 7986667575) (lf 128649974579224)) (node (node (lf 35736342749209) (lf 1130496975964553252) (lf 35736342749209) (lf 35736342749209)) (lf 16040730831) (lf 3162411) (lf 94566053642284)) (node (node (lf 32438747504683) (lf 8191020976244990836744) (lf 32438747504683) (lf 32438747504683)) (lf 7181459523) (lf 3391859) (lf 1035927976698970166)))) (node (node (node (node (lf 1204357) (lf 8855491097756464660534) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 6493974564656153624584) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1892455) (lf 94567060045848)) (node (node (lf 81605370723245044590002182) (lf 8456421448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915996995749) (lf 855777397621211156) (lf 103915996995749) (lf 103915996995749)) (lf 132507192058031) (lf 1035947770123173978)) (node (node (lf 12215050374) (lf 1130500272620437512) (lf 12215050374) (lf 12215050374)) (node (lf 44535120453701) (lf 111063426596938) (lf 44535120453701) (lf 44535120453701)) (lf 3195139) (lf 8855247889082935050268)) (node (node (lf 55528894275619) (lf 1130534359763107882) (lf 55528894275619) (lf 55528894275619)) (lf 1728661) (lf 3359035) (lf 1080958476622889004))) (node (node (node (lf 1409392645) (lf 1080983764853276730) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 7231889363602151653384) (lf 1433647) (lf 1433647)) (lf 8121016421) (lf 85771236081692)) (node (node (lf 2214731785) (lf 128651317035080) (lf 2214731785) (lf 2214731785)) (node (lf 1396180759362191382) (lf 882787995034877974) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 132507191877809) (lf 126453166309478)) (node (node (lf 18143888236557) (lf 1130525561656688652) (lf 18143888236557) (lf 18143888236557)) (lf 14698504387) (lf 3195149) (lf 8486484144393913319452)) (node (node (lf 125905692565637) (lf 138002669486160) (lf 125905692565637) (lf 125905692565637)) (lf 122610245066955) (lf 3342663) (lf 98964502806580))) (node (node (node (lf 319495) (lf 5771952192) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 7674728314962298044424) (lf 16040583343) (lf 16040583343)) (lf 130307900137643) (lf 9328721978)) (node (node (lf 1543675923) (lf 1026940569861783642) (lf 1543675923) (lf 1543675923)) (node (lf 12685058205) (lf 855777398426517536) (lf 12685058205) (lf 12685058205)) (lf 1859763) (lf 98964099989528)) (node (node (lf 720662262378037388) (lf 1130500273828397082) (lf 720662262378037388) (lf 720662262378037388)) (lf 5436465227) (lf 3244315) (lf 810742499382820908)) (node (node (lf 12416508041) (lf 6272523563778688778248) (lf 12416508041) (lf 12416508041)) (lf 2105567) (lf 3457381) (lf 8855491096656953032756))) (node (node (node (lf 614411) (lf 1080989262411497536) (lf 614411) (lf 614411)) (node (lf 3557187619) (lf 855777397084340236) (lf 3557187619) (lf 3557187619)) (lf 15906676909) (lf 126452897726536)) (node (node (lf 99516339626131) (lf 1080989262948466788) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235375299) (lf 104465954029606) (lf 15235375299) (lf 15235375299)) (lf 2056427) (lf 8053768216)) (node (node (lf 10805805200) (lf 1130496976098770982) (lf 10805805200) (lf 10805805200)) (lf 1712209) (lf 3391789) (lf 8412697176895033917484)) (node (node (lf 58827831861283) (lf 6124994647185017716744) (lf 58827831861283) (lf 58827831861283)) (lf 15369789603) (lf 3375481) (lf 981884780365283382)))) (node (node (node (node (lf 1335431) (lf 125351036977210) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 720650711867850760) (lf 95119232770189) (lf 95119232770189)) (lf 7986798663) (lf 126452897726488)) (node (node (lf 1695889) (lf 119855223881800) (lf 1695889) (lf 1695889)) (node (lf 101716973625493) (lf 999880487445512212) (lf 101716973625493) (lf 101716973625493)) (lf 1080995317913796782) (lf 1035953267681312868)) (node (node (lf 18143619751945) (lf 1130514566271811592) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120453641) (lf 107764488126532) (lf 44535120453641) (lf 44535120453641)) (lf 3285391) (lf 85766739279900)) (node (node (lf 10773348923200854310916) (lf 138000521019440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 52232641470535) (lf 3522875) (lf 8412535051706494795828))) (node (node (node (lf 9463472261) (lf 1053967664244621370) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 104465953783816) (lf 3154468903) (lf 3154468903)) (lf 8121016393) (lf 98959939239947)) (node (node (lf 5436088337) (lf 119854821228630) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 6272631660065350516762) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1153054011597390000) (lf 131949449314315)) (node (node (lf 2214830101) (lf 138001461182484) (lf 2214830101) (lf 2214830101)) (lf 14027415749) (lf 3244303) (lf 8855464061865049227292)) (node (node (lf 10847144912193109417990) (lf 138002265882694) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1126021967331803290) (lf 3260747) (lf 8412697181293080428596))) (node (node (node (lf 1368199) (lf 131948912115776) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 999873890375745544) (lf 62126769446957) (lf 62126769446957)) (lf 9224444023324234498218) (lf 128649974464519)) (node (node (lf 10134659219) (lf 1035947769519194202) (lf 10134659219) (lf 10134659219)) (node (lf 1564854) (lf 882806692772347936) (lf 1564854) (lf 1564854)) (lf 8121147495) (lf 125351036928024)) (node (node (lf 846764701413179532) (lf 1130534358689366042) (lf 846764701413179532) (lf 846764701413179532)) (lf 5302214727) (lf 3244321) (lf 1026915279751823404)) (node (node (lf 12416589961) (lf 5534689829625983565832) (lf 12416589961) (lf 12416589961)) (lf 1712289) (lf 3457387) (lf 1080962875072053300))) (node (node (node (lf 1663115) (lf 1080990361923141696) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 882809989965053964) (lf 12282405043) (lf 12282405043)) (lf 69826572574827) (lf 131948912115723)) (node (node (lf 12147990677) (lf 1053968764695822438) (lf 12147990677) (lf 12147990677)) (node (lf 15369543875) (lf 104465954062378) (lf 15369543875) (lf 15369543875)) (lf 2056381) (lf 1080989262411497496)) (node (node (lf 2886000675) (lf 137999849930790) (lf 2886000675) (lf 2886000675)) (lf 16174948559) (lf 3211569) (lf 8486529189186280128556)) (node (node (lf 129204227498147) (lf 7231799291609604079624) (lf 129204227498147) (lf 129204227498147)) (lf 15772442819) (lf 3539321) (lf 1080963973643829302))))) (node (node (node (node (node (lf 286731) (lf 8855419040162426601526) (lf 286731) (lf 286731)) (node (lf 1053936882281627786) (lf 8781325793804024987656) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6778560549) (lf 3383707)) (node (node (lf 9887652997286160605194) (lf 131949449314368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1482805) (lf 855768601528057876) (lf 1482805) (lf 1482805)) (lf 69826438291535) (lf 119855827861590)) (node (node (lf 47830836387863) (lf 128651317149802) (lf 47830836387863) (lf 47830836387863)) (node (lf 15369543813) (lf 1071961176328224810) (lf 15369543813) (lf 15369543813)) (lf 1720444884563640414) (lf 126452293746712)) (node (node (lf 15235063971) (lf 1130500274902138922) (lf 15235063971) (lf 15235063971)) (lf 5839151171) (lf 3473717) (lf 8634112148975479734316))) (node (node (node (lf 1597587) (lf 126450682888250) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 738665110377365512) (lf 103915460010125) (lf 103915460010125)) (lf 135255904018658) (lf 9329115160)) (node (node (lf 1695919) (lf 125352782102600) (lf 1695919) (lf 1695919)) (node (lf 846776247694688404) (lf 855777397755428886) (lf 846776247694688404) (lf 846776247694688404)) (lf 1974385) (lf 125352379449355)) (node (node (lf 120407060603027) (lf 1130491476795719692) (lf 120407060603027) (lf 120407060603027)) (node (lf 5436416009) (lf 114361960628294) (lf 5436416009) (lf 5436416009)) (lf 3547567) (lf 85769960554524)) (node (node (lf 12148121765) (lf 16845881528) (lf 12148121765) (lf 12148121765)) (lf 12618104422856248672278) (lf 3473729) (lf 1026919677798383668))) (node (node (node (lf 11074117765) (lf 1080990361923141690) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 882809989696618504) (lf 12819243183) (lf 12819243183)) (lf 1925227) (lf 100059450884107)) (node (node (lf 14026940557) (lf 126452293746774) (lf 14026940557) (lf 14026940557)) (node (lf 12416630964) (lf 855780696558796826) (lf 12416630964) (lf 12416630964)) (lf 2056439) (lf 1026915279751708696)) (node (node (lf 103914654638235) (lf 1130500273559961622) (lf 103914654638235) (lf 103914654638235)) (lf 14027366541) (lf 3195157) (lf 1035913684658733084)) (node (node (lf 127005875298467) (lf 1130525565817438282) (lf 127005875298467) (lf 127005875298467)) (lf 69825364451415) (lf 3490135) (lf 8486529193584326639668))) (node (node (node (lf 9740205143287027277830) (lf 8053768256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879686289) (lf 666609715362562060) (lf 11879686289) (lf 11879686289)) (lf 15906726117) (lf 9060286528)) (node (node (lf 7748434236364146507923) (lf 8634112179761805312100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222913568) (lf 7453250307880231714852) (lf 175926222913568) (lf 175926222913568)) (lf 8523800631) (lf 8053587992)) (node (node (lf 6375596059) (lf 1130517866417356832) (lf 6375596059) (lf 6375596059)) (lf 7449862223) (lf 3227943) (lf 1053936877918748716)) (node (node (lf 101166882275464) (lf 666607516339306504) (lf 101166882275464) (lf 101166882275464)) (lf 6913040483) (lf 3342703) (lf 100063611666486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920779055136822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 7453178234893030866952) (lf 26941055131661) (lf 26941055131661)) (lf 125909249589412) (lf 3539327)) (node (node (lf 11611119757) (lf 126450683002952) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447603) (lf 720657308937617428) (lf 103916265447603) (lf 103916265447603)) (lf 132507192090831) (lf 9060679766)) (node (node (lf 84023517546408279781031942) (lf 1130488177992351752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98530627489893313900199942) (lf 909831590145245232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2105585) (lf 8456699928)) (node (node (lf 12013887651) (lf 1130514568553513002) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3424567) (lf 8855491092258906521644))) (node (node (node (lf 1409359877) (lf 8053768250) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 747672309632122888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135255904018598) (lf 85769960259591)) (node (node (lf 2214731789) (lf 126452293746760) (lf 2214731789) (lf 2214731789)) (node (lf 1396146124410372118) (lf 101165136658454) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 7583965233) (lf 1080990363735162982)) (node (node (lf 119857170497674) (lf 138001461116940) (lf 119857170497674) (lf 119857170497674)) (node (lf 12175256455500754599946) (lf 999906875724578884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3227913) (lf 85770363273244)) (node (node (lf 15369412773) (lf 138001864179780) (lf 15369412773) (lf 15369412773)) (lf 6107521051) (lf 3211591) (lf 1053941275965325364))) (node (node (node (lf 1105927) (lf 128650914381882) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 999903580008464392) (lf 16040452267) (lf 16040452267)) (lf 1630363545428901930) (lf 100064014286859)) (node (node (lf 11879587985) (lf 8456699990) (lf 11879587985) (lf 11879587985)) (node (lf 172627285327898) (lf 909811792090808346) (lf 172627285327898) (lf 172627285327898)) (lf 2056419) (lf 1026919677798285336)) (node (node (lf 103914654638229) (lf 1130534358420930582) (lf 103914654638229) (lf 103914654638229)) (lf 129755929673868) (lf 3293463) (lf 8043591158634331406380)) (node (node (lf 11208532105) (lf 5534653800828964536328) (lf 11208532105) (lf 11208532105)) (lf 14967070927) (lf 3318163) (lf 1026919679543509044))) (node (node (node (lf 106507) (lf 119855223881792) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 855771899526119436) (lf 1466419) (lf 1466419)) (lf 1974509) (lf 125353386082376)) (node (node (lf 29138736029701) (lf 8855491123045232099428) (lf 29138736029701) (lf 29138736029701)) (node (lf 5033746499) (lf 104464611065892) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 131948912115736)) (node (node (lf 35736342732825) (lf 1130500274499485732) (lf 35736342732825) (lf 35736342732825)) (lf 14966972619) (lf 3195179) (lf 94566456295468)) (node (node (lf 32438613270563) (lf 5682272789415183171592) (lf 32438613270563) (lf 32438613270563)) (lf 15504023779) (lf 3424627) (lf 1053942375476887606)))) (node (node (node (node (lf 1335429) (lf 1053942376416755766) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458380) (lf 828750301493461000) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6913024071) (lf 9060286488)) (node (node (lf 1187979) (lf 1035947767908483144) (lf 1187979) (lf 1187979)) (node (lf 103915996995733) (lf 104465953882132) (lf 103915996995733) (lf 103915996995733)) (lf 131407411994831) (lf 1035947770391609434)) (node (node (lf 18143619768341) (lf 138001461084168) (lf 18143619768341) (lf 18143619768341)) (node (lf 4899528773) (lf 114361961480272) (lf 4899528773) (lf 4899528773)) (lf 3219847) (lf 819740898920677404)) (node (node (lf 55528894341157) (lf 138001058758704) (lf 55528894341157) (lf 55528894341157)) (lf 14161584277) (lf 3391803) (lf 1080958477025542188))) (node (node (node (lf 2483134469) (lf 119854821228602) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 765686708141637640) (lf 3288719403) (lf 3288719403)) (lf 6913040457) (lf 1053936880133685292)) (node (node (lf 3288473609) (lf 131949449314376) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 936831191234428950) (lf 105015777091751) (lf 105015777091751)) (lf 1153054011731837136) (lf 126452293746699)) (node (node (lf 2214830107) (lf 1130534357749841932) (lf 2214830107) (lf 2214830107)) (lf 15772246211) (lf 3244301) (lf 8855419025868775440412)) (node (node (lf 8412526040113556504708) (lf 138003609010270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122610245001371) (lf 3375433) (lf 1026919677798563892))) (node (node (node (lf 581639) (lf 119852807815232) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 8191237149027105013768) (lf 1450033) (lf 1450033)) (lf 131407411962059) (lf 125351036928007)) (node (node (lf 1812111379) (lf 1026940570264436826) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 7453277327278972731424) (lf 12684992669) (lf 12684992669)) (lf 1728691) (lf 100060390408216)) (node (node (lf 846764701413228692) (lf 138001461231642) (lf 846764701413228692) (lf 846764701413228692)) (lf 5436465223) (lf 3277083) (lf 819749695013699628)) (node (node (lf 12416589989) (lf 855760904141242376) (lf 12416589989) (lf 12416589989)) (lf 1826977) (lf 3539301) (lf 1053941276905127988))) (node (node (node (lf 1155211) (lf 125352379449408) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 855780695619272716) (lf 3959873587) (lf 3959873587)) (lf 1941677) (lf 126453166161992)) (node (node (lf 10537312403) (lf 1080989263351119972) (lf 10537312403) (lf 10537312403)) (node (lf 1017928978064244931) (lf 936839987327451174) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2056411) (lf 1026940568519524376)) (node (node (lf 1335331) (lf 1130500274633703462) (lf 1335331) (lf 1335331)) (lf 1513254010252492816) (lf 3440941) (lf 8486484153190006341676)) (node (node (lf 90067113590792198824411146) (lf 6493929528659879837704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15772475619) (lf 3408249) (lf 1026920777310076982)))) (node (node (node (node (lf 1597575) (lf 126450682822714) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 7453205256490795139080) (lf 103915460059277) (lf 103915460059277)) (lf 6912794663) (lf 131950455947288)) (node (node (lf 1433739) (lf 1035953265466703944) (lf 1433739) (lf 1433739)) (node (lf 103915996881045) (lf 693636810684973078) (lf 103915996881045) (lf 103915996881045)) (lf 8855513644349823500462) (lf 1080989262411497479)) (node (node (lf 1269787) (lf 1130517864806744072) (lf 1269787) (lf 1269787)) (node (lf 4899528713) (lf 936856486981271620) (lf 4899528713) (lf 4899528713)) (lf 3293443) (lf 85769960505372)) (node (node (lf 11611185315) (lf 1130514568956166192) (lf 11611185315) (lf 11611185315)) (lf 65427317907527) (lf 3350935) (lf 1026919677798334516))) (node (node (node (lf 10000343173) (lf 1080989262411497530) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 882806691161735176) (lf 7449468971) (lf 7449468971)) (lf 8121098341) (lf 98965106786356)) (node (node (lf 5436219409) (lf 119855223881814) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 855774099488931866) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 974947) (lf 131950724448368)) (node (node (lf 2214830093) (lf 1130517865612050452) (lf 2214830093) (lf 2214830093)) (lf 15906513099) (lf 3260687) (lf 1026906485001322524)) (node (node (lf 12282290339) (lf 138002668585030) (lf 12282290339) (lf 12282290339)) (lf 1126020317460381850) (lf 3342667) (lf 8486484157588052852788))) (node (node (node (lf 1122313) (lf 8053653568) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126800) (lf 1071931485487415304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9224444023324234301610) (lf 128649974464523)) (node (node (lf 10403094675) (lf 8855491117547673960538) (lf 10403094675) (lf 10403094675)) (node (lf 1564846) (lf 999900283084193824) (lf 1564846) (lf 1564846)) (lf 8121147479) (lf 8053538840)) (node (node (lf 2214846491) (lf 1130496975696117792) (lf 2214846491) (lf 2214846491)) (lf 6375989323) (lf 3195173) (lf 1035922479140782124)) (node (node (lf 828759099600830600) (lf 5682263782215928414216) (lf 828759099600830600) (lf 828759099600830600)) (lf 2105505) (lf 3539307) (lf 98964503199796))) (node (node (node (lf 1155085) (lf 126451891093568) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 936825693676290060) (lf 12148170915) (lf 12148170915)) (lf 69826572574823) (lf 131950724382792)) (node (node (lf 12147925125) (lf 1080990362460094566) (lf 12147925125) (lf 12147925125)) (node (lf 15369543875) (lf 882809991978319914) (lf 15369543875) (lf 15369543875)) (lf 2105581) (lf 125352379449368)) (node (node (lf 6644097059) (lf 1130514568285077542) (lf 6644097059) (lf 6644097059)) (lf 1974481) (lf 3309873) (lf 8634103141776224976940)) (node (node (lf 129204361715875) (lf 675614715594063880) (lf 129204361715875) (lf 129204361715875)) (lf 15772442787) (lf 3187075) (lf 100063611781174))))))
set_option maxRecDepth 524288 in
private def p18406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a41b2856b0a4216cc18882ef138a1e261b783d08bc32eac4d544a982fa06ea049c251178a1e5c055809300b612a428ec03d00d512a65d581e681271e5c0558093178a1d541288977048201544a38969130e05f42548915016a25845d2894112aa06e406c85690a3a15340858119127605360a68174895309443aa8bc512d2265c4bb898702fa2f2c120805509fa13ec27c84cf098e076c25c842912de1034115841b0376159c28d85e11336268425487890916267e0f88846933713d41a383411336267c203844911cd2e8626884c705820b725cdc2ef07420c4a3cbcbc500ee09444bb875517ae25a44c3879717362f4a3cbc17d048201545e68bc712aa2f2c12080550ace146c29e80951742059c3cb4bd789ea01c40398955130e2db41268bd5804a08225e9cbcb0482015404a853d0a36159c5e882ab05c209344c3817d17992f4602a84f503722e9c0bb8987049a08225cdc07717422e6c5e7cba512c12f165e282dc9743057c0b089551742251a5e6c41b03752f26021806a978b09443aa8bc9134225dc5c68bad130e05f41208055055606e42b3851b0a7a24b40378bcb178a025405783dd12c12f2e1b2899c978b2f145e3895502ce057c4d183d912c12f264bb8b8d175a261c0be824100aa0aac0dc85670a3614f4496806f01660d6c04a8bc5178e25540b3815f0f2d2f1e03c8ba0978b251c0b081690f2f25841eb89a28f1f13d43c4878f09021e5a5e1c0950a72144c2bd84ab04bd2f0606980d916da254a000c0610002042a5dfc6010af922262f9854a90fb13d44448883090221f25dec4fb09f212e25ddc54b177317cc29e457f8a4215fa4a6c16502ce25325d8c00506212ebe038807312a52ea605f80b7123d2e7617e840a973725540b289469723254c0b28944935b01dc0a68b9a934b014c01880b50236265603080950eff2e7429545578bc6155a3aac75512e626923aac77f0eaa13f427d8257130b08ac4b4c24d05bd253e11c8055012a14f428d82dd0ace0aac0dc494185560b72128c25105bd248e0b2810a8eff0b741558b910eaa08844d28ba9124602dc028877f12d208744ca823717260b7c0ba8251029a26144a08ba7005e158c289852b00c226b408c82b9129d2e960a289368eff1dfc5d489228eff0b7c128898505ba2e443aa8221134a08744ca817d046e0aac3bf8ba49753076c4d64ba38c02154a5c8c75512e62e3627e84fb09ea08bc119807b049a060c1044b458bfe16b21bbc35700ae059c04a85390a2617041bb49c98c0214ea4b9c24705bd1d563aa89ac92bb155c2f185bc8ab315640b8493789ee1dae03c812a8eab0b7c16e809b013e2eb44ca8755048e26941068973041e24dc023809104a226140be823505560ae44a781db12461dfc4b48145029a1daa3bfc0550372158c289852b016e2ea43bf811b000201823bfc0550236042c0dc877b8a9a178c2b4476b92ba03640b280551282076c4918119005e02dc3b2c10b00c215242ff852a8eab0b743bf84f70eaa1dec5d18bad132a253c5c684e50ef214245a08b3c8eab0b743bf8bad132a272416f825105ba13d43c9876517462e443b584d1098e253c1608b8d058a0e143cc875509be2cf41398b450bea181c2f54bad89ea01ec5d749c9975a13dc4e489cd05be029c1e84b8d9772034c06c8b8c96bb01f45ae49c9929e2e8c27b83c713920ec44ae8079025e2ec406989951773014c16e82df055608d4128810f130a153c0be81b9176f14842b549c989ee13d44e4807d075a257409780270676029c16f4bb58c12176e30185da976715ac04a85210a812e8627b8ba0976313d45d7c24d04092eb64d68bab85720b725d1cba305bd2ea627b815f02c225744a7807917412e9e0be81b8974713dc04f8ba3139a0b745d3895d025e03844a7816107ae25a25d3c165174b1dfc4a74ba389ee05a40b3894f12ba2e86070812e973f02542bd8b9d8bfe14e25cdc04501212e6605182e0972f026c1704b95878a0f8a5c9c09b05bd2e4627d84cf0602102a5c7c1c508512e364ae8b6d89ee1dc603c812e8ed71dc43c1876b056e26b23bfc2b913591dae26784c708521df421e876a8ee30b8412884cf098e1dc4214877c8ee31d6427b87750f0a139c28486090a4617b43ae827709ea1dfc1f584c5070a1dc22c9c25505bd149e2938592831b2db42ca418b8316063426c4b8b8a522dd2302c4db171214a62948604811302241a84b8989b6142a5b3cb670b292e1e1398b8589e60a2c5c1c5f71703180c2c14b7f8b4a0b8a294c5290bea13ca5bec2d50a092dee13e82a296f3136c2794185830a00aa5bbc5290b412dd6273850a96e714a42d082e496e30b94159858b8b421616303858a8a4b161417285250b492dbe3028b6d8c0e16025b5c27105152da608482b28bdf17bc2624b678c0e17d25b2c5250b1e0aca2e1c6070b852d8e2fd8584874f04241d34b6189ce0ac25afc25f0ac617fc2bd4185830a061c26c4b5d86de0cea5adc0c902e92d660648b5780b201aa5aac3d912412d4e067826c96a316b42ff85c087c30f842824921923a0ec44904b4f80b203340354b4d85ae14125a5c24f04092d260c48200968f11dc2824b4587d213125a1c509168317d459fc6070c092cf626f84f2967713842794b3987160e340154b3784ee0b2a59ac18904960722599c25d0429) (ReplayFast.packedGroup 6 0x43a049c2510eaa13dc27a809304760874055814312fe250c493807d00a625f41b2896912ea01cc16e82ab05be029c19d802716da25440b280d9012a14f428d854b021e0e841e88982828708741288ba100aa050c055821d0eaa024c11d825109f613e426784c70a3a076c25c8429029a12ac20d82df049a263c2bf875e829b076c0c98055047613dc28b841b029a0ae40d384ab12021ab446d88470fa2120c49482730246148e144818d0599144e3038594829b106c4b48517047612ac02a89010d5a1c0c2bf8483122626344a2851302320c7c4af89390b5a0b7c495809b02991476055809304a21d5427e84fb09f2133c26384b9085214744b484ab083608ac4b6857f0571147626784fb081a13f428e8969045612ac3c7820d04262634495842111d2101c1a1898a8a3b13f427d893b0a3a261415c451d841608345d6898e8a2f02dc0588ba90682242a0a1c09304a21d5427d84f9099e131c25c8429122213d4255897d083223ea055c75501561124291809304a22442055c96510fa148c02a875506c201d4049823b12d62eb4055814312be058404a853d0a36159c289891303b625b420d81790375144e02a8161012a14f428d85670a72144c295811b00c2000c5e641438eaa024c10e807506c2148c43e896512d602ac3c98bad1782015411d825109f613e426784c705be026c05381750262145c5d28143125624e4109896d03b612e421489130956106c08c87028a2f01d427b8b9112a6025429d85170aa604941d883d1132502ae5d680ab016e02c4489892b00b214723c9cbad12de05845c8879312bd25be02a823b17851e4e5d68b6d01be24e449b813100aa08ec27a8ba505ba24ac1558035010214cc29a85130a2e158c2be81bd04be11ec23f879292d7259443e852300aa1d541b08075043a024c11d84fd09f6082c5c689690456076c48984ab016e24a40b08b91174a257a4b2c5230eaa0874049825112ca25a44a24965889224424accbbf04bd244627d84f909ea133c26384b9085212ac20d88fa90fb094410e8ba08e1300fc5ac452384a2148c4bc4583805e0182291c75504a2024c4b4897508921c2416e82c509f613e427a84cf098e12e421484ab11f6213448287d510fa10d413982e511de168c20685230326160c14447098eaa0944049821d12d225d4224894300a60d8403a823b09f613e427a80bb02c212e42558929041a25ac0ed891102361c224a0c0bb178524ee4bf8421137924c6300853492532e7c12f4927817e02c44c08341125124561a084ba843b1d5410e8251122a10644be49158eaa106c10e4047808e02423c6c07300aa05f425481f90aca1e1e300856e8e232ee42b3457b80aa12a210ec7550126094427d84f9099e131c218821d0af612ac25c857f89ea267c47d457b8afe08740398251122a131c2678431178e1d54049823b09f613e4388895102fa12a42b185650a26145c2bd856f03f211244ac83410976256c05f84ad12751c4627d87110afe094426384cf08621d5404984f90f0e12ec255878c924b11f446e478d811e261a3c3c21d0afe094448a84c7099e10c45e38755012608ec0638341177a1e1c255898712de1d7a3c3c4f709ea11241d788d88ebf25fc48e84a9016e2d7a388c57f043a01cc12884c7099e10c45e380930eaa13ec27c84f709ea1ddc3af87870f1a0ae40fa8449090612ec063834112fe25640918121129e1c4405d80b712de2d544b2457f843a094448a84c7099e10c45e38755012608ec27d84f9171a15fc4988925041e0ae44a084ba924b01cc4948925124e12a405d815f176524c61ad8365126226fc107894186fe0ae22bfc0930afe02fc05883dd126515fe5c98b8d043a094426384cf08622f1c049875509f613e41ee84bb0afe0ae41078931124a24cc256831d130e25bc48542b989ea1e1c3c6847d0f1d08761288915178e1d54049823b128208744ba898d12260d9405b82b9125600b42d6831d13220f744958953175e257c0af8135012a020c4cdc5390bfe14ca15cc94104a20874489898d05720c7418c8991068e262a10ec4f500f60934102821d171925064b48251098e133c2188bc70eaa024c27d84f912a62504066896f095612e44c3499780ee00f4048484b89ea212c23e8844930f13dc46d884702421d0a4b7c05b00d613f401e803f02b525063aa898d04a2131c267843100b6024c27d84f90976264425688ab05be0c5404d8bc9131516b6016852100ca06ec295800d0a2616b418845218ac615ac28985210a5616cc4a042b984a2087448a84c7099e10c45e38755012608ec4ba898d12260d9405b82b90682263c17783110b5a16cc28985210a5615ac03280030375255629e8094857313ec27c84bb12a9087603b84f5049a0814170821d0572077a4aacba9047613dc5d78953131a26444898365095a236c4238123128f025429c853d0a26146c29585b112832ec403247978be616c22bfc073122a131c2678431047613ec27c84bb0f2e15fc25485630ace144c28d857b0a7a24ec25689bf12b6272c1b28167012924ee27a88fb108e07c412f457f80e608ec27a898112a2260c1ad84ad02ce23ec423809503e215042bf825e922b015402b897c8f2f01cc11d84f709ea1e5c1ad84ad11f6236c42381f104be15ec28985390ac60254254812312a11e5e27b8981137e)) (q (ReplayFast.packedGroup 6 0x8d603e84f709ea0da40688883067507de3aa89b8818f00b4042403380e2014427b84f5018e0eb447d807d06e220f419d89c113260ba417889bb00660c643d489cb068224d40568381046a092412989a31306083c0be81f700ca050c2b8438180fa0dc427b84f50676007c1c084a08f531ea41ab80b909ea128425284a7082a0de45a8887a91f70eb41d789c690e70d5402882ef10e521ee0288873863a0c423f7c0b7015a24b21c0c07d10e5031e06383810f5309544db438185be26da063c121024601c402880c706ea0e0411a824904aa093c3f789890f522664056802d041e18dc0404381818e0db427b84f5094221ec03e833b0702220e00f80a890f70ec41bbc2df1365031e03884f709f613d443d807d06e20cec178835100fe031c11a82550fde0ddc4d840c789f613d443d807d09ee0dc419d82f106a2007c05480c5018d21ee1d8859313650ae611e82b890e70e04054483d80f613d41278209005213dc1b8833a8a930db426784c709ea01ec2a4824f0afd0dde05c831d06ed00c604a80311079213649a834113951fbe4db89b5125e0ec43f745438a860252422c989047e26e241ec5390bfe14ac032482182320432198c449066120562ff85c106f1202e18f8051128d1fee29c80948fdf0d044d947e58a6226223d4c36313611e4e4dc824112f51dfe21084a88ecf2ecc0dd476581fa0e6a2f6c6030bda13123adc0510eb51d861e989b48eb700c40304711882a12922a7c051132914c611b899880170c7c188400180a200042e7856b0372002c001876480030144298854f000106f638881bc8d5b003c04a89c90a29197e12484a08cbb0924252411380b6044a2dac59f0b69086e03b84f50436081231bc99b012917e629d80948b2f092425b459580f615222bec54d05cd15be03981f68a9313d42a4456d8c1208863018596808f01dc0628221008d15361b085a48a93062412582088a3f173c28f4545812a1dfc0314541896a1282297cb730b290d862fd85f8855b150404a425f92ae2f1c4a4412d822e0a2a095c273051503c6078812d0f2615145e3894904be258c0b0805313320ab427e84f709ea04bc095801b004e037c0ae852f131215242a689b90ada0d4c1b0833b136515b611b80731281153627c80c706da0dcc1f140c789f213ec27a80a90942031c25e45499332262411b807301760ab427b84f5014e0cec4d9854904a625ec3c6817d082a07e424d856f094e25622a4c999131208dc03980bb13720d845e1452f811e152212fc2ad178e2524029899909ee13d4097812b174a009401380df026224bc49e806f016200d404085350a6618042ff853b0afa15b42978209014e08d4127833b04be26e44d984ad06c226d404a83d902d226da297c92f00de26644c4823703f205f40bd897b12e207344d342ad89fa13ec27a807b00ee08bc31b412d81e21e4c4ab84cf134e075c27d840d178e134426381d1058613d4156812d0eb6202c134881508821fea096c12d04ae09dc0a282cc855b13d426781d709f610340e884c70ece21cc1348883086610b443d414585c62ddc2ca412d89ea1d84134826105be269c27a884d099e131c27d81d103ae103441e8433085a2112078c0f112e604b2078c12d028a255c4d38bc704ae134426384f503a20b0c3f28821041615245e382e3129226244bd85a3047a0ab45c080f0825b05143c98545133213d4096882083f72e0c144412d934e096c12c820b0a922f1c27a865f0cba25244c486ad041a083c4bd8971125e05f40ed812d03f6245c49e857110fa04642f9852f00c115163c9895684f70dfc25d41458f26153413d85950c0e16840a28999134e075c4b882e30a8905162a68957178e25241058549131207b413d85950c0e1604106820f125e04b449e80d5028a158e13982888a9b09ec2ca86070b02082c15582770ac615342a4898903da03c44bd89a70d5b07340e88971041a2662078c2ab0a9a082c2a4898900e6269c078820d0422266449781dd122e03145e3894900f213dc27a812f174a006c013896302c226941a980a9067609242b4c9b306c226e22a4c07909ea1522078c9a700f2082c27a89710512076c0eb8917133203c4497820f1312060c10340f1816e21f45e38949025a24f406a8119021e1ab407845638556255c2a6c78f05c11526103802516d9151626784fb09ea10343f782c50f52065c439427b859a0b3c13d827704e607b40a2c5630f26082c4ab8917178e252447d892f0182265c0968145127a258c08b8bc7129203044cb814512c60584096893d00a6042c2a4854d0bfe178c2a2856901e22e9c01d897b039e25c247dc211041e25c40ec89988ac713dc3c9895700f22f1c4a488fb12c604bc5d280df125e24f405681190ac523ee5e38949016a046c2b1c87d00a20184295852d0bfe18042b18547174e25ec078892f0422083c4b881cb133103c603c84f7025a24f40788131025504b603c84f7025921f603c84f7005a00bc497893d025b037c0a4812c8f270b7c3c7c255048e024a3afc2770599030e06189ac8d5b151c300852c8b5b24844874583897a12822bfc42d0949154e1b680a88a47164c049451d8182265a28dc0df16d9145e1398522849b01ec12684f5041205dc4a742b9812a08763888ba6829b17cc2b341438be614ba087c0550b0502ae02980951776) (ReplayFast.packedGroup 6 0x18c43e810f0a5a180429a809302c2258c5d28083125d024e01889990006097c4ab84f700f204bc06f893d0232018c087852b0bfe14e411c807500a202541a9835f07a226da033c0510a7214f42ff85f30b82152c033894b0126272a033c31d0951018e05a80b7179e1fba018c00301e2014427b84f50062255c12f81f700f204bc43e802701be24f408c806300e608fc22489b3067626c41a9836906de02e44da89b7063a05a42a240638016090c4c44031800613f427b8249006202e44ab89b500f224dc097801b01be019c001825f12ae13dc03c812f01be24f408c887d00a20d4c1b88373136626dc4d882ef00c5019e03380a88173000c05a80ad0172259c4998ba512b5024e1d08821127d019e06280cf02b9018e18e83a100c60c3c019cb450a5500c61b685408017000c27b84f512ae262403c8bd5025d000e001852312e6000e00180b7133200c401980030172002c4da84f7099e131c27a8067048a08d40fb89b313621124213841911b1019e0188033000602b405c800b136a24bc0fb8341136611244bd81f709ee133c26384f5086226c421088d88063000c05b8999000602b410d400b80160db42a08003016e2662005c003017226d2001c00b0006024c2c980039362019c001836307a626da001c00b0006024c2c980039362094410e8003049a01c40288031001605dc2ca87e5012a14ec30085b90a7217fc2998033136a07dc19889b30682031c497425186f205da10ec003049a01c400581770b2a1f9427a8253136a0db42528415101626c20bbc9b1000609340388051043a1e4c04a853d0be6159c0bb897b0efe07da0bbc4c7043a133c218879300060934018803300e2014427b84f512f626240fb807b084223643b388dd02ee11f4103820b12510876001824d043a26c2126c15f06ee1a5210ec21d001614c40388051012a25ec29e85f30ace01441c0421d80ce15244c44067800626d2018c00b0576024c15d847911f5000e00584f909f60dd4001835306ae1ea425e835706b6270c27a83530936133c263842c8007002c00180930061000e0018375006209541708067056e26a2033c00b133a220c12a82e1055601c4028837312fa270411c8167049a025410e898c806326c4001c375001600cc27b84cf098e13e427d84f5000612ec01882510eaa10c41b2852112ee108449288d8806300c427b8067000612b42ca884500160dac4cc44ad86ea002c27c84fb000612ec01984cf098e10c40fb899906cb12b4290400380620dd400584f909f613d42c1800b06ea00c400284f70006019e1e88694800b13e427d84f50bc1000e018831d001601c402884f506ca14c404a85390a7a17fc2f9852b0b62159c4bd8003174e0194033841505560014252830f0146042408a894886cb0aec1b2823912f50d96018807100a213d404a8989107a093c38883648577002c4cc403186ea002c01984f709f213ec27a80310b2a0aec12884bb13321ddc34a81f713120dbc25689b30892237a3bbc00b0062165415d8251133221141b5c31d00e2014404a85390bfe170425481f6857700c4053837306d61a5415d894c86d7029c16f8371014e0c74005807100a213d41b5803106f316544c44031863a0dd40058033099e131c27c84fb006212ec218877703ee148425683791331148627b84f511c6237c24088da86f301444bb8379084214823bbc793109a1d52018c0a706e600c416f86948063029c16f803086f3029c17082ab01422f444bb4031814e028418e800b00e2014427a8379131208240c1897b133225c411c80308d2f12f424e437986e2029c18e800b00e2014427a836b8a62025429c83650bfe10542e0849d094e0de2005c36b0016091416f433185de0cc234ac167136d0dae4d381d100150d9629e85f30b6221cc4d9400b92e6002a0dec1bd0129098e11e8ba6801700cc1b289b501a2002c1a9826280170d944da80d10066002c4db836b04c5002e1b289b501a200cc0b3800b04c715044d881f712f613dc26784c709ea108421886950d2e236441988dd015211f412188db1312098c0f887768a8313d4124854080170d944da897b00e201441b4836d136626c43c981f705de108404a853d0be616c4005436586ca25ec40a84f707a200cc038837306de26c40fb89b308420bbc4808872922316bc487c6010b710d961a9835706b60d944e14815902a26c2485c0cf02e9000e02880950a7217fc295806500061d9a40ac03300e2014427b84cf098e13d41ab831d12160d943c98431136e25ec0fb81671029242e18e8357006601c402884f7099e131c27a89b712f6059c48581f70f2610c440ac421012a237446c853908fa2052485c357006601c41b889b305de240420f8872920316bc30085b9065d086e497821b131123ee2c981f6910713e427d84f50b0709542c14377936a0f644b1403389ee00cc1bb83d085770aec170487b89ee13d4425c07d06750dde019836f014e0ebc1bb48479096211a426c23b048225da3d4c4f909f613d41ba835b1386178612985828aff0dfc25e44a9895a0de21c0c41f09510d9626784c709ea09242bf403380660eb447d89c10f5221344db83650bc225321b2c9cd070208fc1b2807100a205f42108766909b02b405c884c8f530eb44c98969136d086e121821a870309444c140c7841e031a174c2ab05c1))) (q (q (ReplayFast.packedGroup 6 0x1f403b837f069913b62768b688d671a6c2a4c07d00f21522300c2d30c011a5e238822e8d2b0ee42cd403386ba00ca300c1a7046106460c886008c6f138431b419183222a3409c8a6e8cb72d9430546018c022ae2303c607056518de15984f30c0f149c2fe46038042025222fc45f0c151806543813b14d50646099813514c9063e0c7819109b117fe27185088bf7060c100404180822d5a2f9c443087e22aa2f8c439087a10d445145ef87d2102215ac57516750abe15784c1056917ae239840a8bd30d4c29645e789de13622f2c09d013612822f1c27d05aa0a8a2f0cb630b4917760f8847d160d1766047815c8bab069c15045d388fa1422228c3e508a116562ca86b28ba3119428245cf88da12f22e6c3bd0511167e26a84108b2b16542fb82210b3d17261c4839a8b3f167c32d45c78a1e14122e0c271056516fe13e82a48b730ce412f45b1860210422d6c25f01be04a22d5c59916c604aa2d4c3c50575113e23e844e8b3f01c403982ce8b3b0ce4128459596f21ada2c1c5830515163e07d839a8b130fd41f9802a8b0713042794579871209422bac54d05c915c60b980a88ad703f4153421784ba085a2b4c27305a1159e03a80730abd15861b084f28abf0fa4228400780aa16cc3cb8bb712aa001c042455b8a060d2a019c2ef063e0c440198064810304ec040455987ee08d22a8c0e10129153e07081288a9711dc1a7453187ee1282071c0e3025112be233853081cb04a43b580e504a106e60dc84af0ac90ffe047815882170ffc08545498712097a259c4b304d9089611285448a8f00fc5ab454588de09b22a0c27d0541037602580dd053a040229fc469056d14f61f8840a898b00b4262440787ce10220fcc46f0a0906760bd81f9080e067229dc4a3094214e61fb82b68a6f123c054453582e2020c498855a8a630fc415b452b87ee10b2262c4c500c1148e13982ca8a430a241eccb810b460b8a060c3d90ab100f601e80c116ad03d607a81a10055147e1a4851987b61412116c46b045508a611685030451145623485048663098c3bd83308287050c03040f3805e03cc030451187860b9227cc5850b01101e2038570898b14b4257c931010512b629b8082806301bc01844a980aa1d9a0dec0550379118e1af8b9a818f05840634461847a1e32001c0030b590196028806480c3014403041b980aa06e20fcc07303f1049603881248623015c188408180de0202189c05706250436029810c865f01d4197408380de020a043c06f010d117e2fd85ee88bb17ec2c7445b8bf6174a210c6030ae9003e2f9800e880f17cc2b043d98bfe1fea19dc5ff06750f0e2d585a8877f16ac2ce43bd8b5616221ddc5d10b8d0ee62f485dc870317a42ea43578c0e0d5a1bdc6070bb10de62cf85e686ef173c2f2436b8bc617321a9c60106a50d96300855e86b717c426243578bd613121aac5c90785003e28c800e86a71454007433b8a22003a131c05504c50cc606c805312450cb627a845c839301740e4420980f60822100c07b0401080e03d8202840b01ec102430f80f62d22103c07b040d0aee27b83ba856f13d4230426589ee0ef212fc4f7077d094627b83b8812301dc048424d89ea117a11fc4f508c508d627a845a825301e4094406b865601aa10ec04316b1086e02e8b3483ef000c48f41bb800624720bbc003123504be0018918822b000c486411180b60452087c0dd0129042e1fe802a81e714b4300854701e503c62f48578812b016c088406b92e6002a031c59f0b7d00562ff85508017269c0058063136601e427b80cf00b207540ed8095019204bc00a806a812b2f1c04a811f04be25ec4b1899912e2058405d8b6d02f208e403a811f01e2034c06f893d0076043c3b381bb065a042a087c41f1361042e007851f0ad5033e0018916818f035408b810a812b014c02a894280c7018c001891703aa269a031c06312ad024e03d8b4a80c7002c27c84fb00e226cc4bd899900c605ac04a81f70ad2024c1ec8377097602fc06780c7134d033e0fb897b099e131c21889b106ca10840918846818f000c48b81db12e205e411c805508361d9a049c093012b0f5c4bd80710d2a26dc1af83b1134e000c48b84cf09f6076c04a80b9135e10442a48971133213f427b84fb131208ac10684070ee902e60218b4e812b2664001891703b625c40bc823900aa13e427d84f5136a02fc3b38415012a093c34b4095933202fc4b88989041a12bc49440638016018c4d94093936e0ec40fb8999099e131c27c84fb097210a4255852080c725ec049806306ea1d82031c99912c602ec0af897b0472015403889b506aa018c29c85ff0b8212bc4da837b063626c2049c96302be01c44cc80bb00aa08e44db835f012a14e42ff85c9076204dc1e1408580aa06ea033c53f0129018e1aa8095017e02f44b040318c6e0212005c003122e07744d3400584ca02a2001c0030f1e0b7c001c00300a213dc27a803112ae266412f8079178e04bc0318025004e034c06f800513660cec4d880a706a60dc41b4836f0016082442281f7136e01cc0b4806701290016001825f12ae13dc03c812f01be24f408c803100c621f40788075012625ec2ca89890fca11240fb80b90a9e05a40b089b712c60dcc1ec800481730d744d8409380ea000c12f895709ee01e409780df127a046449b81310062) (ReplayFast.packedGroup 6 0x5dc28f4011813204c400880910266047405a802f00ba016c027801b043e089c0948acf15822b145668ac3153e0bb43ad80d5037614b2055c05902ee000c0518099148202cc0558a1d017a296c06380af0176276c51d851f04460dfc13640c780b2016c4ff8117018d02f602c805b13fe045c05e413b827606e20ddc07302fa0d4a0dcc0af010502ae02c805b13fe03541ee83d714b62974308868f015628ec221843d088a1a24345868d03ae041e1f780bf88de1032055c05900b627fc0b4835900ba28bc0518239017e083c05540b380b206e452d800300b627fc0bb81bb0212045c0838a1d07be0f5c52e83590166141423b835900ba016451780a301320ae41018239048228ec2598a5e8407080c02e8059145e028c027801d12aa05341318201146d080e0518059003a01cc03a8a3714b2115410142b98146026402c80bf0a8a28ea059c05d00b228bc0518099009e00740ba815105ae276c100806f01660ae451b41bb86520f7c02e8059145e016c4ff8a4102ee028c04c801d0c4606ec282817505aa0b5c0a382c7040228341558331146d0ca60018059143a06e452d80bd817a031a0ddc46f088a187a063c05900b627fc0b080a3009e06ec0b8855d1112031c107c2ab128506ee02c801b026204cc4a541b980b2016c4ff800307ba287408b83d314ba0e8c1ba862300ba186c21e82f90c3a0ca421585b708f218a459f8508801b0c04205800989a60e6a003c41f047202ec00383130012003443e4135928206e4529400392c204d402c80030072294c50e83dd03730c8452d403980b20c5c50d83dd128100c603782390162150a001c961026a016400189471481000e4b38961026a131402c800314a6279c02c81770642296c1ed803113b60d24282894f127100c602c832114b60f6c0bb81630146007405780390062141414d894f12ca04c44908201055628dc11e817d037100c60518059009e007423b8469067e080c52c8a3706be08f4018820f042228ec0eb8a26800704d44b084c502d6259c1e2805d000613fc1f18923083e0e84345868f08561114258868c80071314001813512c2259c0dd850507b6254c1d0868692a7016c02c89fd062a280a4a0c31b12811a1e09a8961098a000c4b381bb0a0a143c4a94003878a029402d8059003e006c27b811510f62db41d080030d0d248e02d8059062e27f20ddc36302c6016420f831713ca0a6c4b281bb02a601cc11e89d9058e02bc491496792c204d402e8059145e0c5c5164961864a25824b2c01b002204024b0c31f026a25844b1c3271659258609a831f00b62ad41ee8ae10236188c30dc43d088a110c30e861f0c36257e236881492470aac0de4135873204d2487c05b00b2058c0b489f0826b257c2628135063e01641b1805d00b6013c4f589dd13c20cf44f482ef083e118c2d7890f065e0ea41d8892313bd257e18d813580b204d41cc8a9b064e279a4adc1f1166d14d623f85fe826b13141cc83dd151e01644f3805b1506046c05a8169078a0cf41a38a67005a04d454480e5026214d209ac11b016a04d24acc0a50146007c43d82df0015255e1d089538d1a1114347495188ee09b24a7c01b00220b4c16b8100929b05f4254457b847a15ea4a5c12914192526238850492730264008893892870b6c52444c5898a01644a4894307a6297418b839914ad250e26289491286252a0ddc0a300b2006c008801d053604041cc82d7040228d2035c0a500b2007c43d806b0375250e02c831b1285252e4a484c500b2296c190839914a5252619284c512920f4c1cc8327063e2cb24a4c31f07322cba4a3c317147d245e2fb8b8116d51316262805913ce245c1938a9a922f13141e98a9c898b0c7c48b4135826a131248bc05913da01641e9891713d525161f7840c92870e644a0c31714a91ac65c0828c8d3b110c30d442f8d62110c180869c885710bc264842a927f2ab408d8adc927b0c9418f8b1c92770c6458f493982a6024249bc327148124d649a8abb027229c249ac13b026629b2496c327125924ce02d8aa302322a3a497c339046924b618d805901460b7c524492b88ee023c1a8492782f221f2492c46f096d2446488832e9247006c3b8492185360b1a48fc91f13a604e4504491f827604cc4e8491d921a290248dc5250255246602c831b1481245e02c831b13cd244e236840a91f7016c02c88fa921b0c741918b1c8a4309c42904531885a14c421748fb91c623ec4f1805b00b2240608b89f891f7016c4718059142d238e471811b023a2a02471ca8b02322a8246fca03022e27aa46ec1191561236e08d8ade91b3016c02c8a051446045c4f648ab85c6228e1e1860e8bb30b5c2ec45918236047454243bb877616422cfc4750366167c150488387de10b243ec239095121ce0b28b70909b0fdc11f4847892e0fdc21342ad81ae04e4092405380a605a4156484586f61602419c05b02260084054482186720d3a40ac3ef0815202e27f83db06a11fee14080f9054d175e16b8477011e08ba29cc07d00f614e22e6c5cd0bad1fbe03b807b08ea06cc11847e5834e0aa23d4c46d0a091e4e0cb85628f1f0adc11f846509451e3624684b88eff06bc20646b788de1ada3bdc3810b0d1dde0d582288ed709c4076828a8ecf01dc03c815a8ec308441068a768eab17dc5c085628e2329cc1078ae88d6f)) (q (ReplayFast.packedGroup 6 0x187e26d861e831b06342b1466787220aea32ec4dd118d196626d84df119918fe3c581970fa518c65ab81de8c5b1f6c22087b288970fa4225462b83ce01040f04629886e23fa1d3c3c7074d188e0b58b94874f0e141d3461f89ca139c401461d9146142230dc37504f1173604e83d080730fe401c44c38716185a22dc5cd0bdd102622d8b63051a0a2407484c308120e6a30ccb390c2f0bec1cd4615834206b4015461188de0d421b5c2e50a9a2cf2033c06706d60f32204c2f9081118365ba8b6f085d06f60de85f387d211322f8cb4309e5179e1f7840e8bc313bc216435388da104a0d8c3ef0bcd02360d88412803311cc00c808d060a0d4a2dbc27109c20ac22dac0010c2d167e07b839a838710b421381c30941165e22287ac8b1f1f5422287ae86a70d4c1a7457d84ba0b8a2b4c4db1709159627781c507de10a22a2c8ab0a1102f61e380bc8a67071c216452988e60c0440a451f8a3e10fc22288a08a3f23bc22188b08a2313bc1fd84d889d301140628090898b0234181835083470fd40d1840c895312a42f744b389020ff45da85fe85cf095c17344b1893a0e72256c26b097912a63bd828c893b165c25e449b8cba12f2231c3ef074713bc1d141fb83f62cea22ac37f07c50b9e0b582e6889f0dfc25b400584d60012217c27105110ff61f5848108950e7e138839e87470714216439f83260a221cec37109490dd6288860e83f709c40fd425584aa12ea11cc23909e50d7e07b802a86b710fc22187b086b310fc221872a86a7212c1b48350869305bc15a4341887e110445943318606163a194c59909b61582187c0010d010bb6000866685d7047c2b442e98ada142a15cc57d09e509e6273850884c703a408f815a84830dfc2878240831b0634291424b86e21282120c269097508e635885f6844f178417342258a1e0f8a10fc569031a158a107c9171675080e227847d037b0ee4306850883770c140da84108373000431f41898356104a0c0c0010c5505fe0c4824b041105e612784a082a3139c5c540f5835a03d20a3c7610e2104ee02a81ba827310d42f9411585a61fba079c24b061d036632c80c780e201cc2b440bd89ca141a05bc4d5085902be1f884670819029e27484df09ca240a052c441087611144754099813222bc23d88b4813311fc23e88a881071bc421c86ea810310cc220843f115901ae45285f1113d013e1c482ba80730fec015403585a6167a018c46907fa0cdc11a401f85ae00762878948802b06040e440118936029c24e400780920242001c07101b20594356400180020c7c00883d307ba016c02c801f022a000400189f1140a243c0188519002a007400389ce802b0d8c02d8059068e02f44fe834113de0bac50080d702660ec4197895d0249001e02d8059003e04540088001006214641ee83d3140a243c4f88003003600d4057831713fa001c10582d7010204a429989ef002a0cf415683b11401001e02c801f00b601744fa8001083e0d8c0518099000e27cc0bc8927095227dc120826d096a281a003c059003e016c02e89f50002107c1b1808303ae27dc003823910fa0e7c1ce81bd04f205fc1ad8527056500c61a289228023016c02c801f0002004418d8a02803f00440018001003e00c408b80388063188c30d801f925a020c000800300ba016406380b70232007c0188a13083e10ba018c05d00b20f74518841f07ae1a2c1d08a62803f046402c8031003e11bc1a28a2107ae255c531403180b204e200fc119082a017409d842d07ee04644ac8505072603a402e8059009e007c5098a21068e0cf41e9837f13a6287c46c806b06ba118c0b48a150b6a00c200fc0a50132007c1ee83d702ea03cc0a3834d0576212a09dc959013213bc5cc813b02ea2df4163413b80b2286209cc3db07be2882063c003022e02de31183010d3902ae2948506810b1594042401d80e201bc03980a300b2006c00e80ab13a2275410082d7025102ae038807500b202f41a08a0e80d701ac051809900b2006c282826d05ae088c094891f0c6211143164083800603a404188fb00b2000402d80ab13f20c741ee88dc815701640418003023203a447d83dd0155020e02c8011010602ae48c8a428107016402d801113f2000430c83a107a62912008c31f000302ac000893d0156000c02d8001155e0464017801b064e2c841a38a7b015a01842968931010604c409c81291595000600180ab00220f7409d80a300ba031c08c815107ae0c9c57b8b11166208e405b816905d200020a8c327164d031e02d80c682870974173413b828604ea0a5c32512c5050e051809908de254209dc13b00b205dc051809900b600740ba83dd07be141416b820103ae0c9c55b8af314fe2c2408c82110c2904ee02c817701e6028c04c822481e702640ba83df0167054428240118156000c00880f3005e29c4056813b095a29c405680e9126602ca09dc131126a006c09440f3864e0c94571834715c1031e1938ab68023031c09d80110156000c02d8ab701aa047405a80f282770044001801b026204cc063812915a1031e19380aa817b006c0a58128802300440b080ab0006016c08e80b5005e0c9455a8061068e14b45348931027502ce0178142802302ac001811d016a00bc00881430ab900460558003023a02d400d817102620044094893480230d1c1a0801100b2) (q (ReplayFast.packedGroup 6 0x25404b82c702ea23320a5c0370c4e008404a809f058e052c16d811b95b6046c555414b858e19ac322864d0c4e008404a82e10296053c555816782322a5a0a5c7670cca03a436184e70256246c2c0811b0b0a1702081c31f0295018e04b813102de03b40ba8a8c806f00dc081808500c612bc050809f0d761ad431d81078cca07c4252809f00f61b0c16f82c88207041c01b8063016209a431d86b5095e1aec03d81cb03b2040c0a3c1f10cc9041e01b8063016211b4180841281631ad435f843b0d05018e0318463006d018e01b84af0142027c03180b1028e07640e98107094210aa0a3c3ef013e0b6c49a809f012e09b408381d71479040e51b841f145102c6170803700c6040c25780a1013e12940b3865c80c70b8401b84af00fa01dc03d8079028e1aec30186651492282c51989d7149628e44fd81f303e207d4058806282cf00dc257817d0d56107c1614147895e1aec04f807b004619ac042863b028e07240e781070d7e097433281f115f1051e042863b095e1aec326807b03361ad421586030cca11e413b81f10d861a4c5808aa707421a1a042c07700f61dda01bc09f004600dc0b380850d6a07240a382e1033701dc03d878703b60c4a0a3c08502071ad404f80230392077416d8786810b008404a86270c9a01f403b841505c2051c12b81d903a6077458a866b0cca17e45898aab14f22bd457582ef020602120a3c6a905c20c4435f84150c9a01f403b807b00f2051c10582290cca064c0ed81cf034e09dc58a86450512161c5898ac915fa2bd41c083af033617bc230414780ee01ec31d866b04ba2be458581db028d0b8604f82e0862301ec455864d00ee1b0c18881d3039e0c4e114887d0c750c4627386bb07d210ac23c866504f209dc30482210bb617b43af844b075e0e0c480869a816f133405b41678d521adc35f84330d6a13bc0e28166859312045834037806e1ad401b8949083a106420b86c30cca028404f807d00f601e416f8a331496282c52885ff0592129430482ad0bda134c1d985b90d350b0e04f802303920b8451542ad8142027c03e807b0f1d05f604f80a100f6111c252817d14661124528417d80fa292a0b3c0a1013e14c201bc03702fa059c4a4807d00f21a6c34983a114c20ebc5084037806e027c03e807904be132c269842d038a0b820b3c1670a9205f20cdc2ef06ba0c5c488831082fb02841e8416782ce00840894167882a252403e807700f227bc4e78a0514020ec41b1816705de0cbc2dd85bd0f2e155c18882ad062e27741cc89fc806f028404f8097006e13bc0e285e109aa20cc1614037947a10544a482c700fa292c177835d00f628cc03b89d70c9a0a1c301862713f6042418985af0b660d945db857b145607340e88a25028e00dc0bd819a810b08f40be8037010925265248947813e0b7a4a1c4370d051976257807b146e01f452c8a5f08921aea00bc1c504d211c40f1803d046608a428084bd0972033432e801716ad002618080090b610e3e013838f025304a412f44af80f601f4257422b85a6069c115461d8c3a0b9248fc91f05c925060648040927b08843af49398daa065c37f493789de0b0a168c27303e20b421dac46b07ee0cb2179c2f3076a212a49ac1ab08ea1032499c4f70a0924c63ea82f1001522ae1fb88aa925b11cc2094541858a15023c3cb13083e2bd232dc24f041117e60a28b368adf1aa431d81970c8907fe24c81ff0659038607081128277119c49640858276021222fc45f0a1513e61fb842882cb139c27c408789ce196c5ba406385de0d7402b807502ca150c2fc80630f0e24c4197856f0242021a22cc0d702be04920bcc45902f124b61f8832c923f247c2d14923836e078a490c4df170d236e55988db1489247e110891984e60b32337c11f0ebd17a621a866e8583017402d84d509920b021abc27306ad01962f48064922f09dc15848d9831e082206ac11701a922ae23288aa8a97023c2a541bb88ee06ea2d8c4730b6120862348820919f11d4467487382be21ca06ac16101a9089e113812a8bab0b4c2ea477f85a62d1a24ec2d30a09126e0768b84873b126c25b41a387de1dfa046c46d011a0b540d7840d09aa15aa051c30108da143c1bf849d096e257c205834b07e20e72046c08d08da068c18088fb0826102c0c984d309aa13241cd80f7121e00ac02d80a305be0afc46c490f80ee01f41a7490180f201f412f42bf857e073416148fb87e62e72046c46d060e0232471c4d509920afa296cba30a59237621284d891b306e4187800103f61922467c3f5034a103232ec48d092a0822053c0a70cb908560f88214919b238c50b890113c52116422844c918f0c3446748ad841a0b8a455c48d065922a61068522914303cc215489f8a02057243ec14715f229d41098ae4821b01f4086487b8a0212e240ac4cb0859199e0938666840b090c10248038486092419647ef8486080228dc183040d05660ac851b02b90436178802a81ab035408647118e221d4a3eac87b00151dee08982c08a4b149414444f9885e13e42e0460789b6181c5bc476183e206323adc4ef050a13621bdc37b08991c463d081f10fad1ac618d89368d3b09fc140802a850b0a0c142802a8be3136c2f840ab89b602aa347c25303911a36285856d059d1a2e3fd82a704fe00aa344c08f06991a1e165856d0a19) (ReplayFast.packedGroup 6 0xc3c02c82f900b60dac0c085b502de02b415a864880b706e402d830f0a8203a4000866d1242194202dc30f05da05ac02d436b81fa0b54160c39b09ae0a8a056c2c10002017417285a506c2178427984dd0ce90166176805902d60c3c02dc00106d619b202cc5410b6a0e6402d80590159150602d8059119a16d2296c471093903d610384d30b390036239800c804f04240b2401b804e006c1b880f50a81147e428844110550d0628f88f10682241222cc7210242215a224c74d0e720f1c398442996720e6a16dc70d05b6214444385570fb5108e5c488f6805f1164296802e8723086c196416782ce28f208ec2d30fc902d61c880e680c32cec5a08278805f00bc05a811d00c1107e22484228833143c1bf84bd069a03140034371858a178a15fc4d707160e3430a82be85c3133426a8428800f0d34003834a83131404281818904d215fa0c4c2d703121cfc170874a83130c04281818885c3110439642df88320b920b8c52f0ebd04ce1b882e081ab09dc59d82b50c6e17dc2fe811702c6035411083c311121d7c171855d026602ec0b84255835609a41a984b9119e02bc2e78347083d091e16f824704a9163e37c858b87821b121dac1eb0769156624c85588b07067c0d4802a8ae71cfc220874a8adf0b942d185a517020d842c1456d81da155a2b5c72f08861d0216dc2db0e190d6e1ad862c8aaf05bc48d455386720d322a6c3291231151e0c985168a7b04cc1724537823e16a21acc3590e79063e26a84cd09a2135c0c7817f0cb610a21d2c385078e0e92288c44311c90e3e19a838e898f134c40a408181a202020ffc3fb03fd05e61b8817888b304cc22c446788ce14f21d3c4f5098e133c216801082b313f40ac428389ca0e9a053c4db014d06161418510802b00540f3404b80960612298c3b716b913e648e8b2089c703ec07b8038896b0b942a68b78896711c45a6435f88e60c0447d891309a60fd41cd833106bd129622e82b08307060c32d449f84ee13b224dc4e505c6228c285444b8fae112c2c7449187de16c223fc16f05c9112e3d787d70896023422187c884a7094c0f3444b88961154287837f08de242c25e447b82de0daa22ac50f08a9112e1bf850f08de12dc3eb83c508f202ac3ec4449889223fc2408904889311f423f88fc8847240c484847b120d046e08d8a3c883f196c114441d856e08d412784a28833162c15841b788ce06da20bc2770bd9104e0fa84d30b710ece08f891e875f1d545bc43a1888210fc45d437b813605d21b7c44d0d2a0b2a0d9c2d303661a2a052c50f06dd01ae34e87d509b100c603580a50062110c21e88e88063029401888f4840f11a4497403188060294314402980520804103824f00610dd623785c686df13d42e84365892214da1b1c40f0826135428182a686bb0c0c1cd422782de03b4113432f85ae055a189c1c508550c4613484710afd0bce26d84df117d0bbe16981a70a810b86178884a85b71d2c07687da828f08f40a342c9865612ca161c27109350afe16a856a84d702ec494421584ee042430341f5867214fa0f9c16f04ba2b5c56c844915a507be30c802a83b311dc34441d388ea06ac4a241398176074a040c249096a09b2035c06b0272020445b41d78022128c1b882b683a708ec4aa41b787e210420a7c0d1029d05f621188dc829f09242a9414b86de0bca0a3c0731299041e2d5891881bb09ac25e80cd03d1036e23882690455005600a81e881632cec40740ad927e28fa042c48d09f101b6066854680cb05bc30d4063832e1d82001c6b7000619842228654806711cc019405f96762d9c59b403780ee01ec30040338602243a016c0030d6e00b4019867f087a14a435740338d6e00b400186a3088619fa016c003087e111421c86710a5219da011c2d501fa1d9a009c37516e9000e00186b70161000e20a8013006e017c03b807b0cca008c001842b00a2018c31d82e100661aec0f8802d14e900ce03e807b109900b601680ad00fa01ec58180331601018e03b807b034e17540e8822880a3133426a8426800700dc02f8013004601dc03d800305a6069c0be40038c0619343328051013e025c03e807700f601e431d82e10cd6018c35f826d04ba2b1c57c8b0d14ee2c3c55481ef03da0d7417780ad005a000a031c47900f622ac35d86c303e22cdc2b6827880471994162827d038a175421585e103ce079431d847907ca0fdc12b81930d7608540f8837b0ae5004e335814b006e191402f807700f6051c0098269029e021411482d70d52008c4a186b4804718d404f84ef038a02dc0f382df057e037403186268027051c0a5864500f618ec00984ef038a22ac44186bb0ade1d8433240138c761ad408380370c76051c322807d002601ec01186a90ade06dc21b83e703a61aec23286c3049a11e433284e300a2027c03e807700da01ec03c827305be17fc5728a7315de2afc578860903de02b401682ef0bda036c03241d38c7601f403d80790cca07c455e8ae7075e1aca083c6b5095e1aec050809f020d051e0a5803700be028404f809700f61afc0e9863b04da09740eb86b508661aa425786bb093e11ec0a38afa83af004c01184ef038a220c49141d38d7e074c35484410d05074e23a81ab128a02c20cdc517026e14920bec4770461053e03b807b0d2d052e01b805f0c4e052c00980210202))))) (q (q (q (ReplayFast.packedGroup 6 0x224445c848116f202ac2fb83c5078e176c44c857906560ff2025c1390cb20e1c1b18017075e1d0c006c473001a24b407b804a875f03b411c819312590e1e1b181390e0610f4377436388c6005a1adc02d081e0d8c1f983f5038d0c4e1f784ef005a10342f384fb060e0bfc299831286230b542e3425586e605d41f1404b91f600b420584d3099e13240254139802e143c2368255002e0234231837d015e02940d782d88037143c18840178036005c09c838706b50e865bc85fd078617dc11083af11520b8a1c3c2b9070d04e600b83a106e210d42ca8443115e19cc42d888f0dd61eb409c88268743005c00d8443086a143c112825710b61ca405383a10dd50ae65bc85f5167e136c28781b9044a0dfc23c82570a0e188c15c43a182de0ae21c3c871087a21621bec50f037211bc1bf84b108310d6e4538359887a23b21abc3890b590c4e18785ae857b140c43d41c781fe10a20dcc50f08de113a085c50f0449005e00b816d02160d5a0b6c1c509de05b200bc017021606e200bc1c5002e15740e3856b01da0a0e0b7856e802f006c287801709260df44924017803600b41898479092a0cfc00b82830155005e00b82bc84fb0f441f14017967a17dc2ed8b8100360c4c23c84ef038a021413e8443116a20b42f9856303e2064c00b876e84fb2cf42fb85db17020c4c23c84ef038a021447988430ac6064c00b87850bc207c41f2416d84fa0b140b643578f6a110c3e742bd918a110c44a41c78e02110c37941b990c2110c43c416d857a2e4c4b9862a803700c40e3843f0886224400d81c7087e110c42e847b0ddd006e0e3801b087e110c448401b838e10fc1ac81c700360d6c0e3843f08860e8433e867910ba1bbc0dc8139896a05b459e85fd078617d459f85f71702137c5c3856317120b8c1ab80ef01d606541e4850902720e1c00743578ac610141ab442382de15d20e3c1c70dfa21d4211873d08f62302214c0f900550f661ec8562884700c40e3801b0f9607144608b3d0bea2cfc21188d3098e10a2211cb3f11ee0f1c211442991ee20fc21185370a99071e22283a102ae2162093c1c70bc102d609380b4803713bc16a827d005a006c16281c50ef5012e025839a865f03dc000415796f217f41e185f109560b8a085c557062502b60c980ac804f04dc45d80270e5a0cbc4154027821604dc45d88a50ffe0b740ab87b30a1e1bc416389a7096610a4013889282af04dc45d882b02ae1cb4197c3c1065e226a0abc13702ad0896237857e826f089408585cf026e173c5bc85f70bea088422682e90ebe0ac422c4137905a21843978b3b056a17dc11081370ebd173e40087170fd212d40b786d6889b206c38e83490db50afe01182be844b08942e7810b089a0ac4370821510a9173e0858225089a0ac440d444d905a1bcc13b863702122252158c2b50c0a05ac141422582161fdc16e8225058e269c00f844c844b1fa4325880101fa0afc1cd8605096a173c1e2816b0af20cf41124283878a1152085c10b11761ffc41582830e5a0f04158889a88bf07c40de4385821209dc22f84ec865f1ffc158c85f077605bc37842838216217c41587ff04ee229445b88bb09ce0a0c3d982b111360eec174816b0b0216842b1828b05c610a407484ab065e174428442b18f6620ac3ff82771126139c1e383850561174608f893d0c110ba659f851305d22dd222fc58d010e0884174c3c50ba10a0e085815790be03f416a882b0ffe22ec273828307120e6c1dd816b02ba055c1a1811f0af21d7c1e282e88777004c0b883b5878a047c0274283905622ec44d87ff0de2224c14183bb093d042e0dc83a102160ed421f845e8ba319bc027445f8dde085444843b58dd2085444642b188be10143064151876a148a0a3c27709b6018459d82b50bee17d42fe815102c608842c283c306ce2cdc15882e30176051a085c10b0fed0e8645383a1117102a624b84990151173e40087ff0fea1fcc1e3860483f30b640fc444d8f361d5c3f085cf032e1d521f2c3e50899173e3ff8b3d0fe5039e073835d0055099e1308267015101ae26b84d50c2e0d7403545bd813a05d22ddc77102b516d617d802a85cf1764173805a885310a43d9418185ae0602065c1e5019607822d9c1e503c2010c065c0cb16ad06e60dc882a86e303f41b842538492094a1d1c4d3074510a60cb876c80030004214404b8002012a15fc001057d160e000858289c70004271435f80020d7a002c001000906ce00081b28073000401c406b800201aa1b2c00106c9053e000814e83df00040f745af80021d6a2c4c0010b110436000810c8b53000434e428580020a122b8c0010c290cfe000857081530004054402b800200aa187c00116710396072826485db0b8c0f582570bad06e6412843f1051060623b808f0461042e3fe843f0ffd0176000810a80b311ac282400180b2000417685b503720b14324868100ba0d240c04251867e094202ec1b9061e000402e86750372016400082c50c921a0459d85f5167e19ec29a868489bb135c1cd430f85aa25641ba41b980ba000433a81b9061e03a4000868109ba13cc2fb8b810ca2158c0c98009000217a2187c00100ba19d434084dd09e617dc5c081b90256194202ec30f00021a1402e855d8856155e23c85f08a8322b459b40ad84ae016e16b808f08ee08ca02cc2ed0002) (ReplayFast.packedGroup 6 0x251416982dd05aa01f40e4806d03bf0d741cd41c983ee00dc088811b87ba046a068c0d1035e02ba068c0230a0614e416e82d3004e03441ae839b0392077c19e840e83cb110c22083f483bf0fdc2ac85fb056d072601180d10a0614e41a940d18046140c27e82d505a60a5c14f80ff039207fc0e0839901a201b40ef41c987ee14e418781c9065a03cc10087ef013618c20e4c17d0195071e42081f10f050586595831b165101b628e806d06a10346274826d01a20d420abc161018104be036835a823b2bfc576821114f9012e025868f03c1045638586df0dfe1c3c22f86c881b70c84582407b894201ec16e86bb0c76199436185dd0d7d00d626b838c805300a42024023806a008c1b58034813b026c04e84a280970924136401584a6128c02580148187139c28484a50c15026645788bb086a229a04bc42b0102079a03cca4f16520c74595407783d209140f2406b88d214fc127823480d31c2c36f870d0d921774387403781860ec201ac035074a033401e809702ae01a415082a3034200dc0e34069806a0e9404e8b97099a025c0358035074a033401e809700d216a40ab8037813a0e641c7880b04f900d601a807708ee00da03bc03505ba025c0ba80790732026401a82dd012e05d403c8399013e01f403b807b004e04bc08a826d07ca011c35d80db0c4e19ac31d863503e61afa008c011008e107c58d40c3888a110c37e4035818617542688035004e04741ef877e823b047408785d504fe071c16e81c9008e046c36283c1071e1be20e4c11d07321754268846b0a320452061c0c3073e0b02061c2dd07320f242de837b07ba030c1ef831907fa1ea40d785e716a60a840e481de87fb07dc01343c987320b741e4850f025e033c3d4412f825e009a1e4c0a7021e0e6407c8027089a15c41fe811507a60e3c02383c887fb03e4226857107320e5407f805d07f91136013839901fe0a842d4844d071e011c087811507a60f22226c0ff081501e6301807700f223340c88612881716a4014840a885322ac24688a0881f2c4c18d8b16881b13d428a440b89aa10142d441d78402075a202c3370a7d0ff619b82f687eb0f04470416782ce2aaa1f9c78308821e52191c51f10810c6627d893106a1072613f81c8862b1cfc1e088d483ef07dc18a831906462c9a0fbcb25148e0c745914157928207da011c02301fa055a097c37506fe04ba1f7c83f11ee1bf4406821511810c56524831514990f96234834e87930ec41d388da87631c3422086fe855304dc37841d783ae0cb2127c24f04010936196824d00fa01720fbc709055104be0fb812f062a05da1d3c3a708820ebe46188d5078e23e21d3c8cb11c20f1c48443a580822d5c07f82a8822b13e408a893b14850e7e1cc815785f6055a1c6c4d505ed04564868315147d00d608a8034815700cc18080aa8487016c0c0824311b10e1e48c853d02550c1e0048301119e06d400042ff876e1e220abc157054503ee07d80f70b11091612281c8857f0afc3b242b9827a050a119c471034e09a416982330a1e171c16e800b0572245208ac2ff060e0e6408a415789ae055a1b1c4f70a290b0e27283a483670dfc3084115822a06ca130c4e1058508c628c8350841308cc118826104110d7e27f822a86bb135c1c6838b0ae20a921a9c2a5044b135c30b815784fe071c1ae85a8826b132c26981c281b70db4250402f95922c5451e8b1915b62a5c1d8802e8157134c2cf85888107203c21a8812808f020c0558031008e029e0d783011259020e00b8083070e0892041c0470156020c1d3843d0886005c04681568107005c169847101b6069c134821b026a08ca023c047002e009c006804701560d4c1b180a703621384161808286a70894016835f0272011e0558443087a0d4c05387c7011a10f422180470f8d0d4e21e8445088602ac1a988e9073e0036180800c873f0d4c0558445087a1d0c00b881109c20b0c3814353815608941a9843d0886005c046880909c213cc2fb8b81087a110c00b880904d20e7c02d4353844a00b41af843d088602ac00b815782ae2022112c01b074d011e287846d06fe0c041128351008e0d4a1d3c0ab06f90e1e046813686c71ca421c872a8363005c3fc84390ff9055e21e844301561df44738157107502ae29480ab0273005c09b40ab8156074c05581b1088a110c00b88ef10ea203434f86a1041604e447b435b8b9a0f8a055c5290362110c2228017101a138427985f7044202aa0d8c01b03610ae629680db107a002a09ac03d03c5040e081813484d71ac4521831f164106c62948443002e0ae413581b085731fac15c880e8627136c284426f8972072e0e5842a8273018409c860484d7018411cc479037106c647987851086055e0f8805e8273121459d85fd078601841b382b505c6058c13540ab888a110c00b8341101a1e044ad883e8107020c377404b813a09b200bc04b0272005c05580a70aca11e40d884450f6a055c3d141b18be21f72055c2c5035e16fc1cc8098814f029c21c8596814f1ec421e87d0813306bc1ad404b802e0c0402584450872005c23381b1111e029c457809901560f1c44b85c901d22e1c41341b1802e012c2228139038a15941d18313074e06c41cd819304de03a42b4823909be2252025c01700960cae18084668097012c1808016809704e4025843d1162)) (q (ReplayFast.packedGroup 6 0x166411085f908ba168c12d82b302ae0b92024c001008200fc16e80110096029414d804880971b6427382390229012636f86d90d8a0f0437c84290e0a0eec37a8027027a0c3454c40418022143c02384f50a5a0044023846509ea0c4401f84290082020c0218049069210d43a3404986921d02021c701086a1c1a020c011008e10a402080430886009a021c809087a009a020c011056200fe0088233002200fc27a84650622010201fc03f10ee1da43f8882304ee004444283e903e208e41b74041807e1c9c411888b0fe21b9c1e0886d070a219a01fc011007e21e41198047085210d4440403f808e13d4008850f0efe00440238429007e1fac21a87ec807f004402384f508ca0c44214803f008208544328043086a1c92021c011008e10a401f804106521d7c08f8b3703d60854090841310c5010637184350dc900fe40e8435103d00be13b84e712b607c42cc859b077e17e40de845d0772183c12d8259090613b4159855f16ea04141d58066805b15842cc402583d6047c2094011814e00c40008011007a07740ed81d5004a0b54016804701fa05740ad82a705ba009c0b984d709a20a040c7877116ae08a4021804d06820c8c1f981f101b60472016c2d5007a03f40ae82a70ece05cc05482e0804b000400881db03aa0094023803f05ba00b401e802f054e0b842f280e302ea06442b9402f800200440ed81d5004a0104021802e8083000400881db007e07540128503007a0d3c1a88369026a0e6a01fc0010022076c0ea8025007e00be0178b56804b009402084cd0a55010601e82a70a061404020804301722d5c06483e30aa61732020c3f7102a0e6a012c03d05360e6427a804a8023004416a8025034e014415384d709a213341218025034e004416a8051054e13343b3884704ce016a012c02500220b5400080510ece010402382dd004e033c0248077034206b40e682910ece07bc08880b5012210ac1b983d08083000400882d500a21d9c01283f7008206840e6842b0932125c19f815d068601aa020c01105aa01440128041054d014607e801080930d1c1a283e102b90106140827f09aa0b543b3806b06720122012c2bf002301040288011067a01f401683d30af20092028c07d002200b416e80688083000403e8011005a01040d382d302060e6415384cd09aa063c05b8051038607442f2835f04a90106008807d000200b4032839905ba01b40e6851b085600dc2f2811102ea0102036c06500fa0044016839905ba01ec036850100ef0894153406d86820c8c1f981f100da05fc5828327146501b60f1842b0bca095432f406580fa0044081802d855222dc396885f11761ffc459847d00c9004627a8011005a0b4c2358518805b00441fb84f500fa000404a802d09ae0a0414780510a32114c0948024805b02040088001005a0e4c1ed806d05321032036c2a70a06025c036402d87ee13d414e829301fe03e41cb807709b1004604083f709ea01f40008011034e0b4c235849d0ff60b740138399054e0e4c1ea84cd084e10b403c81d1074e08ac0bc8128802302041cc8011005a0892008c081000201f41fb809507320e4c16e85730022073421584990bf607d4012c57303ca0c52008c3f7054e140c280809703c610ac008880316a6125c06283e3032217341db853b02f21fbc0128128812f0fdc27a80f302fa0cb204ac2a90e5a217c45d87ff02de186c1e08479040e226a048c3a702c1020616e8069004d01f6013844508860fba03bc07700db01b40f1407787ee07040798425021a08fa036c0810855013628c83d304a1012e234823080930b5420580490b7501061a0832307e607c454a8ad5022e2a9a011c205057900060268001009601b418184c30082008c16982d509fa140428186b706fe13c41ae85a909b20a940c38401096e115c20c406d835e02fc26a82a480d301a4523831f164501a619283171491012e011829f0002010427e85010a0603fc27880dd01962d5c03b83950315010601185010002140c026804100960b4c28082d509fa140c03481af052a09bc013839302fa025c135406980fa1062026c0230002013401681de809b140416982d50a060a7c07f80dd012206ca025c043017212b45ab404180460a7c02680f90b66070401685b48053011c3cc8047120e214c4ad88188023200c1364001802206bc0008030802b00a4015401180020b7400a8011000201041cc82a48083008c169850309aa09fc0eb809b1006012c1c881e0802b000401182d30a06072407f80f9002a01ec01885890821005601181c901f203fc00082d30a06032c10d824d013a2d5c00a40018046140c00081a3004d000603680d1000201040e7802f8bca10aa000c0230a020b5406882d300f601b414f81a1035e06b414a835d00020b7403483d307ba00dc08d8551005d01a6011850105aa0344169807b00da0a7c0d081af035a0a541ae80010a36011c16e85030222059c00385e500d1000600082dd067a0bc408880e70a6200dc1f18b5b02cd01ee023809f014201ea036c02301a20b54280806d021e02540218399054a135c140812916b202e41ad8b56812b011c16e8399054a0a0404a81670c4e0892087c39900fb01f41a9406d8046140c4a282d50a0201b40e480ff06ae043c5ab8709025d072626e82a4821f0b74087855b023600da036c0230a06) (q (ReplayFast.packedGroup 6 0x6343b0811f03d6104c38540738d9200040148273016e097438583d9032602bc044407180de1b2400080290d8a027c30780710e1a037c29a86ff0a520022038c6c500de00040148273014602240cd406f80360004014870d00de1b1404f860f0a6a00240e9803680df0004056802880cf019c00b807100de17dc0338b790c9d01c603785f71676019a037c06f044201c40398001059e18f2037c287044201d40528193017e02bc03740bf8442031c03384430ca5029611080c700ce2e0421780170c8d01d6023806680df0364320403386ae00ca033c07500e6019c35e86c10d22139403782030d7101be03786c10d2213941c4807100e6167433183c50d1901be03781090c65019e05186a700ce1ae42b385df077e0412033c06f014a000416c80bf00ce1a6205fc06f078218ca037c6630cd20004321806f0c7201c403980c70202087c11080e90326168c173406f8cd201c403a806f00e600043218663018e087c2cd8193032e03c41dc86a7042e1af405780bf08a21ae2084c3c10d3104160008663018e190a080c5ab018d039e237827a8117039c3d9402f805e022a01bc037020101f61c4807d0b91016616b805882071b7c08186dd08860402081c0050dbd004e5b18013085d040608086ed02060cac0724103812e1bc2080c447008e1bc207fc4e10b8103f61fd8126806700cc18340c981921f6a07dc2db0e9503e6210813b03d62cca079c0130a41039e07280f301cd03d642f825d0ed903ce00b80a3117620ac079800d0e5903ce05380f30256160459f85290a6a0022079c0ed0de1039e07280e70146029a073c0e5094e1ffc29481b081cb04e445240e38442054206fc0df032e097410c80e302820a32071cb810b4604fc0a140df832e15dc0788b630b4e0ae414640dd82222aaa06dc82f0dbe04243f340298daa00a400286ce808b20841c485c9008a16e2014c047087e10d436980290da1034608b89fe819f0f0439640cd80021eca065c00105b1026e224809a81930324065400586020012065c6d30f721c5423d87aa8193005c00680690f95011602280df02920402036c1f100d900a601486cb115607ac02f86cc818b1cc4186872c813b0f1c434409385ae023c04e81808047024c01140b783e211f4165836f077e12fc30785d2813b056c0f582ea80db0fa40de84c106dd016e02d824900d9016e02d81830bad004e0c9801280fb0d0c12f4079816e031407b807d07e206ec257809d00f200aa03ec2fd00f9031605b84af060d02de04782d708ea233c0d582088013002442440ad815a03a409585811702144c2d182ed0a4502b604782d70bb2056c0b583b2801302dc43f82870012095c056818d03d603142eb878b04ba042c47f40ad80120a1c43f80c9015a1e2c31f825d11d6023447f40ad815a0022064c28701890026143887f05c60f642d18b81044204ac29180e903d6064c06281810c7e002447540c590fe1f4c3a2856d0e0902e604780b90b462e04110812b04c6246205cc2e505c605ac12b83ff00b6047c2a340b780021f4a05ac0b5063e0c6c51040b595c60c9c50e40a9808e107a053c8b7002e04dc02380af03261ff427084f30bee2e0421780a680330c140db8018814f00043d840a183e22114095409f87860ef41df8386813b06d40d2802a81371cc43a6849b0e4d0266271839a812f005c0344095832e101a048c001058d022e5488a2102322a92044c9390d91021e4b48973045d02162778b8e800f11cc1f8800681070fc41034081879e0ccc072407d866e152a020c041120501ee23c850c80b313d402c407983fa060203bc19f03520cbc2c1406b80d62d5a036c14f04960762035c0cd011101a62218403026d019e35b837f0a1e11a419c8363069a022c1118365097501962878051091a072a008c011115501762fb85fd170208841e1838680a311943c6404d8132110c1ac404b89ee15241c485ae8093134c07d839a806308f40ce40078672081c20e809d06da001a010c50f1265004e0578046802307ac02f400588ce011a000c00102da00141b88000800b0004002803105de0df2002c00105de0b1400280f901fe004c0d08010800b000416285bf034206b45bd850105de00c4237801300420dfc25b848f000a042a020c8c7117500c60538030807f071c478402f8b22237a014c4ef038a0212009c013002b017400a4013928e0ab408988e2802306fc0654001814e00441198041007e004416e8001002623e4017870f0e9a05bc024852f00510126387874d1032214c0088429120613ac1f3816f05ca05c42d1811f0242105c47283830b71004e00082dd0022004c017c46f0a1e0c44067837f03ba12f2009c049007e010400880130e3605bc30f82390c39004e024803f0002010400882dd0026012c02687490c5e18cc389802f0e7d01360b782e502e21694090845d093e0eec45e404b8e3e05bc11c861a8027012c0268713014a0a6414d8277002605ac22a83c516ea021c304860f022e08841e185411525004e2738171002618741d683c508f203d439c404d84ee139c0b782e502e2004c30e82df0b461694439812106ce088422e8b37093e0f342e5814d083615ea025c71f02de004c30d83c508f20f0407a8836809300fc02080110dbe1b2431286d90c4209dc273804902620b54052870b022a256c0f884850906) (ReplayFast.packedGroup 6 0x144294055800a213a029c0050ec501460028850809f00143f3404d800a1f7a024c0050ee5011e0028752808b00144834043886e006a01fc667002500f61c48012805f143c073401992320b9408f816b003100a604c84d88047006c23b8045067215e412f839907a60f5c2a7834d007a00ba00bc04f0025003e43b8017001e004c47c884104e6230c1d784e50936142c12b86090c1e2e04110809f0ac60b2c39f819303d600fc106878305ae08b2007c841001e1cfc00b856d0dfd003e47c88c31082139443b80010f9a09cc007850b0c12183c11083c3059a0b940b58028801f00043e6827309ca04c41d486a5078a0f2c0118b8104420a2c14482cb059a035c01d817b023e049415d82650aaa0e0c00785ed07da0ce44784023878a21dc00087cd0b460b940b583b5020e03a42e4804f0af20d0c011403f807e21dc1e0873f015a005a011c841023e057443b82d505ae1f343c1802311ea0974018c1451231008e0ae82d705aa227c47c87830f9a21dc420811f0a2e24641df82210c1e168c1718257041a084c0118051001217fc23c82bc80470af4011859314e900a64208b81025603a408f801980fa055200bc0010f9900464338005802e001403480110fd620744328879167a18142fa82e900e90046000804900221f3c2708047088e00640fd820f0bee17d42fe803b044216141e18031108500460248043026200040088053009a1e7c01482150f6d013659d83a10cae0132029c7510eba1b1c13882150ad20354302404d84e217dc2fa85fd17022cfc2c283c3013a09e45ba80ff05c60b942438489025a05a412d806680930004008880f0eb21e741d087e28023000400880430e321e7440787e300ba2de2008c04709ea006c008801f088a2032008c01b087a000402380110032051c2fa85fd0f3e2cfc04e401180361114421804d002223da00ccb790161004e00c80130092014c038808d00aa022c4684055809201c402a804700a6004c0468805106209dc45581eb06520b2a038c0970091015600b8048805b08845c085630256064c03840138092011c0248017005a004c4698069009100b60248013002e10fc434880509c200b43ba857d0ac21692016c049002e004c21f880500021ef400c8271041600b441840138092004c044886a802701240098055002e201a02ac0890091004e00c8049000201543e080130b32182c13c8479027607ac59b883480ab0124270805300f2000421c805501e61d3c3df857d0a8a12442d18479032603e202ac04900a601e4000825d0e9e004c30584ab04f10126029804911c2015404688d480ab20dc02488e1003221b428780550ef200043e18273032e14941ec856302d6095c2c0845501ce2cfc1e2807a80ab20dc02980ad00a9012603288d50602014c03288d50d36012403285eb11a90196220801a80ab00043e1405380a600dc04b80050dee014e00d805300ca21b40b7805501da246c41b406580a601540768443050621a4051844510d5015600080530f4a1f0c179842309e5014e02987390886111402387330e6e019405740538e7210f439a404380020aac02180690e461e9c13086e28087000402185f71675010e02982ab00d21f3c3a08055082a2e043b5804280ab014c1558069008e015403088f70113111400d4061891a06e202ac2ab00d223b2029c05300aa0b8a029c08b008e111c59d80610c0a0ad42fa84ab0476058c1b380bb0b0a014c24540558b4a0d8459d405386f20ddc044805300aa0aba045c43d003500b621c84db088e022c43880a708c200b429140a78b6e030c2c6847901c5022e21c808b08c216dc061845d09562dfa045c5230bf20efc255860f0625009e21d844500110096429885108fa213a00dc02501ca006c034801700350096002801b819a20ac45d8273004a1cb400d885f014e02b43b680f5016e0b8c1ec88b30b42064c0cb8469167e039429a80b4804b20ac42f856d006d006e41580010f6600943b6801b1136217c05680ce804b00043d9882b0036226c42f802501ca22ec0cb851707b2158c12b8581075a2cfc286850f08f2039a012c02505560004201808a804b028c013401b819a006c3b680c701ca065c4158761031a145c01288b2818f0234143805f803613dc28781f88063017c2a08031122d030605d80a4817f21040cb87a0816b2514004409d84f22dd41b3827107860ef429382e305ca10bc5b080bb02c60272017c02f016a0c9c18d80d113cd02ae0e280e1126d019e03380c0814b019c356409d80ce249a029c06700a5024e033833a8113019c2a1400f80ce003a03ac09d10f1006644e886f11ca1bec17984f30bfa0f0c00c847f0e750066472800105e613cc2fb8b810f8a144446b80190326158c41c4019803202ac2d8407385ea10c201bc0370dcd01be238892b03b204cc25b4037806e01d416b8001005202e40814037806e1c3403780a30dfd01be36480010052065c039870b0ec2040a01bc06f094e00da037c06f0df20f0400686c480e7040c044870d0e1e00040148075015a01ca044c32b0e1e01bc37c858b00ce040c000802904e601bc37c8621026202b436480890a2e158c0c6852507b20eb4091858103d607b405d8b3f115603042868487001101d62c7806f80de1c3a038c0e9012501be0818001005201bc364807100e61c3404680890a2e)))) (q (q (ReplayFast.packedGroup 5 0xec0cb85631702168c2c08b3f00aa145c2be8761023e003c00b80c70852010a02ac03b004200140cb8011008a0024025804784e6116c032800f085202c200bc4e50a160f141e3801680770084002807900a6012403880370062139402b8055003600ec2858509078a0f1c1e5823b002e047c28b891f020e06540cc80bb00bd00c624d8031078a0f1c08f8016807718243078b8104420f0c2b1812b0a4624641728195007603ac11b815f0181008603680010042011a036c001000a013405b809f004e01140048061001e08e4036406f80c2010a02fc0eb01490166000802080a3014400080b1015a0322009c11f0025010e0048043000900be23c8257005d006e184801a80ab0c2c00d404b862e006a022c30d0035004e12f801280670cd4009402389ee004a010c02301920084287800700b20dfc037402189ee008c064820b0042001a013c0c9004700740034021803e011a00ec0450035001e003801d015e11bc00080330216008412b809a803b00740328004803b001c051801c800f001c01180010782004c02f80268067042c13482d8804f019400080d4803b007405740238a520012003c01b0012001c21b8004800f008c00480a3003a0c0403d8051015e0f0400980070b92012c00780e907d6000405080c88047002423b802300260f040678027015e0dd41208593018a26c2013c0270035008e040801b004600cc02a802700cd015623b80548067008c040847700660156287837f073900ce011800f000200241648033000a10cc06a402380020e240118036809711e404180a8803b006c29480268033033c00e400f801e006416b809d0002112c05c80548033027405380550002112c2b68036801f0064053801b001e0264022c441001a001200cc075013a003c04c825d006e0004225822700a9003e00780a708de0f0400980cb0041003e03a8045011a0014007801300aa022427283c70a1618240008b810f26112a007c0750712022c0468005013a0114198801b00aa000422581970812158c28b85990b4a160408f801905d2097c07b8437012e0cd4015800907f6012a002c005001d00960028024817f001405f4037800a00da06cc00501b5026e002809a818b00140624009800a0022020c0050081035e002871081ab001407d40d1800a147a067c00503110336002866a818f001446540c3800a20ba05bc0050f7502d600288228163001444340af800a1d2a053c0050e91027e00287a0813b00144424099800a241204bc005102d022e00286ba81130014464407d800a1fc203dc0050f2901e6002876880eb00143c84071800a1e62034c0051115019e002890880bb) (ReplayFast.packedGroup 4 0x8c00c801d00a1002605a827300d200440668003000a01e40cb8037051216042c285130b86127c161807d004600f4198800905f20e6c07b8043030a0054015800f0066004c1684009816a09cc03c81970512161c1c08095008e0022001c0070036000c0108025015a01a2012c0250006001c00d8021005a02b4304801109ca142a012c0030036001c01083c5006e009401680ad066216340668011093e0f1c022807d007e002401c8028804b00f41e380ad0021000e012800301860114004402585ba024406c80dc800713bc003800300360b5c23b808f004a03f410481c5035200d403b82850732056c04380aa806b023c1c582fb07f20bdc03981b300b500960028007003604c427a801901a1006e01080050076065c020805d0186011400480350746001c0208021000a00ec0cb805d006a030c022800900060cc4204801b0c1600940144035809e03640b24029804613bc2d784d905f600cc01a40258186065c1e380bd0c1a11e4042804e80370014003803b0042065c204860b00820cc402e80c3006e0114004801b000604c402b84cf09aa13241fb80390052003c06982f908b612a413a80ef01260d5405e847903720092020c055004209cc002803b032e017c020800f0096116a02fc00500ca019a020c0550852010202ac021000a)) (q (ReplayFast.packedGroup 3 0x12401882570216007403d400b800a065c3b083d90a2e158c007825d023e160459f8043002e0184063400380060054237850f06fe002c262834b036601ac0bb85050166054c22a806f02960e6a00ac0d10009002e002801300a6030c02e84e5050e02fc237837f002a01fc1a1800b08aa0e4c1e284090aee182c10c802f0a0d002e28780b3048e002a00ac00500260a1c02980bf001200540b5839308121694172401586fe11bc1a6845507320bfc0aa4013800600140478013003200540684019811e00140d980d0802b007c0bb821d02b1004e05680088023007403340098262000c0088069016a002401685c50586) (q (ReplayFast.packedGroup 1 0xc02c4005801e000c0028001009a02dc06b802709ca08e40de40038026000c004804300160184008400b80e20014031800e8013000c00980090016) (ReplayFast.packedGroup 0 0x7001a001c0018009000a000403780268013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18406 : (runProg 6 (evenMask 217) (s18406,get4 s18406 0) p18406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h79 h84 h93 h96 h99 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s18406 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5453 u100 100) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u93 93),Z6758,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2556,Z3868⟩,⟨⟨Z268,(R (R Z5646 u96 96) u127 127),Z268,Z268⟩,⟨(R u121 Z1271 121),(R Z7043 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2836,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R Z487 u76 76),(R Z5867 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z7653 u31 31) u99 99),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u126 Z3203 126),(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6432,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u102 Z2072 102),Z3563,Z5300⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5517 u93 93) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6788,Z1114,Z1114⟩,Z2632,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z5694 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1336 u122 122),(R Z7192 u28 28),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2875 u127 127),Z4683⟩,⟨⟨Z609,Z6020,Z609,Z609⟩,⟨(R u52 Z1830 52),(R (R Z7749 u28 28) u99 99),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z3326,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u84 Z892 84),Z6516,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2207,Z3614,(R (R Z5338 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5575 u93 93) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z6841 u28 28) u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u52 Z2678 52),Z4291⟩,⟨⟨(R u71 Z361 71),(R Z5804 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z7313 u99 99),Z1391,Z1391⟩,(R u57 Z2941 57),(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R u46 Z670 46),Z6168,(R u46 Z670 46),(R u46 Z670 46)⟩,(R u102 Z1954 102),Z3388,(R Z5046 u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z6644 u99 99),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3689,Z5394⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5597 u96 96) u100 100) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1209 84),Z6871,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2770,(R Z4412 u93 93)⟩,⟨⟨(R u65 Z424 65),(R Z5835 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z7461 u99 99),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u57 Z3022 57),(R (R (R Z4826 u76 76) u96 96) u100 100)⟩,⟨⟨(R u7 Z710 7),Z6308,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1993 7),Z3491,(R Z5231 u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6735,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u112 Z2500 112),Z3821,(R (R Z5419 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5494,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1075 u93 93),Z6764,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R (R Z2585 u54 54) u58 58),Z3882⟩,⟨⟨(R u102 Z288 102),(R (R Z5651 u96 96) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7061 u99 99),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2843,(R Z4598 u107 107)⟩,⟨⟨Z503,(R (R Z5872 u124 124) u127 127),Z503,Z503⟩,⟨Z1767,(R Z7668 u99 99),Z1767,Z1767⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4898 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6460 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 (R u106 Z2115 106) 121),Z3570,Z5304⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5529 u93 93) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,Z6806,Z1123,Z1123⟩,(R Z2661 u116 116),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5698 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1340 u122 122),(R Z7239 u31 31),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u52 Z2884 52),(R Z4688 u124 124)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6052,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1840 u44 44),(R (R Z7779 u31 31) u99 99),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z3341,(R Z4997 u100 100)⟩,⟨⟨(R u84 Z902 84),(R (R Z6544 u28 28) u99 99),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2295,Z3619,(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5579 u93 93) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z6849 u31 31) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2735,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z365 71),(R (R Z5812 u107 107) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1464,(R (R Z7353 u28 28) u31 31),Z1464,Z1464⟩,(R u121 Z2955 121),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨Z683,(R Z6200 u31 31),Z683,Z683⟩,(R u102 Z1966 102),Z3422,(R Z5052 u124 124)⟩,⟨⟨Z969,Z6672,Z969,Z969⟩,Z2418,Z3742,Z5404⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5626 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1221 84),(R Z6910 u99 99),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z440,Z5854,Z440,Z440⟩,⟨Z1659,(R Z7513 u31 31),Z1659,Z1659⟩,(R u57 Z3032 57),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6348,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2007 71),Z3503,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6742,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u57 Z2512 57),Z3830,(R (R Z5431 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z6776,Z1082,Z1082⟩,(R Z2611 u122 122),(R Z3939 u107 107)⟩,⟨⟨Z294,(R (R Z5677 u100 100) u107 107),Z294,Z294⟩,⟨Z1316,Z7077,Z1316,Z1316⟩,Z2855,(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5980,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1788,(R Z7713 u99 99),Z1788,Z1788⟩,Z3317,Z4932⟩,⟨⟨(R u65 Z856 65),Z6476,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3578,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5560 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z6813,Z1127,Z1127⟩,(R Z2665 u99 99),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z5702 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7252 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2907,(R Z4702 u124 124)⟩,⟨⟨Z652,(R Z6076 u99 99),Z652,Z652⟩,⟨Z1897,(R Z7824 u99 99),Z1897,Z1897⟩,Z3357,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u84 Z906 84),(R (R Z6576 u31 31) u99 99),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2310,Z3645,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5584 u93 93) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6855 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z370 71),Z5823,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7378 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2960 121),(R Z4794 u76 76)⟩,⟨⟨Z692,Z6244,Z692,Z692⟩,(R (R u102 Z1976 102) u110 110),Z3441,Z5202⟩,⟨⟨(R u84 Z1001 84),Z6715,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3763,Z5409⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5638 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6939 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2813 126),(R Z4492 u100 100)⟩,⟨⟨Z461,(R Z5858 u124 124),Z461,Z461⟩,⟨(R u65 Z1692 65),(R Z7533 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R Z780 u48 48),(R Z6368 u31 31),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u71 Z2019 71),Z3521,(R Z5279 u107 107)⟩,⟨⟨Z1032,Z6749,Z1032,Z1032⟩,(R u121 Z2538 121),Z3841,(R (R Z5441 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5508 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6784 u31 31),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u52 Z2619 52),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z5684 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1325,(R (R Z7138 u31 31) u99 99),Z1325,Z1325⟩,Z2864,(R Z4643 u124 124)⟩,⟨⟨Z548,Z6000,Z548,Z548⟩,⟨Z1822,(R (R Z7738 u28 28) u31 31),Z1822,Z1822⟩,Z3321,Z4960⟩,⟨⟨Z884,(R Z6500 u31 31),Z884,Z884⟩,(R u108 (R u106 Z2177 106) 108),Z3593,(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5565 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z6830 u31 31),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u52 Z2671 52),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z341 7),(R (R Z5706 u100 100) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z7298 u31 31),Z1373,Z1373⟩,(R Z2926 u116 116),(R Z4715 u124 124)⟩,⟨⟨Z657,Z6124,Z657,Z657⟩,(R u102 Z1905 102),Z3382,(R Z5034 u124 124)⟩,⟨⟨(R Z938 u20 20),(R Z6600 u31 31),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2342 u110 110),Z3663,(R Z5387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5592 u96 96) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1184,(R Z6863 u99 99),Z1184,Z1184⟩,Z2761,(R Z4399 u93 93)⟩,⟨⟨(R u1 Z398 1),Z5828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1547 u93 93) u96 96),Z7443,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R Z702 u110 110),Z6272,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u7 Z1986 7),Z3469,Z5216⟩,⟨⟨(R u84 Z1008 84),Z6723,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u112 Z2489 112),Z3801,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5642 u96 96) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1250 57),(R (R Z6992 u28 28) u31 31),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2825,(R Z4501 u100 100)⟩,⟨⟨(R u106 Z476 106),(R (R Z5862 u124 124) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1712,(R Z7634 u31 31),Z1712,Z1712⟩,(R u126 Z3195 126),(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z6412 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2053 u38 38),Z3531,(R Z5290 u124 124)⟩,⟨⟨Z1046,(R Z6754 u28 28),Z1046,Z1046⟩,(R u121 Z2547 121),Z3860,(R Z5449 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5479 u107 107) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,Z6759,Z1072,Z1072⟩,Z2560,Z3875⟩,⟨⟨(R Z269 u38 38),(R Z5647 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1276 121),(R Z7046 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2839,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z496,(R (R Z5868 u124 124) u127 127),Z496,Z496⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7654 u31 31),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u126 Z3208 126),(R Z4895 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6440,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2083,Z3564,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z6790,Z1116,Z1116⟩,Z2652,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z5695 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1337 u122 122),(R Z7195 u99 99),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2876 u127 127),Z4684⟩,⟨⟨Z615,Z6028,Z615,Z615⟩,⟨Z1831,(R (R Z7769 u31 31) u99 99),Z1831,Z1831⟩,Z3331,(R Z4985 u96 96)⟩,⟨⟨(R u84 Z894 84),Z6524,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2208,Z3615,(R (R Z5340 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5576 u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z6843 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u52 Z2680 52),(R Z4307 u124 124)⟩,⟨⟨(R u71 Z362 71),(R (R Z5805 u107 107) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R Z7325 u99 99),Z1393,Z1393⟩,(R u57 Z2946 57),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z679,Z6184,Z679,Z679⟩,(R u102 Z1957 102),Z3390,Z5048⟩,⟨⟨(R u84 Z950 84),(R Z6652 u99 99),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z3716,(R Z5395 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z5617 u96 96) u107 107),Z163,Z163⟩,⟨Z1212,Z6875,Z1212,Z1212⟩,Z2771,(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z5836 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z7469 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u57 Z3029 57),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z6316 u31 31),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1995 7),Z3498,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6738 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u112 (R Z2504 u110 110) 112),Z3823,(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z6770 u31 31),Z1076,Z1076⟩,(R (R Z2607 u116 116) u122 122),Z3883⟩,⟨⟨(R u102 Z289 102),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7072 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2848,(R Z4602 u107 107)⟩,⟨⟨Z514,Z5956,Z514,Z514⟩,⟨Z1770,(R (R Z7688 u28 28) u31 31),Z1770,Z1770⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4899 u76 76) u124 124)⟩,⟨⟨(R u65 Z851 65),Z6464,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 (R u106 Z2117 106) 121),Z3572,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R Z6809 u31 31),Z1124,Z1124⟩,(R (R Z2662 u99 99) u116 116),(R Z4074 u100 100)⟩,⟨⟨Z334,(R Z5699 u100 100),Z334,Z334⟩,⟨Z1341,(R (R Z7248 u28 28) u31 31),Z1341,Z1341⟩,(R u52 Z2885 52),Z4696⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6056,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1871,(R Z7788 u31 31),Z1871,Z1871⟩,Z3351,(R Z4999 u100 100)⟩,⟨⟨(R u84 Z903 84),(R Z6560 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u46 Z2297 46),Z3620,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5580 u93 93) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z6850 u31 31),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2740 u54 54) u61 61),(R Z4324 u100 100)⟩,⟨⟨(R u71 Z366 71),(R (R Z5814 u107 107) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z7355 u28 28) u99 99),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u121 Z2956 121),(R Z4784 u76 76)⟩,⟨⟨Z686,Z6216,Z686,Z686⟩,(R (R u102 Z1971 102) u110 110),Z3425,(R Z5054 u124 124)⟩,⟨⟨(R u84 Z997 84),Z6680,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2420,Z3753,Z5405⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5629 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1227 84),(R Z6923 u31 31),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 Z2807 126),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨Z443,(R Z5855 u124 124),Z443,Z443⟩,⟨(R u1 Z1663 1),(R (R Z7522 u28 28) u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3033 57),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z758,Z6352,Z758,Z758⟩,(R u71 Z2012 71),Z3505,(R Z5252 u100 100)⟩,⟨⟨Z1023,Z6743,Z1023,Z1023⟩,(R u57 Z2518 57),Z3833,(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5502 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z6780,Z1088,Z1088⟩,(R (R Z2612 u116 116) u122 122),(R Z3976 u76 76)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1317,(R Z7086 u31 31),Z1317,Z1317⟩,Z2857,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5984,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1791,(R (R (R Z7734 u28 28) u31 31) u99 99),Z1791,Z1791⟩,Z3318,(R Z4935 u124 124)⟩,⟨⟨Z864,Z6484,Z864,Z864⟩,(R u108 (R u106 Z2164 106) 108),Z3579,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5561 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z6820 u31 31),Z1128,Z1128⟩,(R u52 Z2667 52),(R Z4115 u124 124)⟩,⟨⟨(R u7 Z338 7),(R (R Z5703 u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7254 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2908,(R Z4703 u124 124)⟩,⟨⟨Z653,Z6084,Z653,Z653⟩,(R u102 Z1899 102),Z3372,Z5030⟩,⟨⟨Z908,(R Z6580 u31 31),Z908,Z908⟩,Z2313,Z3649,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6856 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2748,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z387,Z5825,Z387,Z387⟩,⟨(R u126 Z1544 126),Z7423,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2961 121),(R Z4796 u76 76)⟩,⟨⟨Z695,Z6248,Z695,Z695⟩,Z1977,Z3443,(R Z5206 u124 124)⟩,⟨⟨(R u84 Z1002 84),Z6716,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u112 (R u108 Z2485 108) 112),Z3778,(R Z5410 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5639 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z6950 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4493 u100 100)⟩,⟨⟨(R Z462 u42 42),(R Z5859 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u65 Z1703 65),(R Z7547 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨(R u112 Z799 112),Z6400,(R u112 Z799 112),(R u112 Z799 112)⟩,(R u71 Z2023 71),Z3527,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨Z1038,Z6750,Z1038,Z1038⟩,(R u121 Z2541 121),Z3854,(R (R Z5445 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z6785,Z1105,Z1105⟩,(R u52 Z2620 52),(R Z4026 u76 76)⟩,⟨⟨(R u71 Z321 71),(R (R Z5685 u100 100) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1326,(R Z7153 u99 99),Z1326,Z1326⟩,(R Z2872 u127 127),(R Z4644 u124 124)⟩,⟨⟨Z551,(R Z6004 u99 99),Z551,Z551⟩,⟨(R u52 Z1824 52),(R (R Z7740 u28 28) u31 31),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z3322,(R Z4964 u124 124)⟩,⟨⟨(R Z885 u20 20),Z6504,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3594,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5572 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R Z6832 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u52 Z2672 52),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z7300 u99 99),Z1384,Z1384⟩,Z2928,(R Z4716 u124 124)⟩,⟨⟨Z663,Z6128,Z663,Z663⟩,Z1923,Z3384,(R Z5035 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6620,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2344 u110 110),Z3665,(R (R Z5388 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5593 u96 96) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1196,(R Z6864 u99 99),Z1196,Z1196⟩,Z2766,(R Z4403 u93 93)⟩,⟨⟨(R u1 Z405 1),Z5829,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z7444 u28 28) u31 31),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,(R u57 Z3019 57),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨(R Z703 u110 110),Z6276,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u7 Z1987 7),Z3470,Z5218⟩,⟨⟨(R u84 Z1010 84),(R Z6724 u99 99),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u112 (R u108 Z2497 108) 112),Z3803,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5643 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z6994 u28 28) u99 99),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2826,(R Z4502 u100 100)⟩,⟨⟨(R u106 Z484 106),Z5863,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z7642,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u126 Z3197 126),(R (R Z4882 u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z6416 u31 31),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2055 u48 48),Z3545,(R Z5291 u127 127)⟩,⟨⟨Z1049,(R Z6755 u31 31),Z1049,Z1049⟩,(R u121 Z2548 121),Z3861,(R Z5450 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5482,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1073 u93 93),Z6761,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u52 Z2564 52),Z3880⟩,⟨⟨(R Z270 u38 38),(R (R Z5648 u96 96) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1277 121),Z7048,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2840,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z499,(R Z5869 u124 124),Z499,Z499⟩,⟨(R u102 Z1757 102),(R Z7655 u31 31),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z4896 u76 76) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6448,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2095 57),Z3566,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5526 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z6797 u31 31),Z1118,Z1118⟩,Z2657,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z5696 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1338 u122 122),Z7197,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2877 u127 127),(R Z4685 u124 124)⟩,⟨⟨Z621,Z6040,Z621,Z621⟩,⟨(R u52 Z1834 52),(R Z7771 u31 31),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3333,(R Z4986 u96 96)⟩,⟨⟨Z897,Z6532,Z897,Z897⟩,(R Z2210 u44 44),Z3616,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5577 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6845 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u52 Z2683 52),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z5806 u107 107) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1422 84),(R Z7336 u99 99),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z680,Z6188,Z680,Z680⟩,(R u102 Z1962 102),Z3412,(R Z5049 u124 124)⟩,⟨⟨(R u84 Z952 84),Z6656,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2401,Z3718,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5619 u96 96) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1215 84),(R Z6892 u31 31),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u126 Z2800 126),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5837 u124 124) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z7503 u31 31),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u57 Z3030 57),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u7 Z716 7),Z6328,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1996 7),Z3500,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6740,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2507,Z3824,(R Z5427 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5496,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z6772 u99 99),Z1077,Z1077⟩,(R (R Z2608 u116 116) u122 122),Z3884⟩,⟨⟨(R u102 Z291 102),(R (R Z5674 u100 100) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7073 u31 31),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2852,(R Z4610 u107 107)⟩,⟨⟨Z515,Z5964,Z515,Z515⟩,⟨Z1773,(R (R Z7698 u31 31) u99 99),Z1773,Z1773⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6468 u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 (R u106 Z2119 106) 121),Z3574,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,Z6810,Z1125,Z1125⟩,(R (R Z2663 u99 99) u116 116),Z4110⟩,⟨⟨(R u7 Z335 7),(R (R Z5700 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,(R Z7249 u28 28),Z1355,Z1355⟩,Z2888,Z4699⟩,⟨⟨(R Z650 u93 93),Z6060,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1883,(R Z7798 u99 99),Z1883,Z1883⟩,Z3352,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u84 Z904 84),(R Z6568 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u46 Z2299 46),Z3642,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5581 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z6851 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2741 u54 54) u61 61),(R Z4364 u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5815 u107 107) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7370 u99 99),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u121 Z2957 121),(R (R Z4785 u76 76) u93 93)⟩,⟨⟨Z689,Z6224,Z689,Z689⟩,(R (R u102 Z1974 102) u110 110),Z3427,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u84 Z998 84),Z6708,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z2423 u48 48),Z3754,(R Z5406 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5630 u96 96) u124 124),Z194,Z194⟩,⟨(R Z1232 u96 96),(R Z6925 u99 99),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u126 Z2809 126),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z452,(R Z5856 u127 127),Z452,Z452⟩,⟨(R u1 Z1666 1),(R Z7531 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3034 57),(R (R Z4845 u76 76) u100 100)⟩,⟨⟨Z764,Z6356,Z764,Z764⟩,(R u71 Z2013 71),Z3517,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z1025,Z6745,Z1025,Z1025⟩,(R u57 Z2524 57),Z3835,(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6782,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2613,(R Z3982 u76 76)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1319,(R Z7109 u31 31),Z1319,Z1319⟩,Z2858,Z4630⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5988,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1819,(R (R Z7735 u28 28) u31 31),Z1819,Z1819⟩,Z3319,Z4949⟩,⟨⟨Z873,Z6492,Z873,Z873⟩,(R u108 (R u106 Z2166 106) 108),Z3589,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5563 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z6821,Z1129,Z1129⟩,(R u52 Z2668 52),(R Z4116 u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z5704 u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z7265 u99 99),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2914,(R Z4704 u124 124)⟩,⟨⟨Z654,Z6092,Z654,Z654⟩,(R u102 Z1902 102),Z3373,Z5031⟩,⟨⟨Z909,(R Z6584 u31 31),Z909,Z909⟩,Z2332,Z3651,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6858,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2755,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u1 Z389 1),(R Z5826 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1545 126),(R Z7425 u31 31),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2962 121),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨(R Z700 u110 110),Z6252,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u7 Z1981 7),Z3445,(R Z5207 u127 127)⟩,⟨⟨(R u84 Z1004 84),Z6719,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u112 (R u108 Z2486 108) 112),Z3780,Z5412⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5640 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R Z6973 u31 31),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2816 126),(R Z4494 u100 100)⟩,⟨⟨Z472,(R Z5860 u124 124),Z472,Z472⟩,⟨(R u65 Z1704 65),(R (R Z7588 u28 28) u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z6404,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,Z2030,Z3528,Z5286⟩,⟨⟨Z1041,Z6751,Z1041,Z1041⟩,(R u121 Z2542 121),Z3858,(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5515 u93 93) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z6786 u99 99),Z1108,Z1108⟩,(R u52 Z2621 52),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z322 71),(R (R Z5686 u100 100) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1328,(R Z7155 u99 99),Z1328,Z1328⟩,(R Z2873 u127 127),Z4674⟩,⟨⟨Z557,Z6008,Z557,Z557⟩,⟨Z1825,(R (R Z7741 u28 28) u99 99),Z1825,Z1825⟩,Z3324,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z6508 u99 99),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2200,Z3596,Z5321⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5573 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z6839 u28 28) u31 31),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u52 Z2674 52),(R Z4259 u93 93)⟩,⟨⟨(R u7 Z343 7),(R (R Z5794 u107 107) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z7308,Z1389,Z1389⟩,(R Z2930 u116 116),(R Z4723 u124 124)⟩,⟨⟨(R u46 Z665 46),(R Z6136 u31 31),(R u46 Z665 46),(R u46 Z665 46)⟩,(R u102 Z1951 102),Z3385,Z5044⟩,⟨⟨(R Z942 u20 20),(R Z6632 u99 99),(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2345 u110 110),Z3666,Z5391⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5595 u96 96) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,(R Z6866 u99 99),Z1197,Z1197⟩,Z2767,(R Z4405 u93 93)⟩,⟨⟨(R u65 Z415 65),(R Z5831 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z7445 u28 28),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,(R u57 Z3020 57),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R Z704 u110 110),Z6292,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u7 Z1990 7),Z3471,(R Z5229 u93 93)⟩,⟨⟨(R u84 Z1013 84),Z6731,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u112 (R u108 Z2498 108) 112),Z3806,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5644 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),(R Z7001 u31 31),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2827,(R Z4503 u100 100)⟩,⟨⟨(R u106 Z485 106),(R Z5864 u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u102 Z1744 102),(R (R Z7643 u28 28) u31 31),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 Z3199 126),(R Z4891 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6424 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u112 Z2064 112),Z3546,Z5298⟩,⟨⟨Z1056,Z6756,Z1056,Z1056⟩,(R u121 Z2550 121),Z3864,(R Z5451 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5485,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1074 u93 93),Z6763,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u52 Z2576 52),Z3881⟩,⟨⟨(R Z271 u38 38),(R (R Z5650 u96 96) u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1288,(R Z7059 u31 31),Z1288,Z1288⟩,Z2842,(R Z4590 u107 107)⟩,⟨⟨Z500,(R (R Z5871 u124 124) u127 127),Z500,Z500⟩,⟨(R u106 Z1758 106),(R Z7659 u31 31),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4897 u76 76) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6452,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2097 57),Z3568,Z5303⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5527 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z6799 u99 99),Z1119,Z1119⟩,(R (R Z2660 u99 99) u116 116),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R Z5697 u100 100) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1339 u122 122),(R Z7229 u31 31),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2878,(R Z4687 u124 124)⟩,⟨⟨Z632,Z6044,Z632,Z632⟩,⟨(R u52 Z1837 52),(R (R Z7777 u31 31) u99 99),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3339,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u84 Z901 84),(R (R Z6536 u28 28) u31 31),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2212 u44 44),Z3617,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5578 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z6848 u31 31),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2719,(R Z4315 u93 93)⟩,⟨⟨(R u71 Z364 71),(R (R Z5810 u107 107) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z7344 u31 31),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R u121 Z2954 121),(R Z4778 u76 76)⟩,⟨⟨Z681,Z6192,Z681,Z681⟩,(R u102 Z1963 102),Z3413,(R Z5050 u127 127)⟩,⟨⟨Z958,Z6664,Z958,Z958⟩,Z2413,Z3722,Z5403⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5623 u96 96) u107 107) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1220 84),(R Z6894 u99 99),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u126 Z2803 126),(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z436,Z5853,Z436,Z436⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7506,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3031 57),(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6332,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1997 7),Z3501,(R Z5243 u96 96)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6741 u99 99),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u57 Z2509 57),Z3825,(R (R Z5429 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5498 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z6773,Z1079,Z1079⟩,(R (R Z2610 u116 116) u122 122),Z3886⟩,⟨⟨(R u102 Z293 102),(R (R Z5675 u100 100) u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1315,(R Z7075 u99 99),Z1315,Z1315⟩,Z2854,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z519,Z5968,Z519,Z519⟩,⟨Z1787,(R Z7699 u31 31),Z1787,Z1787⟩,(R u126 (R u112 Z3304 112) 126),(R (R (R Z4903 u76 76) u124 124) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6472,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3575,Z5307⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5557 u93 93) u107 107) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z6811 u99 99),Z1126,Z1126⟩,(R (R Z2664 u99 99) u116 116),(R Z4113 u124 124)⟩,⟨⟨(R u7 Z336 7),(R (R Z5701 u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z7250 u28 28) u99 99),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u52 Z2897 52),Z4700⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z6068 u31 31),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1893 u38 38),(R Z7800 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3353,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6572 u31 31),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u46 Z2304 46),Z3644,(R Z5359 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5582 u93 93) u124 124),Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z6853 u31 31),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2743 u54 54) u61 61),(R Z4367 u127 127)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z7377 u99 99),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R u121 Z2958 121),(R Z4793 u76 76)⟩,⟨⟨Z690,Z6232,Z690,Z690⟩,(R (R u102 Z1975 102) u110 110),Z3428,Z5200⟩,⟨⟨(R u84 Z999 84),Z6714,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u112 Z2429 112),Z3756,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5631 u96 96) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z6937 u31 31),Z1235,Z1235⟩,(R u126 (R u102 Z2812 102) 126),(R Z4490 u100 100)⟩,⟨⟨Z454,Z5857,Z454,Z454⟩,⟨(R u1 Z1672 1),(R (R Z7532 u31 31) u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R (R Z4846 u76 76) u100 100)⟩,⟨⟨Z770,Z6360,Z770,Z770⟩,(R u71 Z2018 71),Z3519,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨Z1028,Z6748,Z1028,Z1028⟩,(R u121 Z2535 121),Z3837,(R Z5439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5504 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6783 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u52 Z2616 52),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z318 71),(R Z5682 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1320,(R (R Z7128 u28 28) u31 31),Z1320,Z1320⟩,Z2863,Z4632⟩,⟨⟨Z547,(R Z5996 u31 31),Z547,Z547⟩,⟨(R u52 Z1821 52),(R (R Z7736 u28 28) u31 31),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3320,(R Z4954 u100 100)⟩,⟨⟨Z882,(R Z6496 u28 28),Z882,Z882⟩,(R u106 Z2171 106),Z3591,(R Z5311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5564 u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z6822 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u52 Z2669 52),Z4240⟩,⟨⟨(R u7 Z340 7),(R (R Z5705 u100 100) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z7273 u99 99),Z1372,Z1372⟩,(R Z2925 u116 116),(R Z4707 u127 127)⟩,⟨⟨(R u46 Z656 46),Z6100,(R u46 Z656 46),(R u46 Z656 46)⟩,(R u102 Z1903 102),Z3375,Z5033⟩,⟨⟨Z915,(R Z6592 u31 31),Z915,Z915⟩,Z2336,Z3652,(R Z5384 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5590 u96 96) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6860,Z1182,Z1182⟩,Z2757,(R Z4397 u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z5827 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),Z7438,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2963 121),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R Z701 u110 110),(R Z6260 u31 31),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u7 Z1984 7),Z3446,(R Z5210 u100 100)⟩,⟨⟨(R u84 Z1007 84),(R Z6722 u31 31),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u112 (R u108 Z2487 108) 112),Z3783,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5641 u96 96) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6983 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4496 u100 100)⟩,⟨⟨(R u106 Z473 106),(R Z5861 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1706 u99 99),(R Z7613 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4877 u76 76)⟩,⟨⟨Z811,Z6408,Z811,Z811⟩,(R (R Z2052 u38 38) u48 48),Z3530,Z5287⟩,⟨⟨Z1044,Z6753,Z1044,Z1044⟩,(R u121 Z2544 121),Z3859,(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5516 u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z6787,Z1110,Z1110⟩,(R u52 Z2623 52),(R Z4038 u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z5693 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1331,(R Z7181 u99 99),Z1331,Z1331⟩,Z2874,Z4681⟩,⟨⟨Z599,Z6012,Z599,Z599⟩,⟨(R u52 Z1828 52),(R Z7743 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3325,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u84 Z891 84),Z6512,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2206,Z3613,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5574 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z6840 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u52 Z2677 52),(R Z4266 u100 100)⟩,⟨⟨(R u7 Z344 7),(R (R Z5795 u107 107) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z7311 u31 31),Z1390,Z1390⟩,(R u57 Z2939 57),(R Z4724 u124 124)⟩,⟨⟨(R u46 Z667 46),Z6152,(R u46 Z667 46),(R u46 Z667 46)⟩,(R u102 Z1953 102),Z3386,(R Z5045 u124 124)⟩,⟨⟨(R u84 Z945 84),(R Z6636 u99 99),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2346 u110 110),Z3670,Z5392⟩⟩,⟨⟨⟨Z141,(R (R (R Z5596 u96 96) u100 100) u124 124),Z141,Z141⟩,⟨(R Z1205 u20 20),(R Z6868 u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2769,(R Z4407 u93 93)⟩,⟨⟨(R u65 Z418 65),Z5832,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z7450 u28 28),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,(R u57 Z3021 57),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨(R u7 Z707 7),Z6304,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1992 7),Z3489,(R Z5230 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z6732,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u112 (R u108 Z2499 108) 112),Z3809,(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5645 u96 96) u124 124),Z247,Z247⟩,⟨(R u121 Z1270 121),(R Z7017 u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2830,(R Z4504 u100 100)⟩,⟨⟨(R u106 Z486 106),(R Z5866 u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u106 Z1746 106),(R Z7652 u31 31),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 Z3201 126),(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R u1 Z827 1),Z6428,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u112 (R u102 Z2070 102) 112),Z3550,Z5299⟩,⟨⟨Z1062,(R Z6757 u99 99),Z1062,Z1062⟩,(R u121 Z2551 121),Z3866,(R (R Z5452 u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18406 ok18406)
