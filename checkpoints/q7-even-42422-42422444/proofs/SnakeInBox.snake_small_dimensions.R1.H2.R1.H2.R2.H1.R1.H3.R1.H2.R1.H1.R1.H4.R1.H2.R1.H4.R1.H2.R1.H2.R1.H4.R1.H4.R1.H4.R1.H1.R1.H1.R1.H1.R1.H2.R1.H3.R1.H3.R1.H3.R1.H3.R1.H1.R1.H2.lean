import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s26731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495776267) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 1035944469373550664) (lf 103915460059301) (lf 103915460059301)) (node (lf 104576584825608357357961290) (lf 138000521297968) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162407) (lf 765702099425329174) (lf 3162407) (lf 3162407))) (node (node (lf 10201669766) (lf 16643981364) (lf 10201669766) (lf 10201669766)) (node (lf 1107986675685277862) (lf 1103463281693196296) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 134155788124324) (lf 828743704423596040) (lf 134155788124324) (lf 134155788124324)) (node (lf 3318163) (lf 93465468026912) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 9150404810258172526636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 1130488178797658132) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 891787499989942280) (lf 811091) (lf 811091)) (node (lf 954846692946640920) (lf 999907975907491910) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 11476967587) (lf 7114326068) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 138001997414432) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 693635708220522516) (lf 1007709) (lf 1007709)) (lf 125351036878859))) (node (node (node (lf 1138823) (lf 819738698689445912) (lf 1138823) (lf 1138823)) (node (lf 3154468903) (lf 126450951569480) (lf 3154468903) (lf 3154468903)) (node (lf 1810525) (lf 1103490773510832196) (lf 1810525) (lf 1810525)) (node (lf 3211569) (lf 909831583300042774) (lf 3211569) (lf 3211569))) (node (node (lf 139271) (lf 125356808634426) (lf 139271) (lf 139271)) (node (lf 103916399583387) (lf 1130500272620437512) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407143297191) (lf 74773770190856) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 108858631045152) (lf 3441003) (lf 3441003))) (node (node (lf 118759605084308) (lf 8412670155297269645356) (lf 118759605084308) (lf 118759605084308)) (node (lf 14295801989) (lf 134700107366420) (lf 14295801989) (lf 14295801989)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795)) (lf 11543085067)) (node (node (lf 94569074278532) (lf 954863182198407222) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726248130400632900) (lf 1130507971080994852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1148555360443678942) (lf 8781343814799604269076) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 100064887128118))) (node (node (node (lf 1409392645) (lf 954846690329395224) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 9150611997831264501844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114587355) (lf 138001997692998) (lf 17114587355) (lf 17114587355)) (node (lf 3473723) (lf 891797393312579610) (lf 3473723) (lf 3473723))) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (node (lf 11732412989545260630046) (lf 1130534357481406472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61030076801099) (lf 74773770272776) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 972868785957175334) (lf 3449251) (lf 3449251))) (node (node (lf 981886983751221386) (lf 1116987273641803820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57730333745223) (lf 138002265882646) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523800631) (lf 828747003226963980) (lf 8523800631) (lf 8523800631)) (lf 1138784)) (node (node (lf 1035927981061849222) (lf 8486529194683838267446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14967054535) (lf 1130512369261789222) (lf 14967054535) (lf 14967054535)) (node (lf 3178761) (lf 738671709728833556) (lf 3178761) (lf 3178761)) (lf 116557561462868))) (node (node (node (lf 188423) (lf 119858310889516) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 125351439925344) (lf 12550824099) (lf 12550824099)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 909828290133966874) (lf 3457353) (lf 3457353))) (node (node (lf 3556974613) (lf 139653278580836) (lf 3556974613) (lf 3556974613)) (node (lf 140200551833775) (lf 134702523580428) (lf 140200551833775) (lf 140200551833775)) (node (lf 13503584176538181550126) (lf 7231916385199915925512) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 972886383511928902) (lf 3441023) (lf 3441023))) (node (node (lf 4228112411) (lf 126450682888244) (lf 4228112411) (lf 4228112411)) (node (lf 119860392116362) (lf 1130511268944838682) (lf 119860392116362) (lf 119860392116362)) (node (lf 1693419988264583256) (lf 747674510937079820) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94562832187399)) (node (node (lf 837765199746654346) (lf 954865382027067450) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972287513) (lf 134701583761450) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543)) (lf 1144034161180262490)))) (node (node (node (node (lf 155659) (lf 10200973336) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 119853210615880) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610379350219) (lf 138001998348358) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 91266444738582) (lf 3309863) (lf 3309863))) (node (node (lf 352267) (lf 116560447045686) (lf 352267) (lf 352267)) (node (lf 136901614297241) (lf 1130488177992351752) (lf 136901614297241) (lf 136901614297241)) (node (lf 61029942616103) (lf 7453151213295266594824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 107764488110112) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346069) (lf 837764095804915756) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 1130493676355878932) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 972852293282758664) (lf 2023669) (lf 2023669)) (lf 981868287690473483)) (node (node (lf 12013854883) (lf 1117018059967332404) (lf 12013854883) (lf 12013854883)) (node (lf 1745107) (lf 138003608223776) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 101165002047508) (lf 2056381) (lf 2056381)) (lf 136348770959412))) (node (node (node (lf 1204363) (lf 1116976278525083672) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 981901273442500692) (lf 7449468967) (lf 7449468967)) (node (lf 6510321749) (lf 1103503967650562116) (lf 6510321749) (lf 6510321749)) (node (lf 3391797) (lf 972886377069330454) (lf 3391797) (lf 3391797))) (node (node (lf 385055) (lf 139650460008506) (lf 385055) (lf 385055)) (node (lf 9224227824150620029082) (lf 1103489669972656136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1071983720075411622) (lf 7453178234893030866952) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211631) (lf 828755800930730020) (lf 3211631) (lf 3211631))) (node (node (lf 3959644179) (lf 9371900847131911159852) (lf 3959644179) (lf 3959644179)) (node (lf 56629748359235) (lf 16844587030) (lf 56629748359235) (lf 56629748359235)) (node (lf 991349) (lf 666609717644263436) (lf 991349) (lf 991349)) (lf 1138740)) (node (node (lf 125355869642884) (lf 1035927976699035702) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530437) (lf 1130512369127571492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 101165002129428) (lf 3162371) (lf 3162371)) (lf 981886982677020730))) (node (node (node (lf 9463472261) (lf 8412697165899917639704) (lf 9463472261) (lf 9463472261)) (node (lf 1369121227842879504) (lf 1144030862041235540) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 139652943790238) (lf 138002266128458) (lf 139652943790238) (lf 139652943790238)) (node (lf 3277119) (lf 6493992588950267789338) (lf 3277119) (lf 3277119))) (node (node (lf 1204243) (lf 14630518874) (lf 1204243) (lf 1204243)) (node (lf 12819325111) (lf 137998104707084) (lf 12819325111) (lf 12819325111)) (node (lf 109412288176133265261412394) (lf 7453223270889304653832) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3187075) (lf 7453340383171314171946) (lf 3187075) (lf 3187075))) (node (node (lf 1812111373) (lf 954863182198259764) (lf 1812111373) (lf 1812111373)) (node (lf 48933166948361) (lf 16442523670) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040055) (lf 7453178237092054122508) (lf 2040055) (lf 2040055)) (lf 15436144742)) (node (node (lf 58827831877675) (lf 1035927976967716918) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577716423) (lf 1130525563401519142) (lf 16577716423) (lf 16577716423)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449)) (lf 116555346771979))) (node (node (node (lf 1368199) (lf 11543593004) (lf 1368199) (lf 1368199)) (node (lf 11363716796102272647188) (lf 139646433312864) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1035953273856082082) (lf 828739306377019400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375445) (lf 7453367395972985421850) (lf 3375445) (lf 3375445))) (node (node (lf 117108257235091) (lf 17046683754) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819308721) (lf 1103490769752735756) (lf 12819308721) (lf 12819308721)) (node (lf 139654017630382) (lf 891813890416492552) (lf 139654017630382) (lf 139654017630382)) (node (lf 1105931) (lf 130854232637544) (lf 1105931) (lf 1105931))) (node (node (lf 6375858207) (lf 981901273039798324) (lf 6375858207) (lf 6375858207)) (node (lf 14832722061) (lf 1130525562596212762) (lf 14832722061) (lf 14832722061)) (node (lf 136905708437688) (lf 7453277316283856453644) (lf 136905708437688) (lf 136905708437688)) (lf 94565113888779)) (node (node (lf 26941055131685) (lf 981886980462428218) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769369) (lf 138001058758704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 909808495569223700) (lf 3326231) (lf 3326231)) (lf 7114326027)))) (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (node (lf 846773498580123788) (lf 1117012562409111624) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245066907) (lf 1130511271360757822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 891809487940616214) (lf 3244331) (lf 3244331))) (node (node (lf 1400971) (lf 126456051843126) (lf 1400971) (lf 1400971)) (node (lf 34638576115739) (lf 137997836353544) (lf 34638576115739) (lf 34638576115739)) (node (lf 65428391780391) (lf 74768938352648) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457381) (lf 122058139484192) (lf 3457381) (lf 3457381))) (node (node (lf 18143619751945) (lf 94564443029548) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021443) (lf 134702523645972) (lf 55531042021443) (lf 55531042021443)) (node (lf 2007219) (lf 666609712812425228) (lf 2007219) (lf 2007219)) (lf 1026904287253135384)) (node (node (lf 8338730055520019054755) (lf 139646433312820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1794259) (lf 1130494776941264932) (lf 1794259) (lf 1794259)) (node (lf 137455329837244) (lf 999880487445118996) (lf 137455329837244) (lf 137455329837244)) (lf 837769595577647158))) (node (node (node (lf 1597587) (lf 8043600154838469885976) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 9150566961834990714964) (lf 12819243183) (lf 12819243183)) (node (lf 1810651) (lf 138001863475268) (lf 1810651) (lf 1810651)) (node (lf 3522869) (lf 999910174259494934) (lf 3522869) (lf 3522869))) (node (node (lf 1302667) (lf 15301640264) (lf 1302667) (lf 1302667)) (node (lf 1548475) (lf 1103492968507588616) (lf 1548475) (lf 1548475)) (node (lf 66527500755045) (lf 792708304429383688) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 7453340379872779288612) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 981879283881033772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736542807803314182) (lf 138000118136854) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040053) (lf 792710503452557324) (lf 2040053) (lf 2040053)) (lf 12483387450)) (node (node (lf 10846928735012479320070) (lf 954863183674900534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510330671253) (lf 1130525563267301412) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 909808493555613716) (lf 3227907) (lf 3227907)) (lf 1144016568994218042))) (node (node (node (lf 10000375941) (lf 9371972893730832941080) (lf 10000375941) (lf 10000375941)) (node (lf 1450157) (lf 1144034160576036954) (lf 1450157) (lf 1450157)) (node (lf 1585320401457348640) (lf 138003608305758) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178821) (lf 7305658335394219212826) (lf 3178821) (lf 3178821))) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 137998104789004) (lf 12819292335) (lf 12819292335)) (node (lf 7315742765) (lf 7231871349203642138632) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 909828291610361904) (lf 3416479) (lf 3416479))) (node (node (lf 1279072873453092876) (lf 1144014369366392884) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1663051) (lf 137999044313114) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 882782497342226444) (lf 17114783927) (lf 17114783927)) (lf 1138794)) (node (node (lf 90068884532267570048622602) (lf 954865381221662778) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 135254427451590) (lf 1130500274902138922) (lf 135254427451590) (lf 135254427451590)) (node (lf 3326221) (lf 7453277320681902964756) (lf 3326221) (lf 3326221)) (lf 1144030862041055243))) (node (node (node (lf 40133852274697) (lf 12482723892) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307581975) (lf 9372063007504822370404) (lf 34638307581975) (lf 34638307581975)) (node (lf 59930162274341) (lf 7969624018563054534664) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 909817289648668704) (lf 3539285) (lf 3539285))) (node (node (lf 116558434312338) (lf 1026915279751774252) (lf 116558434312338) (lf 116558434312338)) (node (lf 12752191664) (lf 1103500665357533196) (lf 12752191664) (lf 12752191664)) (node (lf 958547) (lf 7231979435594699227144) (lf 958547) (lf 958547)) (node (lf 774702701744422923) (lf 8191246189211708604484) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 122058542669978) (lf 1117009263874179124) (lf 122058542669978) (lf 122058542669978)) (node (lf 14832672909) (lf 137999715434528) (lf 14832672909) (lf 14832672909)) (node (lf 2056315) (lf 7453340366678639755276) (lf 2056315) (lf 2056315)) (lf 1144008872681259052)) (node (node (lf 59926403964965) (lf 9150611983537613340730) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711884953) (lf 1103490772168654896) (lf 16711884953) (lf 16711884953)) (node (lf 3293467) (lf 891797393312530454) (lf 3293467) (lf 3293467)) (lf 139647305891936)))) (node (node (node (node (lf 1138821) (lf 126454038577176) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 136347495694408) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391789) (lf 108863999754262) (lf 3391789) (lf 3391789))) (node (node (lf 3020038157) (lf 12482838586) (lf 3020038157) (lf 3020038157)) (node (lf 11585104751532957843482) (lf 1130494775062216712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131407143526567) (lf 891787497707847688) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 104460584468512) (lf 3309929) (lf 3309929))) (node (node (lf 119309428007061) (lf 1116987273641525292) (lf 119309428007061) (lf 119309428007061)) (node (lf 14295802051) (lf 1130512368053829652) (lf 14295802051) (lf 14295802051)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603)) (lf 83572212711448)) (node (node (lf 10773348923200854310916) (lf 8412553067204515938358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734814781461) (lf 1130500274499485732) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529086) (lf 7010456383720266088468) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 981884783653765174))) (node (node (node (lf 872488965) (lf 83569326751768) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 116555346870356) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701903) (lf 1103503967784779846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 765696601867157530) (lf 3522871) (lf 3522871))) (node (node (lf 1433759) (lf 17046683720) (lf 1433759) (lf 1433759)) (node (lf 34638576148527) (lf 1103503963624030216) (lf 34638576148527) (lf 34638576148527)) (node (lf 1621353597059760200) (lf 891787497707929608) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 1116987273641721900) (lf 120409073868947) (lf 120409073868947)) (node (lf 126457193447558) (lf 138001460477974) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523817079) (lf 76972793446412) (lf 8523817079) (lf 8523817079)) (lf 14228217940)) (node (node (lf 127005875298467) (lf 1026920777310273590) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 1130500274633703462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1071938082556870676) (lf 3318163) (lf 3318163)) (lf 9329000520))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 1035947768177016922) (lf 3959873587) (lf 3959873587)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7305676349792728727578) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 16643981408) (lf 14161240211) (lf 14161240211)) (node (lf 17114325151) (lf 1103475376589717516) (lf 17114325151) (lf 17114325151)) (node (lf 69826438324327) (lf 6494019600652427411464) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 891809490222497840) (lf 3539325) (lf 3539325))) (node (node (lf 2214846487) (lf 116553870278708) (lf 2214846487) (lf 2214846487)) (node (lf 12175328513094792527882) (lf 1130496975293464602) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 6272631652368769122316) (lf 2039929) (lf 2039929)) (lf 17046683659)) (node (node (lf 102815948431523) (lf 1035930175722291258) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332425) (lf 1130512369530224682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 101165002719252) (lf 3260687) (lf 3260687)) (lf 1035947770123173978))) (node (node (node (lf 9740205143286557491204) (lf 786484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957927) (lf 138002266234954) (lf 101717107957927) (lf 101717107957927)) (node (lf 125909316706469) (lf 666607513789169672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 91266444738592) (lf 3473755) (lf 3473755))) (node (node (lf 84022336846697872777953286) (lf 819749696624312364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 137998105378828) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 7969876220142187741192) (lf 974899) (lf 974899)) (node (lf 819738698689216523) (lf 999906876395864132) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 2617548835) (lf 119853881704500) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 16845832224) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 7969885229540465754124) (lf 1007675) (lf 1007675)) (lf 116553870114827)) (node (node (lf 11068532859376786292772) (lf 9372062984415078187066) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133398212635) (lf 1130522265537675312) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 108856349032470) (lf 3490077) (lf 3490077)) (lf 1117018059967332363))))) (node (node (node (node (node (lf 155653) (lf 139646433312779) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 116555346772040) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357961242) (lf 1130534360165761072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211559) (lf 792723697592205334) (lf 3211559) (lf 3211559))) (node (node (lf 1138699) (lf 17046683700) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161190) (lf 1130484879457419272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892455) (lf 7010429355525432049672) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 891809487940616224) (lf 3408225) (lf 3408225))) (node (node (lf 1253401) (lf 9371765739143089799212) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 137998641659924) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 7969903241739952013320) (lf 811059) (lf 811059)) (node (lf 954846689523597323) (lf 972888577166475338) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 12013838499) (lf 136347495694388) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 138002265882656) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 81366008119316) (lf 893021) (lf 893021)) (lf 126452897726516))) (node (node (node (lf 1204359) (lf 954846689523826712) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 136347495776328) (lf 4228243499) (lf 4228243499)) (node (lf 6510321755) (lf 1130512371275055172) (lf 6510321755) (lf 6510321755)) (node (lf 3244337) (lf 891820483057057814) (lf 3244337) (lf 3244337))) (node (node (lf 253969) (lf 126456320278586) (lf 253969) (lf 253969)) (node (lf 105015911276715) (lf 134702523547656) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805189808295) (lf 693629111553441800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 999910174259494944) (lf 3457387) (lf 3457387))) (node (node (lf 972878684850651272) (lf 8486457131592242069548) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15369543813) (lf 137998642249748) (lf 15369543813) (lf 15369543813)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763)) (lf 11543863340)) (node (node (lf 125355869642914) (lf 981884780365283382) (lf 125355869642914) (lf 125355869642914)) (node (lf 102762974726248130400632852) (lf 1103489671851704356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1148555360443678910) (lf 738671705165398036) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 102263910105146))) (node (node (node (lf 2483134469) (lf 8412670144302153367576) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 9371972926716181774420) (lf 1450033) (lf 1450033)) (node (lf 14967070879) (lf 1130534361642156102) (lf 14967070879) (lf 14967070879)) (node (lf 3506491) (lf 909811792090497050) (lf 3506491) (lf 3506491))) (node (node (lf 2214731785) (lf 14227947604) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719070832476190) (lf 1103463281961631756) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61030076604459) (lf 1071931485487104008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 792726999885283370) (lf 3473785) (lf 3473785))) (node (node (lf 8043618172539877081226) (lf 1144008871808679980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166964745) (lf 134704670638102) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647)) (lf 15301927012)) (node (node (lf 1035927981531652230) (lf 1026920777712959542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16577716441) (lf 1103492970520854566) (lf 16577716441) (lf 16577716441)) (node (lf 3211529) (lf 7305658332095684329492) (lf 3211529) (lf 3211529)) (lf 1026937269984591883))) (node (node (node (lf 319495) (lf 11543511084) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 1117018059967332448) (lf 12550824083) (lf 12550824083)) (node (lf 15369789603) (lf 6124949611188743929864) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 972878684917268506) (lf 3195211) (lf 3195211))) (node (node (lf 5704458261) (lf 15435907174) (lf 5704458261) (lf 5704458261)) (node (lf 140200551833759) (lf 138001058463756) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114718439) (lf 7305703361494888349704) (lf 17114718439) (lf 17114718439)) (node (lf 3506559) (lf 108864000032838) (lf 3506559) (lf 3506559))) (node (node (lf 6375596059) (lf 7114129460) (lf 6375596059) (lf 6375596059)) (node (lf 1663173) (lf 1130512368456482842) (lf 1663173) (lf 1663173)) (node (lf 1693419988130267224) (lf 828755799320117260) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954857688331354156)) (node (node (lf 837764100167843978) (lf 9150539925943575281722) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526426865689) (lf 138000118644778) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 7969885233938512265236) (lf 3227927) (lf 3227927)) (lf 1144034161448697946)))) (node (node (node (node (lf 286731) (lf 100065759117336) (lf 286731) (lf 286731)) (node (lf 103915460010125) (lf 1026940568519524424) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610379350171) (lf 138003608961118) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 792726996127137814) (lf 3326247) (lf 3326247))) (node (node (lf 614411) (lf 119858981978166) (lf 614411) (lf 614411)) (node (lf 16711622809) (lf 74774642688008) (lf 16711622809) (lf 16711622809)) (node (lf 65427989127207) (lf 7969660047360073564168) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375461) (lf 108863999754272) (lf 3375461) (lf 3375461))) (node (node (lf 18143619768329) (lf 9150422824656682041388) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (node (lf 2056437) (lf 1071931485487693832) (lf 2056437) (lf 2056437)) (lf 83571944194072)) (node (node (lf 15235080355) (lf 1144039658134208564) (lf 15235080355) (lf 15235080355)) (node (lf 14698586323) (lf 16442523680) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 891794094777614356) (lf 2007261) (lf 2007261)) (lf 139646432870411))) (node (node (node (lf 1335435) (lf 1143997876691959832) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 8412697198885266473044) (lf 7449600047) (lf 7449600047)) (node (lf 794717) (lf 1130525565414785092) (lf 794717) (lf 794717)) (node (lf 3424565) (lf 999907975236206614) (lf 3424565) (lf 3424565))) (node (node (lf 647199) (lf 14227767368) (lf 647199) (lf 647199)) (node (lf 9224227824150619963546) (lf 1130511267736879112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108012517094375590) (lf 738665108095631368) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 765702103586127908) (lf 3285391) (lf 3285391))) (node (node (lf 6107127827) (lf 981879283209945132) (lf 6107127827) (lf 6107127827)) (node (lf 56630151028807) (lf 134701180551190) (lf 56630151028807) (lf 56630151028807)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565)) (lf 12214919222)) (node (node (lf 1368103) (lf 954863183003811894) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 1130514568150859812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 855765297221861396) (lf 3187075) (lf 3187075)) (lf 1026922976333217803))) (node (node (node (lf 10000343173) (lf 1026904284635856920) (lf 10000343173) (lf 10000343173)) (node (lf 167129056133136) (lf 9372062998708729348180) (lf 167129056133136) (lf 167129056133136)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 7305649328194964455450) (lf 3309887) (lf 3309887))) (node (node (lf 1543675923) (lf 125358956118106) (lf 1543675923) (lf 1543675923)) (node (lf 12819325103) (lf 1103466580496564236) (lf 12819325103) (lf 12819325103)) (node (lf 109412288167125515646877738) (lf 6494001586253917896712) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))) (node (node (lf 2214764557) (lf 100062001020980) (lf 2214764557) (lf 2214764557)) (node (lf 57729259970569) (lf 16845176854) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130743) (lf 765688905285763084) (lf 16712130743) (lf 16712130743)) (lf 15435874315)) (node (node (lf 58827831861283) (lf 9371981917422762115126) (lf 58827831861283) (lf 58827831861283)) (node (lf 1108007568621060294) (lf 137999850209318) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3178765) (lf 7453250299084138692628) (lf 3178765) (lf 3178765)) (lf 116557561544788))) (node (node (node (lf 1630343) (lf 136350985551916) (lf 1630343) (lf 1630343)) (node (lf 1387172460461588500) (lf 1144050653250650208) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 7453376403172240179226) (lf 3391829) (lf 3391829))) (node (node (lf 117108257235077) (lf 94562832252972) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685090993) (lf 1130512367516958732) (lf 12685090993) (lf 12685090993)) (node (lf 1958065) (lf 909828288926007304) (lf 1958065) (lf 1958065)) (node (lf 10201653272) (lf 882809987549134910) (lf 10201653272) (lf 10201653272))) (node (node (lf 12819095707) (lf 116554675683380) (lf 12819095707) (lf 12819095707)) (node (lf 1810629) (lf 137999044902938) (lf 1810629) (lf 1810629)) (node (lf 1121531563521802424) (lf 792710507210866700) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 94567328989228)) (node (node (lf 26941055131661) (lf 9371927876426256826426) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426767385) (lf 1130507971886301232) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 999880488116797460) (lf 3195163) (lf 3195163)) (lf 9329000544)))) (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (node (lf 846771849111306380) (lf 125351037239368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245001371) (lf 1130512370872401982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 909823886718533654) (lf 3260715) (lf 3260715))) (node (node (lf 1663115) (lf 12214681654) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 1103472077786349576) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 792708304429301768) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 12348882976) (lf 3506533) (lf 3506533))) (node (node (lf 48930482233353) (lf 1026915279751938092) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 138001058529300) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439)) (lf 1035911486239457304)) (node (node (lf 1351717) (lf 1144050653250650164) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1103475378200330276) (lf 1728707) (lf 1728707)) (node (lf 69826975227967) (lf 81370839957524) (lf 69826975227967) (lf 69826975227967)) (lf 100064886849590))) (node (node (node (lf 1597603) (lf 8412535036313332006936) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 9371927890719907987540) (lf 16040468655) (lf 16040468655)) (node (lf 1810645) (lf 1130534361507938372) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 1071967769371164694) (lf 3359031) (lf 3359031))) (node (node (lf 1433739) (lf 15435874376) (lf 1433739) (lf 1433739)) (node (lf 12685107373) (lf 1130514566271811592) (lf 12685107373) (lf 12685107373)) (node (lf 57731273498697) (lf 101164196823048) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 7969885242734605287460) (lf 3359091) (lf 3359091))) (node (node (lf 102815008776339) (lf 9371927868729675431980) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736546106405347334) (lf 138000520839190) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007269) (lf 101164465176588) (lf 2007269) (lf 2007269)) (lf 1105992)) (node (node (lf 10847144907794593103878) (lf 8412697182392592056374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002018649834406084) (lf 134701181108260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 972858889278324756) (lf 3252619) (lf 3252619)) (lf 1144016569262653498))) (node (node (node (lf 11074117765) (lf 1116976278525526040) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1026940568922259546) (lf 1466419) (lf 1466419)) (node (lf 1585320401457315872) (lf 1130534363252768862) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 7453232287984164061210) (lf 3195205) (lf 3195205))) (node (node (lf 12013707411) (lf 139652607492186) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 1103472078054785036) (lf 12819292319) (lf 12819292319)) (node (lf 7315693613) (lf 7305658325498614562824) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 101166881767472) (lf 3441021) (lf 3441021))) (node (node (lf 1279072873855746060) (lf 102259413696564) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 58829979639883) (lf 1130493676758532122) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023655) (lf 891789696731185164) (lf 2023655) (lf 2023655)) (lf 16644104312)) (node (node (lf 90068884532266470469812234) (lf 981886979388538938) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135254830153926) (lf 138001058709546) (lf 135254830153926) (lf 135254830153926)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383)) (lf 119853210615819))) (node (node (node (lf 9739988966106397196292) (lf 589876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512784544503578662) (lf 1144050653250650218) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 107598678076773038304280644) (lf 630578721601978376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 90166933094432) (lf 3359067) (lf 3359067))) (node (node (lf 954846693886673028) (lf 94565113954348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12617973936) (lf 1103503963892465676) (lf 12617973936) (lf 12617973936)) (node (lf 1007735) (lf 7453340364479616499720) (lf 1007735) (lf 1007735)) (node (lf 83571943833624) (lf 891820485338775620) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 6509830169) (lf 1144030862041055284) (lf 6509830169) (lf 6509830169)) (node (lf 120959836651660) (lf 137999849668640) (lf 120959836651660) (lf 120959836651660)) (node (lf 1040507) (lf 7453367388276404027404) (lf 1040507) (lf 1040507)) (lf 100059182432267)) (node (node (lf 59926403964941) (lf 9371972912422530613306) (lf 59926403964941) (lf 59926403964941)) (node (lf 136354006204568) (lf 1130512369932877872) (lf 136354006204568) (lf 136354006204568)) (node (lf 3375389) (lf 909811792090447894) (lf 3375389) (lf 3375389)) (lf 1035953267681312868)))) (node (node (node (node (lf 1204357) (lf 10201415704) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 139646433230920) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 134702925938750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457325) (lf 111063023042582) (lf 3457325) (lf 3457325))) (node (node (lf 9887652990688889487364) (lf 116560715481146) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11585104749883086422042) (lf 1103475376321282056) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 127008828350631) (lf 909801896485765128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342697) (lf 891820483057057824) (lf 3342697) (lf 3342697))) (node (node (lf 119309428007049) (lf 1144008871808401452) (lf 119309428007049) (lf 119309428007049)) (node (lf 15369543875) (lf 1130514567077117972) (lf 15369543875) (lf 15369543875)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419)) (lf 1116976279532273688)) (node (node (lf 10773348927598900822020) (lf 8486340043499488362550) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51133264076869) (lf 134702523777060) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902398014) (lf 7231817312605183361044) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 100064887046198))) (node (node (node (lf 1409359877) (lf 1026904284635660312) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1117009263874277460) (lf 12819226791) (lf 12819226791)) (node (lf 69825364451407) (lf 1130525565549002822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 101165404782618) (lf 3359035) (lf 3359035))) (node (node (lf 95668115947654) (lf 119860995244116) (lf 95668115947654) (lf 95668115947654)) (node (lf 34638576148511) (lf 1130525561388253192) (lf 34638576148511) (lf 34638576148511)) (node (lf 61030211084363) (lf 909801896485847048) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 7453367402570055188518) (lf 3375481) (lf 3375481))) (node (node (lf 837756402512576650) (lf 1144008871808598060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 48933166964805) (lf 134703328296982) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495)) (lf 14630871130)) (node (node (lf 127005875364007) (lf 1035927976699232310) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834291348) (lf 1130507971215212582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935)) (lf 136348770959432))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 9371981937213971415130) (lf 12550856883) (lf 12550856883)) (node (lf 7181475939) (lf 630578716099051528) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743))) (node (node (lf 945853788618653843) (lf 126459138850916) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911309471) (lf 1130496974353940492) (lf 105015911309471) (lf 105015911309471)) (node (lf 69826438324303) (lf 7305676339897124077576) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359103) (lf 972881985465417790) (lf 3359103) (lf 3359103))) (node (node (lf 4228128799) (lf 119852807815220) (lf 4228128799) (lf 4228128799)) (node (lf 12175328519692063694858) (lf 1130500273828397082) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66528440295513) (lf 7453223273088327909388) (lf 66528440295513) (lf 66528440295513)) (lf 17046790270)) (node (node (lf 102816082649251) (lf 102261695512634) (lf 102816082649251) (lf 102816082649251)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7453340371076686266388) (lf 3293455) (lf 3293455)) (lf 1035947770391609434))) (node (node (node (lf 9740205143287027277830) (lf 15301640244) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015777091751) (lf 138003608412254) (lf 105015777091751) (lf 105015777091751)) (node (lf 134155788370116) (lf 6124985639985762959368) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490139) (lf 101166478606368) (lf 3490139) (lf 3490139))) (node (node (lf 10256524826167014998022) (lf 8412535047308448284716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 1007715) (lf 882780300735184904) (lf 1007715) (lf 1007715)) (node (lf 819738704393715736) (lf 1071964470836527172) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 2885984291) (lf 1117012562409111604) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 138001460477984) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 7969903243938975268876) (lf 2089211) (lf 2089211)) (lf 116557561364532)) (node (node (lf 11068532857727317475340) (lf 981901273039798344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909905947) (lf 1103503966308384816) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522845) (lf 111055640723478) (lf 3522845) (lf 3522845)) (lf 1117018061242564708))))) (node (node (node (node (node (lf 286725) (lf 1144050653250650123) (lf 286725) (lf 286725)) (node (lf 103915460059277) (lf 1117009263874179144) (lf 103915460059277) (lf 103915460059277)) (node (lf 104576584825608357357895706) (lf 138001461477438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227943) (lf 909817289648668694) (lf 3227943) (lf 3227943))) (node (node (lf 106507) (lf 102266795671606) (lf 106507) (lf 106507)) (node (lf 12416639129) (lf 134699301388296) (lf 12416639129) (lf 12416639129)) (node (lf 57731273482279) (lf 7231790284410349322248) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440993) (lf 909823886718533664) (lf 3440993) (lf 3440993))) (node (node (lf 18143619768341) (lf 837764093523214380) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1103472078591655956) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 909801898499457032) (lf 679987) (lf 679987)) (node (lf 954846693215076376) (lf 999917871512141912) (lf 954846693215076376) (lf 954846693215076376))) (node (node (lf 15235063971) (lf 139646433230900) (lf 15235063971) (lf 15235063971)) (node (lf 6107586627) (lf 134704670638112) (lf 6107586627) (lf 6107586627)) (node (lf 1711434936395595868) (lf 747678904554274836) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136348502523956))) (node (node (node (lf 1335431) (lf 83569326587928) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 139646433312840) (lf 7449468971) (lf 7449468971)) (node (lf 6241869909) (lf 1130514570298343492) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 107759119400982) (lf 3309873) (lf 3309873))) (node (node (lf 385041) (lf 12483117114) (lf 385041) (lf 385041)) (node (lf 105015911211163) (lf 138001058430984) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846534) (lf 828747002958528520) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342701) (lf 118754235842592) (lf 3342701) (lf 3342701))) (node (node (lf 118759605084296) (lf 954857686116761644) (lf 118759605084296) (lf 118759605084296)) (node (lf 1026937276495052932) (lf 1130534358286712852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691)) (lf 1105972)) (node (node (lf 125355399856260) (lf 100062001168438) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726246480931749908) (lf 1130511269615927332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1148555360443547838) (lf 765693303332274196) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 954865381221548043))) (node (node (node (lf 4630683653) (lf 9150539907251877609496) (lf 4630683653) (lf 4630683653)) (node (lf 1369121227842879504) (lf 1035944469642133588) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140202699612319) (lf 1130525565817438282) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522875) (lf 84669374922778) (lf 3522875) (lf 3522875))) (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070564040734) (lf 1130484879725854732) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 109412288176133265261609034) (lf 6272631650169745866760) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506553) (lf 909828291207708714) (lf 3506553) (lf 3506553))) (node (node (lf 2214813717) (lf 9372062976718496792620) (lf 2214813717) (lf 2214813717)) (node (lf 57729259986953) (lf 134705073340438) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114800375) (lf 7231817308207136849932) (lf 17114800375) (lf 17114800375)) (lf 15301640203)) (node (node (lf 8486322024707295297670) (lf 9150611981338590085174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577667271) (lf 1130514568285077542) (lf 16577667271) (lf 16577667271)) (node (lf 3227913) (lf 7453232284685629177876) (lf 3227913) (lf 3227913)) (lf 1026937272601968724))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (node (lf 1387172460461703204) (lf 1144039658134208608) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 7453340374375221149722) (lf 3293515) (lf 3293515))) (node (node (lf 46732801155093) (lf 136354877866086) (lf 46732801155093) (lf 46732801155093)) (node (lf 9371806279240076607646) (lf 1130507969470382092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 111063023288394) (lf 3539327) (lf 3539327))) (node (node (lf 4228112407) (lf 136347495497780) (lf 4228112407) (lf 4228112407)) (node (lf 1810635) (lf 1130514567479771162) (lf 1810635) (lf 1810635)) (node (lf 136905775325369) (lf 7453250294686092181516) (lf 136905775325369) (lf 136905775325369)) (lf 981879286095626284)) (node (node (lf 837765199679471754) (lf 8412697184591615311930) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526963769417) (lf 1130534359763107882) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079)) (lf 126452897726560)))) (node (node (node (node (lf 548875) (lf 102264782405656) (lf 548875) (lf 548875)) (node (lf 846773498580123812) (lf 1035947767908483144) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510733373595) (lf 16443179112) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 101166478606358) (lf 3162411) (lf 3162411))) (node (node (lf 1155211) (lf 12214599734) (lf 1155211) (lf 1155211)) (node (lf 136351858475160) (lf 134699301470216) (lf 136351858475160) (lf 136351858475160)) (node (lf 57731273252903) (lf 8191020976244990836744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 111063023042592) (lf 3391845) (lf 3391845))) (node (node (lf 48930482233367) (lf 954857684640268332) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 666609712141336588) (lf 2007267) (lf 2007267)) (lf 83569326358539)) (node (node (lf 12013887651) (lf 1117019159478976564) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 16845176864) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 909808493555531796) (lf 2007229) (lf 2007229)) (lf 837769590141796359))) (node (node (node (lf 1597579) (lf 819738699897421848) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 8486484175180238897236) (lf 11879702699) (lf 11879702699)) (node (lf 761941) (lf 107759992111172) (lf 761941) (lf 761941)) (node (lf 3473717) (lf 108858631045142) (lf 3473717) (lf 3473717))) (node (node (lf 647215) (lf 14630469704) (lf 647215) (lf 647215)) (node (lf 9224218816401005428890) (lf 1103490769484300296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108016365720617126) (lf 747672307484590088) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309935) (lf 792723701350400036) (lf 3309935) (lf 3309935))) (node (node (lf 6107389979) (lf 8412697176895033917484) (lf 6107389979) (lf 6107389979)) (node (lf 12027628456416746422278) (lf 137999715434518) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 958549) (lf 738667307118805004) (lf 958549) (lf 958549)) (lf 12214951990)) (node (node (lf 56628540137507) (lf 8412670160794827784246) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510599237781) (lf 1103500666968145956) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 882786895388737556) (lf 3195139) (lf 3195139)) (lf 102261695397899))) (node (node (node (lf 11074084997) (lf 1116976278525444120) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 1026940568519573594) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401457348696) (lf 134704670769240) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 7453223280784909303834) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (node (lf 12819325087) (lf 1130488178260787212) (lf 12819325087) (lf 12819325087)) (node (lf 109412288176132714901618730) (lf 828753600028393480) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3375485) (lf 882798992432857130) (lf 3375485) (lf 3375485))) (node (node (lf 1279072873855795220) (lf 1026920777309929524) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 57730333745161) (lf 138004682096662) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114783975) (lf 792710503452639244) (lf 17114783975) (lf 17114783975)) (lf 15436177510)) (node (node (lf 90067113590792198824411146) (lf 1116992771199942710) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122060287918278) (lf 1130534359494672422) (lf 122060287918278) (lf 122060287918278)) (node (lf 3195149) (lf 765693307493105684) (lf 3195149) (lf 3195149)) (lf 1117009264881107028))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1117018059967381604) (lf 1499191) (lf 1499191)) (node (lf 59930430971941) (lf 7305541231908302716936) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424597) (lf 909811794104107034) (lf 3424597) (lf 3424597))) (node (node (lf 83572884127876) (lf 981879282806980652) (lf 83572884127876) (lf 83572884127876)) (node (lf 12752224440) (lf 1103492968776024076) (lf 12752224440) (lf 12752224440)) (node (lf 1949872) (lf 972878683709308936) (lf 1949872) (lf 1949872)) (node (lf 10200743947) (lf 972881980096708670) (lf 10200743947) (lf 10200743947))) (node (node (lf 14966579355) (lf 1026937269984591924) (lf 14966579355) (lf 14966579355)) (node (lf 1613965) (lf 1130534358689366042) (lf 1613965) (lf 1613965)) (node (lf 1121531563521802424) (lf 909828289194442764) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116987273641295883)) (node (node (lf 59926672416811) (lf 1026922976333529146) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711885013) (lf 1103489672657010736) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 1071938082557460500) (lf 3244315) (lf 3244315)) (lf 136347495694347)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201333784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 126450683084872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410684874907) (lf 1130514569895690302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 96764002959382) (lf 3309867) (lf 3309867))) (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909034) (lf 1130493675550572552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 101164196741128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 891817184522125344) (lf 3539301) (lf 3539301))) (node (node (lf 101715094446217) (lf 1035922479140896812) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953868501719538221060) (lf 1130507970007253012) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651)) (lf 83571944275992)) (node (node (lf 55528894341157) (lf 837769591081353270) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728659) (lf 1130496975964553252) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 6272586620770541846548) (lf 69826438225983) (lf 69826438225983)) (lf 954863185889493046))) (node (node (node (lf 7158066364012550996100) (lf 837753098406936600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 1026937269984690260) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 1130514570432561222) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 118754235842582) (lf 3408183) (lf 3408183))) (node (node (lf 1302663) (lf 868424) (lf 1302663) (lf 1302663)) (node (lf 1548461) (lf 1103500665089097736) (lf 1548461) (lf 1548461)) (node (lf 66527500755017) (lf 855758700152094728) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 7453250308979743342630) (lf 3391859) (lf 3391859))) (node (node (lf 120407194820755) (lf 1026915279752134700) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736546106338197510) (lf 16443179030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007253) (lf 891789696731103244) (lf 2007253) (lf 2007253)) (lf 1138760)) (node (node (lf 10847144912193109417990) (lf 8486484158687564480566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 999880487445200916) (lf 3260675) (lf 3260675)) (lf 9328918600))) (node (node (node (lf 13221601413) (lf 1143997876692402200) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9150612001129799385178) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401323098144) (lf 134706147213416) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162439) (lf 6494019610548032061466) (lf 3162439) (lf 3162439))) (node (node (lf 14161191059) (lf 15301640288) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 1130493675819008012) (lf 17114325175) (lf 17114325175)) (node (lf 1639370194860933164) (lf 7453232278088559411208) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3473789) (lf 7453367408067613327408) (lf 3473789) (lf 3473789))) (node (node (lf 1302559) (lf 102261024309300) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 1130494776270176282) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577781943) (lf 909804095509102604) (lf 16577781943) (lf 16577781943)) (lf 16643981323)) (node (node (lf 90068884532267569981440010) (lf 102261024423994) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254830104774) (lf 1130507971483648042) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535)) (lf 119856096346202))) (node (node (node (lf 79791760533807327459983364) (lf 14227767348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512784544503578646) (lf 138000118751274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 107598678076773038304280612) (lf 666607513118081032) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 891803990382395424) (lf 3391835) (lf 3391835))) (node (node (lf 116558232961156) (lf 1116987273641361452) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 1130525561656688652) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947)) (node (lf 83572212269080) (lf 909834883848290372) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 10625756950164884619280) (lf 119853210615860) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 138000118136864) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 882782499758440460) (lf 1007723) (lf 1007723)) (lf 102258474123275)) (node (node (lf 26941055082509) (lf 1035930175990972474) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 1130514568956166192) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 96760244731926) (lf 3391773) (lf 3391773)) (lf 125353654567012)))) (node (node (node (node (lf 1335429) (lf 136349643374616) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 125351439925320) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 138001460822078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 118759604551702) (lf 3522861) (lf 3522861))) (node (node (lf 11610988677) (lf 119859250413626) (lf 11610988677) (lf 11610988677)) (node (lf 105016045559979) (lf 1130496974085505032) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805726941383) (lf 972852292208476168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359083) (lf 107759119400992) (lf 3359083) (lf 3359083))) (node (node (lf 101165338624136) (lf 8043735273822407524396) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377182403) (lf 1103500665894404116) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403)) (lf 1143997877296545816)) (node (node (lf 125905692565667) (lf 837769593363054646) (lf 125905692565667) (lf 125905692565667)) (node (lf 51133264076821) (lf 101166076616740) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544365527102) (lf 7305604288900155785236) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1026920777309929483))) (node (node (node (lf 2483101701) (lf 1116976278525247512) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1144030862041153620) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451359) (lf 108859503738950) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391803) (lf 855768595756744730) (lf 3391803) (lf 3391803))) (node (node (lf 1140957193) (lf 14227865684) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 134699302060040) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030211084331) (lf 972852292208558088) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408249) (lf 882796793409601574) (lf 3408249) (lf 3408249))) (node (node (lf 981871590588432522) (lf 9150611975841031946284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57729259987013) (lf 138001863180310) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 6272586616372495335436) (lf 8121147447) (lf 8121147447)) (lf 1106016)) (node (node (lf 819750800901554310) (lf 100062672453686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14967054547) (lf 1103489671985922086) (lf 14967054547) (lf 14967054547)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567)) (lf 139647305891912))) (node (node (node (lf 1105927) (lf 11543314476) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 1117012562409242714) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 5682227753418909384712) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7969759136447480545306) (lf 3293511) (lf 3293511))) (node (node (lf 1220629) (lf 15301689444) (lf 1220629) (lf 1220629)) (node (lf 140200551866551) (lf 1103478675124649996) (lf 140200551866551) (lf 140200551866551)) (node (lf 69826438291535) (lf 7453250292487068925960) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 6443040820) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 138001058578458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872496543863466164312) (lf 738667311682322444) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 94561490010123)) (node (node (lf 6862972516324592599178) (lf 1144016568389795898) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332287332377) (lf 1130522265135022122) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 7305793440084505690132) (lf 3326223) (lf 3326223)) (lf 119853881704459))) (node (node (node (lf 83572078723204) (lf 15435874356) (lf 83572078723204) (lf 83572078723204)) (node (lf 9076653869361651925158) (lf 1103458883646619656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155788370084) (lf 6272559592575707807752) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539291) (lf 891806189405683744) (lf 3539291) (lf 3539291))) (node (node (lf 10256632912558071889926) (lf 8486322023603420708908) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 137998641578004) (lf 13356277955) (lf 13356277955)) (node (lf 1007699) (lf 8781532959386884407304) (lf 1007699) (lf 1007699)) (node (lf 837753097467133963) (lf 8191327255104513048646) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 2886000675) (lf 125351037239348) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 134703328296992) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 909804097522712588) (lf 2056411) (lf 2056411)) (lf 119852807651339)) (node (node (lf 97318390292645) (lf 116554675683400) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 1130525564072607792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 118753161642006) (lf 3244321) (lf 3244321)) (lf 1144039658134208523))))) (node (node (node (node (node (lf 548869) (lf 94568200896536) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 1144030862041055304) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584816600607743361050) (lf 134703329247300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260711) (lf 909818389160312854) (lf 3260711) (lf 3260711))) (node (node (lf 221195) (lf 12214403126) (lf 221195) (lf 221195)) (node (lf 16711622839) (lf 137997836271624) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 96764002959392) (lf 3490145) (lf 3490145))) (node (node (lf 13745439023113) (lf 837764095133827116) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 738671711003901972) (lf 14161600707) (lf 14161600707)) (node (lf 111830139851395718072385586) (lf 8191327221019652587528) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981868290710913048)) (node (node (lf 11476983971) (lf 125351439925300) (lf 11476983971) (lf 11476983971)) (node (lf 6107586579) (lf 134705073340448) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 792714901499068436) (lf 2056413) (lf 2056413)) (lf 136347495333899))) (node (node (node (lf 1597575) (lf 1026904284635496472) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 1144050653250650184) (lf 4228243495) (lf 4228243495)) (node (lf 761947) (lf 1103500669115629636) (lf 761947) (lf 761947)) (node (lf 3375413) (lf 909835981346619414) (lf 3375413) (lf 3375413))) (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (node (lf 9224227824150620029098) (lf 1130507969201946632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365720846502) (lf 7305604282303086018568) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162479) (lf 7453232293481722200100) (lf 3162479) (lf 3162479))) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 137999044263958) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 425995)) (node (node (lf 1026915284114751620) (lf 1026920777310076982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400518164) (lf 1103490771363348516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555359906676926) (lf 792714901499150356) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 954865384912748602))) (node (node (node (lf 4630814725) (lf 9371900836136794882072) (lf 4630814725) (lf 4630814725)) (node (lf 1369121227842879504) (lf 1117009263874359380) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 17114587295) (lf 134703731245130) (lf 17114587295) (lf 17114587295)) (node (lf 3244351) (lf 6272631660065350516762) (lf 3244351) (lf 3244351))) (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (node (lf 96114251522628260181950494) (lf 134699569823756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 109412288176133265261609002) (lf 6493992579054663139336) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539321) (lf 972878685991010346) (lf 3539321) (lf 3539321))) (node (node (lf 2214813709) (lf 100060390408244) (lf 2214813709) (lf 2214813709)) (node (lf 57730333745221) (lf 138003608223766) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791)) (lf 15301959780)) (node (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 14967005383) (lf 1130522264866586662) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 747678908983590932) (lf 3260681) (lf 3260681)) (lf 1035944471588290644))) (node (node (node (lf 1122439) (lf 126455380754476) (lf 1122439) (lf 1122439)) (node (lf 1387172460461703188) (lf 136347495776352) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 7305793443383040573466) (lf 3342667) (lf 3342667))) (node (node (lf 5704687637) (lf 16643981418) (lf 5704687637) (lf 5704687637)) (node (lf 12819341497) (lf 1103489670241091596) (lf 12819341497) (lf 12819341497)) (node (lf 17114718383) (lf 882806691161735176) (lf 17114718383) (lf 17114718383)) (node (lf 83571943604235) (lf 118759604682840) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 6375596055) (lf 139646433034292) (lf 6375596055) (lf 6375596055)) (node (lf 1663117) (lf 1130522264061280282) (lf 1663117) (lf 1663117)) (node (lf 136905708437720) (lf 765688909446594572) (lf 136905708437720) (lf 136905708437720)) (lf 1035922481624170540)) (node (node (lf 1417261) (lf 8486484160886587736122) (lf 1417261) (lf 1417261)) (node (lf 53332287234073) (lf 134702523875376) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 8781541973183208931348) (lf 3293463) (lf 3293463)) (lf 126453166162016)))) (node (node (node (node (lf 286739) (lf 10201137176) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 119853881704520) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066955) (lf 138004682702958) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 909820588183601174) (lf 3195179) (lf 3195179))) (node (node (lf 1269899) (lf 125356540198966) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 74775045341192) (lf 1531963) (lf 1531963)) (node (lf 61029808365607) (lf 666607518621007880) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424613) (lf 118759604551712) (lf 3424613) (lf 3424613))) (node (node (lf 48929945346057) (lf 981879282807144492) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 1103478675661520916) (lf 1613893) (lf 1613893)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251)) (lf 1026904286984699928)) (node (node (lf 15235113123) (lf 136347495776308) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 138004682096672) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 972858889278242836) (lf 1810621) (lf 1810621)) (lf 837769590141796363))) (node (node (node (lf 1335443) (lf 7822239225953552613400) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 981901274113589332) (lf 11879702695) (lf 11879702695)) (node (lf 14832853205) (lf 134703328591940) (lf 14832853205) (lf 14832853205)) (node (lf 3506485) (lf 972888576092618774) (lf 3506485) (lf 3506485))) (node (node (lf 81605370723245044590002182) (lf 786504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9224227823600260169882) (lf 1130512367248523272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 765686706262507528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342703) (lf 909828290805055524) (lf 3342703) (lf 3342703))) (node (node (lf 50031738740763) (lf 8486484153190006341676) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 137999849668630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958517) (lf 765688905285681164) (lf 958517) (lf 958517)) (lf 12482723851)) (node (node (lf 56628540203047) (lf 8486457137089800208438) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311307415701) (lf 1103503965503078436) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 891794094777696276) (lf 3219847) (lf 3219847)) (lf 1116994970222805003))) (node (node (node (lf 13221568645) (lf 1143997876692320280) (lf 13221568645) (lf 13221568645)) (node (lf 1450159) (lf 119853881753690) (lf 1450159) (lf 1450159)) (node (lf 12986944728738600517664) (lf 134705073422430) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 14630600794) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 134699569905676) (lf 17114325179) (lf 17114325179)) (node (lf 7315742821) (lf 7010510420318724866056) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 909820590197129258) (lf 3391869) (lf 3391869))) (node (node (lf 1279072873855795212) (lf 1035927976698888244) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12101532535098123517960) (lf 134700509429786) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2089207) (lf 855760899175350284) (lf 2089207) (lf 2089207)) (lf 1106026)) (node (node (lf 90068884478223274941366282) (lf 1144014369366818870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254830153938) (lf 1103478677137915946) (lf 135254830153938) (lf 135254830153938)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301)) (lf 1117009263874179083))) (node (node (node (lf 40133852209157) (lf 12214255668) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638307680295) (lf 1144039658134257764) (lf 34638307680295) (lf 34638307680295)) (node (lf 57731139018789) (lf 7453115184498247565320) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 765702099425329184) (lf 3490133) (lf 3490133))) (node (node (lf 954846693886673028) (lf 94564442865708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12752224432) (lf 1130514566540247052) (lf 12752224432) (lf 12752224432)) (node (lf 958563) (lf 101164197412872) (lf 958563) (lf 958563)) (node (lf 10201686040) (lf 7969885260326791331908) (lf 10201686040) (lf 10201686040))) (node (node (lf 14966841503) (lf 116555346772020) (lf 14966841503) (lf 14966841503)) (node (lf 1810573) (lf 134701180551200) (lf 1810573) (lf 1810573)) (node (lf 136905573990584) (lf 101164465848332) (lf 136905573990584) (lf 136905573990584)) (lf 1116987274916986924)) (node (node (lf 24741897609229) (lf 1026922976736215098) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368537) (lf 1130511270421233712) (lf 14564368537) (lf 14564368537)) (node (lf 3277083) (lf 101165404733462) (lf 3277083) (lf 3277083)) (lf 139646433230859)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 7114326088) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 1130522266477199422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326251) (lf 107764488110102) (lf 3326251) (lf 3326251))) (node (node (lf 24740152582149) (lf 139650191573046) (lf 24740152582149) (lf 24740152582149)) (node (lf 11585104751532957909018) (lf 1103473177297993736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143526599) (lf 882780298318888968) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506535) (lf 909831583300042784) (lf 3506535) (lf 3506535))) (node (node (lf 119307280490633) (lf 94565114118188) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940565910847266820) (lf 1103489670777962516) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635)) (lf 83569997447179)) (node (node (lf 10773132750418740527108) (lf 8043618185729653817398) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 828747003763834900) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 981884780365135883))) (node (node (node (lf 1089541) (lf 954846689523990552) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1035944469373648980) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 1103500669249847366) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 122052770775062) (lf 3424567) (lf 3424567))) (node (node (lf 1433735) (lf 16643981384) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 1130522262853320712) (lf 1564735) (lf 1564735)) (node (lf 66527500738633) (lf 882780298318970888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 909828290939273254) (lf 3424627) (lf 3424627))) (node (node (lf 120409073901723) (lf 94565114314796) (lf 120409073901723) (lf 120409073901723)) (node (lf 15503777987) (lf 16845832214) (lf 15503777987) (lf 15503777987)) (node (lf 2023543) (lf 909804095509020684) (lf 2023543) (lf 2023543)) (lf 14228185172)) (node (node (lf 88859811120685952352403462) (lf 981884781439172662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9002984002601856041108) (lf 1130496976098770982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 81370840039444) (lf 3293443) (lf 3293443)) (lf 125353654517832))) (node (node (node (lf 11074183301) (lf 11543150636) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 9371972930014716657754) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 138004682096744) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 828755800259641370) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 868448) (lf 12013756563) (lf 12013756563)) (node (lf 17114325167) (lf 1130494775330652172) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 882802290967740464) (lf 3506557) (lf 3506557))) (node (node (lf 2214846491) (lf 1116994970222805044) (lf 2214846491) (lf 2214846491)) (node (lf 12175256455500754599946) (lf 765696606900404250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023607) (lf 76972793528332) (lf 2023607) (lf 2023607)) (lf 16644137080)) (node (node (lf 102816082665643) (lf 1026922976333332538) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 1130511270018580522) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 909828289731313684) (lf 3244303) (lf 3244303)) (lf 1026940568519524363))) (node (node (node (lf 9740205138888510980100) (lf 14630469684) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015777091763) (lf 138001460928574) (lf 105015777091763) (lf 105015777091763)) (node (lf 107598678076771388835266596) (lf 5682263782215928414216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 909818389160312864) (lf 3440987) (lf 3440987))) (node (node (lf 116558434312324) (lf 819749695013699628) (lf 116558434312324) (lf 116558434312324)) (node (lf 4765294659) (lf 134699570495500) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 7453367386077380771848) (lf 974931) (lf 974931)) (node (lf 819738704125280280) (lf 972885278631592004) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 1335331) (lf 1026940568519524404) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 138000520839200) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707)) (lf 116557292929076)) (node (node (lf 59926672416805) (lf 1144016568390074426) (lf 59926672416805) (lf 59926672416805)) (node (lf 52233044189211) (lf 1103500667773452336) (lf 52233044189211) (lf 52233044189211)) (node (lf 3440925) (lf 12348293142) (lf 3440925) (lf 3440925)) (lf 1117018060974129252)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 1117018059967332424) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 1130534361105285182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 12348882966) (lf 3178801) (lf 3178801))) (node (node (lf 94567463469188) (lf 12483035194) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916399648923) (lf 1103478674856214536) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805726941351) (lf 999873890375352328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 972886377069330464) (lf 3391851) (lf 3391851))) (node (node (lf 118757524668552) (lf 954857685445673004) (lf 118757524668552) (lf 118757524668552)) (node (lf 15369674949) (lf 1130525562193559572) (lf 15369674949) (lf 15369674949)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371)) (lf 11543085063)) (node (node (lf 125905692565637) (lf 9371783759039157452854) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132995510293) (lf 138001058660388) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773386943) (lf 7453178241490100633620) (lf 140203773386943) (lf 140203773386943)) (lf 100062672109579))) (node (node (node (lf 4630585349) (lf 8043735262827291246616) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 1026937270387376212) (lf 16040583343) (lf 16040583343)) (node (lf 12913288357382577569822) (lf 134703462809670) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440955) (lf 882790193923620890) (lf 3440955) (lf 3440955))) (node (node (lf 2214731789) (lf 125358553464916) (lf 2214731789) (lf 2214731789)) (node (lf 69823216672815) (lf 137997836943368) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930564976683) (lf 999873890375434248) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424633) (lf 891803992664358950) (lf 3424633) (lf 3424633))) (node (node (lf 981886983952621706) (lf 9371972904725949218860) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 40136939708425) (lf 138001997414422) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 6493947545257412608012) (lf 8523800679) (lf 8523800679)) (lf 786443)) (node (node (lf 1035923583015338118) (lf 1144014369366736950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564352199) (lf 1130511269750145062) (lf 14564352199) (lf 14564352199)) (node (lf 3383707) (lf 7453223277486374420500) (lf 3383707) (lf 3383707)) (lf 981901276328181844))) (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 1144034160576118874) (lf 12282388627) (lf 12282388627)) (node (lf 15504023779) (lf 630578716770140168) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 7453277323980437848090) (lf 3342663) (lf 3342663))) (node (node (lf 29138736029715) (lf 136354743648356) (lf 29138736029715) (lf 29138736029715)) (node (lf 140200551866543) (lf 1130500272888872972) (lf 140200551866543) (lf 140200551866543)) (node (lf 13503516619794991923246) (lf 7010555456314998652936) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408255) (lf 107764488405060) (lf 3408255) (lf 3408255))) (node (node (lf 2080595991) (lf 125351037042740) (lf 2080595991) (lf 2080595991)) (node (lf 14698504387) (lf 1130507970409906202) (lf 14698504387) (lf 14698504387)) (node (lf 1693419988264583272) (lf 7453232280287582666764) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 819749693805658123)) (node (node (lf 783720904639398026) (lf 8043735281518988918842) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 882786897804951572) (lf 3162391) (lf 3162391)) (lf 119856096428122))) (node (node (node (lf 9195012228) (lf 868404) (lf 9195012228) (lf 9195012228)) (node (lf 1107989974287311026) (lf 1130480481410842632) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1099004218327990436) (lf 6493920521460625080328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 909820588183601184) (lf 3277151) (lf 3277151))) (node (node (lf 10256632915856673923078) (lf 819749697295401004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 1103466581033435156) (lf 13624713411) (lf 13624713411)) (node (lf 1007667) (lf 7969885227341442498568) (lf 1007667) (lf 1007667)) (node (lf 83572212432920) (lf 972886378143219782) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 11208532131) (lf 126450683084852) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 138001863180320) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 972854492306014220) (lf 2056379) (lf 2056379)) (lf 125353386082356)) (node (node (lf 97318390292621) (lf 1026937269984591944) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033349713947) (lf 134701986414640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 6979584022) (lf 3195173) (lf 3195173)) (lf 1117019160485757030))))))
set_option maxRecDepth 524288 in
private def p26731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec2ee45b98c0218242d585b90b8219747ef500b8bae02ba804c0af0ba6175c2d585b30b8219647efcfdf00ed401e35c8658a00b018c0328bc0a00705dc0f2500182fa06ca7ffc2fb06693ff67b98237005e07927fdc57d06f20df47fccbf51e7a2fca56ac0c9019e3eb45ac40a1981e028456a8ba49fef2d8c79e8b649feb01cc00180f89fe717347eac6cb0c413f3e025807c9f7f024c05d4ad59f763e4411d80690afe15f42bd827b05ca06f4058815502de05ac019817702fe0d847df8ad516ee2d6c7d0c14715bd2b560308fd51f423f3c0f481eb15a93e860308fa09fab2b6c5ac814716e93efe0588f911f7e2cc2050c23b00d202840bf8fd517493fbe7f780ae9fd73fac0574ff18d72178a7f7c5e31fdb1ae42eb4feb8bb23cb407c4fe9815e175c7f3c5b30bc60402124c2491fcb16e43124fe39fc22da40b38b269fc3057c0b18b469fbf001c1974fdd810e02245ac4fd382fe3f3602981a0814308ec2bf857b01423f327e8cb5902be2cc27c4c08d1f0d2c2636485de81433f4411d808d1f12303c0aa816f02d63f4c044822501422c225ccc049013d2c260348b99165a2d4c5b88bb1018e0dfc7db8103020a042c5848a9500a201f2050cc0f047602347c48fd11fa605ac0b7857d01422d6c5fe836717ea130c1fe88ce9f6f01847db4fdb820601f27ecc061007a030c0858f8b80e602bc7c585c08143303c11d808d1f123f447e9817b02d605bc0aa8589041a01a40f48fd51fb202840638fcf06ce2e0a7ecc22501123f6430f85ab0ba62cdc605806106fe02ba7ecc225048d3f5e11d80691fab09ec0de4fd3847601a40de827b17a53f462c4823b011a3e24106801d013d3f3e11280890afa0de42618931039e183c2d785d5015e031c5a883fd17113f36172827b17493efe0178fad006615f40b7836116662cb45938b41168e07a426183fd12612e962c482f291532e9454a833f1751228e2bf857b039222a426c88a29f4308940448bf517562e0c62281e9018e0dfc7c64f898afe3f32607c5890afe3e247df808d181e06a411d8fa1041a3f360c381e4986705ec044836d06ce30cc625804705f200520d4c1a91f993f0e1368fc29f9b3f347d08c029f9b303c5e68fbf011a3e240f385890afe090c106823703ca00bc7d68b6d010e3f347e580c7171d3f362bf82371f7e02340f280251f0a02ec0b78c529f97086c0318f8c981f3efc7c481e70406081c5f28c0301120864607815502de314c5a68b8f1f0a01840638f8c981f3efc7c482070b1215fc2bd8c0f04760b947d1c27b05e5303e7df8f89040e300c6078ac1018a080c5f28bcd02fa018c7ca8b6d043202240f382450c3e16ac1b683670b5218346198c4b039a00fc17c812900293dee7d18600981f3efc7ca8b6d00a6303c033807d022a3dec5c74fc982be03e27e3c23b05013f162d585df01f53f0e1228f3903613f0636486009f7f3e247d08fbb8b1215fc1088215012208dc7dd4fbd842a3eee0c081e49f731b2432a4fb18d9617527c4cf89181d2c965928147011a2bea7c4cf8905d2300a7c4cf9117ca3e240f48bb503d63ec457d4fb7819e3ed605785d71f6716cc2f180fa9f63014c7d7c08d013d3eb60b58f729f57014c04f4fa98bca1aac3034fa781f201cc7d2c5df1f471b242e04fa185d2303a7c8c57f01223e427cfc09306c13e762dc86089f1315f428e851310c23e240b7816b18a62db41fe8c4b1f373cf41ea4f99809201f234fc6d10d3d3e263918f89171d3e5e30480af0b72176a7c8c23703c106a67c88b8e8347068c00e81a89f2b15fc2be8f93811e04fa7c8c15916993e3e0be81b09f1b0914057861f1f171b242e94f898afe15f4592813f16d92c960a28147164a2bec7c3c051013d3e162be837b06ee3e0e6218f3d18953e062bf857b016a02dc1724f7f9ef22ed27bec57d0af621b4430843710c53dee0a28b249ef305fc0de4f77803e00cc0d04f75809e3c7a2dfc6db0b7e1b3636685849ee715fc2be8f71811e050a787c5391e1d18e627185a28b7b16f431c4f5f9ebe18ea0c5c53507da15aa0c4c1890316149a7b7c53b096a15727b6c12d02993dae29c8f629ed31af4314c6d10c513d9e2a0859a8c671b743194f658cd61b443414f638ae6166a7b0c6db1ebf1b743134f2984ce18ae2c28f290c553d7629485609eb710c42c846b78d6e141a2fbc5f70cdb1b043364f598af615142d14f578cd219ce36e86728acf14c42b34f558afe0aa4155826103bd3d4e2fb8f518d8218aa7a7c24f01753d360c7823903bd3d2e11b81dc9e9308d40ef438787060e1c18a80150ca21b242d44f47889a1afc36086849e8b0aa479b8091030208dc0ef4f43830208040ee4f41859e0aa279fc06700f93cf6049830506c13cee1238f398c021b2430f42ad8afe0acc1564f378afe0ab279ac57b1e670ad42c84f3180d6154c19c4f2f8cb63cb635585e49e5716143478f298d821b4a793c183030a149a792c5490acd15be28a8521079d15b62a3856c87a714c42b743cd87a6145c1e64f2395660ff455d4f2180d60bf419c4f1f80ce01fa78ec06706713c6e29e83e90ac13c662c286731e2f1b743664f1584720782789c5290abe11d4788c6bd0d1b1b443464f0f8abe1664786c6bb1e171b7436d4f0981b204f2783c5290a7a15821c7c38d071e00d22aec5290ab9) (q (ReplayFast.packedGroup 6 0x41ec07c509fa13e42960b58589214a0bba853c4eb169942960b68b47214205ac59c82271652030c0aa805f0172429405785d30d9217048278afd0076044403950a58112021459890a3a1262b22850c57d06ee0dec5a08f3d167d427e0b5805f04e2412c5bd80c3021601cc2e086c90bbe4132840d08103c941360b58b7b0216055402f904d162a032c07d504d8162413284ecbeb04e22cca82bc57b0afe08c482b509b9fe217b2843c181210d42661b08bf4a12f06041085095845a2eda32fc64d0cbd424e046857f03fe0782807d00f015d42460298203211f06040d0508d81862dca845cbd105262faa844c09120dd2b8e0a38fab15c5421e2bf809103fa078a83bc10720ed3f5e0bf8fd6a10b051c56445cfa06a173a841c0cf01f13c8e0348f22a10300bc0a0507f81120732471c52911c54196047857d0afe419283ec22d03c941be2bf906ea08b411458145b38b6613a283dc0c9028118f6368863ca0f31aac309507782222ca283ad04f16051afe289851d0d7d41ce2e086c90bbe03fa838c05701d93eae04682071f5541be0c3823503c9185608d83ce8b6f185400a86810b6d41b611781bca0d7157c834c5850d7a1b44367506780fa419600d8140a05b162408a82ec9f9f02d47e74fb389d60bba791c22f1ef1238e29c855e91af3ecc30846758da219d235fc435079d19ae26b84ec8c6f1b0435f45618bb602ba09fc57f114a15ec4748589027e0adc15e889305da0a1c14288e710fe206c294853904ae18dc13386310c9e1b1c2b083e911ad18de070881a827f15fc3a8857d11c618dc09f8b508c6f18dc47187510afa15fc593813f82d604fa31dc6d10cd518de47186371e46206c31d86df0da218f48164f23820a2d7438f8b128c7715f4467857b11d218ec4738f6b086e235a31dc50b0a260fc42b546378afe2294816863b0c6e1b7447386270516206c43f810514ef14bc12b82668c6f14a431b887e91c715fc45285890ae229dc5bd8b3905da419c145887f11ce18dc12b82968c6f15ec474857f114a146c28985710c7618fc32286dd0d82193c35d86370dca419444982590a8209cc0d58f230b32122426b84a711c5419e3a7881b021604145538fcf16294196143828511ce206c29c810d0ac1418e2c482eea05b15fc4528571205941861b08c14a0bf07945ea505d85d22d72310c1d50c1e1b2c310824aa0b7095c1325059982a0de460f5055811e15fc82a505782d60b9282ac1e303c200bc05c8f72a0a70d2c01f8076a0a311642588f12a09f023c826c57d0afe4112825c08f0afa15fc01d8b15208b03440a0503984b20af414b502d852e095c43f46db8dba1b6c7b54f238a52095c14b863b0dba1aec2af4ba596b2130c5b2443d9e462a22097c12f087a2da22cec59d04862e927fec21904362eda7d6c06117be2b540b381009efb018454e8be317b2042c1a2807a961b0dec1bb902c8b6712841ea459d9efa090c58685b3047e15ec2bf88070b3a3ff40b58fad05ca006c13d8f3f165e2dcc0858a989ffb15f4430857f10b604b481b8b991ff916767be88070afa21842bf885b0e3e1674025812d1ffb2a245a8810b164d1c7e0688fac8b3b090c58685b31efa3cfc81080dd0e3e1c842be88610afe216c2bd886d09ae0adc2b888570a5e095c13386310c4e193c36e86e50c760a5414b8219025e3e3421d859c9efb090c58685b3047e15ec824816b02de13a47fe8f87207241140a38f7d171141167be8b68a0733df457a4f8781623e1a7fec5130a3a0f542508b731ffa2d5281bd03720722b140a28acca073052c0a38b00961b161c285851d208a412c81c811b022a0ed45cc8b0d0182031c56850498af615fc827502b8a5e40aa586cf9110be412442b80e7161940e682590450b0e142c28e8f3f0096013c81c83b9018e201c7c8904910be038c586504ba08a08fc2bd857f20964134827c28505c94136810816f1f2241247be8bdea0973e44822902120922a745ba8b310216201a824c23f0436018c2bd84e909063cec800502b84ae40aa80ed01d164e055c5945011895e3cf48084fb1815e3ec430750478d921832822c24309d9410e2be8bdb1e7a2f62820c063043e16ae05785d30b56187c125503f81160de405785d30b56187c81e4fcb812208dc2bf81e103ce3f2a81ec21f049540ee35c8604a073006c024804b1f5a40de5688b0302922d4281ac6b90b8940ce2be8ab31e7a2aba80dc06320353ff60a28b0a8b6702847fe9033165e16cc0ac8b729ffb15fc041808701122d545db816b1ff940ce0638b728b6702845978061181e40bc10f80af0bae16cc2f18b732066040c085810515322c2c0338fcea0674094818c06101f540be2be837906fa40b65e28f3d17813fa60308fe8a04b03240679024a05709947af8296a0531b7431d50278912124c62050259f5a2d52811c57d1e7a0d9c5755021818e0314548501f8a5e09947b4855ea03b05640af8b509fab183c7ea8246a03700ec0395019978a124c61a45cd8d96173280bc26d1f1d3c5e2be8b5516ca124c79e8b628b7f141c2c28f170d65166e2df859a8b5f022c03185d50bae16bc2d986630c0a06cc0098356a02b1b2c3074fed9fda1812809c063200140465e28ab32002031479d500f8ba61b242e5500d818207d41234b99811a2e622eec37906fa30d22ddc65f015e) (ReplayFast.packedGroup 6 0x86c1108b7716ea2d9e1288f90961706d45a8808702aa02e4058805f0af615fc5bc82e916ee03145858b8f09d2120c12586230d7218140d990011f4d2c2e5bb837f20812c060b78b7a8d6b1b4435a850695c7182434085e702012b7e0f381cc8bfb033c0aa805f0202179435586072159112e5b98175961605d4812810b0186055402f8bcb1f8a01cc8268039177e0db456b41758216030c02f81750bfa1ae42e285e300e6042c0aa805f000603ea0bacae30216030c02f81750bbe1b242e0861f00e600e401f844b0436092a225cadf06da2fba0bac1550186042c0ba90750b122b8c179816f036a017c8398b5316d2112c5b380fb0192032c580908d80ae41de08c80eca0eb15fc571810b018606d405c80b100be2e442e085c50d921ae42ef862320e62d6c10d824503ce07a40f08b58a0e7055406780fa95c7042c06181b502aa017c1748b5d019e2b8c5cf8fc517212b8e0da8ae316b9417682e8b5a9723017c01e80729617042c06181b502aa017c5c88b0b1f3641cc5af8beb2106177c0a386c9182e2b942e080751f5600f45d0507382aa2e44585810b0186089c581504584a20bba585cb91036a042c06181550172017c5aa8bbb210641142f18ad7028a1ae458586471f0e41cc5db82231fbf0a4c1604b91836a042c06181550172017c7ef8b551776021c067904515ae05145858f8703ce41cc5db82230526418c7d58b9102f6235c0e6507383ce017c849820317722e4410e803d048a01cc82fd0350c4541160da814716a93f7e1388c17036a2d7c067810b0186055402f8fdf00ea3f167e285c09fbf00e401f8ae506da30427d9c0b9016215fc0bb817d20bd305e0da81711f66304419f834918260f0460b4fb3836a2d7c0a3836d15c93e6e08580c304362c0a7bcc14715b519565f29087176916ce2748c02836b02e4058857d0afe05b40da85b3211a2f222d9c16d02d616248448f790caa16cc1bf8fb31f0919562be85130a3a02240458f9b17b516ce844816d02d6055402f865517aa2dd406185b31fbe02ba2d9d0890172144c2bd851d045616cc5f24fdf9fbe42245ba810b208919567ef865520ee042c83a4655a0e619547ef816b02aa02e405a80b100be15f42bf8141005e00c4064836101f2179435585d90cb602bc1118225037e305460f848309423ffc609507380da030c81080bd20e62dda83dc22304322faa822c6551fbe055402f90450bad41ce093813f01862b441b390731705411635c85e301fd3de684486551fbe05b40b5815500be30645c48bdf018602241118f79015e175c35c85e320f53de60b680b10afa15fc85d9045188919567ef81b502da05ac0aa80b9016a02c402f857d04da3de45e48c1917124224061810b17be022411190b5176200f47ec80730b821b2432a90bb188a3cf41b08c3b00660bd417f81c51856120c19f8330a17702e42bd837506f230ec62990b3894213a2852c4c318893de60da80b9016215f42bf8f79211b42348408bb6a11b06d48528b0d1fbe2dcc085816b177642340aa805f0112088c7c550a58076413c585504d80be00fc1a58074961b15f45864f79817202c42be857b0afe3de41bb837f06f63e1427484a1208a30d27bccfdf1ef2196c35585e5209a42cc01e8f790caa1b242e090891fbe017c8528b750186042c03950b984562f92852d0b31ef2196435c85d7024e04fc0aa805f00da022411180af018640845bb90a520e7130c83950b39ef2196435c85d704da05ac0aa805f216a42ec5d08b710112088c06180ae9ef309b405c80b5216642e47bc88a98162017c036857d17563cf41b08ba905ea0bfc454832ca177422485a8b94a17342cc852d08904da3f7c0b58155017202d4058857d037a00cc1b08b83182a2f6c04490a4a16742241368fdf024e04fc0b58155011642cc2618bd516ea08ac85a90b79fb22e5285ac0b9016a3de2859c26d017202d402f90b3216a120c7ff8f7f09423de45d44f7f84da02e405a8f7ea16b02e405a857b038a13a40bf8bb4a167022c8448fdf02d6055405c857b216613a4045908900be120c7ff84a118262e048528bd8a167307c5c78be5214b088c7ec4fdf82da2d1c850816b167206d459790891662088c59480c302aa017c04480af0bb61a0435685d70d7219642e986c90b82049c09f80b9016a02c42be8fdf169a130c5a083610066412c84fc483037d3f7e05c805f0af613a42508483167e2d2c1a28fdea0971654270504586c200c40a041b5836a4292801c0b9016215fc7c781b120062cc20dac06d036a4114061902116ed411684f8155016215f42bf904b044e2c0c83b810b208942b605c80b10afe3e3c0d88fa7a0062dd2581c05f1fea1a0430481b1001e00147d341b5a13e05b40aa80b90162017c2bf904b044e2c0c0da8b8902163fd434086091f1e06c48018bde9feb017c2e485e71fe92c0e8258227213e055405c805f018602f4568904f21262c0c5ba810701963e3c7d480f8836b412c113909f02aa02e402f857b215a1aac2ec8607036206d40058483015e13a4858c37f1f0942b6825909f02d6147c28981ab050615ec85690b1112d3fb67f681b4a1631654839c4eb171d412e84f816b02aa017c8258b7b0186042c8398072a15f2e0c79e8b80a15b17940aa90ab80be042c07f50a98d56192283dc1550162017c2be857f0216))) (q (ReplayFast.packedGroup 6 0x302c60f8bd5044a02bc05c80b5016215f41b0865105fe304284fc12915f205bc8124b3795f216cc0ba82e91e5e06d48448fdd02aa017c05785d70d72178c5bc8b15972a2cda57cc3151e5e302c2d981b502ea42247ee815500be2f5460f8b7b044a05140a380af162a2b942ea8fab1f0e1b2c5d081e70b5a183c57c443f8b2a10fa454c1e7036a05d48448fdd039a07440bd8bb5098622a284ccf2f181605d40da80b9016a02c42be908506c2194417f8b60965b2cc45648b2d1f0e2b7e0bd8ade972b017c08580fa862b06d40ba90891fba3cbc0aa805f18164184057831520e6174c36485c10b6605d4844805f1f562e5401e836d17ae0cfc03b431598160c548428293036a05d48448fdd1e5e055402f9061015e17643558649064e02e405a851b0a2612940e1826d058142160ba9089036a41d609f8ba516d90d76261835ca0e705d48448b75036a3de45ac5061844642e218acf2f181606d40ba90891fba055405c80b50162017c2be836106c60d9c18a8be517ae08ac32880ae862b0bd400f803100660c5282fc435204b0c9c804c513164f14741ea46518bae1ae432c82f50066017c19f909f065d0c560da817521123f74797815500be088c05785d30d9219442e08b2716fe00fc19f831500ea0e5c81b810301dd2c9e0da90091592051c5935009836a05d48448fdd1e5e055402f8223015e175c35c85e30ba61b242e080b9016a042c8048b61007e0cfc03a5009a1063e8613681bc9e5f302c19381b506fa17745b6836715f6051c5c74c0b89d616ca2ddc2e9181516ce0ba81b502aa02e402f857b0b762d6c2d98beb02de02845bb8b3317fa13a47e2810b019e120c6008bf3068a0dec07d8f2f066516ce0ba85bb036a2d6c05c85b31ff6300c7e28bf306ea2fd41b38fa116ed16ce0ba90890b762f4411181b516b63f740aa80b900be15f405785d50d9617ac30786630b662fcc79e8bf5171a3f14601900389860d627e2c57b21652e3611182930022004c098835503a916ce0da817521123f742dd8bd10446055402f80af0bae1ae432c80b10afa30041a285b3065e0bd417d90988b6702e42bd8483090e16ca2e2c3451fa516ee2dd821d0af602e47e2817509d2128424185c5036a42247ee81550b1215fc5a88b75171a2e0414983451fa60dd45c1836704222b440f589049fa7017c80445bb9f8a05d405c857b09d2128424185c5036a42247ee815500be2c045ba8b8d17022e2410c834506f616ec1994fc582ea02848314f8583d2091279ccf3d188907b60f685be95f305d48448bd5036a3f74058805f0afa00f40bd8015039e0bd426190608b8b17142764ad58216420a2eec5dd18860dd462545c59e72079c56a81e903d62be42e24f7d8ba602ba57ccf8502e9171679c8ad503d605d405c857b09d212840da90891fba055402f85c51efa31048018af906ea0d9c62445c595aa08642e286b90c46092a7c2c10b15923f4c5964f7d80be01ec826834518460db45754ad582ea02e42bd84e909422b54844806d17be05bc7e28b310496417c7be4f3982ea02e42bd84e909422b540da90891fba055402f85891e7208441b38f8517be2f645ed816f06ea3f147c64f8582ea16248448f3904220d9c56a82191f0a05bc8314f8582ea02e42bd84e9094206d48448fdd02aa017c61d8c4506ea3e3279cc5890b3a0bba56ac175036a02e42bd8ad506fe0ddc1bd8f391f0a13a42508c351fef051c8114ad589da06d40ba90891fba055402f8ad50b563f1683d821d17a92b560ba80b90af613a425081b521123f740aa805f1fee05d4844815500be01b45988ad502163f147be5003a1122f8c7fbc2190b553e9e7ee8b5902fa3e5a79cc57d06ee0dec7fb4b4b818a13ac5bb4b3d9e7a304a585cb0b045208ac5dd4b0b979a089c60f45fd898627a20bac5fd02ea06d40aa80b900be2c9c5978b47010e3ce48508b0b16622cf45a6822916963e5c06280bd21462cca5a5c48916952cf60ba81b5164e17f45a380b9165e428479c808702aa017c2bd84e909063e9c7cb821b16793e5e7cb81b2961705d42fe8b4721422cbc79c81b5164e021c0aa80b900be15ec1108b0b169a13a424181b30c121a042ed80af1f4f031459ec4eb16652c2e0ba8b2f044217f45a390a1036a2c9c043815500be2c2c5a083fd09862ca406180af0baa1b2c331835a961706d4593808702aa02c402f857d1e7a0d8459f82f505fe124c59e833f065e196435c85d7015e030c59445fd82ea2cbc79c81b5164e021c0b78b39044e2ca406181550172017c2be857b0bfa06cc2418fa709d22ccc5a68493167e3cf45a08379015e1754365860f16162cc414984c303a93e9e2c4824305dd3ce605c80b10afe05dc0be81e5166117f602f817502de2ce40da8b27165e2ca406185fd044e1804364861f1e72092c84e4f3982ea2ca406181b5164e021c597816f1672089c0aa805f0c121a042ed80af0c0a1ae4323861116162cc40be82930586075426d90a6961706d45938b290172424c84245fd810e089c0aa80b9016215f42bf90030c12180430286810d921ae42ed861f0c8e02bc1608293166207940f0803303ce0d841228b4116660de4853444b8afa0de41be90ae82eb05d42258b0b044e09c42fe81b516a12c2e585817516f52fbe2618bd4977f3ce41254b0b82ea2c045c4844b1616) (q (ReplayFast.packedGroup 6 0x16542458bdb05260fec10b8163178a05f4312827115d5189602f82c70c8e1ae430281b0891707b4858808702c60fec10b805f07fa08b45fa80c5016641bc5e28c4b046e30542ca848b09123122245c0af0bb61a0435684e087f707b41fe8c4b2162058c043812b00be15ec2bf83fb17b608943128c1505ca09b431080af0bae1ae42f1848a8c4b2f6c2bd857f052616543d987b1017518860618b8287f707b41fe8c4b2162058c04383fb018a02f45fa909315dd18365e2904117e9122e5758ad517050fee02f857f012241bc0f28bc5004a00cc0bb82291f2e120c19c901883db021c095805f0afa04b40f683fb01263cf456f836118762f7c17f8c2b007e0cfc1b38af5017a2d2c10b8233047a2ff45e481eb02fa073403b8485a06a18421fdc1ed025a021c02f8c4507f6085c119823d047e08e45fe8bc918322f7c062817d02c2121461d848b06a61882245c05f015e3e5c2e984830d923c842e08c2b20a63142242c3751f2e123462843fb83da31140968087025613ac5fe8b4718a22f7c7f08219018a15ec274848300be0fec61d8fc5179205f48008f970c0a0d4c35c861103a90fee06283750b890fde5df8f8e83db021c0b18625042e08cc11e823f03da2be45f58bbb16f230720f6c62507ee0fec1fe8163025a021c2be81ed1e7a0d8c4ee848518460d2c6204485868a0cfc61841ed847208f4119821700be15c453c8bdb17ea2f14062817d09ca31245bc8c351e42309401f834b00ee170436486010c1a40040d881cd0916121413781ec96f303141bd848d0b8918961fe8163010e04ac02f857b09d213ac2418b4716962f6c5fa80c50432092c31186250d721a0430285db200202bc5e2837b1f8a30d25a5c57d169527762bd857f13ba10dc4ea4b7195de051c5c14b4b81260d840138fbe968f15fc0488b1f83ca009458ac09101750046008832c95bf15fc048823903ca00cc2be8360836b146c289857b012241bc11c8175895613a2095c1b50256031405e817516b62b341b384eb210917b67e284eb17e516de1b38af48b672f7c56d83fd06ce2f6a0bac12b018a030c5bb8175062b0ba45bc41758256030c05e8ad106ce2e0c0ba82f906da2dfa0bac12b018602f45688367170605d48448b75062a2e3c26180c516ee02940da8fdd16f60a4c59480cf0b662dc40bf82071f9916ce02f803d02f616dc0ea43158256030c5a5412b82ea06d405c857d062a04ac5b18f3d1f8a4212095cc0b162a05bc0958315036a05d48448fdd02aa017c2be857b0afe2c7c2d98adf1e7a194482c80cf052627ac4f4813109b617b45c786b9028e042c2d885e315f6420c6198f7e95bf2e047fb85dc8b672c7c60580b902ea0c5458a816f03a204ac2d981b521123f740aa805f0afa02bc2e985d50d921b2c2e085eb0c1e198c58d8adf1e7a2d1c067813105262dec60a8c1702160d740038074968f2ce45a08b2d971a0d7256fcc1305262b7a58fcc0b017205d418a8b1502de074484488a9163d2c560ba9089162a302c05c831503a2303c11285b305d22f4a58acc0b02ea16cc18a8bd7036a05c41748c0f036a05d48448fdd02aa017c05785d50d96198c095857d165a2d1c79e8b150022033c1ae8b40962b2de40da817521123f740aa805f015e175c35c85e316292d1e18a8c08965b05d48448bd2964b16548524b1b971e307c592829303ce04c400781cc95d72d1c1fe8b408ca32d341bc8b40889742245ec8fc5115107460e88223044a304c7e28c1e83a342245ea8bd91f8a4182095c651181604ac2258b8e825705d48448315115202b4095812d0b6606d47ee815500be05140a381d106f2408c5a08b1b15de3eac7c38bab03ce05ec0e686110d72178c5ca41d1828e02b4095812d166e2c9457d835303ce081c0e88bb51866184435c85b09153410c1bc8be48ca319440b78175211222a45758b19a0c23042575c65102de22a409683150b6606d40ba90891fba055402f857d015e17542eb86cb0d7217ac30786630bc62c7c56f8f3d15d62e3c5808b8315fb2e348014aeb825604b42d981b502ea42247ee8155028a051c5ca8afd15923eac5964adf970205140a38b1915d63eac7c38adf17512c7e0da817521123f740aa85b316ea2cc48398fab216d22a618a85b3036a05d48448fdd02aa02e47e28b81167e2f64609814704462bac7d58fd9175119460da817521123f742d9831517ae055402f865102e23cbc6078225015e1754365860f0afa04b44548b1f187522a609681b502ea42247ee85b3062a2f5c0aa805f0ca205c47978c0f044a02bc2eb86b90bc619642ea86cb0c1e15f41fe8f831e7a2e0c0a2814716362bbc7d588a91f0d3e0e095815517022e5459f4f2f8b6605d40da817105d20c5405c8fc518112f5e2be84eb216230ec85d8f38963f2e2479e8145028e311458f8af509863e1c0f381d0966f15f47c14af98afa304c60c8f3d07fa3052328d04307fa2f7a18ac1b502ea42247ee815500be302c797831516da2d6484c8225015d0c5618a8c0b02ea42242be857f213e2be44f4902502de2f5460f86510986305257ccf2f181604ac57c816f17ae2cda608cbd5044a307a5ebc175211206d40aa80b100be15f40b88c0f044a2dd45988bdf07fa2e545ed85e506c21aac17a82ff0cb60cb419f8bd68ca306d40ba90891fba3cbc0aa805f062a) (ReplayFast.packedGroup 6 0x2f420e8cbeb180605840978bb90bfa10fc5fe41b583622fac0b0808700be0044601822b015e17543658663025e04ac2be857b036a42245e881d1091d06d61378490802306c45f58161036a422411e85ed17a200441a28c00836b06c45f58161025e021c095805f091602bc2ea86cb0bd6183c33181b50c4a0b0c5c68bd0836b06c45f58161025e021c19381b5211604c40678b328c4b15f47fc45fd87821892248c3270a26146c257857d0af62fac5dc8c0317fa16542498a5a8023021c02f81b120f602bc2eb86b90cb2175436585eb038e04bc845801088972f6c59882fb1f5a17a432f832c83a32fac2488c0283532c2c57781a8836304bc095857d0af6090c3ec8069045e06c40e8844b0bda17f42d980bb0fc6136c3ef45fd825e04ac3d441d1845e0c9c5a584eb0bb906c657c87d9045e42240348243025e04ac2be81b103a217b460785fd169602ec04687df09862dc22fec12b16ea02ec0468f7883a306c43ec822f211201a4121812f010e04ac02f85ed03a202bc2eb86b90bc619242fe87a90fb519262d98b4b0c9202ea3d4c57d0afe1ea23edc57d0af62f945ea85950fc602ea248c57d0af615fc149859513d506c63ec9089025606c4275905f0c4212420d8c7d9045e422409780870256017c2758b19015e175436586630fb606c458f448f8892123a0d8c08700be1f64844822f09d62c640578069025e04ac2be857f0f5206c23edcbd50b662d2c58d8c148c931f6c60a45fd845e4224034812f025615f42bf85fd0c921ea614987a90175192602f86488bfb15f42bf8c3b17be314c79e82930bfa311258fc5d50d96198c3ec908904de123e097808718a62f7c2478c4516370bec1ae449189222f7a0d8c5d90d5619fc097843f03611f66095851f0a2615ec2bf8b1f0fb1279e2618bd2925f3fb405747e184423e3a3ecc12f025615f43f0892f09d641643ec8b3c925f1f84043805f16f6055c2758b0b015e175c35c8b390bc62dfa3edc57d01222fbc3ef47d98b662eec2be851b0a2615fc1938493095e1f643ed8a5913ce02ec1168bd5049a072449747e1825e04ac2be857b0fc211242be84eb2162314c1be83791e722e0a3f0c26f025e04ac2be857b0afe13ac58d8bc9179a16544f587e10fc602ec149909496370584043805f09d62c2c05785d90d5619fc097857d0af615fc58d83271e7a2cdc5d4829313d22c944f54ba980d604ac5d48161025e10fa59bc161010e017c05785d50d96198c30785eb025e06c45c68b3696372c2c097812b0afa146c289857b0afe12bc5c18b1b09261f644f38a5b052616545d4cb1517bd2c6e2ea86cb0c1e17ac0b0812f010e2c6c0d84b8d971a0d5a5c7c65717131b2c3314011802204c25c1c57d0af615fc61d8c430b2a27ac3f0829317b22c561168b1495af2edc0fb8ad697032b940fb8bd496ff033c5ca4b278af604ac28f85130afe2c7e11882e515fb0ba414045d3815e174c2eb86c90d72170432c8075000e0cb257cc12720392bd62be8f9e95df087c1148bb895ab15fc568cbdb04a2078253dc27114f3130c4ce49dd80d208bc05d47b396ea07dc56841758a36144c2bd81748cab17ac30786630ca91ec611980ba83db058404381ec8cab05840438afc82eb08cc0ba464997b22cc406783c101f6043c5ee462580be42745fc8b33021e03fa310c57d0af611222e5c22d163d04be137812e8363175c35c860517ca02448378bcd056e2c2c02f865502f206c41388b4c8b6f09c4581448b843a089c5dc42c384722d1a137c57d0af604ac22441ed819e09c47f4412f8afa07b4161812f1e7a30ec24585b7091e3064137849198a61244112837d010e017c0be84931f2d123e2db808702c2123a2dbc0bd0b6d123e62982250afa3cf461d837d00be02bc2e986c90b96123c5fe83670c4a2bd2247c57d1e7a19246298c3b06fa089402f80af0bae1ae432c862118a630ec1be805f1792124c199448b83da0b0c629857d025e3cf461d837d0126021c5ef906f179208a4249848b091e30640b087b089170b0c5ef812f018a122c1168bfc8f6319242be8f3d1fa630ea324c57d1e7a30ec19f8363185504be161812f01862e222edc48713e916ee24989f483ef08b4849412f83da0b0c6298c4506f207dc60c848f17be130c0978491979216ec050412f83da0b0c6298087024e15ec2bf85bb17fa23a4820812f1149123e043812b00be15ec2bf809120de08dc5e481e505ca08a40bb826d0362182434085db015e09be0ab8b8883ef07b41618c5306f2021c02f8161045602bc2ea86cb0bd6183c33181f721122bf45ef41f783da0b0c6298379010e058402f822b015e1754365860f179207dc5ef84c3052605f40ea41f785862f240f68c5306f2021c0b0805f045602bc1fc83ff0c922ff4048822b015e175c35c860514f615c42bf8f8d03ce078c0bb81811f2e06c45d88491091e09bc0fb85be8c9302442e986c90b960b0c043857f045a424c0f08af503ce0fea312c1eb07f51886095822f169518365e08487179516ce6078c1e8587144c2be82c31e7a2c9a245c093025615fc05e8b1f0b650fee01c809a85870ff40f690b102c6021c62583fb0586305411d82310c421832161c3fd09162f6c1fd821703da312c8588163010e017c14985950c4a08bc5fa80c5015e17643558649058518960f683fd1896)))) (q (q (ReplayFast.packedGroup 6 0x2eec2d98c131f660bec2498b39019e02b42618bd51702421c5d08043015102b62898bbb02ea16cc60984930a3612bc2bf80ac8257144c04b81750a3612bc05c80b10a3e15fc0958bc5189640640b1412b812e05d458585130a3612bc2ee9005010e055405c80b10a3e15fc14181b10256071c0fb81e502ee050c0d48b73028e2b5a0d4c271167e2ca45648493017e3e5a0a1c1430c1a409c0a1c57d0afe06a2095c5130a3612bc2bf812b02862f045db8bcb0526130c2ed41b18a26146c257857d0afe2f345a68c4304e2315c24681a9933604b44da416385062d04138899b05262b420a1c27103520a4c598412b8afe04ac1498a7881f7004454e829302c502a600a85ad0d96195c7ff40978afe025c04885ca813f403c04d4097812e06d40e88b5e812f3f742759075028609bc04b8011154e01ac03f804b009240da04bc51f0a260a0c054857b0afe0a4c04b8bc51682312c031817d019e09c44cf899d09b22b8c0db40978526147c2898283015215f42bf8097013e27a40d884c304e22f3204fc29302c6025c04f83c1039a2f34597902f178e195403080cf0d96178407d810d16e50736035806304e22d3432886550d9617540578b29017e01fc0248ac8813f0ff457582711791025e149857d0afe1e343c88997133a0d4c0d884c306aa033c5e6817d03da04042f286ab0b6a184c00a81cd006e025c0f3809f15f509be3109008835315fc1388b3f169a06c42dd4163802215fc54c8a8714f62b020a1c4eb20ea02a40088a9d17aa2f6c5db8b3117ca019c1bc81ed16ea02fc56d812f809201fa095cbe514ea15f428d85130ae215ec2bf8bd9095e058c4cd89b51396272414883ff07f2164c26084bb0b7d02b60d4812d13e902a6054822304422eea054c12f17a9004621f81430bae10fc1378093028600442be857f01522d6411b81e500660d82054c44b00222d6c5aa857d04de3cf41a88143027e146c28980a9181e12bc78b88a310ce0d9c7dd40a9815a028c0548143025615ec248426f887e112c05680a30152050c008812b00be15ec2bf8b5516b609bc0488f91046e07940f382e502ee3f0a137c011015a028c0548143025615ec2bf8315091e2d62056c12b1f2a04ac0a1848b0b5e10fc137844b0afa3cf40a1801100be146c2898b5516c62d6c10d80ad181e12bc1be84931f4e1d2c7e5426f82563e540a1826f0baf04ac2d7c57b0afe08ec172827b00222d72137c26f091710fc24545ab95fa415a245c0c300222d42137c12b04de3e540a1801116aa086c82e426f887e112c0088b5b16ca2d54245837704de2da2245c01116ca022c0a1812b00be15ec2bf80af1f96175c18a8b590d7208fc302901705c9112e593814287ef017c057805f0bae1ae42f18fa101f102b62be8f3d002204ac02f8adf15ea00c417f8f7316c22d6c5b18b5516b200fc19f80c500ee17043648601015a40020d8c1b1169907460ad8b508287418c275812b028642241178f9503a1050e008812b0afa15fc1fb844b01263cf41b08b630062050a225c3f709d604ac7ca801102562d8c18a806b16290fde2758b0b002204ac02f857d0afe0fdc1a8809306c200cc01882f51ee62db45aa8f1706fa0cd432e86810c1241f4008805f20022d621fbc12b09d62c2c7ca83f6887f04ac7ca43f7864e1774008805f16da2d545b2831509260bec843833516a619740bc86810c1206ca18ac01120e90b0e0448fe883a3004409f812b16da2d2c5d241b189862cc20b1cbe509262eda097c227176d02b62468b6a81433ee42e040118022030c0628b77014200440618314814302b40978011017a02842be816315ca16cc1b3848b182906a65dd85b30afa146c28984af1826124c52c41638afe15f4097844b015b004406280c316ee004405e80c30f65028600880c5025e04ac2be857f09d6058c2258bea802304bc09581b1002202b40e882c3181e02840d4837d087e16ac45442c383a200440d8812b0b1215ec2bf823f05ca09b41618b4b1f4602b413785af07ee2c345e445af97ea0ddc5fe42c3847e04ac1618b4b17b60ddc1378bde88970a4c44e41a99ff6300a0b1c2c317a100460d8812f002207440b18c0f014206a422585ab80be01b42be851b0a2615ec2bf889d11a6233c26c81c909864044466444b836207440b180a10352303c0978087024e04ac02f857d0a36144c2bd843f176e234c46784d9119a12bc19390431fa216bc057416383a206c409585890af615fc11f82e51f46004422582190bb2021c02f826f1792058c2d545d98022112c10c812b0af60744248c57f091f08fc172826d07ef017c1fb444b825615ec0e8857f047e0b94136805f169610fc5f1848f1f8a18845ec83450895123e008812b03a208fc21f857b09d2120c2bf82e504da021c093805f176e09bc7fe8fe3125d07460d89062836b05840ab8b7a802306c4097812b0afa00440da8c0303a2189421f8bd10917130c467443f846e2d1a0e8c0a11772300c2be851b0a260c9c24984af119906d600881b1010e04ac02f857b0afe08fc5a382e509d22f441368483036a17b45dc826f04422ff40b1892e836b04ac11f857b09d215fc172851b0a260c9c255827b17d100460d8812f010e017c5f581610022300c11580af0baa175c2ec86cb0d721aac2f5860f0cc6178c33f81b517e618940e89089165a) (q (ReplayFast.packedGroup 6 0xcc60328330865f0194197435981160d62196c06506590cd603283348667019419941b780c606da0d9c06303650406030810081fb018407e40ff80c203fa07cc06101f10d5e045835686b7022c1ad42698a5e09a2133c52f04cd09ae297826a874f14b41d343a58a5a0e921d1c52d07450996297826483ab02240ea455f8a52157a2cbc5730b2d0a562bc8294880f15dc20344038aee100a14dc57905350a662bc8298852f15e414b45638a52158a1d0c52d074116662b9859888e714ac23944758a5611d2347c6c10d6d1a26360868e8c931b4432446198da218622fac6d10be9005635c80148d0f1b247be45a98d9216a2327c6c90d4d191632786448c63193c318461d8c9e18722fdc64f0bf51a0634486868cf71a2433d466f8d1219ba2fcc6890bf119fe35886a28cc31ac433046678d621a42283c6dd0a0d193636e869c89ab193426a46638c9a1aba32cc64d0d35195634086ac8ca71a0434c45ad8d9616b2328c6cb0ca517fe36585fe8b0b1b642c2464b8dae1612324c6cf0b09191e36a85848b631b4c2c245078d66141a26ac6a509a900562d880148b5b16b400a45a98b52005231cc29302c2088c160462580c61f82310c0cf00c23f2230dc0491e7d184e034906c8c1f14bc82d418b8a92062a306c57b0c7118260488f4c8c0b02447a4460181223d2a2b6c5310ad917f60488f4288fb14cc23e41bd80d206f20e2c0690389070603481c0837f01a40df41c380d2070a0f2c09103c9077604881dc83bf02440ef41e1812207820f1c09103c5169e2bd85a68b4715ec2d142a98afe0aa22d0c57b0b4116962bd85a4876b14d41da44198afa106220dc57d083510762be841c882f15f420b433980d60ce2040c067010111ee299847a890314cc240447f8a6611fa1ddc53507750ede29a83b6876714d41d943b98a6a0ee22b4c5310ad115ae298856a855f15fc15742ab8afe0aaa153c57f054d17be0478f08827b023c09e413b811e04ea0a0c08f0281107e2be841e80ff0d4403f41638122058a2f6c011206517ae2a385668bcb004455d45e380222ada2efc011156517760088aae8bb7004455545d980222a822ebc011153917560088a988b97004454a45bb80222a1a2dac011150516ce0088a7e8b5f004454445ab80222afa2c9c6b10c3515c610e824a8a3f031480d451d856a0832285c1471d0912460a38d64891f35b4245c1471d19112e2258147028a348a225cd55029236c221fc1451bad10ee063824487ff051c6af41f7810e058414980cf00c6089c0be827103ed0fe672983619abe051c73b435580920d4e0338fda862b0584031827121050b1e03088d68523033c0af85c10d92177c5ca41b5810e06d2137cfe9020210ec2f38117058d07de0ea8fe70c2107b60f581d19faa073a0dac131036a07520e6c449072210720dad0790bdd04ae7fa81178d02192a04fc22700c605847ef8f8f0c0a1ae4323407f80fa147c28985ab00fa2d9c095809f00fa0ba40a180491f0201fa04fc1b500fa08c42bd857f02560b940b785130a3a045c04f41b580fa0ba427589e7181d045e81b8fcf022e0f3a095c51f0a2604ac14041b18c9a199a0d4c04d1e7d04ae174807c813f0044548812b027d01f62c4807d05dd025e065810501f101f604f8097036230140088aa720ca01a403e822f023606a435f8c1883631624176809f00d2025c09385130a3a06c409f906d003a00bc7b9816d036a185403e41b5813e42240088ab3153a13ac2618ac08363027c11781b1012e4194034807d0236144c28e81a9079d06c604f822f211201a404b801115662a742758ac103522aec2ca84c300222a1c548857b050a2154082904f150506a6047816d0175058e2bf907c82870044552409f812e027c60a808f0afa15fc0a18127027e2f5426184eb0b65050e1169080813f025c2c482ed013e050c08d85130a3a3e540b683ce8287019c047857d0afe419a04fc127027e004454c8ab31522018c113808b02b613ac560837909862a7482a908703ee079c54a8a7f017e010c04f4097a0c6050c04b908909d641d20a1c58905de025c03480110286058c5534143812e01a4008814302c62aca0bac01d1e3d050e275809700d2050c0b1c58700fe012402783728287422458c822f00d20044285851b0afe2b0454e837909860a4c32a86cb0d52050c55784df157e120c0df8f2102fe2aac23d8a9508de27ba0a1c3790022137c2438abe825f3ec40ea40fb81223c52057c067009a01fa056c0910b1215fc7de81e0812f025c83140a983ce2e6204bc57f012e02c405c815501522d7c5b28b550116018c11384eb20ea2db484381f703c20de45a98acd03ce010c04f80bf16a102a604b80b90162004428d85130afe02a40568aa709d602bc5ea81e50066050a057c0ad09d641642d98b0b012e2eec7d98c1500222a9c0aa80b5098605c4580812f00c60044553808715ca02fc05785d50d96183c03f81cf009a07bc5d040ad812e02e4058851f0a2613ac0568bc505062d041388ad51896146c289857b0afe0a4c4cf899d09b2129c4cd40ad89d602a404b80b90162146c289857f01f607dc0f28033028602b207dc0970a3e144c14184eb016a03ec097851f0a260a0c07d9037205a3f3a0a1c4a71e3904ae0a38a7e815b004453f8147152102a60438097200a05d42ee812b182a) (ReplayFast.packedGroup 6 0x17040be9047039e079c1748e8d1f1210fa0cdcb9105d23eac7574157812e066405481571cca066c18b83f9040e17021fccd4906c300e40394317812e055c0cc8e65044216dc6f94207844205f47e090470c4a0aec0ea419b844205f47d58e4d090a2e440f385c31f5e17fc328805100aa367c734819b1cd907b61758590833700f4237834b0336039c18b41578152066404b8311044205f40ab8e210526075430890351bf62e440a38e051f5634da0abc221160609c474b81451bb6051c6b88f8903ce081c2428eb0812f0664054809702ae074e1748e6082af055c1748cea82af055c245809503a5055e0ab8d6d03a7112c0adc04b1145055e1748157044205f40e981e7039e18447f887e11c35055e0ab815f1bf5025e0cc81ed1cca32a46f980971a92390c0ad814b1b3d056e13880971a92390c0ad83611c9a06a408a8e6086c308840be81ef039e18447f880fe812f390c110817d1732079c0e786111fe237cc0318271012e367c4978e6083db06641b081ec86e3108c2d84361844205f40a383159d2e0a4c0ea86111fe20c546fd41ed833208840be8361044205f40f6804980923c7a1b0ccf3052607543088ff1062a326a0f6c1ed1ae10c460b081571d2d07b614981d51a6e18447f8831483a72e647d78cbb00a207b20ccc3f90152033466a8e531d6a39dc061805f010e05147d58dc51d4e01440bd803d1f5e01cc0f385c10b86411c2ff81d3033204b409485a904122f145e18591086610c41b888bb06223aea066ce5306c2394c73b80cd1d6d0ffe16680ba852308c40b780ba848b05bc3ed40cd80ce3e6408a81451b8902a60548ed10152033476240d38436122426f40cd8152398406981470199034e0548e61015235b4066824501521b6421f40a98152034c72f850b1ad1034e054824507fe034c72d8d4902fa07ac36b40d38fb2034c24841d184ae0a52069c147028a348c06981191af6031c69b80cf0216265c6be40d3818e34dc067899f007e35cc0a28d23021607446ad805715da00446be829100f60d341a28d7b1aee0ebc17e8f3101e60c941df80d308f2149a4cfc10b0f2201ca3ecc7d9028e31bc69b8147020a348c1a9c04b06a5266e21983b48fb3051c637844b022a206a1ffce43019a39fa122ce5307fe3ad2054c0a9048a397c67287d91d09233601981a48fb31f640618157119a384c06786d2919b00fc1b68ed48fb3042c70946d19e4e0692122c0a9048a396c66e8e0f02be033c73f810b1d9e383c06286d1209a0db476547b3828a39fa3c6c20b0b21091646680a90f1a091465487d91b3e1b6602886d8860740a436642458f1a233412287b300a20c0a3d9c7b30222042c6c647b38f66014c1814997869a01ec3c8c7910b811f660be82190222147c0e885c11c9a411c02987d88f6707440a28dbe8f1b033472140a98f6601240548e5b1cfe3cfc08a878c858f086c2448f3b036502a60248219119a05f44cb8e431e7e040c08a8d9f015237cc06581cf02b20b1a4cbc06d048923361ff8e528f67397c30d81151d0a05146e8478d828a372a36cc6c9018e1e3236bc0c70db109161ff80cd048a055c49787b30206326c06780510d9205f410c86d68f670ffc0668245125e031c55885df0f662334664492f80a2228e08a8f3e848b09140f6810302fa086402487d902ae18447f881450fc23632122c61b03db051464440cd87fe05f406680c5048a355410c808903d9091606680c507fe09144518db10f1a079c7c448d79fca092a181c0c502fa08647d781e70605228e0838dfa848b033445180c5048a3e22466c0531f1203dc10588a988661642451c0cd03a239c402983ff02fa08646d8851f0b82411c3ec424583ce09123ecc6c9039d0746062821903d21212066c3ff02fa02240668d5503d603040e840cd819a0d5465d40cd8fb203046aa87d901460ffc65d80cd015e39c2066c17d043207a40e786111d1a3fc430d81151b6203346fd489d8a9e1682066c0cd20611f661ff817d01121f646aa81eb03a11f8606790308fb708fc05d47d987fe05f465d80a90db11ece0be821903d20c0a3d4cf2d20611e360be86d984320c0a1ffce770db233543c683fe848b0864044824503a2188c002903500e51e363c68e068f232c24352478d8216031c1488073007e0db475d46dd85fa0c92124c2490b9112160bd803d039e121403946d99cee0ffc73b861b0206055c70380cf0db202bc75346d9843207a40bd86d7858e073a36ac08903d205ec0e843039faa073a180c3030602149a310c0731f4a1882369c0730da3170458490308d9f181c79681008d97042c31046c983ce3eba360c55705051afe067810087ef01a41fb426f82d209ba35cc37f2095074610c81d08d6f018c7cb459b80c624ba1c3c5730b350e161c283868d67086c5bc45b980ca16e2358c1591fb10d76045835c8d5f0ddc7ff46ad8ae63c3a355c5311e491aa62bf8f44812f056404b46a780d602ea352c15917291a8e0ac8f9a87f702141fd469d8af240aa34dc579207110f6008843c8d3315cc7b346918afe3d0203bc05f00ed01ce02f807280f3017c03c407580be01d203dc05f00f513362ba84cc899315d426444cb8aea132a263c575098d13162ba84c4880b15dc20244018aee100223bc52b08ed026e042809a83a702240e941cf8112073a098c0870261))) (q (q (ReplayFast.packedGroup 6 0x135c06687e2813315e426986cd0126023c3e581c908b60c0c283812d07020c5c3df40838a7a10ac2948579012602340418091011e1fd432586490d021af478d8f5d07ca1ee412c842b03922c2c72b8e0d1ac63b1415d82b90132051c7db837708a11fd6049808d09a21fd43e58433063e0dca5bcc72308560f6c294857916f2192435e8f070e592de6268875096ef05cc71d4acb95962d443914b6784ce1b1e31886c71eb92d860468019012200ac0d282128c5b199c3164b51856a0234048825104212d3e12a80e104cd2cfe12a826695971cc45658b77167210cc59f4a919522161257fc62b0c1d2b2e5bc8aff15952c7e35e86290c1d2bfe0468091011e0bac57f8b1f16ce023404781ef03d234fa58fc2e7025a2d3c58f8b3895ff0b9c17581e7003200ac0d08b61025a2bfc5a78b1f85262c7a5a7cb3f0e0a1cea3efc7df03922ce60488b511672051c0a48da496732d4404680911a2e05146a54aff811a02446ac81471cdd2b2e049808f0b22143c59c841d0e760234047812d15962bfc0a58b4e96f302cc05880930af60b9403e4b7783921d425bac3dd16e70e0c1d14b5f87da1aaa382c093011e10bc5af46f596e61bd4073870496e7038c070877a96e3360468681471b052dae1d18b6984ce19c6318867096cf34f40fa8e5496c30234048808f1a76391c0f58e4896bf0e2c20e4b57803200ac0d043038af20244047829b16ae0c0a5aec1d304252d6e26881c90536131c33f864087a70fc414583d296a7191c333847296a30234048808f1a7a38e40a58d948fc71f8c15e879883ef0dd40fb4b4d803200ac0d24b4b825a1f7a5a3c093011e0e44220841e964b15e43244b0b8af22c2a58fc08d011e2c7c59245bd8a7a16f258fcb1f1b5605246a74b25964a38f2597c2b7165d2c9e3188b26968302340478e3b1a82052c6cb45bd84ea3d742de86c6967f00a400c80f4967b095c7944b398052006429a80f4966f10dc2014b338126023c598c39108392cbe048808f1cc63b1c1498eda965b0ad412882f296530f6c1c188a3914616c22b5c54907e215aa593c6c70abd2c966cc814b1a852c7e0a281471a392c6e11a8187037d2c6682680f99f4a03e2586c22f16052c2e26881c90d9a40a414a418d831a063c2934561811208642b04b0382fe06fa580c37905f6124c19a4afd9f3e10c436c4afb81160ddc3434169844e05a48054af98182031c62f4aef821e03fa576c16b054a04ea575c53f0b3107f611681fd0302077236dc6db0d752b96788855e865b116c23b407580ea0cb2571cd25021e343256dc06b07992b5e340864a95ab024411b80ba95a3032c0678d0e959b01847da4ac983d605f483f4ac180b600d255fc4650aaa149a55dc37d090e0cba55bcd8f1b220f046c54ab382b23fbc07f4ab1854a1802342c429089a1a0c342863b0c6e0e9c1d1833d09ee1572557c4c715570adc0e382a6954f0b2412d82a6954b0af47838f0d1ec52a8622c847481ef152c2b440d181a204ea078c0f7003603c254ec429074d2a661c583b2952b0c1419c4a918bf60542544c6890d412a1e12a863104c92a0e337864a94ff10dc211844e94f710bc1c583b48917133c2454a7987160ee253ac31f0771296e26886cd0c9a132252cc55707a927d61c483b693df191c33f84ca93d70e241da49e7863e11fa31fc63f1ea229da4e5c55704fd27262ab83ef079d26d62318034933f10dc2024997810e022c208892f870619de33b88a38cda0e8a3f0c5391eb91f66231846100691ece1c584168db30e4420c46d785661642208c4250821194627380ba8c73039c0a846258a9e16922d4c6cd04ae40a414d450b8a9e0b3c22085a4893b41a42ae449184ae0a6a247c18103bd122e0458089087d12168348f5c887f116c26544118706101a1fcc0630cba401c7ce900b001606ca1aac08b06f21a1a1a9c01b03410c5e218841c8623015c0d241f785f60d14050c32f014201da0eace15068a38420e9c533034906d601f80c5069601da0ccc117058101d60508074825f008c09e4113882217ba066c54f0b4502a60b2827101f1025e04b80a9019a337473f810b1c1d033672d8e7f0206019c7cc8490815302a40668113036a030c7468e431bf607dc1748e968227025c0da81131c86042c6f94113836a025c05481d30152025c06681b502260c440be806306aa04bc0cc810b06a50666149822102fa018c0448dfb03323a8a089c3110152025c06681b502fa018c1aa812f03aa044c0858e2f0782389c1be831683a7074c08582e91c350c1e24b849d0a4d07560be8221052607543088ff1060e37ea1aace97021638821a9ce3106fe0c5e2758e32862b11a42934307819e09c408041b5819a02a40da8ceb19520c1c0fb8c9a860f0ba4679426f84e218e20dac09706a606d47218d9f020a37ca0dac35508950666067827104de06d2066c097019a335473b810b1c0d055e18483070a4d04be0448223052604ba04bc157012e066466e80c31cfd066e7bd81b28333066c04bc157012e030c7218157012e030c05481d302ae025c061819902fa029418a41d385d23a320b0c3890765055e054815702c20ba4762416182ae06640e98ec9044e396c0b085b71c1d074e0ab8cdd03373b1472d815b0f66372a0abc1990152025c0ab81d303360ba424742078c5609a20cdc2210336) (ReplayFast.packedGroup 6 0x1c4c38d86e70fc614ec35d86c51e161a0422684230e0e110438e8f6b0b2e137455940df8982049400a806900ba0cfc1a283430e921cdc77b8ebd185a3be408c8e9d0186042c06f871b0dce124c1958ab31df63bac356859f0e391cde1a183450982049400a8b711d4a0d0c00a812509822dc41a2836d1afe02f41b18f0306ea022c1b58c4d00d23b0419f87490e6e01740858ab3171e3bb206fc0df0ffd1d2671a8b711c49130600a806917960cfc1a283431b8e37ac6ef836306da37a4694808b06ea0bec01c80bd165e1d246f6822909260d643ff84bb09821a142b187c70d7a0c7c34684730fe51d266c980691b8e13ac6e9821b0e9201c66db805d00e205647c54bd18c5209aa597c2fb06ea02d4241806f08920fd45978334979700540358027002e362c6f2834d0696378c6ee8bcb0e922edc19283ef1b5e042c5e6c71b096e1c3a5e5c4b50ea52f260358de500d2370c26b8489095b1d24254c4ad0a2a12a25e3c43313d504960358125178737545d4c3451bb1049600a812502060f9c5d4833f17860fcc1d78e1702163a225e1ce1d02163a3a092c01500d6019c5e181250e360f9477083451dcd2f0e00a806b17860fcc1d78bc481bf158c06f86c4978b2f141a5833f1dc52f1676e83451dbd2f0e1f78bc18046005c07a46c98d92091a5dfcbbf1c8205246a94bbf829605146a34bbb8a6616425dcc06b1bf2041c6d74a75871210cc53a4bb78aa62e825d8c5390b2d1c562c1842108521c041c483b9063e1c3c239845b0e292e3e1738590956709c41138ab2971b05146534b7182320ebc1f9406f8a9a01ba597cb8f06ad2ade011801701d92a760af8fb6825f02d4097474f829632b23a1c54f03a91cde05a80670af615f422485e48e571af4392c62904c91bde1388fea8dd71ba463c8c59028e31da374c6e918be052465146e98296051462e40a18026001405041af80ce06ba1c3c423070d1b8e2a582870ad11b3e07283a688a718b413241ad816a01ac0d68448802b005435541d580d60e241e841ad87220f4200ac067035a040c1f68015092a06be0d781d51902019c0828c9483ab06bc0338cb2835f06bc08581111b1106be6d481071bed00560d68015035e114c1f6806b0d9e1b8c08881071bf207546ff46e3802a06b405a81af07da114c08184950d9e008c00b82b5056204ec7d786e302162dc2371c06b1b5e07546db46cf82061254597806718ea01a463d80b7016a008c01282b505620b9c0ee813b190631f463b8271013d1a5e36781b6892b008c00b80f288a702d42248531065315f47ad41af87da06b40818023002e03cc0d78329020e042c6da41af80ce327c0d78cbe865301ac71b8e2b03ab0d1439941af820a32320d6c3f108a2005438e870b0aca0f5c14386f70a8206bc0d68596835f01ac03484d7095a1c4c26c8714835b1b8c06fc68108561132038c06b00d2042c0888d851b1612346c9406f80d601a427184ac802b0fc439286eb00ce008c00b8b8d09da138c3a4801507da1cdc079806f01ca323a037c7250dd601ac03480670046005c39b80f301ca321c2468c7a802b2e941eb83f1171a13b427187490e9e117426b87330e7a1bac00a8345069612cc3a1806f0216041c22983ed0d061cdc31d8a9c80df1c9437583d700d6008c00b8e23063e1cdc07980e5156d0056375806f00e20a1c39585430e4a1ba41eb806b00ba008c00b8495035e06b434b81d51c5a092c1948623002a0fb406f80f31b251a5e3758023002e042c08383ed01e636da24ac0691c1212540858bb10d2d2ed65d0870e8de72cbc3794bb18d02114a5d5c67114ed2ea603580671c3233a40858e8a974b15142b44ba180d601a45ccc45f09552e5601281a4971b13ac7ac854505d215a25aec58d16b92e0e2ab81569703086c35b45b98b7206ca5bfc2b305512dee0bc8229036519960278f3e89bf15442d1435986b2137c32a86648d7f057c35f4b79844206da5bbc16502012d2e0e786170cc6137a5a3c6470cfe131233cc67f0cf12a9e1588aa696832d0407080e710852d0641380e312d91bce38080e70de52cbe07180e10eed2c2e3a181950e492bfe35e868d08e51fd62bf82b10b211686271854d0b411f8e29d855c8fbf0e243e0c5570a4d1efe18987b988b611ca3d0c4f709f22daa3cdc55105aa16923ccc391082e2a541ea47938a7215721ccc501073211da3b2c45f08f51006211843708011bee2978afe8c1b2d44041456b8a8e15a20cdc19b00ed020e041873088a315242b4444f856e0c0e2a6860c857310a42968259057a2c2a041c2b901061d5a15ccacb03162b2c0148019057215ac0778b41025a00a400c8765031615ac07787de857700ac0de42b9959602cc0588b33168e163c17282ec81332b5c227408381061e6c56587230106026438287d50a5202cc04680910056023c213812d04b215e472b8d411bde07cc2c28645052e09c40de8e4e81331c8c0418acb01321f040e484d104b20234048842d0606358c0a38e7a81331fac041c723159602440478b7901061e543828799025a026415c83ef1cba07243d042b9811e2ddc37d409987ca1e4a041cb790e462b2c294842b0af2020c26986490d7a3c6c2c2864504b214f404c870505721c645a5829707de2cbc1f287b8857315e426986cd0c9a09640e4845b16160c0c26382b7025a)) (q (ReplayFast.packedGroup 6 0x6660ff807100d6081474585371d06066403584ad1d4106660358df9019601a473a80dd177202d40118bbf02760a3c1748e9502ca089c13880a90332179a29bc07100d608146fc80cb00d239d406e81ff177202d4011851f043617048238b0901523a5429b8d53177e2bb409d8e7d051e2b2229bc07103fe081403580dd177201a473a851f0b923f9410d80c5002e1b22256c34b06da3a6a105c0cb041510ee065879084171e4428f420583fe01c405a806b0046081421d84ad041610c409e8bbe895b01ac0a58ae8887701ac1b6836f041630841a58c3e841701ac1054205840a07fc0388111018600ec03580730b822c240a58d3501961a92102c1ff00e20db41b382048417019c2ee8590840b005c7d781450222030c01d80b500d601a402e8023040a082c159813b1cd6392c72c8e671ca237c417c8b91019606b42e141ff80ce01ac0388cb9029631b4033806b1932056406581052062179c7f280171f5e079c21d81ff19b510ee033806b1932056406581052062178480a806919a602d4011822102fa41fc147813b171907fe00b8faf03ce01a4035806719a607fc671821b087506b6044817d0b5903be29083b881bf1344242407180d6019c06f8bd700e203bc35781ad00d2019c1bd8ab719a2325c67d8167196e2e8467084eb095a14da5d0c48d0436031c1fc8335001a004c5c04ab780ce008c00b833d20ee323a3a1c3f30e7b10cc1c483b88d5f03bc038806b00ce1ab467441ad835a321a2e6c06b00d2154c25544958436088466c4357992e0cf465040ef86ae0d2c077807117ae01ac5e2806b035a37921fec2710d450f0e2a983d4813707d404d435780d601c40778edd17ae06b46ee40ef80e201ac5e28bd700e20cfc1a280ef0232377a077c071067e0d1455b8dde80e312545eb8023002e03bc06f83c306ae0d141ab837b00d2371c6c9836306da059c6f48d2901160bec01c80bd07fa0cd4580807087fb02f404580691b8e02dc02e80250cae401c2e6900b07f608840f381df1b990d5e033837b016a01a402e802318f60d8c64482fb191e1234357865717120d5c1fa83fd027a31da38ec06b0e0f148428a83d4878701ac24a8bd701be10d41b583630e7a362c6f0816706ee0f0c1d4841707de01ac6c58067190e10d46d783d50216153c383870b086e1c721e1c06b0e7a0db4690836b004e005c19287430aca2e843cc812f07851d0e033806b190e02146c580691b8601741f98103179a373c2758bc91bcd12560358bc3092a2f0239bc63104d5125606f849500ce0d8c6758cef05f6019c0348ccd06f602d402e8023091a1abc32b8b8906ae0fd41fe813d1949125606f837b17860db41b18bd700d201741a28ba91dca387c75c8d6f0116059c05e84951da62f340818742892b01a475c8e1f06c63b9402e84eb1dd212541148b0102061cda5e1c06717ae01ac1d78bc319012f065e08dd497b314641ea4bd781be2b6e21a8ada97ab157c5e9cf6904cd2f36062821b0d0e2b342e0800300e52f2e1a0834719e92ed65da8eef069a3bca5dac34906963bfa5b9c33f068a0d0c77b4b0b82fa1ada559c22120251b6e36d88e28677340419d8cfa8acf15142b347f3964e2cfa3a9c027002e14d429983248bbf01a4033802715ea01fe03f85de8e9310945b946c78d8e29da3a1c3af09291cf61d78119092903be1d7811901dd1ab6677833d19cd037e06f873c82c310cc0b0468589f2099a260c6bd0c522cfa1e1c06b076336746d781471a4101c66f684eb1ba6086c03840df80ce037c00a86850982323464586ad00ce322c0348c7b191a01ac6438015004e005c1f783c3191e0cf42468c85064a2e841d847378cb6401c796900b001240c2356c06707e610cc53a838907720d8c644806700d231ec0358c87191e2cbc24683170ffd130634280df00d6019c2608ce9035a33fa342c0150d09130600a84c10d0b0f943a944ad89ae01ac0348487095914de685833d19f9130655b80df00ce14dc2608cee8a6f037c00a806900ce04646838cd70a6e0cf42468cf906c6340c59787ff0d0a0c5c18f87c68a6f037c0338d0889bb116c26784748983019c06f8ced00d2333400a8027002e0cf42468ce7075e0c945db83b18ffe1a143e343ab8e363d747b785630a6e1c4c25b8bb48657117c23e4317896a12dc3f941d58a4214541e841ad82322ada092c45908e503d611385b681bf1304092801501be03d418b832b035a0f941ec87cd0aa60752195c33f06863bdc7828363165e3c0a18bc0f500d201ac25484d7002a0f5c5b8811906560cfc3a48ebd185a13ac0378ed7062e3a72195c01500d201ac25484d7187a3afc71684eb00de3b647508317818a086c08581590b6e1c6c356871c81eb01ac00a834d06960d1407a81ad16e204647788e230786042c5d08bcc835b01ac77e806f0aa606b207ac06b0655037e260812500d6037c18b834d069603d4195ce9f002a01ac5b88e9a81eb0d2c00a806b01ea2dc408c8e2302160caa07ac0c306960d340358e291dde042c1b68d79007201cc2e185cd01ea0fea195c71b096a1c4a07ac023002e03d40f3806b002e009418f81a716163aca18bc015016a01ac0118f01187e0cac1eb83e507b20d243e68ef30e860eac1d8836308920c5c3fa813a865701ac71680691d7e3c0400a805d1dfe046475080c30216) (ReplayFast.packedGroup 6 0x27ba389c52d01ce2a42387c5730a721212385c06b07a91c0683485628def14e429e89508de70f641ed89648dd315cc2ba89908dcf0f6c1ee882882d3150455240178962005a04dc06302d1010e021809a8d932dcc5da46af884a2dd2348c4cf0f7d1a0e29a87de8cc3108c4cf4571818e15c2054c16d01510cb6267832c8caf10944cb43fb817a0fea302c2b10d2116e6043857d01162d9479e8b6301122d648448b5515be2db428d85130b7117f62be857f028200c47c98f9f02d601f214ec2370539044e0b681128bbf140420345dd8832149479b45d3810e022424845cd847202ea2dcc493095e1d2a25dc519054d07ee0ca81fa895b18dc2af445582fe06f21d5c25b04f90ea616a84de86b300bc00d81a480eb174c000800d00e90d5e29184aa81eb042c07a434f818a02821a1c2f70661028605085b8862f05bc2cf844885f705f45bc42e788821b62105c95f01ce27fa102c38b083103460b680d0835f109c7b641ad88ce00d20ccc2e505623cda05bc1870c0901c600f80ec80bb08bc0df4025a13604c200bc53b08b22bfc2af401580ce00540cc801719220d146ff4017802a06640388017002a01c40338025002a0664033836d06ad00960a58c5a802f0d1419f814b1c4a0db469c4015804a01c402e81070dce06641a2833f002e0d0c06580dd00d21cf41f980151d3a3af40b3837b0186082c5668ed7045213ac77d405d80e206641a18025002e017408280dd0e860fb400a84350e3a173405b405d802e00941a18071035a0fcc00a805d086a1c720d6c0dd0e7904be21983b880bb019c1f685cd0e021c4c23d870f062612cc67d4045884a0e0c1d0401786860664038806900ce011402e81070ea6005c1f6812f195a12343ff831f062d04be0838017075201ac033855307aa0d8c5978cba802f009c00b8325176e02de03480670ea602dc2468cac816f1f1c072878280bb0d0c02e83ed035e0d0c02e8565008a0c3c01283d700d61c043858015085210d41ea8381074218ec341845480bb0094022834307ae1c2c1d586c50d02170a022c30f004a0d0c1eb8071019603740828159008a0fcc38d83ab0d8640c43308f2d0b8e29d438784b7069e00ec0618072808b00941a183ed0de601c2020c179170100960cc8071035e0d0c0128045025e009c00b804107de0c92020c0b702060f5c035806900ce0c7c02084eb095201740a58a8f151632ec6608cc306ea0bec24682290f8e1f941ac842909762b5c22a405d80d2019c3a7404180d2019c3a78041012a032c033814b196232ec57c821b06ea0bec102815f02ca328c65a805d0cae0cd42468cc080bb019c02e8023035a2bb4657420580ba052c0208095010a032c03380231fd61abc13881ad196a32bc57686e8816f02dc08180cb00d2019c1b68c6f18be318c04583750bba12b4633412f86c60112054c4130279011601280710332019c02280a906ce1e441b38067067a052c63940bf8a1e14241ea40a980ce32dc19e8752808b066401286c90bbe040c03880cb00d2019c02e812f05ce0dd417d804519a232dc6708cf10436056406386f6808b032c034806700ba011405f8cad196232d410d8165015209c47f585e115f216b40d68179195e424465540bf808a032c034806700ba05641028cdf199602a413882270bc23fac2d681ad017e05e466c8c672122331a102c0cb00d2019c2fe8ccf043a08122fec0cb09590b9e0338714853b0a742fe412f835e0b9c09744ad82b212b2102c159040908260d0847e825f06640d780b7004a01c4033820906e610c409786e88f23052c635420986de08223a9c0671981082603382090b2102de05b80b5209201f2364c6c90116019c1b3871599ee0cf468246c9810a019c635833d18e51abe2f090308d5b10c409e45df8332009403881af00ce08242ef858f065204bc1b786e88bbf177c03381ed04132af419e8aa8804b066419f8345041200941b68e9c804b08240cc834500d239e41048199068a0cfc0d780251d3a00442eec7530a6f0dac0f64025841206640388025017a03146a64025820600941a28e86804b0d1428f821b0b923f941238d5703ce032c28f85c1161202a41a2802503d605247228e9915623a02104c199068a0cfc038820906d60dbc2ee420983320d1419f80710022040c0d780b7004a14dc10586ad06da0d9c35784eb185e3bd477d859106ea0bec249822906b2082426181df1d991abe1b68ed68d5b0d1419f85dd04160d140088753029607b46b545dd829635d229bc199068a0cfc03880690a6e052c6b0453780d20db475e434395b60d0c29b8071020e03740338015023e1c6a1a1c34300ce01c406e8537020e047c3854343833214dc1a18071068a158c362868116e60db46bf814b0b8710ac22a453780e214dc08480dd00d6019c08f83cd086a1c2c00a83e50e3514de0338071197a0664684833d19f20db40a58c70895b086c102c0c7159906be102807101ba06ba102c19900ce12b410286ac895b01c4033820506da31a40a58cb2840b06641a2820501863a4a102c20500e200ec039420580d608145e2444d82b210ee0659030840b019c03880dd023a06641a2833f06861c2c1b6843b040a10d400a83ab0d7a1b1434686810e2a113221dcdf7029634ca102c0710b822c2406582051d22059c8184205887601c20ffc34b1841))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c06f4207890211f419189b481bf10c45e4809d040e231c20c80df0b0610ac51c8a351476247c0ca845b0a721e1478940df8a5e10c4049835110be037c3bb85dd148d1dde1eb852f0ae610c41a88777147e134c0ca87f50b0a143c47e863117c626c23bbc52f0ae613442c286310f22065438a8ba9038e12dc13282550eed1e4651a83e513fd037e461852f0862024c1a880df0bbb29043e68715168e0ac40e384d712fe177206fc52f0ae6037a3bbcaa7134110661a882070862024c3bb896b05621fd421587910a1e14440e38419054e04dc16580ba8c5b18b41354785946a12dc4fe420788622f4c103472b832a0eae3958f0685133d7435e868d0c520cb41cf826a81bf14e406f4207813a0eac3c280e7085a14b421888270512240c4b1819509a62f24539820713990a26073842d0a5a10c44818963032a134c1448bdf14e5258e2bf8bdb1281240e2bf8bdb14d90a260d1826b0c6216145ce8b07051203c2413c827120610b45e1855901ce14b44cf89bd126e15cc59f862b89a618aa4a6c0f11609240e073842d0f1a0f5c1c888fd8aae0f3a413c0e7085a1e341ef8a1c8fcb15fc5ed8a708f0b15d404e83ab01ce10b429683510f0a1f9441384cf0b62191c7a8866d0cfe2f5c3fbc0e7085a1fdc59f84cf120623dc5e6831311fa2fa41d348278fca15d4073842d0a5a10c41a88bdd09a216c43238f510cda19fc38ecb3f138a271c5e6871d13811f96216852d06a2209c3f247f792320c4c1d383d912711f96218857f01260ac45e282c9151604dc3fb8f4f05dd1e1604e83ab0aea039c216852d0f0a133c2d88f510c6e19b4133c26b04ce141427c83a508de157a3c2c09d0756039c2168bc30f1a0f7c50943ab88620eac479898709a61e144c8842d0992258a3c2cbc9131d132629683df096e1f921d5c6e907561324216852d086215fc0498351129a1c545a381c709ae0ac454585dd0f0a25fe09b8f4f09d9253e5e4898c929b10b4267852d0b6218dc3448691128e3c1c1ed8bee8eff1dfc1ed897e8eff1f8c783894e89930d44216852d0862024c4c5877f11e22534268854105621fd42878511083204dc32486471e9e1b7c33f84ed09ae13245558598931b264c26c898c875710b421883510756262629688278e2a071c5534691896e1a421d5c6e9085a14b42bf898b11e2134455382b105922a2c3fa80b7131214241d58539050a12141f1882697df2fbc25b895c97df1a444ae497f930a13644bf4beb8a8614ac258906a881b0ac42064bb98a762ee25f4c3d70bd52f960ca8be384aa09925efc5730e6f1cdc2c24bdd8afe24f45edc2b115152f665e18a6497af065413542098066007c1044bd38a661fd25e6c45d09b213125e4c5310fe92a1e54385848e7b250c39e89ce840f15cc12a82068e7b065439e4bc58562096c16482a88ea71d4c0ef4209861a0bfc1044bc387b62ed2349c6930d2a18c43378bc304d11f8e25887e2978714141d2471d8bd60f5c38e4bc19ed21572548cda11b72051c6954605856e0bba206c57f059e2a442d2840d0a3218125dcc4b10abd2ede16e85510b491c6e38d83a4976b039c3c64b598a5e1212541ca83074d1e363d08b588277024c3ed409d827602741b444bb8976169236bc6d702d62f6479b46d797b20a9a1b4c2b30afe0944106821106d21e347cf851100620ab4153816b02790276218809d0a661b5a04ec13b01392ea62ba845b099e3cac23a472b84aa1caa5cac4cf0fc9027621882b30afe024c79982510a1e1444106821108320a9c04e813705962e5405d4b478aea116c2678b4697431e0c3c04b6d96da3e7a5c6c45f0aa6149a36bc57f0dad236e25a88da96f33da42b14b7596e6284c1f5884a96e70f941f4883a96db0c3423d4b6b856a2a2a59ec5290a56262255bc0dd04cd1cf612a8268804f009c7cf4679872600d221fc4cf087d177e093841089e314f42af44ef8af214bc59e413b956e04ec39e44cb8bbe13bc27884cb0cf2101a2efc6cd0ffe19cc2ef418f831e060423e473d8e7a1d4e11687528e7b07940198f9e8dc31cf43704b6587b60f7c50b4b63967e3d842cc4b599eba2d5635e86290c761c7252ec3d716d508062b982008d4329cc52e8573165d19de576838307b619da256c4ad0d411a1632485b10d7a3d44342855e95f3117c57c492f87b224bc5764b2f9e322bb257fc2db04fd2be62a384a495db0e0c2004adf806a098c56dc3950a4d2b5e29080da95930e5406d4ab782762a3a552c01f03492a462d285090b212a3e15981d7012609447cf8027151e0d942bf8f330a220ffc5bf4a8f854a0bba545c5310b2112462488f5f0c1d04ee218813b0db127be22e84d9099913062608f06933f29cc53489cf07b6265e12a80e717a63c1a4a8c323033e11fa39ec63711c51c2e7a88266882b14a429689708403192435e88e282770d9c218857d082a04ec299859104020d8c39e847e827704ec38547ff8aea27ba39ec5150e791f962b986490d7a1e4a3efc3d907b6287a3e3c0e70f7f0e9c338826a8f2325b44b787838a561c523a9c23909d91c2e12882b50e1504ee00e801b03ca02e409d474f8a8a169239ec45f0f311c2e10a81810349105620a84310afa024c15985910e7a1424385473d83ae04dc05d47158aea133c38a471d87461c6e28282668b5315e42d4471588b6) (q (ReplayFast.packedGroup 6 0x263616f84e70b451c7616f871d054d0ed612a869307ae0ed406e87cc88a7114c23a498b8aa6149c0d6c4650359037e0ca80de93130c641dc44038a0a100a23bc4d308ed1c3e2588aa08d13133c295870e88ef14ac0ca85b10d123d44135826501ba140c23b83b892830f5c4f5439d84aa1504347439b89a6133c4a0428989c6168414884ec81bf0a241cd839d01bd261e26984cf1249260e0ca886c930310a4072873688ef0c3c23b44c788b6131a413c52b104d25fe12a86ae92f3039432e497588f6016c0d046098afe18224b7cf5d1e1a16621f3c3e7140925a61c9852692c719cc20146af81ca2da4357494f816e250e13d82a68f270b3c3c9493f847a06f2499c45f08fd24be14289ca9253153c38a4923886a1682481cf471eb923ce1c18b369183230425a88aa90c7218c41e48f187b60f7c1f1883890c70f741f08a18909b28f41f28a068de71bcc4b2898307b225c2379c84d0de60f944ac484d92ba0f7c4b5483d909a20f41ec88449057098415347018a521c023fbc2a90556024413047e5811e0244155426184c2098c01a479385560aa404885190f251f362978f288f733e7c1b94793859e3d54155871d8472168a304c2a70c12149a38ac2cf0b491c2e29c8b6688bb117426c8aaf15d50eee1eb83ba8daf0e042828ab707711a4e29e8b588cf714e429e89ce865b0cb427984ff16cd18b647184f99e261af4281872488a713e4229462b82e605322efc4d306c910062bf84008a970fb42f54365832a0d922a1c55508ce149a265c19510d5009e2568026898b3cdc154823703bd12ee215842712e90cb6294832c895b14d421987f4890b14a4242449d89a224b220ac5290939100612d868286d3037459f432d96b216c427c870a861b118c0ce847c81bf18b4196409d832a218a013c0df004e02743154027898a009c4b7852f01be28bc2bb8a3f06d2109c04e8925032a134c2a5830c86d313140138a3f013a2494269896f148e037c1b48a490b422edc2a14369924a134c517857706d2108c51c43698a7214bc2d886370abe12dc50143658a5e2a1a186ca871361009e013857f0562177a013c0df0d2612ec1588575098a037c0138f3d01260d4420a852f061a28c45258a411476133c22d84230ffe192c5a381c70cf6135c20084ed07021b5c7a7430d81be0da40138093061a3e7c0198031095a0d943c985110fe912b615880b9059608e409e82aa861b037c1b484bb056215d426280271e7a024c1a883651f3e1fd4019830d0a2214243c982cb054e0aa40e380b7024e12bc38e871509a2132c2118a3d146a12b451b4793856202ec3c8c1df059a0a9a1b4ca8f06d1105625d84c501be25a420a897112e625b44b5842312b20f9425b8b948e7b065445f471d924224a425689228e2b28ac51984ad14591a86213842b14511a4e1b18b6c895b14e426784b1095a2f32348cf470f250abe12d82ae8cef133c57287b8898b12ec262466d89a6192225dc0df013a0ac416785a70976139c3488f9e8c9b016c192453f89b214fc2cb44c581be0274262862b84123e7a262c09d098a037c216852d06a219dc073864d0a9618ac2b9866d0d26134c0ca85b10d9a3d44339826904aa26f457689b68d270d444988937125e245a336c66d14c11a4601981de8cdb294c1a8892f143918ae52f8a6f12861cf42bb862a8c9b19dc073842d06a21a44296864d0cda250453384d30d4119363268a6c8d2319dc073842d0a5a297c537894314e615dc1c184d3120629a233bc42d0a5a0d444bc86e91322261c47984d30d9a26043398aec8cdb15cc296866d126219dc49b466d832a134c39b464d94a619dc53044c58d22037c04e84c50f220ac40738575085a14b4013809306a21a4c3e684d10b623d443268715168e06540e384d704d2094c27682a7059a3d3a326c3510d261f34268842d0aea14b4366864d0b6219b47a880e71056152c38e47cd81ce10b41a888f106a210b42968715038e2a9c2ba84cf0d9a19342d8866d1ea21fda349c2b10afe1f34158857f06ca2a2c3f28a27032a0c4c34947cd928a177e1b28a8a898b1e4426244c9805e077a262c0e70aea10b429683510bbe132426885b10d9a3d44336864d167e2f5c3e684d714b613140e38501154e0e8c1ed89b88f9b0ac4013857f012613b41b2824f1e9e16447cf82cd0a2200cc0ef82a68993039c2ba842d0a5a1f342678715099216c40e38f51154e2cfc47b45df81ce15d4216852d126613442d886cd1ea219cc59f8bd7138e295c2ef8bc4926715d4296893f126624ec2678b2892070f6c45148f1925a24d44978912905715d42968a63127a29542688b2e904f06545d447cd925a19dc49a477f885a2f623bbc0e310551a4621680df1e7a1a443bb852d06a22d1c26b83650fea253c284850d09491a4621680df1e7a0d44158809d0f9a1ddc2ba852d0e2a2d1c4c485b10d9a071c26b86890ce61a443bf878512b6177c79b477f8a5a15d42d886370efd1dde06f842d013a1f342ba852d06a21b3433987910eed1f3620c87918a660d943fa47858a32148c252477792ee262c576897c8a8724944b78a3f148a26c452381950a86414232ecb69074d194e329865c8d27039c21686930659152e12d8aa70592152c14380b704f9177600e8612881b064c18787be81bf103406f4419899e134447840df8862) (ReplayFast.packedGroup 6 0x840798019005203b41338b39011a0abc3f58173065a34440f983a509aa17441fd8f3f18f10e9600c802b08d611b40d28da2855f0384357802084cf10cc4a040f3803200a407982af0dea00842948b3908961ce428c83a50aea12fc324864b0f9a16c435e866f04ae09547a882670f4e1e5413582ad0ec50abe39c8021003200a407986f50a520abc1d2c7cb07c61c62157c44b167202cc046808f0aea130c25f864b15221f342d8866f0a0a095c12a8f5104d6064c195848109d20c3c1d287a7055e1e5239cc0210dea1ce43c687ca8e73006401480f30dea1abe2258b39097e0cb2225c093011a023c2258d9e881b1d94206832a8ad7038419645198e220f8c3e2441f88660c7c5504357886a1e6a010c0210ead07362be80b10126023c0e64021804200b419c80210126024404786e307a615ac0cc86ab15963cdc1df83c107da094c20f87290e821bbc39c86af0e750aee0f781eb1b79066615a82b1010500863ab86e30c1a008405880b30dc60aec0468029003202440478a51059e066428c83570ad20a2c27480ed0ea21d6c3a687290dde13640708a90855b0244047825b05590ec65df83b093c327846078c6103d2319a607c1eb03de331a1abc51906ad3026689846f1a3d2d760e48ea88293052413442af8122023c16e82ae964f02cc2744a5f875e0c92528c091011e0ac415549e198ca33140fa8cd881df10cc18f80ef13cd2336215842d13c121162158a50905f10ac32445cf8b9e0fea410c82101ce20ba412c5110b1a00ac0488019011a297c5ae80828dcf14f45938be28a07016c4668324813b027446a42658a06099208fc3d70dce0374412811e8e7b1cf429a885e8e7b14cc29a873c9053114c48f482598122e2c604804902962bda373c6e7104a0f8c29a80e110e920960718c0e9047211407388288dcf14c429a8c1710461b9c4124c1781ce14d4408445389a6114a531c179043606ca520c5c100e51bce29885350de614cc43181950fbf29043ef8a6298270f7c6094c1594261f7c4ff4c1387ca28d2608c5330a6a1b72607c5310a6a25c407088449813302460783df1812039c4394c0f981214c40738880981713942764c098a6614c429a88bf118a12dc4554c058aaa0a0a601c33907a9300612b81c90535103e21687cc86170c2c2078f9e97fb037453b83d716f10346068841688a706542294bf985aa0c0a5fac433063e0eca547ca8f006916962a784470b490aa60b682a897e710c420b431182fe0c42124c249172118b629c84d30c592fbe16a82f097d30e245efc55707a12f7629a857d085e164217fca3d05fe01f24e4c38913910a5615e825905292f6e296842d0c911fee24684931bd91e263c48149028a35423c4cd45029638fa3bdc01f1e3d132e46f84cb11011dbe3fd876f032a1e223b1c77b0ec606543e242bb857602ea5a3c259052d2a2e5a38a8b18fd2f660828d1a8497086412544f9830e08d40de432f87f20cbc009c00d00261ada0e1c23d03850b9e21782e688a713e427a845289f313e42af4bd781ce2f36216878c976f016c0d34099885602625d8c42d01c60e9a232c465066e12aa2cbc53b09b2165a4f6c9ed057a26e25d4c2d305e12e761ca83d0898f116c333867f098e11d25cac2b520892db602d8974869f086c1a74b6981220234107872296cb024411a80ba96b3059c0804b478222042c6c34205885e0812385c2570e152cf60738b3e966f09545944b2f84ae0a5a594c3e9155d2c1e21683a695eb041c0828cc08a0f15e412b850695db18a42bc82570a0e192421086d6898f131c0c981c7041920e612884ec8d43128441c444d820a1132263c4cf098d030621686a08087030402149f78ae627da54cc42f15312b962978b3c8d7308ac35c4adb80c23faa55bc6070b8e01cc00281b2953b021c54e466d8a5619b2541c52d15051c760738a76835f06bc7a98a768b47168c11c871d0556035c09e4aaf81c22d9a2fbc4270706038c1d185f7035d0b6616c82d7017528e65b28a0307ca28e2555c4370d312a86046809306e528a63648cf914523422547c7331399145e28b851901b50c76230831d08f52a2e088810519252a1e291851504fd29ce24f852694e3063c0f249698aae25a2126c213042a09340f245b3834205fc14045a9839216a22cec5d90b3a16ca4fbc5790aea27da52fc08f01223cda4bac09314bd0aa60b782a88f8315f439983910f8107360e6841a83bb08b40ee459d9f2216740f585d68307148c0c1897494d707242484353805e0d4a52fc2ff0069295652a8db31916042c6c74a5b84a2085252aca55193a04446fe4a55820a041c65e4a4b84a208341778a45846e079251ecaf500f928de14089cb146708ec0df4a31847e13a2516c3f3079928a619e8cfe944f22dc46283d911b128662aa87330a4d27362ab8ada92df24441ed890c8e6709743994863923224e41ec89268e67097c01a4015802a1cca41cc23d037d20de41c883707d227f241cc3e307b620e241ec53912dd0f9e431883d07ce28ea4e2c557072a097c293484d896a21ca370c6e100eb01d442646c1862e1b02140c557050126d629785a88dc3289c52583d914d501d61ef83db14350196032807487ff1b845d842cb85960ffa4cfc553094d18b60ca862c9327155425349918ae615d4524498f832a217a4b1c9630d99))) (q (q (ReplayFast.packedGroup 6 0x2b145618a951e62120c1b18d1f007e0d2c03b85c11f822acc68b8f3d15fa0e4409b818c80f3029c07a8d2706ee348c03c834b0e9901e605380f51a4e01e42e083771a4601dc01f874c81eb000468a815502de03d207cc2711a3901e658480a7000234540aa807901eb347468680a581ea344203cc16b1a22343456886a4800705540b580031a19001e0628b90800334340038d2b00f23164000818902563442000cd0d02aa31640c48d11018600046928aef00133cb42e3807b069a34a2003cd0d0012001c052818718b102966868d11021a2f64032c0f31a49002603c8d1118b2343408581de80033164061810b000234ac003817f1a2600f403985c1161202940aa806480072b44818400198b2042c0618155038604ac0048001000600f456d8d13043e08940528d1905b6345a004c10b0256030c0aa81e500e6002407c41e58312017c0aa80c3025618847c58d0f045605ac68e40798ca602e40ba81bc80cb40c40b58ad0800f02e40df8d290d4234840de826d090605540f2800700f231641a280651a4e0dec686865b066501960b78d0d00ca344203ccd291e7e199402689331812205a003c0b9037a3434694826d037e120c0aa80ff0bd23cb432f85c70e3231641a28079000e0cc20f2c0b9037e34a43508d21037a09b424181551a4a0d0468680ff0bd23cb432f85c706620d0c0038d1f00f23dd462c41df98b205540bf8d13007a077c68e816b1a22343456880c30da5077e68882b71a52019468641c386fa0dfc69083c11a4d0626686818782163442095c26d017206f427c817f1a2e344c044822502560cb40ba8c58825709b405c81bd02ea0292006c00d1a2e0cd42418b1a814b34a4032c12b014a34ac62c80c31a3a055405c805f158a2b0c032826d1e46344c01e81c3037a13e40398483093e128468b90350312348411181f706f6348c1858d2680cb3164061815500ca344c01e81e500e501960528d2b18b2030c68e85c51a420d14032807b1a4e17040b68b090d96343a095cc59018634740aa80b91a320874095826d11ae3fd2095cc591a3a087406184551a2609240f381e91a2e061c0ef40a598b2030c68e8155017202941e38d0f02da349c2ca82c51a3204ac2b8826d0c46115481a8b911a250b1662c80c3078e343c0b680a51a4e0dfc162826d1e46344c35884f90112345a162cd1d1a4e16541bf84d7018605547fa86550d72120c2d38b0d0eb21ac4689412b818604ac16245c5817212845814065818605541a2837b00ca08ac10e8d2b07ef13ac68c43c7814a055462c8087078e3484243837d0b890f1e0938171158a2b0c1e380cf014a02e462c83f706f2348c343830502aa02e405a802118b22b14561845504da2c6468f805b1e4225d4399849b13990fde067808702aa02e41fb40a58172316405282250456087c68b8d1d1a32061c0b58d111a1a343c08582db0d0f344c01e862104da06f216dcf2305b607f2069c05f0452122435b8687000a2902007c06b004202ec56a8217047608c468b8d151a3205f400781b3018a182c33180d309861c44691432d82de34441968d268cb7196c79680fe8ca7346c142808085ef347c17b86528dc31dec78e4697869606de19c82fd1a3d003e01084890fb634aa005c16500c209c4005900b1fd240ec00781b68017002400586968bd7085c11782311a2a34740be827109b706dc7d486be87b334ac1be837f06f234846938d23078234941e08f3d178e11042f586e109b628e45118a6707b2291a2ffc2191f0907967d290aa831b06340f241978452065c3a884891a51065e03386030c0e40542ff8f2d01fe40c41388003019e2b4468e808f015e05ac56a8d130176345c11881971a311d465bd80af1a251bfe58086ff1a461d361b18d1e8e8f019c05d42238112088c805474186022b0239dc0f31a351ce62468d28841f345c6898d19041e07a44324653890e347c604833d1576194c25c45dd8bba3c7a398c22516951cb613d8d1a85f30be47ba8d1e8e5302245854723818e344238cc11b1a351806063815d00810b1e03382a5848a0a760108d2883c334440ac8d0c808312240208089010e002c68b8d0f058e0a9411b81e703c1010610d80630d6e01047c6817702fa344c0f38d17053a2ac430082a309891c46035848915aa345c0be8ab3058e3f040f485c11a260d8c68f81b5015e31620cdc0010016066a2dbcd0d15c616da37fc49305ee0df419a419782f607a40cb907f0c7f18fc59745198aea14621f3c3e7106e23c41f583e510810f261c48c02878b0f141df8526878f0f1c1e481888deb3c1c4e346af8d5e07bc0f48d308d5f34b40f58e028c97099c42345d18e66272a28cc5770af227a226acbad023e2c1225fcb090875112e0ac80fe881f22ac1ed88ae87f720240738810874b05ac06d436586963032196c37f0d610abe02a8c1084cf039c3bb41cd8892073405d41f392ba29dc4ea40f382360202049c32500662eda010cb510126008400c802b03420cac3a64021804212d439a409396a21c8c04981f30e8e03cc5a882670aee0064048802b0e5206540d38751065a0abc5538b5d0e610cb614282af86ca1cb2079c3f501e5099e26784d30ed507ce39d8431166503b6073840e81271ca4076808f0842024c59880f38856109c3ea40ed804203cc076841f0e2212dc37f40ed81c2) (ReplayFast.packedGroup 6 0x84033800100821ec468c40419a2a34a40108067000202ec69480631a4212340018d2b1a2208e411f8d171a3a01045594065800634ac694802100ce000411e80ba80c7000c69580791a3234a40108d1100ce000405d8217047a08e411f8d151a2e34740be86e1090606cc020d03b0c4615c2001cd290006120c24386e11a41000e001873b0102040c03283cc800734a401080010006345402089dd1a3101060018d1502ea0104693808102060192020cd290042029c6888041030e3472020c37f0b2a15c4270864f0c3d000e6948021014e34440018d2702ba010468e809f1a321c8c0318570813f000c69380411a3a16541bf8d290042029c0338001162a345c559860b0cc61382020c37f1a52008468880010c0234641188746800707846948021014e344404f8d190e46018c2b88d1d1a1a01040e180031a49018e0318d290042019c00286230c3e40ec1aa81b316f6348c0bb8d13060a013401a409f9a520084053806700022c543a38d170462347404f82711a19027e55986072152180c5c480050002027c1608d0f051e3dc41fa84131a460de417c835c815300044ee40a39a1a05942db4025806e3162011c00100d217247f280210176277411e8d191a561c8c81e40099a223164011800907ed008e14e80010f620092004c009000a0004034806b1a2a348435183fd06ea09b468e8d230b3e02a41728ad11a1e0a3c01140259a22316468c800901a5008e055831707ea00943524009847a08fc68a83fd1a39001601880091a4202c4687800506f60dd46938d23001b104c7cf400581ea008c68a80091a42343407c8005025634ac249800b1a3a08dc68b8ab30c16197c37f4005804634540068d270012348468680c901461c8c68c80fd046608b40808d2b1a2e179c24980048257008c68a8d0d01f2032411f82391a3a345c0b282710585008e68880f5046a345c04480f9045e34643918d0d00c208ec68e816520163fc4064801b159a1a940818f3f18b100360118d15001a08ec07a400d9a3a002469080c91a1a04ac5ac85e90cbe3fc40118d1502ce018407c81591fd2088c00641598e46346411780f48257008c68a826d001210d40588d0f01b200bc1e181c0804704ac68c80091a42008c695849301ea3434064822d0462345c68e827103be2d62011c12b00463462009c493002504ae3918d0d02ce002469080f90e72004e1fc8013066902c605881591a56008e0118029022f00043d8410d8052008c05d40b19a3203d439181591a5602c468a8d0d02be002469080c9006208fc11c8d1d1a2e09c41498117025604320acc0b11a2a34340af80091a4203e4249837d01ea062468c872302b209c40f28d1c831303d40048d21016234542498d0d045a17ac68b41598012056469040b1805e02c40c4872300ba34620c4c1270162065c01781890219065e0048d21005e0df4695823d026207120c3c23b0e5a06f20acc37d021b3434043815f019203e47f440b18012049c058823d01e902c628b878515ae1292004cd0d02b2061c68a8d0d001209c468e8d1b016234340cb8c59021a120c07c80c90e46344408587a9156d079611882371a32345c3918728830f061c004826d1a1a0184017861309f206f468c8d1704761c8c68e81650ac23f94125419780363c7a0c3c197030e34720cbc10d001234341388d1509420f620c3c10d004600a400080bb047e0f6207ecd0d004600a400080fc821b00c419c40fd852234744ee82711a29002600d80091e3e3162004c1971a3200c41ca83391a1a032400483c11a4e059c0808f2d030e1c8c2418d0d01f22b145618ab71a2a03fc25080d71a56343c1bf8a9c8013065c68c872300620e547988d25079e2b8c00480fc8007000c0868d1082b3056468840fd9a1a03241e08ae301f9066e0cd859a832f34340648031032e08bc118822d1a2a347468b833909062ddc0efcfa905f5065e01480010d4d062613681c08263097c56441178be2045c137412b82620dd41fa8f9f1a4503fe24d84a30a4d03e610b80f5804600a4069c001017502d624c8a7281630ba468c4079800208cc14e874680cb01940018d211a22019c0008d2900420d0405d80791a32031c058823d0472345468b848d156640ec311824a816334a46908d2b1eea02bc17b407980ce00046948021017634844ee82331a2a1fec25488b280071dec19c800300f23452053c001042e1d1a03ccd290042019c0008f75015e2d944ee89331812083a001cd111a1a056419c848300ce00040018d2b058e34a468e802104e202ec07f82390bce345c002cf9d05f5000e6888d0d02b2065a000cd11000a349403c85e91a1a04340008d150896000c07c4005800a1cec62c40799a52001462c80011a2a3dd478f80a7003e01e2053c00518b202bc32c8d291a3e30241a384b880f3120c2468f1d1a4101960328d1a800b34a4002803781863442002c079000234540aa80051a4212341a2832f044e34740c480031f4a01ea002c189014e348c04580011a2a03d4693807902aa02d40588ac51586034c69581df1a4a04ac8268b9100e6347c6898037000a0bf47908553077e120c24b85270d6e2e0413082211a3207f468b412b8002345403181550b8204ac57d41df8002345407a8d27069a01ec2e090351612026c0018d1c8257086c1fb40a7860a000468a80f50172)) (q (ReplayFast.packedGroup 6 0xede4b48a8e874f09bc1db41a580a60692110c5730af227e20c3c119030d073e0be8221039d0e76297842d01ce1cda1cdc56f133d0e6604885cc86fb2c7c2ae437b8a6a22a21bcc2b1054d0d861ef83db122104d609a84430db10d760ca86fa86ab260c441434f87220f3a15dc2bb00010d0e01d80c3022201ca1a0c88d112a0f6c4444335832a0342199c39b127a134453643318326183a197cbf50a42279a196c6710e910c2e0b983dd0bed03660a080d90062300a182c16d1f2502861c483ef01410bee29e8bd4821f2f0453b40a187663c8411d407787b614a422d84cf150601dc087846f0141010e0218ff320190be6294868485ef0e2401183ef047609bc17e83b285cb0f6c3a440d78282036401880d685b7213443e40d78aae035c7c9816d14b205ac1498338819310dc064426784ce192c070897283ab0ce40ea40c9825a109c06440b381661ccc16d42df92ae039c4f142db8aae3f1c2e842c7817a0d82162cbab0e910b0e41180e301c225c2160c079119901ae070842d00d614143e642a59b6e2bd46ff429d94d2087c52442938b1a162407f82828523087c45f428f93e61f844f842898ce209a213ec77f148509c607382bd16c5035e06b814084df03a4075803484cb1f947aa41c1885e070204dc25f013508ae2b9822a80df01bc1814261885a18e2125c433131109267dd859c847b094428e423b87de2fa211bc55308c908d61428ba8846710bc3d9423185be168a116c42d0e2508ae297839c83f7134c0fd406f80de0a22114c2b514b5089e1588792844b1094479422384ba150a10fc42d1785083e25b88da840314a4297897a81fb094407e8a5a83fb151c57c8b99065608f422a41f7885616c20f2c127083907860dc819083bf109c0968962838b117c4f3406b8a5a01aa0e1c5290401070654c83630f6506f618f8764836f039c583409380b6024a00bc017061e2ee435e8aed0d7506d62a983d0836714ac29689fe833710cc1d9419780b2297a04ac0950d5e34ba0c4c25704d1061e1d780f082ef14b4451415f8592096c4e541598a7a0526294906a82770b3c176412b857a242a026cf77009a1ccc2d9412389a60654346862904ca11d208bc11710a60fbc5234117978e291a087c52f0852191c2c285bf0cce18c41cc8268821314bc4c04101963e1f82004c009094d03f60d19097034903e66e08e730296357207ac285050103561f284390d21034e16c85a50ca10346258853b203d03267b586df0c7a19d42018296812b02543578e0103ea382a058c02f0066081c19240ab885a1f1a054c5b109f611ca053c0d50cf1029615a8bdc8147034459840a187b6105204fc5790909026e55382c916360a0a03dc25b15fd01e6190812e80ef13dc279842d1145013602b804d024501ae216806a80e302dc602406b81c6228a034c03100e100160028d6b1aba07a46b3406585620bb2031c10f02123202020c52f0b51000e0348002807f095c2678195180207240a481fa806f0954557402587122fd2011c3ef13d5004e21680e717560e9a007c1c90529002e216842b14750026291851504f900160028ec303de3ab2002c1f503d63aaa001c17f0e81000600980091a4201ac01280051a2a086c0018c590e46017c000800b1a52008405d82391a2e02240f0900b0e5240d424181b5036d002e694800b1a4634ac0048d21002600940028d150436000c62c872300be0004007903f1a3a0594686400b8012348454a8483000a009469580231a3a004c68a821b0e46002c686402380123484009800318b200040078d2880270024690806b004a001468a821b0006316439180010026028c5718d1d15aa345c01180371a563c8468f803f00e617046948fc109122aca01bc3d90047008c6938025000a345410d87230006316400980a31a3a0024690806b0549008e01280051a2a086c391800318b2004c0518d1d00123484035800106fe0ddc695813b1a45004e0048d2100d600040e18d2b0026349c1bb8d231f7e139454a401380120f046904009802602ac0044013800631640128723000a345410d873900c634a2004c025000a345410d800318b21c8c68680230906004c6958d2900c60dec0044013804a001468a821b0e46004a011c025000a345410d8723004634ac009c37d0025008e6868025000a34540018c591a5212341a2874b069e1acc004c0091a4d001601b82351a2e08f469580250e46000c62c8d29000a344c36a85ff0986188c691903506c606d468f4005804a00dc11e8d2b1a52000c62c80690e4600140bf802316da347c0da85c91fca40f2011c17f004a000c62c8037046a345c11e8d2b016601a40028d230986008c0da8d1f00b600d417e8d21068a22d201bc0691a52000401080ba804b3464694802100ee00940108001091212346958d2104661a9a012cd1b004a0ba40018c5900d2345401b8d0d1a3a05940524025808234ac010800318b2000403280791a2a12a41148b150176345c012823101122acc68e903b1f82170404d807b1a1a2b8c0b282710386066a04dc00318b20d3469283c10386026c6934079804202a2032c02100ca01de0548d1480cb0104695800318b200041148b151a2e00945598fc10b820194690837d00c501960018c590d2e000c62c8077007e06da031c345014101060108116800734a403280031a56) (ReplayFast.packedGroup 6 0x28020b4c259057a0f5c29e83db02d218d435e86df04e62ee434c85990356285401fc435007d05a631481b282532c942678a02812f0744443853d0fc21af435d863d0c66077c15e825902d220f42de82730d360a540938129025a079404b809f885a10ac4fe409782fa071c0d5837f02ce10d429e828f013e19b426781cf0e62184430b84831fe206c41ad809720622a540818a2c83cb18f414a828f13fe2f6c25e8a1c83bf221c0e887e10d7a18a44e88b3d12a5074600b88b8824b0af43f086bd0c7a256c080872b03a2064c092890e8397133c2634125838e08f2068c2bd1e1640a434c843501a22d1a07cc437070d03460938204813304b421386cd20521a6a01fc4d70735005e068801707da159a00bc8b7002e12b40684017852e005c24b82de802f0a5c294828f024a005c136879b06ba03e421586cd0c8e16c481485931ea202640e5844112b600fc50741cb8f361104487409984da03e421587a313a6111404c40f993aa24441ec895d142e1164258819501f211d200bc125052e14a4068828f002e0b5c0e5842b0d9a40a4173825903be177c4ad838b085e21fc22d81c90ffe0a6c1a881e483bf243c21781de85cf0a3c4d1894711ee0e2c2178476839728240e589a485af0a3c4e9899512a6121c1c5842f0769026629489d5106a0fa40b98098802f183406880a513a6256c00b83c683bf0a3c475890f07160ed20e5c2e70669049614b8529051e226416b82d50f360ea4181843509ae0d7409684270d9a191c0ef86732052199c2808505080a0a6c045812516b621fc51081950e1d04962808761122e24540e584b1024a0e14023847486bb0b545ca42d791320a5c294828f05ae04b4213835d0d9a40a45a382b706062fac14789610bbe245219ac259122225740ca8335089e1a721aec28f128e0d7447b43359222285419a895c85af226414b852901a214d41478f35084204b41c0853d079a3cd412882b50af60b5a1e6c28f05f605221c0c251056a14a414789470d9a40a43028b2e85af153418183cd05ae0e041b78464852f0a5c24b891309a2287224bc57b01a2122615a837a852f275c3db852901a20a3c4af8a13052e244c21586cd2052122424b8a0b0716111421783b5134d11163cd8285088a0b8c5f74497825a300450e4489942610ac41d84890ad50a5e12b80d10a6a0a3c05282b504a23cd45058421025a1b348148605052d124e2158148802f116429d8529002d12360968a0a87770c3c06e83ba8913287c5b98a1285cf049c173448788562752239c0db00f200d2237c42713a511960c6821087332654482872b12a50bbe0b68441022503460688263859e294415885a505c60bba089c113027a098c3044015802a0e621dbc015076d0e9e00a83a685ef005417b426f802a09ba059c0150165013600a804c8163005405840a7802a029a0d6c0150359112e00a898a808300540204439802a1d02214c0150ba1109600a8a18880700543ec41cd802a07321fec01515bd0fe600a882a85b3005416c43f7802a19421fac0150f810b2e00a82ca871f00543994357802a1fda103c015040d0cce00a8b148617005456a4245802a0912171c0151e9d02ee00a80ba806b005401a42c5802a0e3a068c0d1041710c422085a10a9e1e620d9c71d12b90626220879a81a322ac44c80d10dc622b40c48873115e25fc1e9880e8313269418583d3105903461ab818913f627444ff8a05121a2564096819504ae034434e844f1401062600a818903660f6c3dd8040836700543da804083130d5c0d9828f018206245058a11121e134c2d886370fc6283427183a91e0e268a0c4c357113206240d98357113203041c1820b05be0cca0c4ca1f1232259417181950311082e4af820b05890f6650a8bf913490d5e00a8b5100810cce147833306ae077a199c28f0b62077c31b84350fc616844d48a2108b60cca1e6c92303bd0f1e0378a0c85bf134c267891681330a3c2d880990c6e10d43f182de83130cb40c4433384b214f434742fb896222ca147c573051e15d451242e381ce28120a6c0e302990a3e2bb828f0aea283a147c44112520a3a16fc5a113b10b06220874e851f15e42ba89da851306e44c941dd885e29e20dbc36f0b2104ee12a82fa824309542bb87cc822f109c59240f98d161a54814861d0c6200fa069c2b1027501ee45b88df0966239203bc54f1e420f42033c46302fe11f2025c2e30b49010606982d90199002e005804b1e3d002e250800b0bba13b2005c3cd1e3e006402480af1eea019c0dd80bb1752128c03d812107820efc2d0812107de0f5c00e8289020624cc11482d303ba272c0b882ed04a6049c2c789f706e60d441ec800b0082045c0ca80f9096e22d445788ab0856039c03b411790be0f1c42e40418082248449a8429176901060db84d1036e27dc5728041022e192435e81c9051d06de5eb8a3e822f10ac16081c914c1010657280410856027451a81b7073e36ea020c649136a1af4147400b95ca0ccc005811714da24f402089f0822f27dc00586cd0b0a40a431883f5032a0b7c13480e7022d0fd6076892685bf065460082df04d10f66114887f10f6215c43c842b0f06072443843c7896e0c4c1e3409d813a21e21e6c2850bba128427643c79bbe35d40a58e9c87870cac192428987e215b20dbc1b701ce0a22153c2b3054d)))) (q (q (ReplayFast.packedGroup 6 0x16941fb80cc834326ec1ed89ae832310b421589aa82d705ac47d84cf11fd05ae26884d31385037e4c3892109a228fa04fc42d085622f201fc5730369002e01f82db01be027c01f816b0322002c14988af0a7a2cda06fc03f05b6027c01f80d7096a000c0128a7507ae03742608890813f037c01f809e830710b4073865c82db0b64518416b807e035a06fc03f05b600fc460803f000612d41ef89971121027e16d88c1013e2f0c457403f834205ac06f80030ab212b401f411382da044a0b5c1cf03060c343b28021056a094441c84e506da08445ca8a71054605aa0e7c18301be029414484b7050223540f988cb0a7a0f940e741f987de0a320c1c183034306f406f418383060f9425b88d4830712dc0c1886511ba21ec2ba84d10d2610ac46a4183896e0a020b5c57f06561d9402d845f0a66154c15c40df81be0cac0c9802100de14cc001852902d606840c18a071342280c48681f913422f8c4ac41f989a20a3c31386312052161400784210fea27420d0c0df015b02b43b2418381be0cac3b2805b030605ac06f832b0eca016c010806f08be000c0d0817f133e135c14b855b07b6286c4ae89a504e227520b5c0df0eca05ac056c2b504a220e4272836d042202b4059416b81be08dc0b580df0656008403780030326231c44488c310be226c29c82bd001e13440e486410c8a164c37281f90b32090c335416b87be05aa11bc32b0eca016c0c1c5330fea0ac41a9908f03061aa41bc82cd0d5905ae06f832b0eca016c010845f0a66000c2a9816b061a0ad4128883909ca0db422a8211046e29c405683fc82d7037c1958765052e016c0b542b986020ff20b5c2b10afe14cc0108353211e060c2258f3706f20e440b585ee852f037c3b2830f004201bc00182970042037c037832b03260eac43f8857110621c415c8878852f27dc449885909a210b454180e710dd0a4e001888681bf037c144c02100dd077e29e825501ca0f8c5b340df83e6077c06f4129934e0f7c4d640ed84aa03b206fc12901bd0a06001888e84ff0fac1ef884281bf07cc29c857301be12dc13f887b117e2374432825509a203b206fc87304fe22c4455885d116a037c2ef427f8006221c25b888e84e7046417641b3963606ca120c42d085625aa11ac395028108360fb804b017507de17084e709bd070618f847a837311e41db41b58aea23a20d9c1bf045e08320d8c24900f906160b7844882830ce45ef40db8a4606c202bc1a90cca1202005c80f096a2062004c31b08f5000e0a080570012009400180f10016155c299802102e211ec18d8323071e061406d41b1830611f202bc1410ab2002401083f3063e29d4240847b00ae146c201837b056a0d4a0c8c021063a0c7c53a847b08c609ba0c7c3ef00490506004800302810616033828282e311840ea40db871e00d41db83950bfa036a0a0c14106460c6c1428021071e10a4140806714650506142848108f606142918a3680071564001800881670ad41b58bba80071d94195805b063e0c6c05983f307ce000c0d485e2800700843b2832b00b60c6c1c7853308be0fd42aa89c5076e000c0c782890d822a9c2728141017502ce010838f050a272c05982d3017504d654a8a588013002406b411d87120f5206bc20f05f6083c458400981ae002414285550355002606b8021001213ac272823501750026004800b85a20b4c01080ba801320e409a8bf90aaa27dc06b8285001207cc543827f094a094c005811d01ba05c40ef8539090a2d9c21681b082e314e40ef8b6703c904d609a82d304e504d606b8285026a13ac1784135850a008400481b908660bda06bc19101ae03c42aa827305a6035c0b8843301ba00847c38069147a0dec1c481350f720ebc02c81b5071e0a4a09ac3890aaa0b4c5fc81f30a7227dc2948443026a070414983d704a61f845b3863710fe06cc20c81f682e30b4c15a837b00d228f206bc24100e209cc5fc81f30102035c2ac83f303be05042218a551026074440a414185a6155447e834f072a05040b8427380420b8c60580ba8483035c0ef8bf9025207ca119c4cf10d106460c88070837702dc14141299072135c094883c826b0e442218a5881af156406b80fb8e8627d206bcbf9004212b4219832106320d8c1b6838f01fa068c07d81e3058a00d413980d7046604d40e682e305a206ec272824081f7119c07d4273871e11ca06bc5fd01ae0dea07ec2b501f901c612d82c900e106461648b9480e301c455340fb83720a2407d8190849301fc12440098aaa0022102c2b5042507ce45c84b711c1079620c887e83bf103c25b8c1283a314e40e7c423086e240a0d9c95d096e25f20d8c959096e25b20d5c25b059209fa0bec5790cd904961ed88be819315cc2ba8a6e812f10cc011403f8a520a3c44381d1007e025c1eb8899024a032405280d114f6189c06e8b3f02fa1b3421581f282fb134c47540c9915a0af4294828f025a032404c84cf09a604fc2448910824b0af41eb8a130192282c4af80d114f6189c1b440f9886e095429e8529155603e436d86df08da1c9204bc7e10d7a1aec31e8097057a2d1c068812d024a123204bc09713ad05a65558129856e2e5204bc097014a0e6204bc46f0d12276a01fc1d1110e025c44c8c15013e096415e83d70a7a14a40b481290c6a1af436f827317721a642cc81ab007e) (q (ReplayFast.packedGroup 6 0x7d4163406780ce24fa1c5cb23164216421c2c87501c22042083c107058d092628d895108fa11ec1b68f1f06c601f41248fd702850aee0b982ba82a710ac0708b4f02e6054a1becb41001e0b0a1b0c4310f3106060b985c2812b02540c0838486b7072447a43578346132c5d942bb87ba0aea0fec3c103f90d4631d862917b610b420c41af81c205cc0d7434f800618b20cfc00b038500d60cf819d006904ae095890086832074406837d101105365268a2b109205cc0a64149801614e40a443238a5e1cda18dc00b0abd0c6600d8360861b0d6c09e84c483c30c7c24041d983b20782170c43106c62cc216bc30d006a067c10342d38afa10c45b542bb94fe3d943a4429d85c60b5a149cfaf0036014c103428986a641c2051c0e701463d5c3a4424b8ae615dc52b424386360c8c1c741539ea6054a120c42b11b1089607388c48393039c4934109832a04220d0c2b507cd064643f819510d1060600082bb03ea3722097c12f100d01a6034824a82b3084410a818107e904fe7d78356825f065440440f9803200b205cc0b909d103360198aa4814704b4112400f8016003c07c8575099e04fc29a843301463cd4066812f0a7a26fc21583ba825f028c09f84330a6a3cd400780f9019a116c26785750cee0c3c2af86bd0c5210cc29583bb0dae0a4c35a8a9904aa0f5c17089be819b028c09f84330a6a3cd407c84cf0aea003c0c840a3827e12b4051813f086603e4267857508a6033429e82890775033607c80a308a604fc267857502b2124c48340a3827e14d407c84cf0aea003c0c880a30562033411340a381f2133c2ba800f08d6028c29e894b069e0f9417040a381f2133c09f81a10866133c2ba81490abe19dc25d86bd061e0e2c34f812f087e0d4405141a18aea124c0e488ee8323261437b849282b3116c26782d30abd04fe07c84cf0aea05640c8853d092604fc45e419182b203e426785750ab206440d089ab06820b820d0c4cf078d056607c84cf0aea09040ac824305c2252a09fc53d099e15d40ac87f3073e19da07cc00f027e03e4219887f0a6a3cd44e782550cf629a43f98b2901ba008c42a40f9827e21fc007829d16a2068407c86bc8343158c2af806f034103e609f887f0c520c6407c413f90fe114c434400f91c604fc00782b503961b0a09fc87f001e238c35e863d0c5203e459e86e7032608f40e38295118612b445240f9856a26f410f89b1095a02941bd899d027e26da007c8e30d7a18a4210842508d6107c00782e50386133c0f2816b075624c415e80f88843238c35e862908421096256842511c61af42b9852b17b6192421588290481109623581e502d62cf44c3442191c61af431486bb0ae614ac20f800f08422f6c324828901a210ac48f442188d607940b58b3d01a2261a007c8e30d7a18f42b9852b09a618b4417887f001e252a20fc8e30d7a15cc295841f1212241c267882e883f238c35e85730a56134c316882f12a90b96213842b125505160a282e4808b0c4c022441d806204f21bfc57306fd106e09d89b887771c0405483bb05f11066073826b08e21c6a054c529015213d42798b52881f25f44258b4f13710be617c84f309fe2f5211ac0310469078623381e0880715f479e807d0af6061204cc579013104a6094870087fb0f7c1e641c9839225521fcc25504ae2212169c6770d7a1aec18782d28397094433581ca874f0e241f783a687ef0f941f5884e84bb05c423e415f850a057a0f0c25d03c105061c489eb00d205021fac2c9148906ee2ab8aa70592096c0dd43e785aa0bb21ecc25905350f3607387a116aa15721e3c0e7043e0be42ba89bc85df14a42b186bd0c9215d443f40cd859e153c49482ef01990ed65bc8b3c858f173c16343b19636250a022c3df00890eae49b84cf126900160488021011a00145b443a58aa20a0a18acf2706290e6e06e8a7485cf10ac173439987620d1437540a7814e0f3a1c6ca8b1b4e32c40838df4870f3e243dc4385857636ea016c02d064a2a820d0c53b0a7a06821adc0b90f21025604a810713c10a96152835b191d04a60ac81288703305460987de86ff15e44f9415782ae0f42152c2a50222042c6c9423f89da08fc1d280ba867728a43648bcb06750da61658a44828f0ec4375833f0f1200041b481471b350da66d6833f1b5d0d86018832486b72bd4650435788660dca01dc059064900e601d803900010cee364833a827f04b409f41ad957e06b4212434f802e259a074c41f01de279c07480eb08050cd6073892486332cf446140a98abe1af431b868d01510c06024821485f7009c1c88bf284270244046821285ef0fbc0b042f189a21c02173c42714990b6e2ba82da85c310ac38042df867e33ba16dc4d1105d0b5e1428bee826700a4099417188be05c206bc52f0a0d01ee06b807a816300ac0584207840e0026230800884970e3412541638b1208540b1821285a714bc57640a98a5602a202fc05f1f1508c605c8230859b0ad452540378a7a00da058c01d01610b162bc86fa852f0a5c43142b98fca0fe2151c0e110650a5e4b7836107ca247a149c42710890a2621588f8828b29fc0a28224850321e41ed887484e303740ee424392960f6c4a44237885626e20f9c53d0a76270209bc137039e106c29282a8839f04dc20e4133856600c400d83f906ae075c09980ba836b) (ReplayFast.packedGroup 6 0x364030c3ad0b21011e79f802904da0e242c385cb0bb616ec1d9804700c2026c17a904f0b7216bc35f80cf0bc216b40bc817b0baa42242eb409b8afa15ec1c480ab0136155c1e440ab8b76050c2be855704da120c05583d51e7a01f413d871f0baa01fc2d781790bb2086c26d40ab8afa146c2ab83c11f3e01f413d8317095d00a615a8213005e155c1c483af07a223f417e83390052029e2bd857d0137061451e4029871214d401481ac806300bc1c48249005a1a0c01882b508c6155c0d9823d006b04dc0554031805e0924341847908c20e24016803103ba026c5a880348137155c04d80d7026100c601782490d060ad40b883ad177500be5968277172900a60c38031003600a40178557031600ec0cb8b9d014e100c00d85350aae2e742198141005200bc053839504be03fc141816f05a204320c5c187063e03c20c3c031005200bc137818d0632062c0d08187034906861ca825f005e2e7c0d0418b803600a4017818b04920d4a0c6c28503190696018801b078608d20c6c193031906860168a36831b097c018801b005e00a413783c3146d062e2998243037105fe1068b5117f20b5401581f7037e2d5c23e8523074905b65888b130b21055e0bf81a480ab0c9402a821482930eac410411394ee227a034c069070d043e152802481f7183c44f40ed8006157a069c00d086601a453a831f070d02ae52282828133133c0a4405f81c60e12012c02508562052012c025102e034c40e8099103e15ec02f8807056a0684169837b1016204c40880ed0aee02aa02fc0d3103a026440f854501f6203429881e7059e3d641588715131a003402f826481f720240128817032a134c16240998ae6034c40e8809004a205c2958099100e134c2c286310dc62f9440540998ae6034c40e8025102e14ac15a82d31026206c267845b0b620264371880a8133202401288170a560264115880d070615fc1bd881081a7009440b800f0006034c40f81c301db133c40d40d3804a205c007881b099e15ec0018809104e0be4403848907f502ae0768808804b009440f86ef008100960698025102215cc05584811036064c07d8383102620241ce84d105a6201a07dc10f01f6034c1eb809f10220fec1d1410f804a02ac3b2847b08c20ce4290881b1032152408940ab804a03ec2a480d307ae027c408830f01561484230845f10320ce440d810f0742044e3348f0b0a7e10d41ea410f861e034c07d83d7102214140c18808815711f40c980d301f60f5c055881081f71aac01240ab81562022069cb5f004b055c06983d70049034e0ab881d01f6207c404810f0d7a18a4089818b051a002c069816c831720740ab80fb103e202408786bd0c52044c377800302da0b740da416d9012207440683410d8e064c06e80ee822714f429d880b1032117c4f384010225043e7ae85630a7a000c40540fb903a14e40ab88150fc21aec785880901f6002c0e280ef1032037440d8597021e10dc406800d102503ee40e87e10d7a20240c9862902ae09ac06e831f01f5055e40e8811102a087c404411386622032059c6e308a2078453a80b306a6423207bc32d167d017e0898304807b00f402f40d98726055a06bc30501b101ae13c83b080cb0384215862a80c721cc07b88ab01ce05b41eb80631172035c14788af07e2203c15d88ad00d60b4c032885c82db1aac06b406381ae159c06b8ba507ae005c43988af0856018c06b82870516221c4078b4f0c5e19bc1f688ab0d9e0c3c240406380c622ac07bcb5f01ad018e4398193051e018c42e839d00cb134445a406380c6035c0c9887300ca0a2c147839d116a133c05988b080cb0a1c06b406381ae2e9445c80f700ca018a07bc0d7031622aa032c0f701ad018e4438063056e0af4032889880c721cc073819304aa09a431786810c4e18cc2a0839702da203c0d480f104ea018c0c088ae82db0f4c06bc8b7001621cc45b873502da22e400b806f116622bc29d821f0abe22ac35e86bb095a10cc18f862901ad05b643988b70a72238c35e86bb0c5205b445888af043e22ac2568433063e035e44c86d701ad05b645b8539051e22bc45a84cf0925035e30780d70326115c4f341338006238a056c0ad10722d440b68b94816720e4596825116a20ad4299824900120dec16b80b3051a03c45b5847b06de14842918515042208fc11c813303190a9e15388ae8553002c47142a7813e0ff445e41a1850e068214fc54b117904de1648136840f30fc19f8c2e83b7217c04a8810833f00347cf413989a2067a09bc25b0505023e0478f770671023e19c8f21061211fa006c431001a04dc5e981a2805b14cc5c6400d801a00b400682e1090100b609c808f040d009e4378859032a223a00ac35511c100362188015005a009c1af800d03b61fd2016c29f086200b2150c4cb17350a7e2be843116620a84288829f0b2104be0978816854300541658378805b0064382802c83b716342888f3683af10b41e64015826e0054013875303b602441dd4015886215f400a859105422cc20e7c11f175900562878431039e0ccc00a84ec826f0aa421882b30afa16445dd8b61026e0a9c0eb80ba854f14441598b6105960a9a154c2fb056610c42be84130b220acc28882a916fe0c2c79b43bb888602ea1d5c0e301c22522059c24901650e7e43588e7114e132c5358880871f))) (q (q (ReplayFast.packedGroup 6 0x14cc51e81ed005a14841b5847a805b1aac056800901b600b42b283d4805b0ce41df8a3d0059019e355806706d602b43b2847b011e1c1a033c6e307a6114427680670aca02b406d80810a66035c3b2845f09560db41b181b10789035e1e9845117920fb45658565015a0204047836101e20a4c05ac0d7016a018a076c6290e39039607d887881c7012411440d9856a14cc1148249036d033e2bb8370816702cc22f825b055a15fc2998951076d03363e6850502ed02d61cc810e8037006c0bf8083008102ce0ce81d880eb012c35e80030a5219240e1857711a501361f288bc809701340bf8017009a012c5fc80ed0a76000c2b183e507d61f9c14e8814809b000c2b183d711c601d405a8011016601341fb802507d2286a05ac0750022000c2b188e3016a0f944588047123502d65328047127502ce3f883e50f7901d6001856311c601d2026c285009a0cba028c8a71142011c42d401b8a9e0ac44948227059e142c1188447027a132400d403d80a200f2055c051159902a600883f2814f3b7c16f8ee281430f844bc4085810a28aa04dca4f043e28ba043c55f0d7a18a40438089873609aa043c55f0d7a18a430789df010b087c464406580ca07bc0fa8bce80cb2e4c0f58b9680c30d2c03140538586000c1be402f844a220200dcf93027a006c017405180a20184043800b00a60214278879c80a70144005808900c2003c029813300ca200a044c08700a20224007879d0a7a018418d408980c20144099808501121e2c032cbf900c9021602880610266000c04387fd17f20212044c19500a20184099875906ba1c82043c06100a2021c005832b0109021e0c9806100a2021c1548758810f021c044872704c61244397408b832603a2042c55f0a761d2a032cbb90e95018635e806500c2022c05287450d3e1864042808909161da40fd872681171a7c2fa808b0916021c042887f04c21f22045c087010a1e0413087c280c31af434f86750c7a022c04d848b00c1026e3c085d30f55022e043808b0afe0ac404d848b0fba10441bd87c881370ac42bf808701161f5c208837b0f85019603280ad0a661fd402880790016022c042836f1af901e6104819e80cb1cbc35e80650d7a18f42e988790bea021c04280890856053c14d829902e6094c15b892f1011019631e808701121cbc2e983d90ee5018643f85d30f59014e26e8a890915014602880530eaa1aac1e98061013601941f6870280cb026c03c84230116021c0328405080e140433084350d56022c04483ed0a921f4438a889d0f4a135c2e986410cfe13343e44065810e19f42fd806481371aac1eb86570136038c404409b8d560f5c073865680c30f4c042877d0e121b8c0a9879680a701443f687d30d560f5c1f683d310f222f438680e50cad0146028806100a501fe1e9880880c301842188bc880f31aac1f6877880c3021c04580850112018443c87ef113e1fa42e986410c8619fc2fc89ef04c20a7c3a54061810a01843ba86e30f1e054c1e986fc80c3018403c842b0116022403f8ba110fd01fe0438089136901e603086ab010e02241e980b3013e26d4393406185a61b8c042806109a221fc3cf815307a61c5a030c6e3010a1d743af815307a61bc2029c7870fda10ac02888050ae6021c042852f00c21db403c8585045a17ec30e87cf02a2014c13840798eda1344400406180c202943e74061810e021413085f32052174c00687ae80a3021c042873f00a21e1c28587af0ba6190432185930bf210ac13081510f9e03740ee80530a6a10bc79a876c80a7021404481fb063e1fe2028c05307a610ac0438085011220240b9814f0be640a40288775053609640c4877280a71514043808b00a60f4c0308b5f01e201e437187151792052420584091b3d01e60c4878e80c3014c1e980870ba6190c2fc80650dc61be2029c08502a60f4c3764051859e0b02023c00f0006134c229804701520c3c001804700a20a04177405180a221dc2bb870107ae0582028ca9907ae0bba023c42b10f100d60898878806315ec244402f857210741554029a12e085200fc00f002300a429a83890aae00bc018801f00222d7c01a807b035216aa01ac0cd0629004600f82b50022014c1288159172900461c48535002200c42ab86d1003d004600f80290712161c01881a902860044188827b05fe0ee2008c011005e15f428d8557095e1b0408e40118022161c2be857b0052007c1368389064e0cdc79e8a3d006a0ee40c2871f0b7206a47f185bb0bda050c2f285af04f60ddc06781b10baa01fc10184950bb240847f44035803e28f42be8f3d005206a40a1827b06da06c2014c01f006200bc11d89c900520cdc053823b066e155c1c485351e4e2d341ac8439074d00a611d853501420ce42c38b82803f007c1f7838905ee266c1908028803f00bc1c48535003e00d402383b90b0e088c2ab8061026e0b32023c031003e0e2403c836d01f900d615a837b003e00c45af807b0712161c2d586650771007e018802f0aae0ad41c48535008e007400f8051040a09340b1840108d2026c07f80348137011c00e82b500a2058c2ab80aa80c302d441c4047813600bc023868300620e2429a80d900c211a4183883880c300bc023868301360ad429a846700c2075206cc557008e0ad4055c3890a6a01841e8409b805e011c15a85570a6a) (ReplayFast.packedGroup 6 0x7605780068003001c0248007011a009c08a811b003a00e400081cf003a14cc29884ca800300845828b0f03ea000201cc063000e14cc28485310a6a143c49e892706b60c4c58b804f0dba0f42013c01d011a001c01085330b1a14c429a81a90c360854161802700b900760058039023e007421a8005011a135c00383ff0076046c626403b8a6a099a01cc08d0b161634013800b071500ce45e80e710f1009e0038535022a03c200ec53500c6006c04680070a12143c0ad86150a6614c429a83f3189a014c58e4019804213b2003c509000e0f5c287806300320f441a680588033018c00383d700322aa404e8abc8033001c1eb85330a1214d4287811f07a2023c540400780322ad40038063004e0db429a85330032140c53e8021153e163454982150086086c10c8a97016e2a6a00cc0210a6614d400c801d000e2fdc61382af05fa2bc401d864d16862c740588bac800f0f04003401d80c60d2c00380190782313200cc06300da008429985310a6a006461b8bf106da0fcc5748103058e079c0fa8093174d006629885350a66162c07c8063068a31341f98103000e00841b1836d012213b45ff8b49188e09141ba8c1b043a059401e805b1765001e284850f000e0f2c03d8063000e006403380328033001c01085330b1a14d41b682fd0076193400c84d5012a2bc458e814b1709001e29a8533000e02d428785090a620f5417e864d06da0d8c36e801d0042163400c83190b16105c2888b71061a078c032807b00720fcc0818091015602e40ae8073058e170456384bf000102e61638ace800f018c03d80b5000e0d2c5c580b50a6214d41f9811900c601ec003834b0b1616341c580ab02ba14c429a83f3020602d4031807b000e0d2c1a185c1161210ec5a44007804214cc298853517da2df41f9810302322cec58b844d1e5a171c0a580070a3e2b9c5d18157177902ae03d8b45189e00845fd80630a6614d41a2834b187230a415782fd170e2bcc326810b015502d6031807b06ca02fc03d80210b1614cc2c68535166a2f9c60382af05fa1934570803b173605b4058c1f5020d02ae1c78bae80f7142428783cf157202fc54285310a6a0fcc551810302ce008454f8119151a2a04063843b0bce3f947ce8021153e13b403d848309ca128454b821b14c62acc1238a931536079c247407b957a14cc298807a804f009c55e409d868e0d2c55a40658042019456e8ad303d22b6204ac0630a6a006c37940598b16163403180671822016408f838a8123008406280bd15b9016e02d80210a6616340d181d306da00a2046c0210b1a0bca036c06d004e081a033c34d069230ba019cc2706963132013c02703fe2ab2013c33d068a2aa2010c021004e0a140198b8b169200942c5858d0216041455e815b071500ce0108027050a14cc2988003004a09440d184cb16de2cac08581051526056c58240278042303400182510a6614c40d182a0804314cc12881a30a6200846068b9b0016132a010c251104a093c01080bb02aa010429981a30b161634298853505d20a34081809f00c600cc005801b17662d246268b8b1836009c00a809d04e603cc15f80d507162af406580c3015500ce031853304a2068c28685090a6214d4265803309d6129c30985dd01622a4c1a58ba2806714cc2988356804314cc1288033012202340108b4d012a2ecc5f08af7000a07bc593876b0ee21d9c26c8c54806700cc171405d89962c12019c05d00661634176816f0dc202fa019c05d0066142428885310a1e0ba4141828d02361b841e8405d8a6201742998251034614d4033802509962a4c5b781111299019e128805d00ce14cc0d180031766094402e80670a6a02d439e8874816b017400182510a6604bc1f185310a6a0fcc62640678a6214cc0d18535051a2e6c2658027025e003c45f81df10f5017612885330a6214d402e81a300c601ec5d984cb001e22fc033887a812b0944299853100422d343b78bb2811f016436e405d8a2203d4019c05d045e06fc00e80330a6614c429a806300f60c946178abd06720cfc61f405d82ea0172041c4d3021101de45e871d113d0136007809f0251006e1ef804c800b006c056800480df21fc268885680d303a421980ef063e01a2033c3df03ad006e00d800480ab027407240198c9a0152002c005002f0ad45b082d9172900161058067000a003c00c802b03e614a47ae8637002e25dc0f280ce802f019c002800f003207cc00b802b1eba18dc107806f0416003c29489b302d6033a037c005001e019c01586e70276037412a81f31652087c0978097117d00ae00788d4803315641eb8381071201dc0cd400580820ea40158019034e13ac002406780ce138c41c406797f20c0c167808300dd015e5a789988063002c0f2816b076a037a016c03100350026371802d015a002400d85330d5611440fe8067011e05bc05c8a3d09da14dc02b408f889200b202bc0ad005a019c00486ab08a20a2c5af81fd0672015c2b280db090211ec5ab835301e2118c14987b90b1e0c3405a4067805a1aac228828b16be0ef404f80ad001207f419c80570aca0f5c06d801b0a6615f4221852701e2118c3a98f5b0862066417581cd0526018c10b806706e6104c0a3406781e20c3c23c802500be076c1c680950002010c3df8856805b019c01682e908a100b6228800900ce)) (q (ReplayFast.packedGroup 6 0xa5c051401b802e010400d400b801a003c0dd800b00460ac42bf8027006200bc0168120804700340078023008200aa011c00f00460084020c4d10009008e2bf82b1004e00c400681bb00162cfc007862f0cde01143a4400f801e2d7c006400f802e10cc5af804100060e2401684ad004611dc014800e808329d4020818f00520a22020c481075e097201ec34500c5001e1c88006806f06047b28bb08023001426880290021005e131803702fe098c01b86e3002e098c105800700a204b401e40378c1a0102014c2b5008e094401b821100522d441b48b94806f0ad41b3836f006e009c2be85fd00fa001c0c2843c808f02bc07140038006237a022c003144d00be001802e807f000c1ad403d80060e7a01dc003025500d600188e4805b000c120402b80060722011c003044100860018926803f000c49c401b8006251200cc0031215005600188a68023000c47a400f800621aa006c0031101002e0018894800b239c001c005001e000c005800d0a5200fc474886d09a20b6c24986bd0a7a012c44b400f815a003a006c063000600441f2800d0075003e0078015000a238200ac0190fc20044001800f095a049436286810d7a19d431d80110006003c00684ad000e051445f40118006003c00a80110522004400d804b0041006e0078011000600544508257000a238429c8b29102e1af43148a7701ba025a008c0150036008c02586bd0c5200440c980888023000c00a801b0046012c35e862900221564294832f01d202a445282db10b5004630781930021006e00c80150036007c080819300061f8435e8529043e230c16d80d910bd007e0028003043e231a00dc0150006087c44d401980060f940314015800610ac00c8015110602b442b813910fd005600c802d00290066007887a802b003c43d80051106000c43a83db0a521f8435e80ad0055000e00180150046012c35e8629003221e401a889f01c2183c04580248033000c011804b0d7a18a403b88788007008c0018879054e006400ac8d5001f003c02586bd0c76018c00a801f000a003400d8007008a22f40e888c6802b011c218857d007a0052023c01f001e012c35e863b00c6001c0228005118e003c02586bd008e013428c809900910136060801f803e0052024c3511185011e007804b0d86000c00a887f03960ad400ac015001e012c35e8003008e048c43f4047802a003c02586bd0c5221fc0c8860f17a224242568334802b003c02586bd0d1a000c002846b09ba0054023800f00961af426786bb1e161a7c02482b104b611740388866809314e40248007001e012c35e84cf0a52045c42d4049801e000c02586bd099e15d4314846b001a124c02a4043882e001a01ec2b5004d00e602f83fa800300045c7403780023cd2013c0010b21008e01080630046001400d809f001602b401b86e9004e1c0201bc00b000a006c04f81d71322230c178885e806310c4003402b90fe0b6c42b4027815a01ba011c021037a008418e855900c607840058339004602bc23c833b03f2029a011c1c10043018c01380230056003c13f800500621af43148b41179a0082015c00f004e008c015800716ea001401886bd0c52103c002800f03a200da015c00f0046009c0028b7500621af4314802b14ee130400689988057008c002800f16ea00c435e800d005500c63f086f48057009c007802316ea0014314803700561aec3f0402b80560a8c06880368057015c0124023800a003c01e8039006210c401580270046037426089c702d608dc00580c90a72105201ec0390062003c013806307ae0f9453d80dd0016106a018c063003600e4015800b00620014007800d06fe013201cc063000a003c013803d04fa006c01d8038807b10cc013806300460374003800f000a12b401e83e5113e29944f6812d0c7d00f625680dd001e001426089c70e16266201dc1d1000d00de4e3803710a100e600789b9132e22f2015c005001e2384031802b004e00e401d80a5000d00ee1f281d08073003c46a800100360014007827d056a087c4d680390652001a01cc7e10d763c2c0b44027801e21ea010c96d167e26b200ec31300c50066056807901a60c7c53a80eb027d0046005832f17fa03ba003c8c90032234400288d30a7215cc0038003002212ec43f8493013213444bb80ad11d9004600c88d1000a234c003801d00ea027c00884ad05ca009c1a782e6803b0064468800511a6001c02586bd0b0600740108011004e00e44f4893102fa294a01cc5830ae6026424e40278032234400288d30a72001c0018087032601a2010c5830032234400288d30ae6026c04c84d1004202b410f891c8043006404288d0803b001c2ab801911a2012c35e85f5000a234c2b9825b05922f14158815f0356049c141806b129e0044059809b0132053200cc6e3000f006400e800710ee003c042401d800e21dc00c800f13662934005800511a61b9c471802103261af411e863d095a071c00e4021925a0014469853904961b9c47184930d7a07c431e84ad003b0a544f24007800e006600c88d0800f00144698019040202b400588e3000e1af200cc3d30d560fb404f801d10ee0064031888b1176095418980a0803b1aac1f6806307ae202441f883104aa060c18980091091006600488ca800f218446782db1191000600c80070042163400e83010001) (ReplayFast.packedGroup 4 0x6001c004828b004a0a1c002800f001622fc46a8001111d002e001800f013e001c145803900520044005800c800325fc0188000801b000c003828b001e00e4014800d0021002e00180070516009435583d7000a003c01c800b019a020c11940118006003c04f8009002e0014463898f01be15cc19140018006001c1458000801b000c0078007051600cc14386ab000a0f5c44680f700620002005c0030b0213fc27e800514ba1aaa000c08100010016001800f10ea1aac43c807f07ae0024002400788a2000a002c87b003a00da000c0030516003c0028001179203c401c800700060a2c012800f0d560f5c0058879117a004c00e800911a9002e001800f0d560f5c0b98db718f2018401e8dad1b5e0efc1e083630c4a36d402185f7035e10dc4b9400780060a2c0078039004a03c437186ab07ae227c44d887102e60fe46db8c7900c2060a002c0030a2615a41458081001e03c400780390b69000e0078029000600340058015005a00bc2774003800e000c2678004800f00a400885830016006c00f8031000a13440108019007e0a5c07686df000e103401a400789b2120c003800b0a7e2bac21a803b026a010a00fc00b003e010400c401f803600440208021003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26731 : (runProg 6 (evenMask 217) (s26731,get4 s26731 0) p26731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h75 h78 h80 h84 h90 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s26731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4715 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,(R Z5667 u100 100),Z1107,Z1107⟩,⟨Z2316,(R Z6528 u116 116),Z2316,Z2316⟩,⟨Z3498,(R Z7203 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z1391 u75 75),Z5958,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6738 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3756,(R (R Z7432 u80 80) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z519 u43 43),Z5220,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),Z6108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),(R Z6867 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4010,(R Z7830 u116 116),Z4010,Z4010⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,(R Z6324 u80 80),Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z7037 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4784 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1141 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2348,Z6602,Z2348,Z2348⟩,⟨Z3546,(R Z7259 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5109 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1481,Z5988,Z1481,Z1481⟩,⟨Z2658,(R (R Z6762 u75 75) u116 116),Z2658,Z2658⟩,⟨Z3805,(R (R Z7472 u80 80) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z5271,(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u102 Z1756 102),(R Z6162 u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5444 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2157,Z6368,Z2157,Z2157⟩,⟨(R Z3258 u128 128),Z7067,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4861 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1177,Z5777,Z1177,Z1177⟩,⟨(R u107 Z2439 107),(R Z6648 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3594,(R Z7300 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5152 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u32 32),Z6028,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2731,(R (R Z6791 u80 80) u116 116),Z2731,Z2731⟩,⟨Z3861,(R Z7628 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R Z650 u78 78),(R Z5308 u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1826,(R Z6212 u75 75),Z1826,Z1826⟩,⟨(R u57 Z3031 57),(R Z6922 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z967 u84 84),Z5494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z2220 107),Z6424,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3351,(R Z7093 u116 116),Z3351,Z3351⟩,(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5065 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5839 u112 112) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z7356 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5182 u20 20) u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1597,(R Z6062 u28 28),Z1597,Z1597⟩,⟨(R Z2850 u56 56),Z6831,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,(R Z7750 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5358 u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6264,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6969 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4205 u100 100)⟩,⟨⟨(R Z1073 u117 117),(R Z5544 u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2257,(R Z6486 u116 116),Z2257,Z2257⟩,⟨Z3424,Z7152,Z3424,Z3424⟩,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1116,(R (R Z5680 u100 100) u112 112),Z1116,Z1116⟩,⟨Z2323,(R Z6544 u28 28),Z2323,Z2323⟩,⟨Z3505,(R (R Z7225 u75 75) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5092 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1430,Z5968,Z1430,Z1430⟩,⟨Z2620,Z6742,Z2620,Z2620⟩,⟨Z3763,(R (R Z7445 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z550,(R Z5231 u117 117),Z550,Z550⟩,⟨(R u65 Z1701 65),Z6116,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R Z6879 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4019⟩,⟨⟨(R u65 Z851 65),(R Z5406 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),(R (R Z7043 u28 28) u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4797 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R Z5761 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2360 62),Z6618,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3564,(R Z7274 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5114 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1496,Z5998,Z1496,Z1496⟩,⟨(R Z2662 u116 116),Z6773,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3820,(R Z7502 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u14 Z605 14),Z5276,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1768,(R (R Z6176 u75 75) u80 80),Z1768,Z1768⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5449 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2164,Z6376,Z2164,Z2164⟩,⟨Z3317,(R (R Z7072 u28 28) u80 80),Z3317,Z3317⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5785 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6668 u116 116),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3610,Z7309,Z3610,Z3610⟩⟩,⟨⟨Z387,(R (R (R Z5165 u20 20) u84 84) u112 112),Z387,Z387⟩,⟨(R u96 Z1580 96),(R Z6036 u75 75),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2743,Z6800,Z2743,Z2743⟩,⟨Z3866,Z7654,Z3866,Z3866⟩⟩,⟨⟨(R u14 Z657 14),(R Z5317 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1833,(R (R Z6226 u75 75) u116 116),Z1833,Z1833⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6926,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z1032,(R Z5499 u117 117),Z1032,Z1032⟩,⟨(R u107 Z2232 107),Z6440,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z5849 u112 112) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2556 u117 117),(R Z6721 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3707,Z7371,Z3707,Z3707⟩⟩,⟨⟨Z470,(R (R (R Z5189 u20 20) u84 84) u117 117),Z470,Z470⟩,⟨(R u96 Z1637 96),Z6074,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6841 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z7768 u28 28) u116 116),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5374 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1959 102),Z6284,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6986,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4239 u117 117)⟩,⟨⟨Z1077,(R Z5562 u117 117),Z1077,Z1077⟩,⟨Z2261,(R Z6496 u28 28),Z2261,Z2261⟩,⟨Z3430,(R Z7161 u116 116),Z3430,Z3430⟩,(R (R Z4659 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4758 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u118 118),(R Z5685 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2334,Z6572,Z2334,Z2334⟩,⟨Z3521,(R Z7241 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5097 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1459,(R Z5972 u80 80),Z1459,Z1459⟩,⟨Z2631,(R (R Z6749 u75 75) u80 80),Z2631,Z2631⟩,⟨Z3780,(R (R Z7450 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨Z557,(R (R Z5251 u100 100) u112 112),Z557,Z557⟩,⟨Z1720,(R Z6130 u28 28),Z1720,Z1720⟩,⟨(R u121 Z2953 121),(R Z6886 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4028⟩,⟨⟨Z859,(R (R Z5414 u90 90) u117 117),Z859,Z859⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6352,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7050 u75 75),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5766,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6624 u116 116),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3570,(R Z7280 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6006,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2668,(R Z6782 u80 80),Z2668,Z2668⟩,⟨Z3830,Z7533,Z3830,Z3830⟩⟩,⟨⟨Z625,(R Z5288 u117 117),Z625,Z625⟩,⟨(R Z1789 u43 43),(R Z6188 u75 75),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6906 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R Z5469 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,⟨Z3321,(R Z7076 u80 80),Z3321,Z3321⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4893,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5822 u112 112),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6704 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3632,Z7325,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5170 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1584 96),(R Z6044 u80 80),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2781 62),Z6810,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,(R Z7691 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5326 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1871,(R Z6236 u80 80),Z1871,Z1871⟩,⟨(R u121 Z3057 121),(R Z6938 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z1047,(R Z5522 u100 100),Z1047,Z1047⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6452,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3380,Z7122,Z3380,Z3380⟩,Z4587⟩⟩,⟨⟨⟨Z159,(R (R (R Z5074 u20 20) u84 84) u90 90),Z159,Z159⟩,⟨Z1358,Z5862,Z1358,Z1358⟩,⟨Z2579,Z6727,Z2579,Z2579⟩,⟨Z3715,(R Z7405 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5202 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6086,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u57 Z2936 57),Z6848,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3983,Z7800,Z3983,Z3983⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5380 u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u102 Z1968 102),(R Z6296 u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3124,Z7003,Z3124,Z3124⟩,Z4252⟩,⟨⟨Z1083,Z5575,Z1083,Z1083⟩,⟨(R u107 Z2278 107),Z6506,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3447,(R Z7181 u75 75),Z3447,Z3447⟩,(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4763 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R (R Z5691 u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,⟨Z3528,(R (R Z7250 u28 28) u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1471 u30 30),Z5980,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2652,(R Z6757 u75 75),Z2652,Z2652⟩,⟨Z3799,(R (R Z7459 u80 80) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z588,(R Z5256 u100 100),Z588,Z588⟩,⟨(R u102 Z1743 102),Z6144,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4036 u117 117)⟩,⟨⟨(R Z887 u20 20),Z5425,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2145,Z6360,Z2145,Z2145⟩,⟨(R Z3233 u64 64),Z7059,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4842 u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R Z5770 u112 112) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2409,Z6642,Z2409,Z2409⟩,⟨Z3579,(R Z7295 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1564,Z6018,Z1564,Z1564⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6786 u80 80),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3854,(R (R Z7595 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z644,(R Z5296 u112 112),Z644,Z644⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6200 u75 75),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3019 57),(R (R Z6915 u75 75) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z958,(R Z5488 u112 112),Z958,Z958⟩,⟨Z2187,Z6408,Z2187,Z2187⟩,⟨Z3326,(R Z7081 u80 80),Z3326,Z3326⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5058 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z5828 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7336,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1589 96),Z6054,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2836,Z6818,Z2836,Z2836⟩,⟨Z3879,(R Z7716 u116 116),Z3879,Z3879⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5353 u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1894 u38 38),Z6248,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3071,Z6947,Z3071,Z3071⟩,(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z1054,(R Z5527 u100 100),Z1054,Z1054⟩,⟨Z2253,Z6468,Z2253,Z2253⟩,⟨Z3386,(R (R Z7135 u28 28) u116 116),Z3386,Z3386⟩,Z4630⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1369,Z5930,Z1369,Z1369⟩,⟨Z2596,(R Z6733 u80 80),Z2596,Z2596⟩,⟨Z3738,(R (R Z7421 u80 80) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z514,(R Z5215 u112 112),Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z6096 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),Z6859,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3991,(R Z7815 u116 116),Z3991,Z3991⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5393 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),(R (R Z6312 u28 28) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7018,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z1098 u30 30),Z5586,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2304,Z6520,Z2304,Z2304⟩,⟨Z3456,(R (R Z7195 u75 75) u80 80),Z3456,Z3456⟩,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4719 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z5668 u100 100) u117 117),Z1108,Z1108⟩,⟨Z2318,Z6532,Z2318,Z2318⟩,⟨Z3500,(R Z7204 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z194,(R (R (R Z5087 u20 20) u84 84) u90 90),Z194,Z194⟩,⟨(R Z1393 u75 75),Z5960,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2613,Z6739,Z2613,Z2613⟩,⟨Z3759,(R Z7437 u80 80),Z3759,Z3759⟩⟩,⟨⟨Z546,Z5221,Z546,Z546⟩,⟨(R u65 Z1695 65),(R Z6112 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),Z6870,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4011,(R Z7838 u116 116),Z4011,Z4011⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5401 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),(R Z6328 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R (R Z7038 u75 75) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4789 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2351 62),Z6604,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3547,(R Z7265 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5110 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1484,(R Z5990 u28 28),Z1484,Z1484⟩,⟨Z2659,(R Z6764 u80 80),Z2659,Z2659⟩,⟨Z3806,(R Z7476 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R Z596 u75 75),Z5272,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u102 Z1757 102),(R Z6164 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5446 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2159,Z6370,Z2159,Z2159⟩,⟨(R Z3259 u128 128),(R Z7068 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z5778,Z1182,Z1182⟩,⟨(R u107 Z2440 107),Z6652,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3595,(R Z7301 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1577 u32 32),Z6030,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2735,(R Z6792 u80 80),Z2735,Z2735⟩,⟨Z3862,(R Z7641 u116 116),Z3862,Z3862⟩⟩,⟨⟨Z651,(R Z5309 u117 117),Z651,Z651⟩,⟨Z1827,(R Z6218 u75 75),Z1827,Z1827⟩,⟨(R u57 Z3033 57),Z6923,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5495 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z2221 107),Z6426,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3352,Z7100,Z3352,Z3352⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5841 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2542 121),Z6718,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7358 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1598,(R Z6064 u28 28),Z1598,Z1598⟩,⟨(R u120 Z2856 120),Z6832,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3885,(R (R Z7752 u28 28) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6268,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6972 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4216⟩,⟨⟨(R Z1074 u117 117),Z5549,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2258,(R Z6488 u116 116),Z2258,Z2258⟩,⟨Z3425,Z7154,Z3425,Z3425⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4753 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1119,(R Z5681 u100 100),Z1119,Z1119⟩,⟨Z2325,(R Z6560 u28 28),Z2325,Z2325⟩,⟨Z3506,(R Z7227 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5094 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1439 96),(R Z5969 u80 80),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2622,Z6744,Z2622,Z2622⟩,⟨Z3775,(R (R Z7446 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨Z551,Z5233,Z551,Z551⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2950 121),(R Z6883 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5407 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2115 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z7046 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4798 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),Z5762,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6620,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3566,(R Z7275 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1497,Z6000,Z1497,Z1497⟩,⟨(R Z2663 u116 116),(R Z6779 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,(R Z7510 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u14 Z606 14),(R Z5285 u112 112),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1771,(R Z6178 u75 75),Z1771,Z1771⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z917,(R Z5466 u112 112),Z917,Z917⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨Z3318,(R Z7073 u80 80),Z3318,Z3318⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4883 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5788,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,⟨Z3611,Z7313,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5166 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1581 96),Z6038,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2744,Z6807,Z2744,Z2744⟩,⟨Z3868,Z7661,Z3868,Z3868⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5320 u90 90) u112 112),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1834,(R (R Z6228 u75 75) u116 116),Z1834,Z1834⟩,⟨(R u121 Z3048 121),(R Z6934 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1041,Z5502,Z1041,Z1041⟩,⟨(R u107 Z2236 107),(R Z6444 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5071 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5852 u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2560,Z6723,Z2560,Z2560⟩,⟨Z3708,Z7377,Z3708,Z3708⟩⟩,⟨⟨Z481,(R (R Z5196 u90 90) u100 100),Z481,Z481⟩,⟨(R u96 Z1643 96),Z6076,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6842 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7774 u116 116),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5375 u90 90) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6288 u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3120 u128 128),(R Z6990 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1079,Z5565,Z1079,Z1079⟩,⟨Z2262,Z6500,Z2262,Z2262⟩,⟨Z3443,(R Z7170 u116 116),Z3443,Z3443⟩,(R (R Z4660 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4760 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u118 118),(R (R Z5687 u100 100) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2336,Z6576,Z2336,Z2336⟩,⟨Z3522,(R Z7242 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,Z5974,Z1461,Z1461⟩,⟨Z2632,(R Z6753 u75 75),Z2632,Z2632⟩,⟨Z3782,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3782,Z3782⟩⟩,⟨⟨Z564,(R Z5252 u100 100),Z564,Z564⟩,⟨Z1726,(R Z6132 u28 28),Z1726,Z1726⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4030⟩,⟨⟨Z864,(R Z5417 u90 90),Z864,Z864⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6354,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3229,(R (R Z7051 u75 75) u116 116),Z3229,Z3229⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z5767,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6628,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3572,(R Z7282 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1535 126),Z6008,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2669,(R (R Z6783 u28 28) u80 80),Z2669,Z2669⟩,⟨Z3833,Z7548,Z3833,Z3833⟩⟩,⟨⟨Z637,Z5291,Z637,Z637⟩,⟨(R Z1790 u43 43),(R Z6192 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6907 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z940 u20 20),Z5482,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2183,(R Z6394 u116 116),Z2183,Z2183⟩,⟨Z3322,(R Z7078 u80 80),Z3322,Z3322⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4899 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R Z5824 u117 117),Z1235,Z1235⟩,⟨(R (R Z2479 u40 40) u64 64),Z6708,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3633,Z7326,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5171 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1585 96),Z6046,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2790 62),Z6811,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,(R (R Z7695 u28 28) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5328 u90 90) u100 100),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1885,Z6240,Z1885,Z1885⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6939 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z1048,(R Z5524 u100 100),Z1048,Z1048⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6456 u28 28),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3382,(R Z7126 u116 116),Z3382,Z3382⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1363 u28 28),(R Z5871 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2581,(R Z6729 u116 116),Z2581,Z2581⟩,⟨Z3733,(R (R Z7409 u80 80) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5204 u90 90) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6090,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u57 Z2938 57),Z6850,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3986 u90 90),(R Z7801 u116 116),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨(R u14 Z771 14),(R Z5381 u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6300 u80 80),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7010,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4255 u90 90)⟩,⟨⟨Z1086,Z5576,Z1086,Z1086⟩,⟨(R (R Z2294 u100 100) u112 112),Z6508,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3451,(R Z7182 u75 75),Z3451,Z3451⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R (R Z5692 u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,(R Z6594 u116 116),Z2345,Z2345⟩,⟨Z3531,(R (R Z7251 u28 28) u75 75),Z3531,Z3531⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5105 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1472 u30 30),Z5982,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2655,(R Z6758 u75 75),Z2655,Z2655⟩,⟨Z3800,(R Z7461 u80 80),Z3800,Z3800⟩⟩,⟨⟨Z592,(R Z5257 u100 100),Z592,Z592⟩,⟨(R u102 Z1744 102),Z6148,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4042⟩,⟨⟨(R Z888 u20 20),Z5426,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2147,(R Z6362 u28 28),Z2147,Z2147⟩,⟨(R Z3234 u64 64),Z7060,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4843 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5772 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2415,Z6644,Z2415,Z2415⟩,⟨Z3589,(R (R Z7297 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5149 u20 20) u84 84),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1565,Z6020,Z1565,Z1565⟩,⟨Z2722,(R Z6787 u80 80),Z2722,Z2722⟩,⟨Z3858,Z7606,Z3858,Z3858⟩⟩,⟨⟨(R Z646 u78 78),(R Z5297 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1820,(R Z6202 u75 75),Z1820,Z1820⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5489 u112 112),Z961,Z961⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,⟨Z3328,Z7083,Z3328,Z3328⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5059 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z5831,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2512 57),(R Z6714 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5178 u20 20) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1591,Z6056,Z1591,Z1591⟩,⟨Z2839,Z6822,Z2839,Z2839⟩,⟨Z3880,(R Z7737 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5355 u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1895 u38 38),Z6252,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3079,Z6953,Z3079,Z3079⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨Z1060,(R (R Z5528 u100 100) u117 117),Z1060,Z1060⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3388,Z7139,Z3388,Z3388⟩,Z4632⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1372,Z5942,Z1372,Z1372⟩,⟨(R (R Z2607 u116 116) u118 118),Z6735,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3739,(R (R Z7424 u28 28) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z515 u43 43),Z5216,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2942 57),(R Z6861 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3992,(R Z7817 u116 116),Z3992,Z3992⟩⟩,⟨⟨(R u1 Z817 1),(R Z5395 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R Z6316 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7023,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4276 u90 90)⟩,⟨⟨(R Z1101 u30 30),(R Z5664 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2308,Z6522,Z2308,Z2308⟩,⟨Z3458,(R (R Z7196 u75 75) u80 80),Z3458,Z3458⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4731,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,(R Z5670 u100 100),Z1110,Z1110⟩,⟨Z2319,(R Z6536 u28 28),Z2319,Z2319⟩,⟨Z3501,(R Z7209 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5088 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1426 96),(R Z5962 u75 75),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2617,Z6740,Z2617,Z2617⟩,⟨Z3760,(R Z7438 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z547,(R Z5223 u100 100),Z547,Z547⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R Z6872 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4012,(R Z7849 u116 116),Z4012,Z4012⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5402 u90 90) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2100 57),(R Z6334 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7040 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4792 u90 90) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),(R (R Z5704 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2354 62),Z6608,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,(R (R Z7270 u75 75) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1487,(R Z5992 u28 28),Z1487,Z1487⟩,⟨(R Z2660 u116 116),(R Z6769 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3817,(R (R Z7484 u80 80) u116 116),Z3817,Z3817⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z5273 u117 117),(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R Z1762 u100 100),Z6168,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5447 u100 100) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2161,Z6372,Z2161,Z2161⟩,⟨(R Z3260 u128 128),(R Z7070 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5779 u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2443,Z6664,Z2443,Z2443⟩,⟨Z3596,(R (R Z7305 u80 80) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5155 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1578 u32 32),Z6032,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2740,Z6794,Z2740,Z2740⟩,⟨Z3863,(R Z7646 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u14 Z653 14),Z5312,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1828,(R Z6222 u75 75),Z1828,Z1828⟩,⟨(R u121 Z3045 121),Z6924,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z969,Z5497,Z969,Z969⟩,⟨(R u107 Z2223 107),Z6428,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3353,Z7101,Z3353,Z3353⟩,Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5067 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5842 u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z7364,Z3668,Z3668⟩⟩,⟨⟨Z456,(R (R Z5185 u20 20) u84 84),Z456,Z456⟩,⟨Z1605,Z6068,Z1605,Z1605⟩,⟨(R u120 Z2858 120),Z6833,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3886,(R (R Z7757 u28 28) u116 116),Z3886,Z3886⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5361 u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6272,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3107,Z6976,Z3107,Z3107⟩,Z4224⟩,⟨⟨(R Z1075 u117 117),Z5560,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2259,Z6492,Z2259,Z2259⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4754 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1124 u118 118),(R Z5682 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2330,(R (R Z6562 u28 28) u116 116),Z2330,Z2330⟩,⟨Z3517,(R (R Z7228 u28 28) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5970 u80 80),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2623,Z6745,Z2623,Z2623⟩,⟨Z3776,(R (R Z7447 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨Z553,(R Z5248 u100 100),Z553,Z553⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),(R Z6884 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4023 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5410 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),(R Z7047 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4801 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z5763,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6621 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3568,(R (R Z7276 u75 75) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1498,Z6002,Z1498,Z1498⟩,⟨(R Z2664 u116 116),(R Z6780 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3824,(R Z7520 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u14 Z609 14),Z5286,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1787 u43 43),(R Z6180 u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6903 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z932,Z5467,Z932,Z932⟩,⟨Z2175,Z6386,Z2175,Z2175⟩,⟨Z3319,(R Z7074 u80 80),Z3319,Z3319⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4887 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1212 120),(R Z5817 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6694 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3613,Z7314,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5167 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1582 96),Z6040,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2745,(R Z6808 u28 28),Z2745,Z2745⟩,⟨Z3873,(R Z7665 u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5321 u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1838,(R Z6232 u75 75),Z1838,Z1838⟩,⟨(R u121 Z3055 121),(R Z6935 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z1044,(R Z5504 u117 117),Z1044,Z1044⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6448,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨Z3373,(R Z7116 u116 116),Z3373,Z3373⟩,Z4582⟩⟩,⟨⟨⟨Z141,(R (R Z5072 u20 20) u84 84),Z141,Z141⟩,⟨Z1341,(R Z5858 u117 117),Z1341,Z1341⟩,⟨Z2573,Z6724,Z2573,Z2573⟩,⟨Z3710,(R Z7386 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5200 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6078,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6844 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7792 u116 116),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5376 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6292,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3121 u116 116),(R Z6995 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4247⟩,⟨⟨Z1080,(R Z5566 u112 112),Z1080,Z1080⟩,⟨(R u107 Z2271 107),Z6502,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3445,(R Z7172 u116 116),Z3445,Z3445⟩,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4761 u20 20) u84 84) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u118 118),(R (R Z5688 u100 100) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨Z3524,(R (R Z7246 u75 75) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z247,(R (R Z5100 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1469 u30 30),Z5976,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,(R (R Z6754 u28 28) u75 75),Z2635,Z2635⟩,⟨Z3783,(R Z7454 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z586,(R Z5253 u100 100),Z586,Z586⟩,⟨(R Z1734 u38 38),Z6136,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4034 u117 117)⟩,⟨⟨Z882,(R Z5419 u100 100),Z882,Z882⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6356,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,Z7056,Z3231,Z3231⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4814 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z5768 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z6632,Z2401,Z2401⟩,⟨Z3574,(R (R Z7288 u75 75) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6014,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2674,(R Z6784 u80 80),Z2674,Z2674⟩,⟨Z3835,Z7572,Z3835,Z3835⟩⟩,⟨⟨Z638,(R Z5292 u112 112),Z638,Z638⟩,⟨(R Z1791 u43 43),(R (R Z6194 u28 28) u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6910 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z942 u20 20),Z5483,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,⟨Z3323,(R Z7079 u80 80),Z3323,Z3323⟩,(R (R Z4488 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4900 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),Z5826,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6710 u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3642,Z7332,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1586 96),Z6048,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6812,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3877,Z7706,Z3877,Z3877⟩⟩,⟨⟨Z705,(R (R Z5333 u90 90) u112 112),Z705,Z705⟩,⟨Z1888,Z6244,Z1888,Z1888⟩,⟨(R u121 Z3059 121),(R Z6940 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z1049,(R (R Z5525 u100 100) u112 112),Z1049,Z1049⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6460,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3384,(R Z7130 u28 28),Z3384,Z3384⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5078 u20 20) u84 84) u90 90),Z163,Z163⟩,⟨(R Z1364 u28 28),Z5906,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2582,(R Z6731 u75 75),Z2582,Z2582⟩,⟨Z3735,(R Z7416 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5206 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,Z6092,Z1659,Z1659⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3988 u90 90),(R Z7806 u116 116),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5390 u90 90) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1990 7),(R Z6304 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7014 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1088,(R Z5577 u117 117),Z1088,Z1088⟩,⟨Z2295,Z6512,Z2295,Z2295⟩,⟨Z3452,(R (R Z7191 u75 75) u80 80),Z3452,Z3452⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4766 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,(R Z6596 u116 116),Z2346,Z2346⟩,⟨Z3534,(R (R Z7253 u28 28) u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z5107 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1475,Z5984,Z1475,Z1475⟩,⟨Z2656,(R Z6760 u75 75),Z2656,Z2656⟩,⟨Z3801,(R (R Z7466 u80 80) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5269,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1746,Z6154,Z1746,Z1746⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4046⟩,⟨⟨Z897,(R Z5427 u117 117),Z897,Z897⟩,⟨Z2149,(R Z6363 u28 28),Z2149,Z2149⟩,⟨(R Z3235 u64 64),Z7061,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4847 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R Z5773 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2417,(R Z6645 u116 116),Z2417,Z2417⟩,⟨Z3591,(R Z7298 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,(R Z6022 u116 116),Z1566,Z1566⟩,⟨Z2723,(R Z6789 u80 80),Z2723,Z2723⟩,⟨Z3859,(R Z7610 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R Z647 u78 78),Z5301,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1821,(R Z6204 u75 75),Z1821,Z1821⟩,⟨(R u57 Z3022 57),Z6920,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z964 u84 84),(R (R Z5490 u112 112) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z2216 107),Z6418,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3339,Z7084,Z3339,Z3339⟩,(R Z4512 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5061 u20 20) u84 84) u100 100),Z88,Z88⟩,⟨(R u121 Z1276 121),(R Z5833 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),Z6715,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7339,Z3649,Z3649⟩⟩,⟨⟨Z440,(R (R (R Z5179 u20 20) u84 84) u117 117),Z440,Z440⟩,⟨Z1592,Z6058,Z1592,Z1592⟩,⟨Z2842,Z6823,Z2842,Z2842⟩,⟨Z3881,(R Z7741 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R Z6256 u28 28),Z1897,Z1897⟩,⟨(R Z3092 u64 64),(R Z6957 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4191 u90 90)⟩,⟨⟨Z1070,(R Z5531 u100 100),Z1070,Z1070⟩,⟨Z2255,Z6480,Z2255,Z2255⟩,⟨Z3390,Z7145,Z3390,Z3390⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨(R (R Z2608 u116 116) u118 118),Z6736,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3741,(R Z7427 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R Z517 u43 43),Z5217,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1689 65),(R Z6104 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2943 57),Z6862,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3995,Z7827,Z3995,Z3995⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5397 u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z6318 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7025 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1103,(R (R Z5665 u100 100) u112 112),Z1103,Z1103⟩,⟨Z2310,Z6524,Z2310,Z2310⟩,⟨Z3471,(R (R Z7198 u75 75) u80 80),Z3471,Z3471⟩,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4751 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z5671 u100 100),Z1114,Z1114⟩,⟨Z2320,(R Z6538 u28 28),Z2320,Z2320⟩,⟨Z3503,(R Z7221 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1427 96),(R Z5964 u75 75),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2619,Z6741,Z2619,Z2619⟩,⟨Z3762,(R (R Z7442 u80 80) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z548,(R Z5228 u112 112),Z548,Z548⟩,⟨(R u65 Z1700 65),Z6115,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2948 57),Z6878,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4018⟩,⟨⟨(R u65 Z849 65),(R (R Z5404 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2102 57),(R Z6338 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),(R Z7042 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4793 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R Z5707 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6614,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3563,(R Z7272 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5113 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1495,Z5996,Z1495,Z1495⟩,⟨(R Z2661 u116 116),Z6772,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3818,Z7495,Z3818,Z3818⟩⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨Z1765,(R Z6172 u75 75),Z1765,Z1765⟩,⟨(R u121 Z2964 121),Z6898,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5448 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2162,Z6374,Z2162,Z2162⟩,⟨(R Z3261 u128 128),(R Z7071 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4867,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5784 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u107 Z2446 107),(R Z6666 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3609,Z7308,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5156 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1579,(R Z6034 u75 75),Z1579,Z1579⟩,⟨Z2741,Z6795,Z2741,Z2741⟩,⟨Z3864,(R Z7648 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5315 u90 90) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1832,(R Z6224 u75 75),Z1832,Z1832⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z1023,Z5498,Z1023,Z1023⟩,⟨(R u107 Z2226 107),Z6436,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,(R Z7105 u116 116),Z3355,Z3355⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5068 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5848 u112 112) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7370,Z3670,Z3670⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1633 96),Z6070,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u120 Z2860 120),(R Z6840 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3895,(R (R Z7764 u28 28) u116 116),Z3895,Z3895⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5362 u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6280,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6980 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4236⟩,⟨⟨Z1076,Z5561,Z1076,Z1076⟩,⟨Z2260,(R Z6494 u28 28),Z2260,Z2260⟩,⟨Z3428,Z7157,Z3428,Z3428⟩,(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u118 118),(R (R Z5683 u100 100) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2332,(R Z6568 u28 28),Z2332,Z2332⟩,⟨Z3519,(R Z7232 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5096 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,(R Z5971 u80 80),Z1447,Z1447⟩,⟨Z2626,(R Z6746 u116 116),Z2626,Z2626⟩,⟨Z3778,(R (R Z7449 u28 28) u80 80),Z3778,Z3778⟩⟩,⟨⟨Z555,(R Z5250 u100 100),Z555,Z555⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4026⟩,⟨⟨(R u65 Z856 65),(R (R Z5413 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),(R Z6348 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R Z7049 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z5764 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2380 126),(R Z6622 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3569,(R Z7279 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1499,Z6004,Z1499,Z1499⟩,⟨Z2665,(R Z6781 u80 80),Z2665,Z2665⟩,⟨Z3825,(R Z7525 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z615,Z5287,Z615,Z615⟩,⟨Z1788,(R Z6184 u75 75),Z1788,Z1788⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6905 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z935,Z5468,Z935,Z935⟩,⟨Z2177,Z6390,Z2177,Z2177⟩,⟨Z3320,(R Z7075 u80 80),Z3320,Z3320⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4888 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5819 u112 112) u117 117),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2477 u64 64),(R Z6702 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3620,(R Z7322 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1583 96),(R Z6042 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2777 62),Z6809,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R Z7676 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5322 u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1844 u40 40),(R Z6234 u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6937 u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨Z1046,(R Z5505 u117 117),Z1046,Z1046⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6450,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3375,Z7121,Z3375,Z3375⟩,Z4583⟩⟩,⟨⟨⟨Z156,(R (R (R Z5073 u20 20) u84 84) u90 90),Z156,Z156⟩,⟨Z1352,(R Z5859 u117 117),Z1352,Z1352⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,⟨Z3713,(R Z7399 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5201 u90 90) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6080,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u57 Z2935 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z3980 u20 20) u84 84),Z7799,(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5378 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6294 u80 80),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4248⟩,⟨⟨Z1082,(R Z5573 u117 117),Z1082,Z1082⟩,⟨(R u107 Z2272 107),Z6504,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3446,(R (R Z7178 u28 28) u75 75),Z3446,Z3446⟩,(R Z4671 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4762 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R (R (R Z5689 u100 100) u112 112) u117 117),Z1129,Z1129⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨Z3525,(R (R Z7249 u28 28) u75 75),Z3525,Z3525⟩⟩,⟨⟨Z259,(R (R Z5101 u20 20) u84 84),Z259,Z259⟩,⟨(R Z1470 u30 30),Z5978,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2651,(R Z6756 u75 75),Z2651,Z2651⟩,⟨Z3791,(R Z7455 u80 80),Z3791,Z3791⟩⟩,⟨⟨Z587,(R (R Z5254 u100 100) u117 117),Z587,Z587⟩,⟨(R Z1738 u38 38),Z6138,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4035 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5423,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨(R Z3232 u64 64),(R Z7058 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4339⟩⟩,⟨⟨⟨Z35,(R Z4839 u100 100),Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5769 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,Z6638,Z2404,Z2404⟩,⟨Z3575,(R (R Z7290 u75 75) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨Z2680,(R Z6785 u80 80),Z2680,Z2680⟩,⟨Z3837,(R Z7591 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z641,(R (R Z5294 u112 112) u117 117),Z641,Z641⟩,⟨(R u107 Z1805 107),(R (R Z6196 u28 28) u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3018,(R Z6911 u75 75),Z3018,Z3018⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z943,(R Z5484 u117 117),Z943,Z943⟩,⟨Z2186,Z6404,Z2186,Z2186⟩,⟨Z3325,(R (R Z7080 u80 80) u116 116),Z3325,Z3325⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),Z5827,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,(R Z6712 u116 116),Z2507,Z2507⟩,⟨Z3644,(R Z7333 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1588 96),Z6052,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2825,Z6814,Z2825,Z2825⟩,⟨Z3878,(R Z7710 u116 116),Z3878,Z3878⟩⟩,⟨⟨(R u7 Z707 7),(R Z5338 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1893 u38 38),Z6245,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6944 u80 80) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z5526 u100 100),Z1051,Z1051⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨Z3385,(R Z7131 u28 28),Z3385,Z3385⟩,Z4627⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1368,Z5918,Z1368,Z1368⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,⟨Z3737,(R Z7417 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5210 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6094 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),Z6857,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3990,(R Z7813 u116 116),Z3990,Z3990⟩⟩,⟨⟨Z811,(R Z5391 u90 90),Z811,Z811⟩,⟨(R u7 Z1992 7),(R Z6308 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4274 u90 90)⟩,⟨⟨Z1089,(R Z5583 u117 117),Z1089,Z1089⟩,⟨Z2299,Z6518,Z2299,Z2299⟩,⟨Z3454,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3454,Z3454⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4767 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),(R Z5696 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,⟨Z3545,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1479,Z5986,Z1479,Z1479⟩,⟨Z2657,(R Z6761 u75 75),Z2657,Z2657⟩,⟨Z3803,(R Z7470 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5270 u112 112),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u102 Z1755 102),Z6160,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z909,Z5430,Z909,Z909⟩,⟨Z2154,(R Z6364 u28 28),Z2154,Z2154⟩,⟨Z3257,Z7062,Z3257,Z3257⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5775 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2427 u43 43),(R Z6646 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3593,(R Z7299 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5151 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1571,(R Z6024 u116 116),Z1571,Z1571⟩,⟨Z2729,(R Z6790 u80 80),Z2729,Z2729⟩,⟨Z3860,(R Z7616 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R Z649 u78 78),Z5302,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1822,(R Z6208 u75 75),Z1822,Z1822⟩,⟨(R u57 Z3029 57),Z6921,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z5493 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z2217 107),Z6420,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3341,Z7089,Z3341,Z3341⟩,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5063 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5834 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2535 121),(R Z6716 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7347,Z3651,Z3651⟩⟩,⟨⟨Z443,(R (R Z5181 u20 20) u84 84),Z443,Z443⟩,⟨Z1594,Z6060,Z1594,Z1594⟩,⟨(R Z2848 u56 56),Z6830,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3882,(R (R Z7746 u28 28) u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5357 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1902 102),Z6260,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6965,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4195⟩,⟨⟨(R Z1072 u117 117),Z5543,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨Z3422,(R Z7150 u116 116),Z3422,Z3422⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1390 u75 75),Z5956,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2611 u118 118),Z6737,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3754,(R Z7428 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R Z518 u43 43),(R Z5218 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),Z6106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2944 57),Z6865,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4004 u100 100),(R Z7828 u116 116),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5398 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z6320 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4290 u90 90)⟩,⟨⟨Z1105,(R Z5666 u100 100),Z1105,Z1105⟩,⟨Z2313,(R Z6526 u116 116),Z2313,Z2313⟩,⟨Z3489,(R (R (R Z7200 u75 75) u80 80) u116 116),Z3489,Z3489⟩,Z4702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26731 ok26731)
