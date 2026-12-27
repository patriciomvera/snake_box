import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033524320) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 8412670159695316156468) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 74773770731528) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 8781505956480817807402) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13490004101) (lf 954873081225707592) (lf 13490004101) (lf 13490004101)) (node (lf 26391299260428) (lf 9150485882748046737466) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933166948361) (lf 693635712381304852) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 882809986475393086) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 123157516910646) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9372026963314640552008) (lf 12550824083) (lf 12550824083)) (node (lf 14966989007) (lf 8191264178321450680342) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 101165808402568) (lf 9150395803058917769260) (lf 101165808402568) (lf 101165808402568)) (node (lf 1581243) (lf 675614716802023432) (lf 1581243) (lf 1581243)) (node (lf 14295908548) (lf 8191264183819008819232) (lf 14295908548) (lf 14295908548)) (lf 3293473))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9150639001836842729524) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8191020978444014092300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1053967672365564066) (lf 909828291610361904) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 9887652990688889487364) (lf 1026937272333533268) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 7822320312737077985344) (lf 4228243499) (lf 4228243499)) (node (lf 1663051) (lf 7453376399873705295892) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374734) (lf 104460584681534) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 8634103163766457532500) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192777) (lf 909828290133966874) (lf 62128917192777) (lf 62128917192777)) (lf 140204310257855)) (node (node (lf 2214846491) (lf 7822320301741961707564) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 738665112659066888) (lf 69823216705591) (lf 69823216705591)) (node (lf 135254830006422) (lf 7231979450987862016036) (lf 135254830006422) (lf 135254830006422)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 837769595577647158) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 9150449851752004452406) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 738667310608580620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449665575) (lf 8191264192615101841456) (lf 7449665575) (lf 7449665575))) (node (node (lf 385055) (lf 1144039658738401380) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 9371954901322555981888) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478159274122) (lf 7305631311597431685142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186128) (lf 108858631192646) (lf 16175186128) (lf 16175186128))) (node (node (lf 14295670933) (lf 125358016593996) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 9150612004428334268512) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178579089) (lf 936833390794637338) (lf 132505178579089) (lf 132505178579089)) (lf 3227913)) (node (node (lf 14966579355) (lf 9150638997438796218412) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866527) (lf 792708307113869320) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060489244826) (lf 792724799788285990) (lf 122060489244826) (lf 122060489244826)) (lf 3244369))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 9371927874227233570870) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927851487757353094) (lf 1071957875780075532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 60480320979018) (lf 108863999901766) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 9150539933640156676168) (lf 16174817457) (lf 16174817457)) (node (lf 114362968260748) (lf 101165136936982) (lf 114362968260748) (lf 114362968260748)) (lf 1859763)) (node (node (lf 12282159251) (lf 128657893703776) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 5903588682303826657288) (lf 16711688377) (lf 16711688377)) (node (lf 14698586323) (lf 909828290536620064) (lf 14698586323) (lf 14698586323)) (lf 3326229)) (node (node (lf 12953329809) (lf 8855301945472603127860) (lf 12953329809) (lf 12953329809)) (node (lf 12953575601) (lf 882780299661443080) (lf 12953575601) (lf 12953575601)) (node (lf 140202833862863) (lf 936839987864404006) (lf 140202833862863) (lf 140202833862863)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 15704612970) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 9371900851529957670964) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 5903624713299868942348) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 7674737340853250474026) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1646729) (lf 1026930675263766600) (lf 1646729) (lf 1646729)) (node (lf 11611234445) (lf 9371900854828492554298) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 738671708655091732) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735147) (lf 7674737351848366751806) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940553) (lf 136351656640566) (lf 14026940553) (lf 14026940553)) (node (lf 3557179428) (lf 9150593979034708475980) (lf 3557179428) (lf 3557179428)) (node (lf 16040714443) (lf 999881586957287446) (lf 16040714443) (lf 16040714443)) (lf 8121139288)) (node (node (lf 10404224882845061103626) (lf 8412535047308448284716) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581229) (lf 7305604282303086018568) (lf 1581229) (lf 1581229)) (node (lf 14295793812) (lf 7453232293481722200100) (lf 14295793812) (lf 14295793812)) (lf 3211559))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 9372062981116543303732) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 7453160222693544607756) (lf 117111747289283) (lf 117111747289283)) (node (lf 57181383442468) (lf 101166881767472) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 9887797121270128132100) (lf 1117009265149542484) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449600047) (lf 9150485886046581620800) (lf 7449600047) (lf 7449600047)) (node (lf 113813212455107) (lf 909808494495481876) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144046262788145326) (lf 891820484265033796) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (node (lf 531458844581576742) (lf 9150639019429028773972) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 101553901350691461164236816) (lf 7453340374375221149722) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140204243140798)) (node (node (lf 2080595991) (lf 9371864818334892130348) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 7453232278088559411208) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526426865737) (lf 7453367401470543560740) (lf 66526426865737) (lf 66526426865737)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 954863185621057590) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 8412616117599299239990) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172895966150788) (lf 828755799320117260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032805) (lf 96764003287088) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187979) (lf 1144050653854679160) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 9371972915721065496640) (lf 11879702701) (lf 11879702701)) (node (lf 42336231399437) (lf 738672808166719510) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174940336) (lf 936859779073704010) (lf 16174940336) (lf 16174940336))) (node (node (lf 10256632915856606773254) (lf 139651667968076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 9150666047623862812768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353681) (lf 7305649331493499338784) (lf 132506252353681) (lf 132506252353681)) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 7379517383576880857140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751548590) (lf 891813890416492552) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1826911) (lf 7231979452087373643814) (lf 1826911) (lf 1826911)) (lf 3277145))) (node (node (node (lf 1237127) (lf 1080966174479351866) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 9371954895824997842998) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259987013) (lf 855760901994168332) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 999910180299456586) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 119858847760436) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8634085142770878251080) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 8191210135125922136086) (lf 5436465227) (lf 5436465227)) (lf 8523817079)) (node (node (lf 12416376981) (lf 128658162139236) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 7453115184498247565320) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728707) (lf 7674701306558673305632) (lf 1728707) (lf 1728707)) (lf 3277079)) (node (node (lf 1008911880453079184) (lf 7822320306140008218676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 891787498916200456) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 828759099868315690) (lf 14967070879) (lf 14967070879)) (lf 12080734260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046790270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 9371927873127721943092) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 8191264189316566958122) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 1117002668079775816) (lf 352267) (lf 352267)) (node (lf 11611185293) (lf 8855446063959214129210) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614601) (lf 7453277320681902964756) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332567638062) (lf 7674755366246876266558) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 9150666036628746534988) (lf 12148170917) (lf 12148170917)) (node (lf 1712209) (lf 720660608680460314) (lf 1712209) (lf 1712209)) (lf 16712122552)) (node (node (lf 120409073901723) (lf 7822257251347178405932) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 6493974564656153624584) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577716423) (lf 765702103586127908) (lf 16577716423) (lf 16577716423)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 1008905281637974068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8043618185729653817398) (lf 12416508069) (lf 12416508069)) (node (lf 125907840344261) (lf 693631314334793740) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369781444) (lf 855780692129726512) (lf 15369781444) (lf 15369781444))) (node (node (lf 7527046280383705464964) (lf 1053965467436007520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 8265096213702441074752) (lf 16040468655) (lf 16040468655)) (node (lf 129206375243971) (lf 936830092259754004) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 107759119564868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122309) (lf 139650862661696) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 9372062998708729348180) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 7453376403172240179226) (lf 123709085573321) (lf 123709085573321)) (lf 3195139)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 828755799051681800) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909840411) (lf 8191264186018032074788) (lf 52232909840411) (lf 52232909840411)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1026920779659116598) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 8043735279319965663286) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899528771) (lf 7010555458514021908492) (lf 4899528771) (lf 4899528771)) (node (lf 8121032777) (lf 104465953390654) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695889) (lf 112161729380396) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 7822338331533634011208) (lf 132504104607919) (lf 132504104607919)) (node (lf 42336164282380) (lf 7453250300183650320406) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 1071967769371279434) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 131955623329876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 9371999957110039068772) (lf 12416639157) (lf 12416639157)) (node (lf 8855446076609906966672) (lf 7453232291282698944544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162383)) (node (node (lf 1297071879269629968) (lf 9371765743541136310324) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9371806279240076607646) (lf 101164197412872) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12913153249393756454942) (lf 7674737338654227218470) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 954868683179196480) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 9150666024534118629430) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 909804096448970764) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 114361558171728) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731785) (lf 131953475846196) (lf 2214731785) (lf 2214731785)) (node (lf 92484965266054652776169490) (lf 8634103157169387765832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5302214727) (lf 7453376400973216923670) (lf 5302214727) (lf 5302214727)) (lf 8523800631)) (node (node (lf 10805747849) (lf 131957099724906) (lf 10805747849) (lf 10805747849)) (node (lf 12819325107) (lf 7305577260705321746440) (lf 12819325107) (lf 12819325107)) (node (lf 1744981) (lf 7453367399271520305184) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 2886000675) (lf 8633977045384704884788) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 909801897425715208) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587295) (lf 909828291207708714) (lf 17114587295) (lf 17114587295)) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 900814492534374444) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 8634103146174271488052) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 7305577262904345001996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 999892582073565226) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 1008918476045942860) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 9371972912422530613306) (lf 3288719399) (lf 3288719399)) (node (lf 936859236700815496) (lf 7453340371076686266388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203907735759) (lf 936853182003937342) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 8634085149367948017748) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 7453250302382673575962) (lf 62128917192783) (lf 62128917192783)) (lf 69826908110942)) (node (node (lf 981886983952621706) (lf 7822284272944942678060) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956087) (lf 720650714149552136) (lf 69823350956087) (lf 69823350956087)) (node (lf 135254830104774) (lf 792723701350400036) (lf 135254830104774) (lf 135254830104774)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 1053941278180196404) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 9150422830154240180278) (lf 12416508041) (lf 12416508041)) (node (lf 125907571875973) (lf 720652912099065868) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369535652) (lf 891809489148756016) (lf 15369535652) (lf 15369535652))) (node (node (lf 385041) (lf 1117015862219309152) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 9150539929242110165056) (lf 12819226791) (lf 12819226791)) (node (lf 8043708269824413548682) (lf 7305604289999667413014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129789796400) (lf 936857580050448454) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14295408787) (lf 128656283091016) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 9150666044325327929434) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 909811793030365210) (lf 132505178579145) (lf 132505178579145)) (lf 3293443)) (node (node (lf 12819112095) (lf 8855446056262632734764) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 828759097586614280) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066955) (lf 90166933520420) (lf 122610245066955) (lf 122610245066955)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1116992772475125814) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8855392018564662329398) (lf 58827831894059) (lf 58827831894059)) (node (lf 113812943986883) (lf 855785093665898508) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642313) (lf 107764488273988) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302663) (lf 128654404042796) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 8265096218100487585864) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 792716003695263766) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1071978764487606360) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 128657491050586) (lf 12282224791) (lf 12282224791)) (node (lf 1515703) (lf 9150666053121420951658) (lf 1515703) (lf 1515703)) (node (lf 6107603027) (lf 7305703374689027883040) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 10625756967207516225552) (lf 8855274923874838855732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362584096) (lf 855758701897170952) (lf 4362584096) (lf 4362584096)) (node (lf 140202833862875) (lf 909818390100131878) (lf 140202833862875) (lf 140202833862875)) (lf 3285391))) (node (node (node (lf 1188989885118226438) (lf 1053947875249963072) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 8265006138411358617658) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852101) (lf 1071933684510818316) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 130854232637544) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 8855491107652069310536) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 891795196571336726) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 828750302433935496) (lf 139654083887216) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12550758555) (lf 6493929528659879837704) (lf 12550758555) (lf 12550758555)) (node (lf 48384216547348) (lf 891800693055733792) (lf 48384216547348) (lf 48384216547348)) (lf 3178785)) (node (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 936823495189987336) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 7231979454286396899370) (lf 53332690018337) (lf 53332690018337)) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8634031088580233429044) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 1071931485487693832) (lf 14161584323) (lf 14161584323)) (node (lf 15101313232) (lf 7453367404769078444074) (lf 15101313232) (lf 15101313232))) (node (node (lf 1187977) (lf 954873081494143048) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 9150503897146556252218) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7453205263087864905748) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523751535) (lf 882809987549134910) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 125356540198966) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 9372062992111659581512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040730831) (lf 909809595080851478) (lf 16040730831) (lf 16040730831)) (lf 66528440295513)) (node (node (lf 101165808386184) (lf 9371756731943835041836) (lf 101165808386184) (lf 101165808386184)) (node (lf 1532085) (lf 675614717875765256) (lf 1532085) (lf 1532085)) (node (lf 14295908500) (lf 909815092638990368) (lf 14295908500) (lf 14295908500)) (lf 3195173))) (node (node (node (lf 1597575) (lf 837768496066019380) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 9371999930721760002100) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943860034904068) (lf 666609717644263436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139264549) (lf 936849889374634032) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 9887797105876965343236) (lf 1053958870366240852) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 8265042170506912530496) (lf 7449468971) (lf 7449468971)) (node (lf 58829979623499) (lf 891794095985967124) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788374702) (lf 1071961172301512766) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8855464092651374805076) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553310987325458780586000) (lf 101165405241370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773386943)) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 6494001586253917896712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108007568218308758) (lf 7453340379872779288612) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 864791193073483830) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 9371810780636921724982) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 738667311682322444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 531485236149370918) (lf 909823888732012592) (lf 531485236149370918) (lf 531485236149370918))) (node (node (lf 647199) (lf 1144039659006836836) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8634103152771341254720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1679437) (lf 7453205264187376533526) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 1071965570348023878) (lf 16175186096) (lf 16175186096))) (node (node (lf 117110136283269) (lf 128656551526476) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 9371972933313251541088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 999883785980543002) (lf 132506252353737) (lf 132506252353737)) (lf 3260681)) (node (node (lf 12819095703) (lf 9150666019036560490540) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 792708308187611144) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060489179290) (lf 891813892429758502) (lf 122060489179290) (lf 122060489179290)) (lf 3293521))) (node (node (node (lf 319495) (lf 954865384912748602) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 8412724203990356328502) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 7231979437793722482700) (lf 1646665) (lf 1646665)) (node (lf 60480320978986) (lf 108864000032838) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695919) (lf 105565196386356) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 9371900862525073948744) (lf 16174686353) (lf 16174686353)) (node (lf 112713499443340) (lf 7305766419586253045782) (lf 112713499443340) (lf 112713499443340)) (lf 1728691)) (node (node (lf 12282224791) (lf 131956428636256) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 6493884492663606050824) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 101165807894560) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 15100813457) (lf 9150449850652492824628) (lf 15100813457) (lf 15100813457)) (node (lf 12953575585) (lf 882780300735184904) (lf 12953575585) (lf 12953575585)) (node (lf 140202833862815) (lf 999890383050309670) (lf 140202833862815) (lf 140202833862815)) (lf 98965375057927)))) (node (node (node (node (lf 286731) (lf 16107266160) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 8265123228703135580212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 6051198665889813790732) (lf 15235342531) (lf 15235342531)) (node (lf 15101198496) (lf 891806191687614506) (lf 15101198496) (lf 15101198496))) (node (node (lf 1138699) (lf 1053952273296474184) (lf 1138699) (lf 1138699)) (node (lf 11879686309) (lf 9150566947541339553850) (lf 11879686309) (lf 11879686309)) (node (lf 57730333745161) (lf 7453232284685629177876) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 891817185730150462) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (node (lf 3557179412) (lf 9150611993433217990732) (lf 3557179412) (lf 3557179412)) (node (lf 14966972615) (lf 82470352125974) (lf 14966972615) (lf 14966972615)) (lf 8121024600)) (node (node (lf 10404368998033136959498) (lf 9150404810258172526636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1482925) (lf 7453178234893030866952) (lf 1482925) (lf 1482925)) (node (lf 14967005383) (lf 828755800930730020) (lf 14967005383) (lf 14967005383)) (lf 3227943))) (node (node (node (lf 1335443) (lf 918833289358835764) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 7084387493895012302902) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311491) (lf 675616915825278988) (lf 125907840311491) (lf 125907840311491)) (node (lf 55531914428452) (lf 1071957878195994672) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112709673787525) (lf 1117012563684425818) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 7822338327135587500096) (lf 11879702699) (lf 11879702699)) (node (lf 120410416455883) (lf 8191264177221939052564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712696787118) (lf 891820485338775620) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14161240211) (lf 128655746220096) (lf 14161240211) (lf 14161240211)) (node (lf 531458844581576726) (lf 9371999948313946046548) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 114912858317001) (lf 855768597501820954) (lf 114912858317001) (lf 114912858317001)) (lf 140203706269886)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 747672310840082440) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526963769417) (lf 7453376408669798318116) (lf 66526963769417) (lf 66526963769417)) (lf 3309887))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275464) (lf 9150485880549023481910) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412670172896167501956) (lf 7453250294686092181516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258185) (lf 1071953475720118320) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187975) (lf 100067101294636) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 9150639008433912496192) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388872717) (lf 7305658333195195957270) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 936859780147445834) (lf 974947) (lf 974947))) (node (node (lf 1252017190627065862) (lf 123159530176596) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653869361651826838) (lf 9372026976508780085344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966728) (lf 7453223284083444187168) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3195149)) (node (node (lf 1318945) (lf 8412535051706494795828) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548574) (lf 909828288926007304) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690034767) (lf 7453340380972290916390) (lf 53332690034767) (lf 53332690034767)) (lf 3162463))) (node (node (node (lf 1368199) (lf 1116994971498381370) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 8855464076158700388406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 7453367388276404027404) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 111063023288394) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 123157382692916) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 8855446071655795523656) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 855766399552307222) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 10805764233) (lf 131956697071716) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 630578720528236552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728659) (lf 855771896036704288) (lf 1728659) (lf 1728659)) (lf 3293463)) (node (node (lf 1335331) (lf 8043681235024925491252) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 891787499989942280) (lf 12953526449) (lf 12953526449)) (node (lf 140202699612367) (lf 7453277332776530870314) (lf 140202699612367) (lf 140202699612367)) (lf 12214951990)))) (node (node (node (node (lf 1106053) (lf 810742500255236140) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 8855446060660679245876) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 828743704692031500) (lf 42336097181763) (lf 42336097181763)) (node (lf 876643) (lf 909820590197129258) (lf 876643) (lf 876643))) (node (node (lf 614411) (lf 1144024265575612488) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 9150593969139103825978) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 792714904183635988) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735787) (lf 909831584239665214) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 8412697198885266473044) (lf 12148170901) (lf 12148170901)) (node (lf 53331750412365) (lf 7453223280784909303834) (lf 53331750412365) (lf 53331750412365)) (lf 2039992)) (node (node (lf 120409073868947) (lf 8855274919476792344620) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 7305631303900850290696) (lf 35738356244511) (lf 35738356244511)) (node (lf 14966907031) (lf 7010555471708161441828) (lf 14966907031) (lf 14966907031)) (lf 3195179))) (node (node (node (lf 1089541) (lf 1008905281906409524) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 8264979114614571089974) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342661) (lf 693631315408535564) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369781412) (lf 7453367408067613327408) (lf 15369781412) (lf 15369781412))) (node (node (lf 918828891648401546) (lf 1080987064931844192) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745452199) (lf 8412670166292385923136) (lf 11745452199) (lf 11745452199)) (node (lf 129207314784459) (lf 81370840498196) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 909835982286176326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243022085866012676) (lf 116561655005256) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107957927) (lf 9150612001129799385178) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 7674737332057157451802) (lf 132505178595529) (lf 132505178595529)) (lf 3227907)) (node (node (lf 6375858207) (lf 9371900847131911159852) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 7305676339897124077576) (lf 140200686117047) (lf 140200686117047)) (node (lf 51683154083914) (lf 909817291662245924) (lf 51683154083914) (lf 51683154083914)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1026920779927552054) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 8265096208204882935862) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302198343) (lf 7453277316283856453644) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 104465953521726) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302667) (lf 116559775957036) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 8043699260418551283784) (lf 12953460909) (lf 12953460909)) (node (lf 43985633050636) (lf 765694405930991638) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 114356189331536) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 9150666049822886068324) (lf 12953526455) (lf 12953526455)) (node (lf 8855446076609906933904) (lf 7453250305681208459296) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3211535)) (node (node (lf 1297089471455674384) (lf 7084387492795500675124) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1581121) (lf 7231979435594699227144) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668928030) (lf 891803991590617126) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 954868683447631936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 9372026953419035902006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745223) (lf 909804097522712588) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857656139946) (lf 122058139484248) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473609) (lf 136351522422836) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 8855464086054305038408) (lf 12282405043) (lf 12282405043)) (node (lf 6375989323) (lf 7674737329858134196246) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 12416458901) (lf 136355146301546) (lf 12416458901) (lf 12416458901)) (node (lf 12819325099) (lf 7453151213295266594824) (lf 12819325099) (lf 12819325099)) (node (lf 48933972369429) (lf 882793493800976416) (lf 48933972369429) (lf 48933972369429)) (lf 3244315)) (node (node (lf 11208532131) (lf 8855337974269622157364) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 8191264170624869285896) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9371954918371161129118) (lf 101166478983210) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 12886040640)))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 7453151215494289850380) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 93465468403754) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 1117004867103031372) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 9371999934020294885434) (lf 4228259887) (lf 4228259887)) (node (lf 110514207752328) (lf 855765298966937620) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735727) (lf 8191291221909447508030) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (node (lf 12148056213) (lf 8855446078252865290324) (lf 12148056213) (lf 12148056213)) (node (lf 53331750395977) (lf 765696604954247194) (lf 53331750395977) (lf 53331750395977)) (lf 69826908110910)) (node (node (lf 981886983751221386) (lf 8265006130714777223212) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823350956079) (lf 828752500516749320) (lf 69823350956079) (lf 69823350956079)) (node (lf 122059885166742) (lf 855785095276511268) (lf 122059885166742) (lf 122059885166742)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 1080962875676033076) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 7822284278442500816950) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 828752500785184780) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944135) (lf 891809490222497840) (lf 7449944135) (lf 7449944135))) (node (node (lf 647185) (lf 1144037459715145824) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 9371900858127027437632) (lf 16040452263) (lf 16040452263)) (node (lf 8634004080183119200394) (lf 7453178242589612261398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789599792) (lf 936857581124190278) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 9372063002007264231514) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 8191264180520473935898) (lf 114912724066449) (lf 114912724066449)) (lf 3318163)) (node (node (lf 14966595743) (lf 9150593961442522431532) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 7010555456314998652936) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066907) (lf 7453250308979743342630) (lf 122610245066907) (lf 122610245066907)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 1144014369970962486) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9150539923744552026166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512067) (lf 909828289194442764) (lf 13490512067) (lf 13490512067)) (node (lf 1925227) (lf 107764488405060) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 131952938975276) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 8412670170690432434248) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724033677) (lf 891813891356016662) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 130849266532440) (lf 2023635) (lf 2023635))) (node (node (lf 1302679) (lf 131956025983066) (lf 1302679) (lf 1302679)) (node (lf 1515701) (lf 9372063010803357253738) (lf 1515701) (lf 1515701)) (node (lf 5704933443) (lf 7453277327278972731424) (lf 5704933443) (lf 5704933443)) (lf 3326223)) (node (node (lf 12953329823) (lf 9150422829054728552500) (lf 12953329823) (lf 12953329823)) (node (lf 35738289045536) (lf 855758702970912776) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321423) (lf 8191264187117543702566) (lf 15101321423) (lf 15101321423)) (lf 3309935))) (node (node (node (lf 9731907717) (lf 1116998269764829248) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 8412580091001303466042) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 7453160227091591118868) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 109963377180726) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9150639012831959007304) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 8781541974282720559126) (lf 7449862223) (lf 7449862223)) (lf 2089207)) (node (node (lf 87970997764232) (lf 139654620758136) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911276699) (lf 828744803935240200) (lf 105015911276699) (lf 105015911276699)) (node (lf 46734747664404) (lf 891800694129475616) (lf 46734747664404) (lf 46734747664404)) (lf 3211553)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 936823496263729160) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 7453340383171314171946) (lf 53332689952801) (lf 53332689952801)) (lf 14228217940))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8855392017465150701620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (node (lf 15101313184) (lf 882798991359115306) (lf 15101313184) (lf 15101313184))) (node (node (lf 13490069641) (lf 1008916276754251848) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 8855392020763685584954) (lf 11879686315) (lf 11879686315)) (node (lf 57730333810761) (lf 720657310145576980) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584211023) (lf 8781532989073698357310) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715081) (lf 128655075131446) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 8265096220299510841420) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 8781559988681230073878) (lf 13893198023) (lf 13893198023)) (lf 66528373178456)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 1532077) (lf 6493947543058389352456) (lf 1532077) (lf 1532077)) (node (lf 117112082825364) (lf 8781559994178788212768) (lf 117112082825364) (lf 117112082825364)) (lf 3227941))) (node (node (node (lf 1204363) (lf 864790093561856052) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853827) (lf 8781316788803793485836) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 101166881636400) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 1080980467862077524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8412616123096857378880) (lf 4228243495) (lf 4228243495)) (node (lf 58829979639883) (lf 891794097059708948) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913600174) (lf 1071961172301643838) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 9150611997831264501844) (lf 65425170161703) (lf 65425170161703)) (node (lf 101553901283135817486237712) (lf 101165405372442) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243271902)) (node (node (lf 4228128799) (lf 9150485875051465343020) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 828753600028393480) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332287332425) (lf 855774095059959844) (lf 53332287332425) (lf 53332287332425)) (lf 3195187))) (node (node (node (lf 4630683653) (lf 900819990092513334) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 7822320307239519846454) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412634141899923931268) (lf 7453232280287582666764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531481937211605030) (lf 8781560002974881234992) (lf 531481937211605030) (lf 531481937211605030))) (node (node (lf 647215) (lf 1117021359777448042) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 8855464081656258527296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388921925) (lf 720658409657204758) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 999907975907491910) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 954862087049461892) (lf 131955086458956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 9150639026026098540640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085524113) (lf 84669375381530) (lf 123709085524113) (lf 123709085524113)) (lf 3293449)) (node (node (lf 14966579351) (lf 9372062976718496792620) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 855785093397463048) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410617757850) (lf 909828290939273254) (lf 120410617757850) (lf 120410617757850)) (lf 3342673))) (node (node (node (lf 581639) (lf 1008908580441292858) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 8855446061760190873654) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453701) (lf 7453340366678639755276) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320782378) (lf 936859785516154954) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7600842271574581133446) (lf 109963242962996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 8855419050058031251528) (lf 132504104607889) (lf 132504104607889)) (node (lf 114362968211596) (lf 7453340372176197894166) (lf 114362968211596) (lf 114362968211596)) (lf 135255098540210)) (node (node (lf 10805764245) (lf 136354475212896) (lf 10805764245) (lf 10805764245)) (node (lf 2039993) (lf 828739306377019400) (lf 2039993) (lf 2039993)) (node (lf 14295916691) (lf 7231979448788838760480) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 15101075617) (lf 9371810779537410097204) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 7453376393276635529224) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 91266445148198) (lf 14967070927) (lf 14967070927)) (lf 11543863340)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 8855419039062914973748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 6124985642184786214924) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7674755355251759988778) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 1080973870792310856) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8412724206189379584058) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 7453250299084138692628) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 891817186803892286) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027071633) (lf 105565599039546) (lf 14027071633) (lf 14027071633)) (node (lf 29140413874196) (lf 9371972922318135263308) (lf 29140413874196) (lf 29140413874196)) (node (lf 16040714439) (lf 1071939182068957206) (lf 16040714439) (lf 16040714439)) (lf 2040054)) (node (node (lf 10404369013426501148682) (lf 9371765739143089799212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105565599989932) (lf 693629115311538184) (lf 105565599989932) (lf 105565599989932)) (node (lf 14967005335) (lf 7453250307880231714852) (lf 14967005335) (lf 14967005335)) (lf 3260711))) (node (node (node (lf 1597587) (lf 954862086109429812) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 7379535399074901999670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182403) (lf 6272586616372495335436) (lf 125908377182403) (lf 125908377182403)) (node (lf 57181383196708) (lf 7305766433879904206896) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 774698310208405636) (lf 1026943869403299936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 9150503900445091135552) (lf 11879702695) (lf 11879702695)) (node (lf 129206509478091) (lf 909808495569223700) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 936856480538820676) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531454995955236886) (lf 9150666041026793046100) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 123709085573325) (lf 8191210137324945391642) (lf 123709085573325) (lf 123709085573325)) (lf 1148553160883421374)) (node (node (lf 6375596059) (lf 8412670155297269645356) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 747672311913824264) (lf 140200686117051) (lf 140200686117051)) (node (lf 1549291054346960968) (lf 891802892078989348) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 101166882259080) (lf 7822338321638029361206) (lf 101166882259080) (lf 101166882259080)) (node (lf 1630279) (lf 765688908372852748) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 891817192172601406) (lf 8121098345) (lf 8121098345))) (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 9150666030031676768320) (lf 12953460911) (lf 12953460911)) (node (lf 43985633099844) (lf 7453232285785140805654) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 999910174259609674) (lf 974931) (lf 974931))) (node (node (lf 1252030384766599174) (lf 125358553464916) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653868811560468630) (lf 9372063005305799114848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265082710607389065360) (lf 738678305724858400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244301)) (node (node (lf 53330676293663) (lf 8855256909476329340980) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588751483038) (lf 936849886690279432) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701915) (lf 7453367402570055188518) (lf 69825498701915) (lf 69825498701915)) (lf 3244383))) (node (node (node (lf 1630343) (lf 900825487919087680) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 9150611981338590085174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 7453376395475658784780) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 1071967774337515594) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 125356405981236) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150593976835685220424) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 7453367393773962166294) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 12416458903) (lf 136354743648356) (lf 12416458903) (lf 12416458903)) (node (lf 34088820293674) (lf 630578721601978376) (lf 34088820293674) (lf 34088820293674)) (node (lf 14698569923) (lf 8191210140623480274976) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 2617548835) (lf 8265042163909842763828) (lf 2617548835) (lf 2617548835)) (node (lf 12953526433) (lf 8781541966586139164680) (lf 12953526433) (lf 12953526433)) (node (lf 140202699612319) (lf 792726998811541546) (lf 140202699612319) (lf 140202699612319)) (lf 12482723847)))) (node (node (node (node (lf 1138821) (lf 819749699241558060) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128323) (lf 7010429357724455305228) (lf 46734412128323) (lf 46734412128323)) (node (lf 811075) (lf 8781559999676346351658) (lf 811075) (lf 811075))) (node (node (lf 1155211) (lf 1144024265844047944) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9371954898024021098554) (lf 1433647) (lf 1433647)) (node (lf 114362699792580) (lf 909828289731313684) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507192090831) (lf 909831585313407038) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 12416622757) (lf 9371927890719907987540) (lf 12416622757) (lf 12416622757)) (node (lf 53331750412361) (lf 738675007189975066) (lf 53331750412361) (lf 53331750412361)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 9150422824656682041388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956091) (lf 7453205256490795139080) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577716375) (lf 7453277329477995986980) (lf 16577716375) (lf 16577716375)) (lf 3244331))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8412553067204515938358) (lf 12416589991) (lf 12416589991)) (node (lf 125908377215173) (lf 7305631306099873546252) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909249589412) (lf 882802289893998640) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 1117015861950873696) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 8634031095177303195712) (lf 12819226795) (lf 12819226795)) (node (lf 129207314800843) (lf 1071938082557329428) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 909835983359918150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243039678052057092) (lf 123158724870216) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 9371972930014716657754) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353743) (lf 891797394520850458) (lf 132506252353743) (lf 132506252353743)) (lf 3252619)) (node (node (lf 10805829787) (lf 9150566939844758159404) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 7453250292487068925960) (lf 140200686117039) (lf 140200686117039)) (node (lf 51683154083866) (lf 936838888352776228) (lf 51683154083866) (lf 51683154083866)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 1080963975187660854) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 8412670160794827784246) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302181955) (lf 792710506137124876) (lf 5302181955) (lf 5302181955)) (node (lf 62129454227529) (lf 1071961177267748926) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433739) (lf 123156845821996) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 8265060189303468556360) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 765694407004733462) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1071971067906162768) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 139652204838996) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 9372026978707803340900) (lf 12953526455) (lf 12953526455)) (node (lf 8855446076609772716176) (lf 765699903489130528) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3244303)) (node (node (lf 1297089473536073758) (lf 7379535397975390371892) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 35738356162593) (lf 7305766411889671651336) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 891803992664358950) (lf 15101321435) (lf 15101321435)) (lf 3162479))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 936825694213242892) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 12348883032) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957257) (lf 139650057355316) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 9150611991234194735176) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 891795195497594902) (lf 7449731147) (lf 7449731147)) (lf 17114800375)) (node (node (lf 12416360585) (lf 139653681234026) (lf 12416360585) (lf 12416360585)) (node (lf 12819325083) (lf 666607517547266056) (lf 12819325083) (lf 12819325083)) (node (lf 48933972254741) (lf 7453376406470775062560) (lf 48933972254741) (lf 48933972254741)) (lf 3277083)) (node (node (lf 11476967587) (lf 9150485879449511854132) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 909801898499457032) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 101166479114282) (lf 1843297) (lf 1843297)) (lf 13422911560)))) (node (node (node (node (lf 1138823) (lf 954857688331354156) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 7674512144379207122956) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 1071950177185234986) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 9150666026733141884986) (lf 7449485359) (lf 7449485359)) (node (lf 114362699792520) (lf 855765300040679444) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203773485263) (lf 936853183077679166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 9150593983432754987092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62127843418185) (lf 7453277323980437848090) (lf 62127843418185) (lf 62127843418185)) (lf 69826907979838)) (node (node (lf 8043618172539877081226) (lf 9150449846254446313516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956063) (lf 7453223270889304653832) (lf 69823350956063) (lf 69823350956063)) (node (lf 135254830104726) (lf 909828290805055524) (lf 135254830104726) (lf 135254830104726)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 1116991672695062580) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8265006136212335362102) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 7010501415318493364236) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944103) (lf 7674755358550294872112) (lf 7449944103) (lf 7449944103))) (node (node (lf 253963) (lf 1080989264223535204) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 8634058124478226456714) (lf 693636811892932630) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129386946608) (lf 8781587036667273412678) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 12147925125) (lf 136352864600136) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841255) (lf 8634103170363527299168) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 909811794104107034) (lf 132506252353741) (lf 132506252353741)) (lf 3178761)) (node (node (lf 10671579287) (lf 9371954890327439704108) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866551) (lf 7305703361494888349704) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 765703202024013862) (lf 122610245001371) (lf 122610245001371)) (lf 3178833))) (node (node (node (lf 1105927) (lf 864793392096739386) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9371900852629469298742) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893181639) (lf 101164465717260) (lf 13893181639) (lf 13893181639)) (node (lf 61030076604459) (lf 909835988728627270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 136350985551916) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8634031099575349706824) (lf 132503030833297) (lf 132503030833297)) (node (lf 114362968260804) (lf 909828289865531414) (lf 114362968260804) (lf 114362968260804)) (lf 2023603)) (node (node (lf 1499287) (lf 136354072559706) (lf 1499287) (lf 1499287)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 6107586627) (lf 792721501253402656) (lf 6107586627) (lf 6107586627)) (lf 3195157)) (node (node (lf 15100813471) (lf 7379562419573154644020) (lf 15100813471) (lf 15100813471)) (node (lf 4362469408) (lf 7305793433487435923464) (lf 4362469408) (lf 4362469408)) (node (lf 17114603743) (lf 909818391173873702) (lf 17114603743) (lf 17114603743)) (lf 3252619))) (node (node (node (lf 1122437) (lf 1116998270033264704) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 8855301948771138011194) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 675621313871790100) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211051) (lf 7453367415764194721854) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 9371999941716876279880) (lf 12282388627) (lf 12282388627)) (node (lf 14027448523) (lf 7674755344256643710998) (lf 14027448523) (lf 14027448523)) (lf 17114783927)) (node (node (lf 101165808402580) (lf 7379508371979579588652) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015911211163) (lf 7305586267904576503816) (lf 105015911211163) (lf 105015911211163)) (node (lf 48384216432660) (lf 7674755349754201849888) (lf 48384216432660) (lf 48384216432660)) (lf 3244321)) (node (node (lf 12013854883) (lf 9371864822732938641460) (lf 12013854883) (lf 12013854883)) (node (lf 3615931174303144902723) (lf 8781587002582412951560) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 53332287299617) (lf 855777393594843178) (lf 53332287299617) (lf 53332287299617)) (lf 14630871130))))) (node (node (node (node (node (lf 548869) (lf 15301959780) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9150539922645040398388) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 7453376411968333201450) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 13490069641) (lf 1008916277022687304) (lf 13490069641) (lf 13490069641)) (node (lf 11611234469) (lf 9150539925943575281722) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 7453223277486374420500) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574799) (lf 7453376422963449479230) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 131953610063926) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 9150539935839179931724) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972619) (lf 936831191771381782) (lf 14966972619) (lf 14966972619)) (lf 8121139304)) (node (node (lf 32437673615379) (lf 7084369473998944649260) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581237) (lf 828747002958528520) (lf 1581237) (lf 1581237)) (node (lf 117112082825364) (lf 87967910264864) (lf 117112082825364) (lf 117112082825364)) (lf 3162407))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 9372026952319524274228) (lf 11745419427) (lf 11745419427)) (node (lf 125907571876035) (lf 7305586270103599759372) (lf 125907571876035) (lf 125907571876035)) (node (lf 57181383442500) (lf 999900284157935664) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 9887797121270329483274) (lf 1117009264881107028) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449468967) (lf 8633977051981774651456) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 7674755343157132083220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762365821102) (lf 7674737355146901635140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (node (lf 279253416822489110) (lf 9371972926716181774420) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 101553901350691461298454544) (lf 7231979445490303877146) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204243271870)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 7305658325498614562824) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526963769429) (lf 855774096133701668) (lf 66526963769429) (lf 66526963769429)) (lf 3211583))) (node (node (node (lf 4630814725) (lf 900819990360948790) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 8265042165009354391606) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670170696942895236) (lf 747674509863337996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161893) (lf 999895880608448560) (lf 7584161893) (lf 7584161893))) (node (node (lf 81605370723245044590002182) (lf 1117024658312331376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 9150611986836148224064) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388921869) (lf 7453223278585886048278) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 1071965570348154950) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1237015) (lf 136353133035596) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9371999954911015813216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178546321) (lf 1071941381092212762) (lf 132505178546321) (lf 132505178546321)) (lf 3326217)) (node (node (lf 14966841503) (lf 7084369478396991160372) (lf 14966841503) (lf 14966841503)) (node (lf 7084410014100092207262) (lf 882806691161735176) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999919527894007962) (lf 101166210678822) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178841))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 9150593966940080570422) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166964805) (lf 855760900920426508) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 111063023157322) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 8412724213885960978504) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1695823) (lf 855766398478565398) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 10134659209) (lf 139653010145376) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 7305541231908302716936) (lf 1531963) (lf 1531963)) (node (lf 1794259) (lf 7453340377673756033056) (lf 1794259) (lf 1794259)) (lf 3227927)) (node (node (lf 123708011454609) (lf 7527172400960118521908) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 7674737322161552801800) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587355) (lf 1071947978161979430) (lf 17114587355) (lf 17114587355)) (lf 12080701492)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 9150566944242804670516) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (node (lf 827491) (lf 909820589123387434) (lf 827491) (lf 827491))) (node (node (lf 221195) (lf 1117002667811340360) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 8634085135074296856634) (lf 11879686285) (lf 11879686285)) (node (lf 110514274869385) (lf 765693306419363860) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 8781541996272953114686) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (node (lf 3557064724) (lf 9150639015030982262860) (lf 3557064724) (lf 3557064724)) (node (lf 16040845519) (lf 7453205266386399789082) (lf 16040845519) (lf 16040845519)) (lf 16712122552)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 693629116385280008) (lf 1564735) (lf 1564735)) (node (lf 14161600663) (lf 765702102512386084) (lf 14161600663) (lf 14161600663)) (lf 3309863))) (node (node (node (lf 1597603) (lf 954862086377865268) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 7822257256844736544822) (lf 11879637157) (lf 11879637157)) (node (lf 117111747322053) (lf 7453178237092054122508) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 7453340386469849055280) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918813498284261508) (lf 1026943869671735392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 8043735284817523802176) (lf 12819243183) (lf 12819243183)) (node (lf 120410282221763) (lf 8781559987581718446100) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 936856481612562500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 531458844581478422) (lf 9372026969911710318676) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 132505178595533) (lf 7453367395972985421850) (lf 132505178595533) (lf 132505178595533)) (lf 3162371)) (node (node (lf 4228112407) (lf 8634031084182186917932) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 6494019600652427411464) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794139) (lf 909817290588504100) (lf 1794139) (lf 1794139)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 1008906381418037302) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150503894947532996662) (lf 1400875) (lf 1400875)) (node (lf 43435608825923) (lf 765688909446594572) (lf 43435608825923) (lf 43435608825923)) (node (lf 7584161865) (lf 909831590682116158) (lf 7584161865) (lf 7584161865))) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 9372062987713613070400) (lf 16174686383) (lf 16174686383)) (node (lf 43985633099788) (lf 747680007421476886) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 111057654448202) (lf 974899) (lf 974899))) (node (node (lf 1252030385236402182) (lf 128657088397396) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12416639157) (lf 9150639028225121796196) (lf 12416639157) (lf 12416639157)) (node (lf 8855378520966094717072) (lf 7305658338692754096160) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293453)) (node (node (lf 53330676293649) (lf 9150404814656219037748) (lf 53330676293649) (lf 53330676293649)) (node (lf 9371810785588483047582) (lf 101164197281800) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701903) (lf 7453376409769309945894) (lf 69825498701903) (lf 69825498701903)) (lf 3277151))) (node (node (node (lf 1122313) (lf 918839886428602432) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 9371972910223507357750) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874311) (lf 891789697939456012) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 114361558040656) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 128654940913716) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 9371954905720602493000) (lf 3959873587) (lf 3959873587)) (node (lf 7449747535) (lf 882787996242837526) (lf 7449747535) (lf 7449747535)) (lf 1040503)) (node (node (lf 12416376969) (lf 139653278580836) (lf 12416376969) (lf 12416376969)) (node (lf 34088820293658) (lf 6124985639985762959368) (lf 34088820293658) (lf 34088820293658)) (node (lf 14698569875) (lf 7305793446681575456800) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 2885984291) (lf 8412616116499787612212) (lf 2885984291) (lf 2885984291)) (node (lf 12953460897) (lf 7674755336560062316552) (lf 12953460897) (lf 12953460897)) (node (lf 17114587343) (lf 792726999885283370) (lf 17114587343) (lf 17114587343)) (lf 12483387450)))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 9371954894725486215220) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021443) (lf 7231790286609372577804) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 936842186887659562) (lf 15772459235) (lf 15772459235))) (node (node (lf 1269899) (lf 954875280517398604) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 9150611983537613340730) (lf 3288719403) (lf 3288719403)) (node (lf 936859236700815496) (lf 101165002588180) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090799) (lf 8781560010671462629438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 8412724220483030745172) (lf 12416622741) (lf 12416622741)) (node (lf 62127843434569) (lf 7453232287984164061210) (lf 62127843434569) (lf 62127843434569)) (lf 69826438225983)) (node (node (lf 981871590588432522) (lf 9371783753541599313964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 720650713075810312) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577519767) (lf 792723700276658212) (lf 16577519767) (lf 16577519767)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 1026919680415924276) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 8855274924974350483510) (lf 11879637129) (lf 11879637129)) (node (lf 117111478853765) (lf 7453205258689818394636) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909249589412) (lf 7453376415266868084784) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 1117015860944044043) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8855392024062220468288) (lf 16040452267) (lf 16040452267)) (node (lf 129207314768067) (lf 7010456384819777716246) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129789796432) (lf 8781560015069509140550) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 12147925139) (lf 125357748158536) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 9150639022727563657306) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556937) (lf 7674755346455666966554) (lf 123709085556937) (lf 123709085556937)) (lf 3260675)) (node (node (lf 10805829783) (lf 9371927868729675431980) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 765686709349597192) (lf 140200686117023) (lf 140200686117023)) (node (lf 50033282596890) (lf 999889283538681892) (lf 50033282596890) (lf 50033282596890)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 1116992772206690358) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 8634031089679745056822) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027628456416746422278) (lf 792710507210866700) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 909834889216999492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695883) (lf 125355869110316) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 9150503904843137646664) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082829) (lf 7453277321781414592534) (lf 114912724082829) (lf 114912724082829)) (node (lf 64877763379250) (lf 122052770775128) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1237139) (lf 125358956118106) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 9372063007504822370404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728595) (lf 828759099197227040) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 10625756967207516225552) (lf 7822257255745224917044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362584112) (lf 7453340364479616499720) (lf 4362584112) (lf 4362584112)) (node (lf 123710025195727) (lf 7674755353052736733222) (lf 123710025195727) (lf 123710025195727)) (lf 3244399))) (node (node (node (lf 1188989884648439812) (lf 1008911878707740736) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 7822284280641524072506) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 999876089399148556) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 122058139566174) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9371972920119112007752) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 8191246163922941165590) (lf 6375989319) (lf 6375989319)) (lf 2040055)) (node (node (lf 12416458889) (lf 136355548954736) (lf 12416458889) (lf 12416458889)) (node (lf 12550824107) (lf 666607518621007880) (lf 12550824107) (lf 12550824107)) (node (lf 48384216547396) (lf 7674737335355692335136) (lf 48384216547396) (lf 48384216547396)) (lf 3293467)) (node (node (lf 12013838499) (lf 9371846808334429126708) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 8781559980984648679432) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1071957877793341482) (lf 53332690018385) (lf 53332690018385)) (lf 13691347020)))) (node (node (node (node (lf 1204359) (lf 1008900883859898412) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 9371972909123995729972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 666609716570521612) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 855785096081817648) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217707533) (lf 1008922874092453972) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154468903) (lf 9372062984415078187066) (lf 3154468903) (lf 3154468903)) (node (lf 114362699776136) (lf 7453367392674450538516) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203773485231) (lf 999903577189843006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9371954912317672259668) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 792718202718519322) (lf 62128917192781) (lf 62128917192781)) (lf 140204310388959)) (node (node (lf 1302559) (lf 9371810775139363586092) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 738665111585325064) (lf 34638576148511) (lf 34638576148511)) (node (lf 135254024700054) (lf 101166076461092) (lf 135254024700054) (lf 135254024700054)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 8412580088802280210486) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 7453223273088327909388) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047012391) (lf 909823887658270768) (lf 7047012391) (lf 7047012391))) (node (node (lf 647179) (lf 1117018061242564708) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 8634058123378647646346) (lf 8191048005539336503318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507191877809) (lf 999907975236354118) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 139651399532616) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 8855464099248444571744) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 8781559990880253329434) (lf 123709085556881) (lf 123709085556881)) (lf 3211529)) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 7453277314084833198088) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489244874) (lf 7453277330577507614758) (lf 122060489244874) (lf 122060489244874)) (lf 3211601))) (node (node (node (lf 73735) (lf 864793392365174842) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 9150566945342316298294) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893165251) (lf 101164465848332) (lf 13893165251) (lf 13893165251)) (node (lf 58830516477995) (lf 936857586492899398) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 8855392028460266979400) (lf 12953460881) (lf 12953460881)) (node (lf 936861435992506508) (lf 101165136805910) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795)) (node (node (lf 10671546515) (lf 125359358771296) (lf 10671546515) (lf 10671546515)) (node (lf 1581241) (lf 5460866824533992112136) (lf 1581241) (lf 1581241)) (node (lf 1745107) (lf 891813892027105312) (lf 1745107) (lf 1745107)) (lf 3227925)) (node (node (lf 123708011454623) (lf 8412580087702768582708) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575609) (lf 7674728314962298044424) (lf 12953575609) (lf 12953575609)) (node (lf 15101321375) (lf 8781559997477323096102) (lf 15101321375) (lf 15101321375)) (lf 3187075))) (node (node (node (lf 13490004101) (lf 918844284475113544) (lf 13490004101) (lf 13490004101)) (node (lf 26391299309604) (lf 9150449853951027707962) (lf 26391299309604) (lf 26391299309604)) (node (lf 57730333745221) (lf 7453178241490100633620) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 7674728344649111994430) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 119858981978166) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150666034429723279432) (lf 12550824099) (lf 12550824099)) (node (lf 14027448519) (lf 909809594007109654) (lf 14027448519) (lf 14027448519)) (lf 2023607)) (node (node (lf 101165137297544) (lf 8855247897879028072492) (lf 101165137297544) (lf 101165137297544)) (node (lf 855786745484361882) (lf 7453160220494521352200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112149942421) (lf 909815091565248544) (lf 117112149942421) (lf 117112149942421)) (lf 3277089)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 999873890375893000) (lf 13356277955) (lf 13356277955)) (node (lf 53332622901328) (lf 855777394668585002) (lf 53332622901328) (lf 53332622901328)) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p30712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda40f8906d84c21e543ee878b1ecd113e15281ab20da334203acdcb1c5e34a46fd8bd719ca31940318299011e07c407981a9023200d413c825d0f2a1e4c3cc87dd0fc21f4439987410ea61e743a7801100ea031c16280a50826113c743c5171cfa3a1c77c8e909fab345c68e8c2f1a32018c152808d04f23f52837c77504c141b65da80f31ee541ae2f990698ace17127f2c6930e551dd67f28774a0cf023c03182a50646335c5bf8cd1185203cc1b481f1006a09843ca87dd0e8201c280acfa10f571f443d547a9854a018c0d590151ece1e2c3ee87a8a0cb3714831c32319b941863ef876e9e4f3d9c12b8f26a0bf0234076827d007e028282ec7dd0fc21e143ce905b841a191c1625059822a052282bc11f006141560db80e4a0a700bc224505182aa04b27e1cfc304c13bbe04c8eee8f1f031c359878e8eaf1d5c063500180c64002827c10f09fe0392826c10f209714040724fa59f4a0292824c1ed0449411e16680e4a08b0b3c07250438a861b22820c3231ecd40fe3d9873ca07b1cf403c503b9fce076281cc29f1ecd40de08790348f771f843dd503581320aac07244bd813612f216ec2dd01c9130604d84c0a06701ac15680e4a06314f4364502f80f23eec0ec502d86463dca815c261001e0622814c0350149409e7dc8794a04b0cfc12550238f7a14927edc05f007207bc7ed82608eb71d6c06347678f2a1f743b3901ea043031c3a887df0e7a01d280fc05f0295403e06680d3201d40761c881d0a03717ec78050199f721f0280bc27705853d963a880c68f1f3d9416341518f1e1f443b58150a017017c805501586d20e8a7bacf750f29404e7dc879ea0231cf43ef87630295403e26d80aea01b017c03c500b807201c2804c0f105323dca803c05f0076120c039500587aa0b1a801c5fb0a4d3dce02f8fa10fa21e3c112800f000a3dca7d0c05f0e8a1dac7d05001823206a40488369064606247f68fff9f321dca7c0c011018e3e043984ffd8fa21e627fdc1c306893fe615886aa8f5f1f743d747b98f5a1ee27fbc7ab0fa21dda7d2cfa5018d3fd63a980c69f070da40638f8303113c0606385271e021d427f9cfbb03a13fc602f80e9014201cc7f7cfb90e993fb608c814884b70da412d4feb855e0f327f4c09104b53f9e7cc877c9fcb1f643cb4fe381423f863cc87d10e9d3f7e04a8101051a3eb27eec1e50c153f6e3cc80110fa21ce27eccf990f291d663ac80c69faf0bb41854f258f223c941614fd583e23eae7d58f669fa706fc1e84fd18c921c1a7e7c0ff1f293f36176836e9f97140c0724fc981fa3e8a7b0c0cd01a63d827e3c2ed06113f1612e8fc3818e3e043c94fc18fbe1e427dfc3d3058d3ef63ee878a9f771df47dcc7dd0e813ec60318fb08f4701843d14fb781c20f427dac35907911cd639a876702a13ece3c98f9f05893ec601b80708e971f843a54faf82063eb602980ac9f5709743c48fa98fc21e4a7d3c1a1018e028c7d2c7510fbe1d227d1c095009202b23aac755018d1ed63ee87b49f4301c400181489f3f1f843ce4f9d81363e6e27e80e49f2f3e5c06347a38f46031a7ccc7dd0ecd3e5e3b387dd0ea91e8e3ab8f1f02911cee39d87a29f2b02547b04f938fbe1d8a7bcc0611ef13e46030803901e23d8e03880c71ec61cf27c7c7d90ee93c9e79382c29edf3dbc3c34f8d835205227c5c2b906913e263ef87869f0f1f843b847b38fbe1eca7c2c0c70eaa1cd43da84569f071dc47c0c7e10ea53dfe1f483cc9efb1de40e94f7b83a2031c7b187788333025c0cc4f7982323dde06387551eeb1cd43b3814a8ed31da43ec878c9ee705240388f718ec63dbe3ef873c8ebb1f843ae4f6981323da278bc09b1e2d3db639d878e9ed718443304f69856a09ba7b3c1f104493d963cd8f638fbe1d427b0c05101593d7e377871a833b025c0ce4f5d8dd21c1a1e5c50b0c050f261e580df07913d6e36485030d553d6637f835502ba0bec1a3442f885e16027abc1fd03fe1b927aac08303013d4e0ae83489ea31bac32887049e9f1ba438e4f4d821a07a27a5c6f90e193d2678c80309e8f1bc438e4f45828e05ea7a1c12f06153d0628886c09e7f022424e4f3d9e721b9279dc2e505a2039279cc02b005a188279bc203056e09b279ac2b504d53cce159826c8aab10ec26e454b8a9603442aa4f318de20e641944f2f802e00b42214f2d83ea0a1c1354eff880e3bfa795c09b0a0a101c2604f299e522fe42378be89e533c8c5fd847317cd3c9e3c38f258fbe1e6a791c48508da2faa78ecf1d0b3d118603684609e431edc78fc7d90ed13c760dd86fb0be53c6e06b80dd00613c660fb81f90dc9166e2cd806d0a0a118278bc50709813c5637b870c9e271b0436482b11e23143c0724f0f8db21b7c2ce47cb8fbe1f2a786c0cb1e1703640f44f09933a0e1453f4f0781be07a2782c3ef1e07042c1734f018fbe1ef277fc09b0a0a12e22d0c5a10db6166a77ec2190c713bee77c859a9de7026c2008ef29df313fc036848d07fe118277bc1bb0c0214042f94ef580ce13fc24884609de7135427e84b89de3128c2d94eef856e09ba776c1fb04d5199625186648b6f128c2db45458a6215140724eeb8256065a774c6ed0e113b9e2b1856500613b963848ee38d9e0c22770c2c10d793b7e177839106d93b760fd82b304592c2628e85211611) (ReplayFast.packedGroup 6 0x1eb43d847c98fa21f6a3d2c7d90f9d1e0e3ec87c88eff1f643bf42f18fc20bc2398c7e10e611ce63f0878285e31e9417840118e72004239bc73700211cce39980108e631cc4008472f8e5e0042038c0f100be01c2775c05f034203cc01b80709dbb018c81c4e2f823201847c64519834214623d4c055201d1c4637b87108f4f026479b479981323cca3c9c0991e691e4604c8f2c8973026c25c40b1812a02c225dc09b097512fe04d84be845b01ac1164273813209ca135c09904d509b604c826c84df0264137478781323bb2138c09904e102be04a80ae815b025405640b3812a02ca3bbc0971dd5065e04b8196832b025c0ca419b812e066a39ac06b1db9031e15e8fca80eb01d40638dcb1c5e1cd46b38d291bf61ddc5eb8325193205a4727476f9e4a0972192c0f7034207c4047829900c6045c01b8fb10e7a1f7c397876f0f0e004419285188eef05bc727473582da393a192c18b1ece18542ae836b04bf1bcc36b40c780ea1cd419287770536097c0638d17185e3464687808d04f207c481e40c783561e4403180c7176a312c6a980f3006a0f54038cff300e11e46047829b1b762ea47f18c4484bf0e940b2829b0122097c63f8d17171630bc0f8827904ba1d063ca87dd0e82417212fc09102ca0a6c0d5836904be07c413087950fba05b4836425f812231146458279022e097a192c075064a1dde68e8dbf1bd6023c0d58369054a07c413087990fa21ddc710851902d2324228cc08f022e0622192c73500ea0c9468c8dbb176a06ac1d28d5307aa146464681691be11d4e2fe8487205d1d4630e80308b9f136c2a7451981e63fcc7d843a582da37c2192c73500ea41243a880c71716343c28c8c7f02d23482063c1f100c6024414d81ab06d241c413087930fc21d4c3bd879d0f4e173c0b48e671ac22f2c07883d503b240143d480c7074a17e419286850e31173e1b481ab00c6024414d8b73190603cc1ea81d9200a031c3d483a5064a1a142e787188ea30a6c5d48d171aa203cc0d5836907aa41ba28cc3d5034a03cc0f8806301220a6c04a8fb10e7a1d043ef87dd0ea21e443be879f018e09740ec900504ea09dc28c8d131f5e34da838c29b03e2045c6ed506f8ee20742824c09105361cd403a904903e205b40b2906d0fba1e5413083691a4141b63a08bcb192a41760798fb0a09301d40b68dc4a08303fc7d1c095052202b239ac0750e6a05bc710473580ea1cd47d1816f1be1405e3ca905d0f253e8e14d809103e205ac7d19017185e343c13c903d84ba1e4c3f0879d1f3d405e0f8829b02de316c0768279202d40ae11f8c3ea02f02441b482610f321f443a78ddb000602827cfc29b1f3d3e8e7d1816f1a413e8e0f8809105360da47d18260a023059c64a4fab8b9639a27d1c0fd1f4609d40b787930fc21e7414d8d611f3f03dc1ea82c29bb702440d5836920de062239acdbb1a2e05ac6a883d501ee0da414d87351b891e2e2fd8dda8ee302443bf877b0fb21f843cb877120551cd6048823f1b1207bc13b8f2504c105467cf879280eb01d40a88dcb1c5e37ec6728e4f1a5204640d4808f0e6a09dc11f8da28e6b07c414c80630e69113e6d1823f1c9d05460a88d1d1b7e37ac66b808f03560da408c8063054a07c4191907082a30a6c227878b02a20a6c04881f11f5632ec614836904c21e543c987dd0fc21e143ce8cdd04f203b40f8823f198e00fc162820d0c8e340a7d5c32303e20244031829b202230bc13c8faaa0230c8c0f8809100c60a6c1b4906c8f170a6c6dd8d17199a311404881ab06d2046413c825f84be1e643e887770311113e14d844f0f16054668c8cd103560c8c6f8811900c60544031823f209236323c5c29b202232ec19181f10122018c7b3878b0fba1e5412e82771a2608fc690501183e20244031829b06d209843ca87930fba1f843c5879d202203dc8208cdd02ee330a808c06305363d9c832832302ee08fc6618cc707aa405a7f6c1ab00c60c8c7f6444f889e345a7eac1191f5b01847ba444f999a046403081ab1b760da407e829b1f5901e611f8d8880eb01d42278dcb1c5e34a46fd8bd719ca04640d480f303e2023c14c806300f11d8e08c81a90e7a1f7c3b1901e9d0f04643b3c1a901e6018c8088fb080f31d9c12e87950f261f743f087410ea61e740388079018e0b1401d84531d0d1d9e0798063012a09d413b8da300a602b40818e9102963a4c3b184870fbe40f239acf7504b9113e03a844f1b7e36ec5d48d17199a0da40d581191faa35443b380f300be024414d82610e6a00140818dd700e237743a086b50fba1e7c8024fd580be0a6c07f8fad9eea1cd6048809504c2097c0f782751f5a3622343c05f00e1113e03a809500c60a942279065064632ec66b8b7f19a2023c0d580f306d207c413087950f261f743f087410ea61e743d380c709ce1cd466183d5200a0e9416186ad0d0e1c5413a82771a0a331c3548053019e02b239ac0f302e63ec463d444f854a113c5c58d1d197603cc0d78f7280eb01d439a8fd51b7e36ec5d48d17188a0a6c0488fe386d203cc01a82791fc6097a833c17319153f56191906719751cd603a8fd500ea023c0d5844f1b7e36ec5d48ccd188a0a6c1b4805f023209e439a825e889f06ac0478063054a113c6f58cd706d207c408c907184c21cd639a8794889f0a94031808f089e)) (q (ReplayFast.packedGroup 6 0x1f447fe877904c2173c0ec50a189da13bc5f98bf70e4642461af83cea0730f441c083ce802301d403c8417002206840ba816916fe046402890851f6307c414b90388f0309dc7d94011834207c414b801101fa040c5b98bef022e42843c0401181ee06840f88063052e02447d88b73203e045c3ba801106ce2e7402990ab212142b62e58fff82963ffc0c550ab83421e543cb8fa91f323e3c3bf8ff50316074c0e885cb07a62fcc1e4872317ee13e40a58be50b262dfa7d8c09503e20a5c024816f1f62424612e908584ea02b27d8c0f70342018c14b80910f2a1e5c7d48f991f1e1dfc7fa84e71f62045c0e9818b0b96004484281c7047e36c2842c06701ca0af40a58d050c7a340a7d8d08518f532ae2738ca709da13bc6558caf038e3ec23c0c0cd019e03dc0d08063052e024480f83c707a20f4c0e887790f021f44359907b89da2fdc3918bf2a03f0c7c19b907516fd1e0606680cf052e1e043bc8fbf8e763efc84b4e87a0f60f1a20bc07903e2024403a838f082e03cc8488e87203d42a60b98c5aa14f1a1c01a8c5aa12f07c47c48fc1209f0894130831f06ce0f1a743d091082e03cc03c81f1052e3a1c0b98c5b04f200d4827502781e607c414b825d1f661e5432790709d0f424420b8079204e05b484a827918363a1c614509583e20a5c12e87951f72425a813c1f1052e316c64a827920ba409c12e5091a12a105c03c90911ac2424c6a5805301e60a5c0b48cc3035204646bf90a304ea42a408190a71af942a60b48cc3016204640d490a71afa136c6b8803b1fe1429e08c81a9090e42967f1900ca14707c481c50a186ce1dd60c4877504c1424684a8417212601e40f882972122320a84ac417212a01e284fcf19043d42767dc8072a137143484cc3ff08c142567c89094a12f03cc82e900d193e32a42438475194e3be46505095a1263674849817302da321c7438cc6993f03cc82e86870076327a849c0f3052e09dc82c474183e20a5c3a08277190e424608b905d006e1cf439f8fc10eba0984847cfc702651d0607981f1052e416412e8741190d423639183cca0ff0f241e386fb20f70af439250799d9e18fc7594417882e03b483c8c3716d203b40bb8c5aa0f3105c05b807920f22e5483d81f1052e09dc12e87951ac23e640ba816f190641fc6615079a0f23e44123508b8d222fda83ccf9120f1422637d8724a0ff045c0a5507982ee091220bc07903e2024403a838f082e41e480fcc3704f2407a83cc1f1052e41fc5b4827904ba1e547fe8f990e9e41e40b28b7f210f06a4842c119029541e65b4907916e541fe1c7907f047e316c13c81f10122407a841c2bd21031434072507f871e07c41ec809120521dbc13c8c3ea0f300f40504417882e41e45ca81751ac141e60b881731795105e03c841720f22e5283ec5390d913ece14b8fb304b941e664190791f9141ee6a5823f1ac100460f8829704ee004412e507983e20a5c13a829104ba352c02190171b053dd604883d30f3a1dba20bc079082e2f2c5b980ff20f209d413b8f75173941e608b81f1052e09743ca8f9902da2dfc83bc1a902951d7e39182bd079d00460f882970f2a1e143af8ffd00c6024402190170021105e3ce8416a0eb3b743b48e2e9f630af4072479d84ea3f2220bc07500f207c414b825d1f521e74162817700ce03fc0dc80951f6239aa008c0430022083409a8615082e189a7d8c6b50d6239940638e6c8b9f0d9c1e983c680f33ec46a880f700f22ea42e78c4504f200d4839c0a120921d322e7c5cf1b8941c67dc900ca0933ee43434dcd834200dc03845cfa092322c0b48ccd00a203dc2e782750ec61a1c806803b1b9a41bc6eb810309b602c2837c4891bb9173e02f80f703420a5c048906f000a00ec12e8dcd0f2a3ea47dc879d1fea403416284e708c6145c3568dd70206173a837c0f720db046434390678e7a3e4c3ee505983de00e4827c25d204e1a1a824c05f01ee068414b8091022e00dc343873d0e7e1d0c83087d10eba1dfc0c5813503a61564820c5cb0b6501e67d88078a07b00fc0f78fe181423f8412e40799aa237140d0816f199a046403c829704ee07bc81ccfad04b940be7cc814aa053024413b81ef0edd407e1ec876ea01f101420186e4a0131a1c7b88e2e9f6337147d88ba901e6419c0b68ff3199940161e383c9057a400e37d85dd0e493fce01b811703523fc63438fe38e7a3f6e7c9814a9f6305dc6e24faf8f0a1e527d3c10d0a993e963c68f1f02913e4602990409f1b1bfc1a64f7580a602b21a5c1171bb50d0e1a186dd06953d9e0d88f749e4f018c7934f65835a3de23a9c05f0ea51dbe14b876e9e6f02347d24f3581d63e9a799c0911fb53cb60d18f909bb70a846ed425b8122096a792c4ed20053c8e14d90049ddb02347f847e1834641623efc06d209d1f760d1901e8fb7068c80447d9811a40a23eac4871e4501de02f807680e7017c0394189811e0622112c0630449029604680a481530234054425d812209720c5c08f0315063e047818e8143023405044a78126129a22bc06508ad0636047818c829701840a5414d80c205320a7c061029d052603081488147023405140a7811a029a3e9c51f0999098604882608e671f7439947858fba1e123afc7dd0ebd1f463ef8f648e5f1f7c39747cf8fbe1f523d6c7ad0fa51f163d687c48f63) (ReplayFast.packedGroup 6 0x39aa3a0ce6702320c9402881a101ee3ec413a80b10ec61a1c806803b090e395c26d8e64864b0c9464a46859da213ec766407980221a143a08045082e1e7403c468581fa0044342474182ce337203cc1a1053207c47ea825c8023004403c8dbf1a3a37ac62987b11ab606840758d95177e00d43a08c9102d234bc66b4d9598a636fc14f8d5b01d638cc11f8d949c6709ec81e47b19bd634746298177177e1d040b98c908f0b00d40748fe08e83045c01a80e903e20a7c343873d0e7e3f043ae825d04c209ec8474079802201d4022829900f203dc3a08d19185e07c413c825d0f2a3ee43d880f71a3207c414c8c2f04f2097411f8d13007e405c69e47418f0a38cc6258035034203dc1c780710d0e1cf439f90610eba1d04646816919a204643ed8edf03111d0608b87409c670a640f88e33006a340a719c325183605a463880f7185204647d58c728f0b03dc7198c4b176a08fc3c2803f1b191e1614c823f1c2636340f6827d01421d343a787850e76416a719c0f71c7a38cc71b8b6916fe00f40b48b729c7b07c407b829900c638cc71e8e3782ea0a6471b902b007a08fc6434e3d8232068404780f716d209e412e877506ce108a71bc277207a010c60d4e3383e203dc14c8d0316d240ac0f8829904ee097480b8c729a0703dc13c8fe080f3011414c801100f234646178d0f03e209e4076825d0f2a3ee40bb87b19716145e01a868680f3004420b8c4b1aa605dc5da80ed00f205b46684079806a1a1c39e8f93210d011668b80791b75004603a8045002236fc68e8deb177e1ec46ad85171c7a03c40d0808f053e07c41c78d030d0e1cf47c48fc11dba098417786f3065634be08c8ff09a07040c14f81f100c600cc01d8e3309b602c413a825d0f2a3ea47dc8ff51df240342298e368a2f03c40d080951a06335c0e18169192200dc07881a1011e0a7c6e6868707a61cf428b80cf212d340e08c8fdb0e7a40342448e428f6337ac0b98c91006e1ec2676cf1f0e6d1ec61f387b11c85327e7f180768f6303fc0dc829f012a1ec403b873d212e036c85747b1891638fa28bc0f5053e018c343873d212e1f4406d8e408023011403a80111b7634645da8517191a05a466881a90232384c0b48cd101e63f8c806848b1c1d1d9e7f1900a8a2f34641c78117006e145c6a9905d0e7a1cfc830875d0e831464099852985da0db228bcd19022e05b43b38cd088471e548558f9906430c7c71740118a2e040c72281f1052e011403a838f1efa03dc0088b8b0f6231fc028816919761f6c0d183210e8209d405884db1a5e00ec343873d1f820dbc13040118a2e040c7be8e4500ea004429484228e8303dc08181f100c60a5c048825d1f661e547d486ad1f723e647fa8687201a139c001803b08c6153c26d87dd19d914a60b48051020642140f8829704ba409c3ca90a31a05108e3a08053020607c414b838f0846409c13a80b109b6327c39e8f931f123f0411282610de60dac850832a8a2f145c722804500ea14a45c58d370ec234f2294c51701fe14a40738e45052e01d400881a11dd605a4764876101ce03340678ecf216640643a94ec99d9233f27d5c48b20ce4032775ceeb0342039c06680cf052e3eac65490958ea6121c80cc3d31fce4032775c0cd019e0a5c775905d07a63f9e84b873c9f7f00bc222476181ce0334067829709121ad4806873d1f7e1d12294c4171a1d145e72281f100c6011403a838f1efa03dc28b8b8b1a6e1ec463f805102d232ec0d18fe68a2f3df472280110a2e014402987408a2f42540b4851704ea02c426180f70ec233f46818cff21661ad42fe900d203214a23b0c0f721621d84859c489090e3b3a858c0f71d933b2c76487630916403228bc1a101ee07c4031829704ba145c3ca8cfd21473e64850c1190fb942560d080f703e2018c7d58fe7a10a145a7d5c325194d3df67228045082e2e2c687909302e6344c84a805321091ec60f8829720ba1cf47c48fc1044a09843c0c2ef06dd145e14b809104ba3ecc3ca8fa91f723fd428b900c8ec31d8c8064423864a32b2022c7811efa36fc6f58e431a3a05d4648811702ee356c0b78cd71c7e068402480fd1f5609d405884c309b638cc23f80450aea08fc09a8d950ec218943d884229f570a7c8514f7d8f0203f4033809500ea3df46dd8d1902ee354c0d080f702ea05bc6468e0f19a2045c7098fab1c22071c28080e5057a18f470a4fab8bf2074c7f3814a9efb0a5c72281f11f5605dc687817502de31fc8508cbb022a09740d18fac9c8b01e468b478181fa019c04a80750f0236fc68e8deb1c7a018c14f808f1c8205dc6ad8e3f034203e47be4e4189da39140e38e409c8b139c27780e5057a3912857c63d0c7e39148418e368f0303f4033809500ea1e046dd8d191c1a018c14c808f01f642bc0bb8d531c1e06847bec5fd0fa23df2857c4ed215e071c70850238fa2408a857c4e709de039415e8e148f033eac68b8d3703e21e02850c277047e344a3c0c0fb047e34f468986b50f013eae03780109eeb0af435446858092105c07b807903e201d47ba908501ee06840f88063052e024412e8fb30f2a1e5c7d48fbd1f1e1dfc7fa8c95044a14643428117063e0d9c73681d303160f243918faa8023105c07b81a100f207c40318297012201d400880cf019a03f40818bef203e2fc42fe90a10eb2))) (q (q (ReplayFast.packedGroup 6 0x359c05181d3098617d42898e910aa21afc74b863d1d291156830845488a70a7c04880630f2a3ea47dc8ff50d0e4034273803b006a118c2298c6b213231b22aec0110082046c211878b1c9e1e2c0a38c53053e07c4805836b8e7a3e247e08edd04c21bcc1b5832a83170a7c0f8809100c6045c01b86870e7a1d0c830872f0efe062c0e9855d1a051e2e14f81f10122018c1b482610f2a3ea47ef8fb91fea402c343900d09ce00ec23184531b5242646d54455822e1cbc0c580a3026a185422a855d082a0ff2211c29f03e21e2c672836904c21e547dc900b0d0e331c01a84228f170a7c3c58f730646393c08c876718a708ec6d144239fbe30a2146c275051a41646d1411b8082004408d842303192fde34e872497e713ec2768d3f0d7e34da211c29f03e2108c06681070216043c5ca8bef03422fcc5bf8bcb02d234045b98367022e1dd25f9c1a1055e0a7c0f8809100c604643ba836717e60f1c1e6831f1c5e3c7c3ab84ef20f52fce1f28bca8b970abc83a831f17960f941e34423853e07c42e5842317532dfc5e58b9d82d234045b9836704c21e5c7c7851902da2e52211cbcb053e108c5b48e3304762e72211c3e5023206a4157829f03e202440318ba9172a1dd41b3842304ba09d4173901f078e071c5f98f6509f613b45fb86bf17dd2ea60d482af03722e2c0dc8095055e139c072801318a5172e5d485ca9923185c31845cb8b9633346484d0183860abc1f28337078d33362e58d011999341634986749a03019c0e182af012a039468081a1035a360403ac0750a1636143208d749a03019c0e182af012a039427383e1171532466668241012a322c03382af053e07c404880631922330c69781c71a0235443aa87590eae3ef47fe87c90efe3b74130825d03a2074c18f836704ea0f4c2fd83c905ce399438a86ad0d7e1a446824d51838e340407082af09f613b46828e650d7e1aa41db828f05cd324612080951916019c157829f03e202440318d611a5e03840e38e691eca324427d84ed04ba39b473282750d7e0b9c1db86a89a5f0a7c048806301ca139c5c583d31ef5324608c8f66991706840d48cc28b9705ac2e54b8b853e07c404880630eaa1d647de8ffd209d1dc60dc83e9055e0a7c0f881a902321d263ba8367078e0c7c83a45cb83720abc0bb8cdd053e07c403181a918b6019c04880951f92039413a84e71f89046e020829f03e2024403180110236041c080810b021e2e2c5eb8b9516d209445f783690ee21dd41308c9103a6000c7d487491fea144c051411b8022046c0c6c18d1715113e03187e10ed63db476e418d8482348208dc041053e07c404880630022172c227825117522f5c5ca83691bb61dc4130811b03a61e5c7d48f8f1fea41040c64ba9853e38cc11e82411b39113e0f88d2f053e38cc227829f03e20da413087951f7a05ac12090651db9172e020829f03e202440318011175209446458bd716d22e541b49001012a1dc41308b7f03a61e5c7d480691f1e3fd40c684e70b962fcc0e2859301ca2f9415884f917ed322e0208011191607c46ed9001022e354412090109aa3090466e4ba9808207c45d48d2f97ae376c800811716fe05945b94d179c9e07c466bcddb022e3252666c24118b5322e1208e4e988b01a482a4ba980820a7c0f88011175231941b482610f2a3e647f6816b18512ea614f81f11f9209d412e87951f3205ac1208e4f1fda33723c5c1ab03523392128c1ab0342359a020c0111a2e36ec0208ba90f16311401a80e919ae0abc6458d51034233346978dbf021e375c83780731dda1cf43a1825120c21dfc0c4818d03a6046c6ad4dbf8546377c0d080e9006a1a1c39e873f0e8641843a5877f0142074c13a825105ce06240c686bf0236375c6adc5fb0b6533361f28dc49917004468b8dbb00822ea43c58c4501d200d46458d2f01821a1c39e873f20c21d2c0508251031204640b28ccc9a5f00446dd80410f1634bc6224c8b9a2e2ea407480351916045c69780c11ab61a1a697cd2f17513656307862a9b1303a428b4d5b8e7a1cfc830874b031209440504d2f81d238cc6c4823b1b89335e0208ba90f1631140748dbb1a2e335c6e5479d8c0207a23c5c011020202540208ba91a2e36ec3ce8d5101e2335c6e582af0f1600e47ef8d888f1703c40d0805f011e1a1c39e87431f723e4c3bf81d30f1642846664d1d838e0f1a3c5c0690386039427387550546377c06380750f16375a681c05f20821f4266bcc910e7a1a1c00180051bb532461b482a120c23f043d8800f04c1314e14780ac8f630da40d581888f3b37140088d1700822ea47ef8d89007205b466681a90232327c6ee848b1bb101060208dc48f0b0abc0e3904c8ec7071c03a474f83de09747d7820c8e83157c217449387ee115a20bc69501c9010612080118022010471040c7838601a40634325863e3b72053c74b0ef5010600880411be101e6807844680e300d40384075857a3c42022c6170ced01060088d21008a07c414c807504f209747fe874f0f2e1dfc076809100c6004420b81a11a06074c3ac8785014e01042fa84e70986144c72b8bcb1cca0424249854c80eb0044690801118b6105c022801100ea01e45e581a1064a1d0407b829919ba070c3b180cf0206399484a8e668ec7424c6ce80511f451d867dd81d28e831d040818e650ec2) (ReplayFast.packedGroup 6 0x31940dc83e9055e00dc84b873d00ee31cc2458c70831b07c41b482610f2a3e647f6828d02da335a05ac071023603d407880b70172010400880b506d6061c6be8d6102d208ec6618d4b023200e40c6436b816a01c408d80f1008207c405c8011030e359c1b482610f2a3e647f68cc302d235820c3c28f1f9d02d6038811b0082004405a80f501e202dc05c8187190635f46b08037022e063615783e51b06063403b8c9f0e7a330c0e19096831b025424184771ae235d43d487de830f03d405b80b9030e399403781b907d20abc04a80e703d205fc2ae852d051e02ca0c3c3e9055e06e484b873d012a08ec0c38117006e01dc0c687df06d60abc0dc87df03720fa41578359078e0d9c799907908a2122c75a418d82da06e41f482af03e21d2467e418783720abc6538c870fbe00e4650807708ea32a205ac071023603d4078804103e202d405c8063030e359c6418d7d06d2045c01b82610f2a3ee439983f500ee118c228839f1ae9061e038811b01ea02d405c80410022061c0c68c95022e00dc72781f100c60da413087951f721ccc03b83f508c611441cf8e5c831b05b405c80f5030e02d40c68117006e108c6728c53016e3a5422780551cfa120c64f444f8172039c05680af04ea136c3a786251cf9108e0f8806306d209843ca8fb91f321ccc03b8fed07ea118c2288cf1073f13fc230418d9932400463d418783e23a441b482610f2a3e647f68cfd02da399208dc011031a01c4020801102360e7c0c3842316d203ac5ca8bcb02d21dc45bf4423848205c422744158abe16020c3c39f030e2f2c0b48b7f02e62e5407c8bef02320abc1f281f1016e02e480f877506ce10521cfc1f101720e7c2118b6901d62e543b88ba888470904211844f98b603ac6b04423848205ac3b88cdc873f061c5b98bcb017202dc1cf8b9501f22fbc08b81f10eea0d9c15783e5173a2dfc227831f082b0f2438a902f017602e407387950fae097413a82e70d5a1afc845439f979606e408b816d16fe07c42e583671f5a09820c3c28f1f91046e0c3804100e202e4008839f179605a408d439f8482393c0f880b906d209843ca8fbd1dba059c83141878082345c02081f1002209045eb834b16e5046e0f88bd716fe0da47f68fd904c101c600880710236061c1cf8df087fb1a64392439f9a320e7c646816919a204640d4823b0ece36321cfc0370d0e1cf48308d191fe633440b68d011aa60d9c28c418780e237c403880410236004468c8dfb030e312c01a86870e7e1d743a581ab00c6023c152873d0fa240b4668823b1b1a07b422a81691919061e6fd81871a31062e0f6900b1ede08920c3c101012a0a940d5902d19a201a404780630476363470981ed0072402c39e873f0fa21ce4273863d0c7e385470382b101ca06dc0e28d531c2213b470686bf1df2380c312820d04ea0b9c1e98dcd1ec2323208dc07100222ed403ac2411be101c602080110236061c0388075185e00d414f81f10d0e1cf47e0841480eb01c46908101055e0a7c1f2823b1a26402c03a873d033e425a03ac2af053e02440319059201609d439e82e70fa2425c5f981c71a7501c603881ad0342067c157829f03e201d40c58c8b186e360401a86870e7a3e247e08edd04c20c7c1b383d10e46361432085931ae9062e03a818b00e2067c157829f07d2114a03ac18b00e20e7c1fe8101012a06b40d0819f055e322c6c0806900ea15721cfc1a1033e0abc14f900b0e7a425c1f48d60831701c40cf82af053e0f9484b873d2016108c80640718316144c1cf838f057e316c6b083d700e1144e0c5839f055e0a7c1f481b908a7425c39e90a6873f07c414f845304c20d9c15783e51a020e7c11d81f1053e114c12e85170122018c289873d0e861f4484b877f038e352c663855b1b61145e01c827b185241b461b4513a0161a1c01a8c3e873f34041f282af053e06e484b83c704761cf418f900b20ea331a0c5c39f053e144c39e81f11f82097413a85171ac218540c58c948c2b04047ca455d80d2070c07245178a261cf47c48edd063e0a7c0f88fc104ba09d4130836700c602443e88f930202025415783e51a020b9c1e380d91ec2145c08b818b0296330a2adc1d3023242b228bccad195618f435f8cae8a27402c80684231fbe3672211c23b1b66122c6d7439f855e0a7c1f481b91fce402c1cf83fd9f2236721cfd00b03720fa40808095055e2e2c80684e701ca01b411d836b9b5611dc6d941878236010400881871a520ff41b58423073e1cf2211c517185d0dae08d818700220dac020441584ba09ec689823b1a410ff6694836b073e1cf48058fdf1a250e7e14f81f11f123f0476e839f04c10dae694836b1a1e348414f81f107fa1cf43a18f891f821dfc76e901d04c10ff6805823b1a250dae6908d29053e40b40b68cba84a31bec2ee8728830f046c0208011030e0404085825118ca0a7c7198da30476393a128c251053e07c41b4845304c10a361a58c7a830f046c020829f03e2024403180110846051c28981ab04a20a3463280350d0e1cf439f8fc10e961d74130818702ca028c3978c990c2a04d42ad841507fa18fc74a428d8356094414f81f1051a3f3c64c803706d61a1a289c0110082046c211829f03e20244031855d08a609841b48c65006a1a1c39e873f0e861f443a5875d0efe139c22a8c9902ca)) (q (ReplayFast.packedGroup 6 0x3eee2e685b29f6719f47d8c6130cc13dde2138439006121a61ad808902fd21061cc83d886c70d8c680886b1eee21a44208faf8dda3eb632687069f5710d424d4f77804e03541168f769f4b02241264f7785c20d7c1b18841048a081c7bb8219199a208a7bbc2e106be091400a80271eed19966fa8c5f04f238a21b1c66506c53e5e37986130dad3e461c787269f070bbc1d08df0989309f462447f58a3a1ada3f5c6df0b451f9604d80970b8519963f587e50fea19927bec55f0bba1bec2ce47f5870e1fa41778fc706163e54103812f100e160c36f86328ccb1f943fa86649ecf0794400c5370c151fde04481808ccb026c04a8029002a026440087fb0cca1fdc7be8809008a3d9a7bec2ef1be20e3c1d08251102119961778f7d1012095c6f8838f0742204479987fd0ab23bc433285c90cf61caa7bec09b013201144038f951f211fd63f28e3d06be1fac7be8f83100e3e543f481411dd216ac0bf80890fe93e561048fc69f073e0c7c8c3870fd13e0e3768fd70e1204bc2d58ca90fe93df63f58e210ff53dee17086c89eef0e1c10f4f758cf61c6a7b7c5a70e113d9e27184e10a6e111a6d3c2150525364e175830a98d331a413d8da698a309ec13b8c50987b30f413c8d929ecb026c04a853d09c13d8630886289e67026c04b85d90b853c462d38c2e9dd7128c33047118136025c2b085c486c71c441b1880e9c7b38f4764c71106ca203a388c711101d3a5e3098e9584ae198a73ec09b012e393e2b385e70b8d391604d80991a09390e0f28e069c7b1fbc71e87eb0dda0bbc0a38e429c7b1fbc71e81e50c0a381c2e487eb1c9e204271ece450fde1fac645814706be39f41c78e3d100139f61778e6d8dda0caa722c7eb028e39143f74e698aa61382722c2ef025e39143f9838706161fa2721ce430fe5399604d809720d138f63fd85a71c79397601a80731fde1f6272bc2ef0615225e44c85a7112d393e1d08f4e9c8b1bb41778e4387220caa720c3951e9d38f604c80971a4637cc1b48e509c6f0e441ec4e338cf619d2716c2eb1e8538862d38ee89c2b026c04a84e09c2315642bc4e078bba1812701cf71029137ee3448f5e9be3095c1b64deb8402080c372475981220a5c3ac4ddd821e1542397c06303da1cba6edcbd70981375e04984f30fa1372e15281b30ea92d8607680f716c137162fb85d29b7f06fc1be81949b77042c6d9c1b901c936c60858dab837603926d4c2ab0506368e0fa826a9b3b35e47458e391b3a06e46a94d9d87e20f9c7164d8d8c9618b2579c64d0ca219245794d858ca618b26b8c0691ae1360e308862a9b03131c2628c169afb0b041eb4d758dde1c726b8c06d0b4133ee28687249997043407f8c1c865f33e467d863d19950c9e19386cf065d359e20584609ac319741464d5b835204640c44d53855e0f1a6a8c5591de1352e32e86909a7f026415a80e49a7b03cc3434d3b822a04646034d3187f21cc439f4d2f80c23dda696c1f11fd134a608a8773835240bc3b981889a43016c0184d1981a2033c39186a682a30a5c16181511fd1097614b81ef04ee097268bc6b3058d112e282844a9a27068c7cb814e9a1f06fc1be82b5078d340e30786289a030d843894cfd823e0652678c4310c6133a62b085808897101c23044418882006c2254ce5820602c266ec05509b2335e200844299a31b643194ccd85d60c22663c6e10c6d330e2b08582997f086418e4cbb82ba32de37f85a2995f1bfc1a34cad85c21b0a655c55f0b0932a621a8588994302240c14c998a86182a64ac2eb07320caa646c6df0c6618c402d84030885322e2af8582990f0bcc18e4c83887618da63fc6ff02ba0d1a63dc6170ce131ce25985be98db18643184c6b88221602632c6ff02ba167262dc4350c61314e30d80309897022424f4c3f8dd21c2261bc2b5079930be2bc86cd0e1130a6365862697e7186c30c803097df15842df4bd78ace170216ec5dd0c0d0b2e16582dc976b15243034ba98d3603925cec2bd0d492e561c783d896ff185c3194b738df60eb45b4c5e70e511f5e34986c08f531844333479d856a0df47e9478b812613d43e84775812a03fc072477180aa02ba3b4c36907511d9e25e84c1080213923a7c76703521d3a3b3c767196e06c46964767835e06ac0d98cbe8ea304343ce474f835a06ac67447498376043482543a385360f541d14733807603cc24180728b970a6c1ea87590f560e8a2add03f00e5145e02480ae8a270ac435f85030d4911562f284538ace16fa228c1bd024a0652227c0d11ee9029e37d87268143028405381d288471b9478c80310c32087a1fac1af064605221f4c5670baa16fa1d2c11f06d706d40ca428d84ee07bc7d9418781c6153a08dc61f0ea102e615782e6816b1774301407588161024372407181220a847c1404181220a841b48fc2802300440208071017202d403a8bb501e203d40748d531c1a312c68c811b1b1a08ec6f8411b812a046c15781b90fbe381c31f8e12823707b46fd80b7074a334205bc3231fda1da41124075802201d405ac071016e02e40208011023603c407a80e9016a343c69b8c2f051a061c63f428d812a00dc14682af07d206e43ef90971a621cf403b84771a790a36694818d197605b4690418d864604547d28edc816b01c408d80e901e202e40208011016a30dc8548c1b031a) (ReplayFast.packedGroup 6 0x36400f81af03522f545c48baf86ea06525d6c6df0b0d2e8614c8ba0975711bc85d4ba388ca2f8a5d0c29f175d1f6e19187da97333a9c2448eaa972717443d6876c970b1d6c3d685d09707095c76f420d841a2dbe2e48d7096c703cc14c88158fa234bc39e80030d0d20361f686048fab01b40338b6310290c5e18b8ea909163aaa18bc4811d7108364068b6f0faa0c5c106847108ee11d45c28ed308ea11dc0368b83215201a411d8db91b0e342c01c8b9181e21d860d187610d0d2e1618b820d08ea11c45b787d5170a39bc0b9860a970b2dbc3ea8317041a11d45c1860508ee01b403580692152361c6f28d0b1c9203c40d187db053240b418f8ea121221c8c3208eda970718040b98e7296f308241874b6388ea11dc2388ed2841b0c5c0368b710faa0c5c5b180d900da01ac034860116f2398467a8dd31af203c40d18ec1041a38e414c87db205a0c7c74583df0ebe2e0a106c06d07d608ec6d6803900da01ac6e980db01961a1c39f8739041a0b9c35f8b838c7a3b0a106c1ed04ea192c1064b79862e01b48548317091612043ea8b630c0201b40348d7b19f23aac07881a306b22e0c746909116f217647798eb4970701a40368cf9034603c403590b11ba92de6035806d1baa036c06c83df078e1d7c1b98ec71c1613d432e8b8a96c701b475f848b1d892d860d7902c862f01b403383171e522fac0368067102b3ca4600806d00ce3ca42368bfa862f1f546b8806900ce18040c087d51ae2203423180dd019601b403580670046004c18b854f16c22d8c239847f174e2f7444e844516ce205435f863d17d92056033806d0c022e4c0358ba700d22df406c801f0d862de45b6835f042a2e0c5c4819506f20dd45d9835917aa09e41918814970703ac033806d00d22df40d1806b174e036c06c81d30efa1dec7cc8f871fda356c5ea836721192db603590b296c72d8c033889d16d92d8e0358067175a2d84036806716c62fac23180cb01ba153c0338b830d7e19046014b8380ce18045cc80eb01b2007c5e185d5032e3bcc5c14b6380da019c5f5846717c52d860338c0100d6019c5d5806d0c7e2fa244ec0cb002602ba18bc06d00ce0c5c5b0889d17d12d8618b806d00ce2d845ee847f17d52d86033846708e62f8a18bc7d516de35c430080d9003e004c01084d509b60c5c1af8b6304762de40a2843b043e0a1c1c28cfd00ce2d8406d80d900d601a41ac83c717462e0c5c08bab171a2edc8008bd896c72dbc3ea8d710986135426d835f0a7a180406d80d901962e445b18cfd16f20b9c14280db01b201ac033805d06b20f1c5d18ba117562e5c5f88b6b173e2e345c28bd8974701b4035806900ce2df45d38b89176640045ea4ba180d6019c02e8473175a2e645fa8b6d17422e3c5ed8b85854a2e125bcc06d00ce2de25b1c0db01960e141738b62972301ac033906c970b024c2788f34970701ac034806708e62e0c5d68b9917ea2e3c14c81a3012613c47bc4b7997862ef42398bc096ef068c0ec4b6380da01ac034806700ba2ef45d18b9116f22efc5b181a3012613c407590ad17760dd41b98b85175e0a7c7bc48ad97a211a45e347d58faa203478a88b50ca22dda44ecbe108d230023eac80d1e2a22d444e85a9115a1f540358067175618fc60048ad901a3c5445a889d0b521f5423b870a8fab203478a88b500da019c3ea88ad113a16a45f48ea91d73120c76048ad882a1f564068f15116a1f5444e85a91e2a22d403686511d811f564068f15116a1f5421d88ad0cae2dda652c6cf06152dde4068f15116a42747ae88ba8fab118c06e80cb00da019c2a68b770faa2dc45f34b7788c60374065854d00da019c5b88be88fab01b403387d496e32dc424384891d812dc675c848b1d752dbe5b7806700da2dc4652848b19452dbe5b7847708ea32ca5b7c06700d62dbc31f8b76901b3c5485c85ab101942ee2348bdea173429c2ff50b789f20a9c0478f35807e3cd285ac6df0db2167a859c067048d42c6152902ca15342a424584751cc542a673084771ce9429e0368067214e42a45e484891cc542be7c98148a1571ba438c50a9a152122424390a7215542b619182a51a2542ae0368ec0a153429c78a806d00ce42a42d585a50bfa229c5c98173191542a6853806700da2fa2853c46f08e2019c2368c00a14706a47bc50a18ab215da848c0db01b2424284ec6fb211542560368067179211bc5e850938c1e189a1abc6f906ae1c3a847d00b0e7a088c3e8507981ba0364036806920f217ca845c06d00d242162af859ea0f71bbc3418718a0f3159c2cf506f87323d1a836c2bf048d419e37a870e9ddb00ec2358eec8f6f1d0c3db8471000f115c0038072874706941d150659ee2053a831c1ab07b1416e1fb846708ad41662919055a13a1f02827cf1b08c1412e2868460a083100425c503f8dfa1c9a2ddc5bb03390eb61d685e7033940f62b4840f0dc940be2de8efea05706bc0a44fff835204647ff50278c0635c42a2501f83ce14fc3034b9d973a400a80ecbd7030a0dba80cc5090cd2103c25d4f7d9916381c0b28f7ca02f14f422250118dea1c327f9c6eb0e093fc62af8fe78dfe1b927f1c6110c4d3f8637f859c9fb71b342bc4fd98dfa0ecc3944fd58836195c3134fd38c521b2c3834fcf837234fa7e2c6e90e093f0e25984e299af18cc318805b19ad)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac3724d878ad6058465b4d7b8cae3d726bbc0fb204535be29e87669abf14243634af98d062be26adc5110d8d356629c84310931353e3418f5e9a9306d40724d3d840e0c3a689c0611a2534ce1aa8342905301744144d17842a18e267ec93d0ca624ea67cc5a50b4e24f267bc5a50b4e2bd267ac2150c6533ce15b86c4910301744404cdd856e1b0a66dc08902f533060fd82b304e532e637a872898a30b5c3644c3d8daa0c2a353c2b70d4d30d637486ed13a1309e2d285a713e9300e07a9058814303ac0504071835601c2020c1ab00811d4e07a87528edf02443b7479d8a121e725fac64907e91ede07a87b697db314461e4be98ace31925f2c0fb1a2d2f6e0318dca979713b46e2476985421da205bc2a5016d2dee2888b7a975711dc5d54bc7855e36ea3b9c1190ee5096e150825a978b03e47924bc381ee3c8a3f0c1c10fc12efe3238d02977b0aec116475f838e1d7a3a8c1bb0ea11f6607487d88b7707042dd43a9856a0ea23d3c66b0f4d1e1e15987869777014c10f4bb9856e03925d9c6130ccd2ec617c8344975f17543014ba7876640fa07fc0ff01592e963718348974309dc7cf4b9b8df6159c2f385989733179c5eb4b9180ae05125c4ce6b1cf219746fa4b87883e360a5bdc47103112dc6341867d15f92bce5798af4875b00d41d645bb825616ea5b2c1ed054a089228bc0fd0a2d234e46888d7083e234a5b0c5610b8122b60e08cfc913b169c382479d8cda376a3ccc1fb0f310eb60749072833b06fc1be82b5066e04941e3879d033a159c1d687ff8df61662210c04708f6189421047e18a0e16f42f947d58c3a12c43384761806e34f2351c1f304591a8635080e30d451d7635a8f008e63015405643f58dd61c1a1f8c12f19150ea61b987908147068c051432f863e343a106c0db01960d7c173405d841a04bc034806700ba05ea051c0f71a5d017605187d500ba0fb406583f11e150176033832f00ba42545e6405d80ce0cbc05188ad041a019c034832f16f604540358ba501461d745b2803d0ec2130c26a8bcb09e20fec02e876507ea1f845e281a9175e2e1a02ec08d00d6019c5d280db00ba00843dd874b0e620ea425381ed1762196c5cd826d04ea0a0c05280ed17711f861978067041a01a40998b7a8ec3083409784630046004c64584428ebb032c00984db015d0cbe03690a8862f068c099c115029502a60d8814a814702a403690a9014602a4106806d02660c5c71c848b1c750c5e18b80a3041a02a43ae811501e604bc23180d900da01ac02e8b710fc20cbc2458dd51d6a0a6482e873d1f260fd474683e70ea21d84762432f81e60364036806b00ba374c1978eb3053241741f3873d0ea21d8475f47e18046004c26a8ef31986110a3b0c1b11bad1d76036806919ea122c67c474d8362052218bc0a900da0c5a209c2c107b90fc63008d70865f03cc036806b00d233d46e98e8b031b0a645b04189973211f42418eba826701b409784630046004c0998317088611142c186df026b08ec319413387e204cc15f81cb00da036c06c80cb00d601a400f8b7103d21d4429e8f05050a0e141ac8195078e04d43a7848b1baa33e4705818d1d1904d6036806b00d233d46378d9d1ba603a41ef413380da22745b884db062d028e054820d00da04cc6af81891ab2028c147806d0196004c058832f1af5028e0368069198204540358d4f006e118c02e8023002630d404680e90ec21d3405184c30476352480581ed0e7e1cc43ae8413026a35bc2b884428ec301b461a80e917110f7e0d790b083130834099818901510cbe24484831aee136c6b7418980da01a4660811500d6353c82e873f0eba1d2c079803708c604d42b881891aee0cbc6b784831af50cbe03680230026110c26184db014630d20c4c06d091235ea099c1330c1604cc1ef832f01520834078803701b60364036806b00d20174343873d1f2641840c48dd119e634cc3f08d5b1b9a3fb418f836707a60f1c74441898152083407880370d0e1cf4830806d00d2429c1af835b06b20d9443b8831109a22d41758761197239b40d08117072206223b0c0f1006e1d821efc20d025e01a40338178865f083419781a3015203c401b80d900da01ac00f8b91214e37440ca837906ea3824744829f20590cbe036806919e6429c3ff413381b60364036806b00d204cc0d181a1034a069c66d8cb919c633dc1ef8375079a1c8c1974b89806e4122099cba108c603740658b890a9a130c054820d01e200dc03680690d0e1cf439f8f930e9604cc5d38c269743037406584631712154c0098fa317412e9e08a87dc9743032c0098b6d05ae02b25c4c0a9041a03c401b8b8920921df25c4c5f501522d9e07881d28153019c036820d01522f221d4c09103e21cc2099c0eb014502a6036806717d2019c0368463177e15c42ba8bdd0152019c034812f02f502a6033806d00d22df408a806b174e037406d80d9003e0fb45dd814b0eca1dac7d487ab01522e240ca8baf06ce0de45ea8bb3054a0c8c1d481f104c21c54344865b0d562fb2054c06700da01a45be811502961d943ae874b0046004c22184c300d62e9c065808f01522d9c66e84db015a2f945f38289051e13a45de8ba101f63de2054c115007a34a4054813306ce09d4182838c977f04bc64587f8975f036400f8bae9777019c036806916fa) (ReplayFast.packedGroup 6 0x258237ac4451e821bd42508f6b0cf6280c05146f5888a028c3d487410de912fe25f8401081a16040514a039e6e1b0237cc61b042218ca222c44501461be42b089af88761602395cca50e111be684e84448427186c1098632888b1be405183850ac2111447988dd041231ac6c146f992da111622280a30ac210bc5fa86f5926e439c2d58f370c06257a346c6e70e1111160518fa30ac21604661840100b212ec22284fd1e7d133e85e84bb005e008c00d8f22897b04bc66144959b2604bc2c144238ac20dc602d80570b0d028e05187a90d1a0dc450180a3164212541c289af04124254260840d081e1be421144958d1a0dc4590838514062ca47e880a3092a2cac82484ce892b26bc1048f2b0dd20c2438386d30cae18ac56e85390929108e6668a5686e3028c3d4838108460e147e884bd0d1a028c84a84c1081a103c37c84a10e5619ec58986f506e232e2589cf6b164e2acc85c8a548e57425439590d70942432459389b315c608244bac64b1ec1108e34684bd1fa2028c84a8a010e0212844ba84230e5525d625090a914111be617c86f90dc912f61c084bc8fff16ac80044bd8ffe028c25e89610cf6356a4b0d0950e551ffe05187a901461ffc86986028fff1a343ff84a117ea4324598495985f20dfa3ffc0a30d1a3cac5898b27164a2acc58b85cd0dd21c741cc8eb914a90dc61b886e48d1b028c3468f2b12b2130420687fe8e5713042008eab01361cac1df83c101ca1504363810109c912f625e89598df60ff2346c0a31ade028c34684a112ea25846dc89589adf0e146b750e38b4a10742bb468da1c6028c1c287a91ade1c042508f410d1a257c4b78db912ad434e27e90d2a1d3016c22350e381461ea487150e78dd61c22872c6890dde1c62871c4a1219225ec86dcbf512dd35be84a8d6f21a714f425e4d6fa12a35bc25e4fb1883e15ea6b7c607212a13047d88d6ea18b14bc3604fd181463d027d8c01b01fd3d0684a84bc8f5338ec84a84c0899f2c8452b90d316510a0614084cf0f5219826adc4a11f6135660c883c10b821b6c39440a381461bec5cc87f986ea1ca2268cd9314d9108e33d8f6b1ab5028e2689059070a028c6ac87f9095612bc04d8c530846238a6accf15014625544a689530dd23f42211c4d50c621b7c37086d90436108a629c6390c6610f4629468f8822312a051c4d11d7e3c541c284d10146026c82c868f1ab23d0461f85a91ff3169c49a4f41894243244b94d599e8225ea58ac22b068524e637b844b0b31238e3608ff90d911b362d486511f891a3e218853909ca18c47e486e11ab201b421884e50c6218e436f86d900a6108a051c4d1070a028c862868f218a128436688e304120e047b5867b21ae2c546c148e387022332366c38111c5028e2688385014625a4347c8ef11b208246ca8411083a24e429c907d09ca0afc04e828081471b34268838501461284346c68d0d1e08246668d8321c6107429c893d1e9623ea347d0a911bd1a3685488f4814723b44b6896f100a3d2c48182eb0de20e644208eb506560c2c1eb868f0d1a045405150c5870224a2366d0db09a20e1475f90c50d9a169c46a856718ca433448050db91de134425090db11d9438e308894f929e1b0286dc8f51ed6436c33d90d711c9438629e8606a1bf364c53150dd83960f7286dc5a920014366371837ea08b0b8c82250d78a721b0286ac6571fc5434e3798fd0a1a308246ca4f318ae60c2a268c4d11f462e6a772c4cd1dca19826adca1d0c261bd4392894f8cf61982268c4d112aa356c4a7449588221c2424a8f5d08fe2b726adc4a12191250e1758f308f5319ec6ad44d1870a1ea4268894311b2434484e8968a1a3082420f8d9489a342742684f4192ce23463758f6e89a30e1446884a109a21284864894891a3128446888d711a63d02867c1e50c0943361048ccc89a31344864896e8f53128447a90c911dd134620f87a909a209ec5c350cb8aae32ea84ece3b2139432630986890cc13d067b5867b1e821332863c5430d81356e15f8d5aa18b25bc7f6895ea18714240724c2f825e30ba66eccdd04d94306175908ca17f169c48050bd89fa180a85dc2070c7142e63448eb49dcb19ec7a046cd8e121b34374870b1dca15dc312896ea1673ba44e850a98d123daa853c40f0c41427625d909589fa14243605091871e0f5a846c207061141ce71d84ba9abf13f46af50598ade064c2e0505789fa12ea824c3bd20471bf43944c3d987a15ea800c6571f893fb62d38c3e9f47101c28284ba962b24a420e891e94a329441cc8b149ef30af43634f3789aa13f42c085630ac2130279ac1650b413ca637d86e49e4b130427e84e49e47026c2c085830802415a1d2c3a50c093c2e02e888e9e0306fc1e64edb825e3f5a763c5a70e153b1629d80e49d57008c7554ec383960f62760c56900613afe29e86029d7305742d04eb58de20e6438d4eb38dda1c1a755c0dd09813a9e1de8ea69d531bdc2cc4ea78dfa1cb271dc40f1c7533761558cdc9cdf169c2d48ae89cdb169c2d48aea824b06f409281969c9304342a94e3b880218c2713c6530d71388e29b86029c1732943834e098a12375681e84c09ba7183c32386269ba315642bd4dcd8c1e097e175825e9b9708b41244dc587760d1a6abce231aae17ec7134dbb81de3cda6dcc5591f7536b601883011b3b)) (q (ReplayFast.packedGroup 6 0x49e37f812706923634898518388fa00ec03950a3811e428a8c0c6310df23dda8bfc059088545f62f18606a2f704347e54ba98d322ea28bcc2b11b6145de1db83b501c917662ec86069cdf02240ae817e95bb39bc56e85ab163145d604a809b09c545ce04b809b0b8945c6225839f09b945be0b0859f225616728b6c34704620d326ced1131b3941ae04b809b01a641ac3f2516b82aa0d228b4c15d22cf31948b2c6e3195d458e15d86c2a2c31b6c36e812c81fb10f458f40b181fa02c28afc619085a18c28aec6390c661864221515b887e2c7a8acc61b042208a417d8204a2af0d0c117863322ab1b8436c834690db1944436515386920d1c11583cca2a31724302514f838e0f328a6c3ff22252aa60ad81809447288c5544dbb807e36ea894d129159d452e0ab812ca2930be47a94d8d8dfe3632505c9ff2142282a8a3c88100ba169c44251458d2e19ca8a1c5d517ad45066cf8c5f04f637d2864c4a3219137a632889f69b1709dc1eb46cf8d9e1c72624cde91892362a89fd1170d8944de04d91369b1f363c6f68c5504f6365a6c7cd8f04ee09f46264d8f988209e46c7498587320e544c2436f872a0dba89ed1131fcf159c7f34e9b85560ac43394e1f855609aa6cdc0cd1d35316670f8c5904fa366a89dc05b0c6144e60fa82709e5f3cbc3185137880200c289ac14b00121f42899ce3b097128865108980948b103425c4a23944616ac522513180d200c2897c38f195d44b615e86aa9fef347c1ea8d108ed3045c3d88ff70ed144ae2858460a24344844e25129953e0e4453a5127872a0f6288ac61718f619dc0fa911e94970e7c82586c4948f055c0bd4a45948a291c2d38a4aa20f1b2488a86c294ff441c53f4a2d872a28b2892c2ed1be1049e1a481270dc9448e06780cd079928864ed8257144144865ad8257153d2f2623784891791367637f8d9ca23f19dc34b826a9343268c2d389a0a23b0bd417b8030a2270bec88950fb80d6036c87d511b934a26ec2d289b0a233055c0bc5117819e034435551158a061532889c2fd00614446280854c96c7386c75083691a892c0e0318b6294ff29fc1d08a4095df1bfc2b582fd0dc92b8e5818aef15c5443e0ae8c650b4215a42304f538dfe3d4a598c15d06852c4e5e783ad18b92aa65898a5a9547169c51749f593ea2aa455c85a5157d27d64fa85a90b4e2a8a581cb03166216945a64aef8b52169c577510d9ca238941ea8d62a2170c0c372510994ee0e8451d510787320e5451c51058242048c372510383720f32880c2ed05d628ca87fc61719e943f61ca8d4ea1f701a406c83cd068543e62d48a088fef004c011806700da112424d476782ba0d643fb44a989c21d9c2548f16a1ef116c24e50f58c223f52539c6e90dda29ca879c12f061d43c606780cd079d43be2a1849ca1af107c86b50ed9386082451250eb8732353a86bc41d15ad0efe1df869b0e4d434e323867d1e6114fe29f852d01c9432e2af8494a18b184c33150bd9dd230fc53750a99e86160a84ec6491a05425610782170061329637f8ca4a10314e4272506d86520f5c110906ca0031c2436586289fa317bc3924f319ec21ae413b8f309f77172433d872c9f1f0b8c2a386c496971a2433e8b4a9f1b08245df4f418b921c72798c6110cc53b162f7845d0b4114ae2958ec49e5701b48404f2584120c22791c64b1a053aae2fb84cc86bb0d748334ea98b3a167c28585f28a3b14742664e9b81c2153274cc2b7014d39a62b48f289b1b15a437246bb85821aea6bdc51f0a362b7a6b7cf770c6135b616086b89ad3141c25d4d5b8d3214cc3604cb99e623e5a652c3591ea531ae1af8182984f3e3c39b4b4782ba3e322dbc5590b6d2cae00c802f08852c7e10d863895c72c7c2d58ae29627299c2d28a4a95d30bac37683289543059477d49f595422ac24f6cb311bf62ca24f4c9e913ea28542d28a0693d327b461385ab13d127b64f685a913fd2a862d58aa09447294c2d48a469433025404d80c901ae39a2501c6130cfa198a4f8c55f1e5127064e08e9b0bfa35b24e0c5f90bee35a24b4cd6b1d3217ec74f496185fe0c0401848d9871e1ca23ffcf2509c51ea6174830a8da7100425d44cf85fe186c37244bf8c36413a222c12f1a7910be341864d0d6d0dd636983088147028c25f80a306ea15842e08ebf099d0dd6217838506ea111484e88ef12d223641048ccd1e9624121bac42f014615842e08375197212ac79b88e2885f11144b98445085e42743d447f989fa41ca217c0a30ac2170421786fb0ff11ea65fa8968885f1ea422280a30ac210bc255896114062ba41c289c11446286451087ff13e127062088b13138225cc2d58bf515e1270661f8b4f13822bec1048d8c96272d6c5a88afd0cae16ac3854ae999d2028a501c561085e2d1c5a28b3d1af62ba24b0c56108760e142c384e500a202b4067810112731aac36247a99e6e028a37ac61b0c61111622280a3097f42543d484c0888b028c2b08445097e3e8c75444bf814611142b0842f127111162228d6f088a1bd425f47a9880210342c046f5888a1bd450187a9094225844b64a5f94be2af41cc8b3a9407028c2228a0309423dac33d8b130ac643142604b1389423dac33d858109aa1b02501c3810dea111479584a10f522ccc5ab8b41158e17348378fbb219629b24b0cf6b0cf6) (ReplayFast.packedGroup 6 0x3c3c2468630a1bb3c7404487fd0b5e202c91291e7004e035490082bf24421fcc71e90dca40308641ad8dcaa1bb009400a814521ba05ea8f3c0d501a60f3c04491f501ae032401280150132025c1c1837f0dc61b7437086310c6610d40a291e70476238c2a181e90305479e82186c90be6479a78ed201244a202c17086c906be1ff42d780d7245e3f641d983f303ca057463f86e30dc218c477c8f1ca45f202c9128cad23ea48b606b80d50d5548ae17586ed07ba0c2c0e5812f1e8a0cb2914c6511d91202e405864d1d911ff673287fc9b4f0b5c6d3521da4061b7c8b948638a724872425c863240a212a913c43b22e948967648649100d488e2088414a44310d420a521f8052118290ec09b012a10c426f506b81ae41aa90dc231052548661d98250a42f0d3c1798c7e9d2b184c33e8e94a42b0d6412651ada35a1c9a0c4c4770311286650c843122e9484e1f9921182d60d0a907d0ef03d148269048858a41b4304319520b845a091a904cccd107d369e04a80991b4d481e06a80d306c60f1a312cc0b0c4a305a902c099012e0ef44ac52038136026433b520187120e041b151ff8ace171a7efc5390862139431c8fdf20f947f6017802d060547ee09c91f982ae05fa5d6c43b175a320a8fbc02d0ada46762e2919d0b7d353e4968d4f1261175e25585d70b7d47d604c809b00893fbe2f390888fb33fbc3ec51f3840e093250dc6490c9a286a8f8c45d0b3d47be1f3875ea3db0ffc2244771a17e242226dc4db0ee147ae1168242a3d306bc099518381ea460a8f3c48d0b3147960ee85df0c09478e5d4900299ef17bc1fe4b41964a33dc5a04ae78b52478a56dcae719ee2b6a8f1c5ab162d47865928647165941b617586f107323334103906ca3bf1a6c3614e6f86b239ba8eec14702fd476e1038fc6a3b31924591496392c6169c4a851d7859e08ac12551d5a2f21b028e9c5470d9147460f1860a8f1f03ec3c751cf8de20e8438d4dc79b8e33841918e52a39b0e441eb440d881a16e42604f918cf63e427e9c2091fa53efe00c8fbea39703cc8054d9d9b3a00c28bcc50f22f1472637d85f10e51471e0448246a38b159c5224b7d80be01840328b7c9b8703cc35a8dc2a387017c07982970ead404e809900aa38338b41d9903f07e607845d451bf8abe46f637f815d0b3d02c602480b0a37705a464551b98abe31928dbc5a7214146d664580590b010db61d082ef06d946ce04c82b722f546c6336826ca35f03a403951ad8d421a942878728a3570adc13951a9a2ee1ca28d3c41b0c4d3ade301810d0c09377e1a983f29b9f3adc6e7863b1bbd3ade31f863d1d6d469645f8821041220fa0ebc1d70efe1e828d1cdeb04d546866f5838904d5467e6f58792a027404c1614473a33e11d42398b8ea33f2e3423b8d449327183433b46d389fa1b4a4bfc97f1fae264a8cec1c10329466e39d8bc2a3330cfc19c83f2985b02440478c2ca32f18bc8c5478f853a1e3a0a8c1ef04ee054281dcc11181640a46074e4d834640ec0a44dc3852e0b1a4e0cdc3064639324b4c9c112d119163248644a32b3e640995193896617128c8c15d0301463e15d86a2a0a7016c829821ea31b13a4292518b80b6087a8c2c35b230946262e485bea30f194c800518584321be477e8633063a101402c8137006144c636f85c10b8a103c6b450cb8df61c942f390918a0e12e282dc6e30dba16727cdc553095a138a6afcd5f0d2a19c2716c1db07620fca1b0c927071223547cd8e2d12c60d847bf896486c30d8438786d9070e18cc475895f0412191c6cf4e2d8e2a3e6c810895f071223547168209070e23aa810c2e10d921b0c31985030c2e1aac15d835f04893e6e1038d0112ca2fd44af821911d63f1c1c089149eff19347ae4f438ad6167a716c381070e24547e388ea9193016c89b48c18bfe1abc38c44538bce114a39bc1b5012e04347cd404787f2011c39b48bb83723dfa45ac05f204110862628420916713ac82d488581320acc072487b89e20fec22b426f84de09ac10186708d4f19b435344d7820613f426b80af003612e2438c6170ce5210e34986c290631a4c339468d81e601ca18cc74300e5037637b868d0632007443d85a701ba209443886ff191638b442140dd86323c3400e868d10f616ac06e80d90dfe1bec6b885f31ae217240348067003e004c0bd814519d222148378845086a20c2442c893086a2fd4460487b863221ec37d88c91ae2172437f906f10ad1a3618c868d10f62dbc78a86ff0df6215c83788c890f71bdc43d487786b20d0a428c4a10ce11fde2358eae86331bdc18c87f7107a1bdc37f90cb10ad21367a18c8a8fef0c6437f86fb0fee1b6c426805d092a2112426c6fb0dfe037406c8d710be633a421a88310db61252418cbf510a11fde06e80d91ae217cc6748829086a2fd441a431980d2019c00f8013028a0d7c0bf412786be060200ecf15116a0074459864d07e9007618c884d0dfe01b403580690026007401090b50b3e1b8c1ac8126863301b4035806700ba221445d849d10ee14e412390c11062086418c8c8b0fed22ee0358067049621de1708877057e0174442806d00ce35c424e85c90d7e41bc45d86fb21221c9a856c69318f51ede27587b697cb0a745f2508f80c6423a84bc0632159418e0d090628b9706942e54f27853e425a12cc2591e4d))) (q (q (ReplayFast.packedGroup 6 0x113a105c16f182502ce0f7827704163f347f4408185c61b24084824c8083020402082bb0a1a112c230802f081608b433b83c50d55020602080d305761434035845b01660f1435584d90dbe159c2b586771dfe02041148030810314e42198081093d136602080b3038e0d040e1859c816701040e381c301661bec26c86458abe167226cc041038606e426c8645046a08dc0c046458d920aec248835b014913660208bbd005600640e181b901120d2e0a2817a8167143415d8bbd03fe01040df81c70d5619dc059853917ae3bfa059c041177a07fc28682bb0d5619dc01580190d9208d4170823707920e0c1a580b2899329bc5648391153111362268a3f074229ea226c399072a28d21edc3db130e263c1d0899e87b726144c68391132d058e2c585911ead0296351824c808321941a582bb10ca101c225850d23921aac33484c9014a010400c822d069e058c1798cae80830aec4328407089614348e486ab0cd2132405283830cb63c5423184a1033e0334069867b089a01ac110911d09b22ef435181eb070e1cfc1c5831d015a04bc0ad8089030209340e581bb036a077415f86bf17ae127c77f8411098601041ed86451b4a37f413d8c668c8b1914405ca7f22511916322857d0b6d1916322857d221119167748395101628bc6dc8a3087b70f6c32287fd94fe1ff41ca880b07322a8a3fed1090b4e28f41d08a788c8b0f745218ac9159e1bb4307864487b73d7c1ed877195762b042d38ace808301043fe8771130a0f6a3b8c9c5137a169c4d9404180822fe45cf8bd9176e2ffc5c08b6b054213b40308dba8e7f0aec286886523921aac3348407089613241ad80a489b3101c069911d02c60d4465744c981a601ac319863108721a8c118873e8697112c3a0855f1dfe33a42f4848f1df2170436481b5037a08d40c041d181e20742020c05f105e31dc63a8c67189a30c407a8040814b2194225840701a601ac05281c50bd2162c2c88eff0a7241f411a8237093e10cc26584d8814b219428682bb2392112c78a80cd0cf602941a590430d9241f42488eff238a13245de86a3003200ac0fe8145015e1dc40de85c08ee30a4c12684c906be05ec0e581b506fe220c3b8892f110e2aec51d91cf14ed221e2d389268ee31dc44bd91271d6a28e23b8c771110e16dc5938bed0c9237fa443d1271d6a28ba3b8c5a70ee23ad44b348838ffa220c44385a711a9221e4c5898120da2712441c9b3224e26423fec9991336169c4ce434b846a0d2c0b19166869708dc11a8bbd003200ac059c1450695029643284070576112c35680b31dfe14e483e822f046a08dc05244d99eae2ef2052c4c308c6034c035849f09b210cc052822d0e7f058c265d113195d0296015814518ba37cc0528c968697056c0bf40a5807a2f3c07491af0e7e1d1c3a587c5014a09ec6da8db709da1492059c50d0576472435580cd0ace31cc05982d709922ef43518019015e0a4a059c8650ace143415d91c90d5631cc32d844b019a1ab405984cb0d92124477c84c9177a1a8c00c802b03d6363c0a2815b02f606d4441834b189a2dac62a87fd18810d2e1a588d31c090d2e1d68b8d06962f62441cc8f16ea32246498c1f01d20a32265c8650ace143415d91c90d5631cc22586bf045e08dc2658bbd0032212c24f44cb8ace13260b18fe0898b131465384c91839131626584c5183521fe1b4826090db03d482a881c808313b40204865857614348e486ab0cee1b840ff822d02c621861ac8cae909f3c7c023484b805e07fc3198448908f17841fe48398eca3ea412d483380b61122417c0e91cb920ae0288144903f01640a2481d898a4632151c2a31a95206e0ee860890270774302480b872a0e6451947fd81e60a323fdc5f320d603923f1c12903291a2e1cc8a2c8b6f29745448391157515e674d82f18d2e1b0a140d095063909562388ba284a708445bf408b9016206c04585430ff648942ee8609039609441c786c10cf6410c15f88630ffa3c748fa83db10f221bc04fc6131dd5022e40592251d92369c40d808b103e027c468881c813f369c21a86391dfa081c40990f31955022e78e87f31d92202c912881b10c61ff404487fb23ea211c04588b1113e226430984a30ab2199c3308ef104ae19ec31e85c910ca1b0c7538383057e213c91588328117218c045809f1df9022e431808b013f104487391f5112e169c451861309463b92045c86323ea18c431c860d040e022c8738fc7199a169c425408b8dd6022c41c87e3105620bc2518bb30ab2169c2db86610502095c12a82531de215e436b8ee9022e06b4345809f05e23fd2423d2252442206e40587fb244a369c8fa87fd1d92035c06492291036222c42388870c262344441922710fe1534251894e908f1ff4405922523ea222c06a809b0052009400a80271eca21fc251904f0c262ecc33082570cf621846e7920504591fee912880b1d921fec78e91f501ae035486e86ab10da1b0c15f83d7112a0e643288846912b3b243288894a1bb3b2478e922510161fec8fa80d701aa026404b86ab0d860afc43683d7071e25643288895072a2182436c86d1d911fee9128025002a437491087fb028a39ba3fdd2250ffa4374910835904323bf46438411025e37443fd50dd8ffa202c9128f1d23ea16bc06b80d501a6479c71e90dd208617cc35586c50b42) (ReplayFast.packedGroup 6 0xe9e1d38e4c844701dc60e8283044510260ec83a787aa2642141c0f501f20e9a111c0b7183201dc60e80a9181a038406f822316be265c6048409091e308c60b8c1f0c7a17f461287dd016e306403b8c1d01523034031819f050610843ab87d10f4a1ef429184c31dfe16bc2f485d11841108605b8c19080e02a460682a5053e305460781bf038e1e72141c077183a02a46068063033e037c60d84c507f2148c3e087bf0f7a1ebc3dd87d10842129c14f82991816196c6078c1103ea0a0c1364409932e302405b8c1900ee30740548c0d01c2118422583ff0812306c26f80931b02056c6029097182a06fc0e38c070b8e30842d88ad28447225c0548c0d054a088c60a8bdb1d4d225e60f8c231dca000444b47dd8122024c0478c0f1836301c33681bf23921aaa05bc0a9016728b460640778166304403b898f16bd02ce611807716be02a460680b309223812059c07716be02a460680e1019a02dc2a980b30fba3054609823f02de302c602832316c91f760e389970c0902ce0548c0d0532067c07080cd182605bc0598c04816f1ab40548c0d00ee2d7c6118895181607b415f8245132e302407b829900c6067c0b78c05016e1e7c5e18c15037e071c6038c21011e1d546ed84f31832112c60d40b78152303414c8f991f7a08941918c15037e397203bcc23015230343ee80f1181206dc0da81b9180a301c60a83231b7202dc78f80050e8601da775c6bf0aa51f760548c0d0fba381631f8c1897b73dc480647dd9dd6381460d80a9181a3b2461087dd0c7a30945ed90071e3b3be460b4bdb812602a46068063033e0384066873d0e863ee47c990611bae1dfc5ed829f0532305460881b9038606fc75386bf1812301460385531a7616c42fa818f1dbe0762772c0a9181a3b24610848b1dc93bae7028c1b012602a46068ec918421f742318ee5a01a1cf47dc8f9317b63b9460a4e5d980e34ec83b4e05815230343ee844b091a305c01d863d184a225c14f8299181e30443368512912f02a46068063033e3d8c0478c07037a06fc70247dd81763b2461084f709e6306460d87dd08c6112a3eece5d184a02ec7648c2109ee30643ee88969d9302a4606819f038a071c60290b11829397605d80c5015230340cf84fb184207140e38e058f6a30526edc0a910ff18fc60647dd9f263f0405d80a9181a067c3ee8c1510fe30840e290b118091f760dc81c3037e30246028d3b0fb921fe05d80c5015230340cf80e10b9213cc60d84070f6a06f46038ddb0f3a196c60781f110fd373e2448e5c8153373c05488d581ee03cc1d3cc09132e2d7a054cec9033e037c609823904622d7c6118c0b00be2354702874518421cec7758c150536375c60d80a9180a06dc60483d517423e7c6bb8c0f04ea30940fd91b08153304c11c8eeb184638146108ec91f260e9c60481b51a7602a2775cec91f263b960cf81c3037e301469d814a9d931cf446a8df29aef0a746bb48d59b9e235406f80f320161a8c60548d589b2235203bc68700ee03d42418477183a305c77c8c1891ab302c46a8dce9b7306dc0da8db891ab34845af8039063e03cc343873d1f263a9c60983391846301480483a711aa301a753c1c3037e36e66dc8c0491a7234c60a4e5d89da22d2702c1c5038e06ec60283a7181137ce6908b5e9b9f36d460843a79b6a0e9a6dcce2f180d0e9e6dc8c2516be03c460a819f01c2037c608829b07aa373c18f83a71f421c5439d82c70d5a1aa26e7cb5f182a0f5414d80f109b2302c80982771b771cd46074db996be03c460a8db518221ac45e1879f09b23ee48058c0a9b6b08d460943a781e20f5480a83a69aef1ac41634ca780da022c07282b9194e30321cbc51f03b20e5c1eb4c45821631126a5c23707e5348611c8c12995701d42304ca7811618fc31e8c192106309263ac6b31aed0cfe602833f1829220e0878c1d09d613b44418c1897db13ac2768c1902c630825d1c3e50ebd2b266048c1f02f617f42c98c2109da069c2e945cf852e09dc80985cf1fd1267e0d881a7180a30240b5899f16bd2aee01582b911a608b2551c8d30e691c8624580f3112d16ee276901a87a30df42dd81c7056a0f441e3872123411e26609823118151ce631e8c228167019c3c4878d1f521ce478f814f02960c8c00181191a76304c60a8097047e06fc69f8c0b01ca303c15780b318212a263e087bd1f3244d253cc067020e039253bc3670329297604882a10ea928d614c829f182240dc6074a33a01e3482518cc1306723012516c63f1845267e4c38c1101f600e4039873d0f66113c612850910f6306a4cdc4ef1849266607a8072932f05dc60949919822263e1208c12931b03ec35a8526930f11b460f498584ee0b124a7c33918251036283840c91ab06d460448d3866a304a458cc0f1a1e301a369c4d50da5228e0338109113f1d8c44cc08b1845225e39e900c912b08fc609488b980a220e2c98c2090cb302408881a50ec63052417c59318091ed68168c048e7f0f5460a44d98462304a227c63b184506765af8475183d001e003816d1811001e0cf81a1034e06946038c21182a05bc2c98b5f183e306423a819d0f6a3ee4003419d8b26067460787950f3e113c60682b9046208d41af8c0b18220f1c0f7827706ce3fa2227c5931832025c0348641184a1d8c391875f07a60f9460882c70d5a)) (q (ReplayFast.packedGroup 6 0x1603b8025003e00b40ab8c05000a30640a58c07025204ac00684e709f213dc27884eb184a308460d8c1d0b7a130425c86690dca1c7c77b87e1181214fc29b82bb05620af46068c11182a088c3ed8b5e801b001460c80b3001a0ab460888d502ae301415c8c15035e0acc6078091046900360068c2102ae301416c8113005606741e88c25029a08b418f87a3035e2aec60a43d1800a09ce2278c18833b007c012807701ce0a0c072850118390036006819d063e00ac1398c0d06330ae4116423585b2044c697419d84e6303400682b902ae30140d8814b180e04ac09482d9022600ac0ce87a30122024c6078c1b06fa3304116866f06821b920cec00518321ebc0ce400d800a306400f802500ee0034073828311aa307460883a7033b113c612400d982a00340898157180a0c643a68f9904e630340d8814b180e04a4030802b14ba303c1598caf0459003618c80051832044c0ab8c050e9a1db43dc8273181a06c416c8235033a304422b88d5001a1e8a18cc273181a055c60281b1000a306418f8db51822304c46a8239046206745af8c0b007213a20cec239033905360a58c07005a00ac0488093181e053460d4273800a1cfa0a6c5090cda09cc0c984c08297055c0c29161000a3d0a054cd21181900160ab8c05022600b40a68461015230742488b5f000a030c05d814b1ee216ba002c02d029a11840548c1d09222d7c2468c170076055c2318c050226001461081b1193d00160548c1d029a00140ab8c05003e009403b831918221e140878c1520660c8c6064319805a053423080a9183a12445af8c2302ae301403b88d50632068c0d78c09182a332c65340a9805a05342308005063e055c602801f004a1e8461080a90812068c0d781a9181230546038bc718220f442628c0e8a2b00ec141886d0a4a306c261902e898b2d7c1418463184640343a2873b07b2370a204c02d029a055c0548b5f050611842318c0502264292054c02d029a307c230846302ae301416c8113132e123c6048c23182e068c2fe80a9029630943b685150f8a1eb4608840909891e861418511005a053423084630ad6055c602806105b2044c2e481b109da0c645af89971812308c60f859d0c1234bc5448bc50bf21bdc32688b6863300b40a6846108c6055c60282d90226052c6978f1f00020c62291c37d181d13a616c8735181e024445a414d82ae301416c811309ce142c28284ff1842306c60e81b101260a0c697400582ae301416c8113000a139c285850509fe308460d8c1d0362024c14187a2800b00b42308463029a3c7c3a1852316be001460684e918221a3646a900c8b5f12346119007182d13a601280770f420ab481987df0b5e13a460e40058a462d7c0a68f1f0e861dac7b6846305b21a340028c1101761e82291c14d0eda1f1423189970922123c6048c1d182e307c2fe84c50a4630443d085151335001623182d9000a01ca346c68d000b0014112414d82ae3014089814c8f431e8415882ad184a219639c8c0c8f43055c60282d90226007c012807701ca1f7c53c80e7021630745af8c09034605243d18f1f00021d0c21080728eaf36d460644e989d2309460d87a10ead20be2858505184216c460d4321864208b23eec32304491efe38f86e48f5f007c012807701ce0a0c072850318390b66015829505b208b416c8db518220a6c46947a180562ef43348aee8f3b0df4603479982923c8443d475785c61a921b9c3850f320dfa16ccc0d054a0a7c60a8c0f06e6303414c8c1100ee009414a8757054a305400f80e5053e303c1538c25005609cc3c9866b05b22bbc1e34757981a0a9c612850d0e7f28b460c46af854e309403b85031469189639286d90ce1001e06081b3000e0cdc60a45c7834e16ea2d7c4ef09f213d460e8c191836026c3ef42a989de0aa43aa45238f5a1ee460b840911663062204c4630bfa0a0c2938c2109da069c29184c308123bfa293c4630bfa308c4c684ef0a4e3092262c2830a22306c26284e90a45149e0e5851100da0afc611808b0b5e219429345af9846022c03685af182a021c3b145af8d6a17f414183d517861e843bf8b77105d149e0e58511057e2d7c08887630e7e1d4a28ac50d00ee0ac444c8a78881316bc2e843a785623f2a111c1090a0202dc60c806700ee308c04580e504460aec43f422398463064105c63b184906f60b78c04816f308c895840707fe305c05b84df098a307423d89971812307c2fe860b15a902de05b819f8416301205bd12b07fe305c60f847f0816265c604814702fa08fc120835f0c4a18d46088aa507aa30544518c25047218f460640a989de068c03082830bfa1abc2428a890a4d01de0cf80a9181a01dc60e82830446171c5af8997181202dc61081c5038e07046028c15180e34ec1528323011e1e8c28a83a6816f01dc60e85c716be265c60485fb09da0a0c0548c0d00c6067c05b8c05038606f460a8c07054a023c3ab877f081102de03b8c1d09da171c5af89971812088c2318283016e30640548c0d0f3a06fc60a82a50646112c60d80931a251e762e38b5f015230343ce829913211e766038077183a13b414190a28b8f088c03b8c1d08431224611422380ee3074141822309da30842108ec916bd108660f80a9181a01dc60e822309da30840e38c15038a301419181bb1812070469d82830bfa) (ReplayFast.packedGroup 6 0x307c0318b5f18220e9c3be87c1001a307427685f705b100363e580b31832164c6108c1f182200ec606829900c62d7c00380e7019e017c0868c09034e17e409581d91836304c1e983d5182a0cdc87887150ba6003422540b3807602ca054cf57045900ee608800701ce018c5af8c130462302c0a6900a800f02dc46a814b183202ec01d80a90a16001c61040a9815230540a581bd183102a601d814b0366306201dc273183a02ec0a58c1900da02dc0548c0d0532018c5af88d500ee07c46078099031e305c01d847d230622d439e87450126002c7c487cb0e76306c11285051a7e039460a82b7064630946098c0517ca05b41cc8ac8831f07c460780990176052c60c806d016e02a4606829900c62d7c46a805f00ee0ffc0c787550126306c28280e5056e082a0c7c14b18320acc2308fbd00c62d7c02f80b711aa02ec0548c0d0532052c60c85051836024c7fa8f870a1630846eb879b04e630742868c250d660b1c1e980e303e2303c03b8339182a098438a83cf186e0c7c1b3837d044a301c007882f031d098605b80a9181a0a6446a806316be017c05d814b1832141460d80930eb61eb41398c1d0a1609846104339816e02a4606829911aa018c5af805f0176052c60c85051836024c3ad87ad0a1630841398c1d0a1a309438b82619796307a0f8c273183a02ec0a58c19016e02a4606829900c62d7c46a805f00ee02440f887590eaa3ff43e48fb92306305c1ff82b30896412c2308c1b184a038c32e86b30f1e098434883d3072a2e2c60a42b380c62d7c05b8463074d09ce05d814b183201b405b80a9181a0a640318b5f11aa017c03b84ff0416308c04580e5056e303c04882730eaa3ee43998f1c84e7082c0a58c1900da13fc03b8c230116039415e82728507068c6044273982a06ce0d781b31115082e61280a910c906f603b8ca7184502ee0548c0d01761ce461240bb837a308405b80a9181a0a6446a806316be02ec11a8c1502963064036889e837b02dc0548c0d053223540318b5f017608d460a814b183201b403b84ed09f613cc60e8c2518360af47ce40bb8186052c60c806316be02dc46a8593183e308427684fb183a309461188990916031c1d38c150efa02ec609414b816602a60de82bb184a09cc05481bd0576309405b820b183a0ae460a82b3181e0a5446a806316be308c24482831816112c0a540a9837a0aec61280b70416307435984ef0566303c04882b9182a0a5406a806b11aa018c5af84630506302c0f9844f1832308c054828d82c63082054c06316be017c00281b31b9e1f4401987bd01510a0e048805f007209dc0f780730e7a1d147e0873b04ba3fa412c82c307261a043e8420b837a0acc60782bb184a02dc46a806316be308c35884d918160a3412c865b0cba1e7c60d8fb90da61ccc60b414b83e602dc0318b5f037a0aec612829501c6035403580051836052c3998c1700b600c41ff863b183106f60de820b183106f60de8c1d00d601dc27f889901c9082e0de8c1d00d6308c03b808b01ca140c1054007800e304a0dec06b016e0afc0318b5f00ee308c045848901ca0ce460c863b184a0a0c2878509045a308460d831f067e28c43cc887b00061ee43a381bc84b30a5c4c24007800e06c460240b7816e30420dec471133102de05b8c22833f01b490f80e4816f1d5c04580770c7a18fc6128c1905623caa054c03107fe101c60b8c1b08f62072031c99100c6309439c80a880c7308c045806700c630740848077016e13fc07288d5057e265c60482bb056e0af46068c0f182a0f5444a8c0b048a40ec0a88259064606f205fc3a3032902de0318c1d18320424611808b00ce01dc31f863b181a309415d8fca80c702a40cf8c231c0a0f4460f80bf132e30240d1829900c6308c35a88d50116019c24285bb184202dc043840909de30943b18527182a466c3e144098532018c3ae40bf932e30240d1829900c6235461180bf183e1214544898c87a3265c60485fd183d0a0e15f8c250a12306c2878c21130e0fec04980650506139c0f981fb1816303c14b899f1f090ce660886b511aa14342828c2518360ce40f981fb1816358460743398a0a306c2858c210a1a309446a8005045a0cfc6f9848906710cfe0d881b3067d0ce602f8093053a139c63a88b51b0200cc1ff8f1a82c736d460f84870a1601ac02f80771822164c0b18c050d1a1cf47dc8f9307a20c846038097067203921e8c28305720acc15d8c15181e30940d7809105510e8e1b383a286730f446088c13029b08c460587450e761cf47e08409182a115c602833902da05340d28c0888af1cf47e08409182a08c460587450e763e4c0d7814d029f0c7c0a7414d81ce033c0a6822d0e6a2fb46078ccb17423022204c0cf0462302c0738077066a08b439a81eb0b9e303a1e8c7890072039c03943a791aa41c216cc98d184508d660281af0f69088e30b8636833b36fc603414d80be1cd43518c0f1816024415080391ec5052e03b806b110a303c3a2873b0e7a1f3c02f808b01ca40cc15d82b91822309460a88d50d6213d43c58d77073a0a8a095c1a71bad02ee0b68c090bf20f540ec400d80ee308c045806d09f630940068c1109e6306c05d848d182e00ec23180730e861dfc39e80c3183e45ec2958c091f4617e432d866d03b2303c1e983d51e4e3052006c10f074d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffa0dec45b0dfe157c21b848f222647ec7a98f57006106ce08f81968363014405741af8cae1c2a0d3c693014d001600286510c9e192c5a941a3805e09ac13882b70fa9067630f803a831f2fcc31a418b8d261c9a0b1c353068d056616791de829f460437c8bf31eee2c7a0a6c15905f237120a5c697082d05261798351027a0c72095c2f306a23d4a073ce531bea0da469240c5848e081c7b040c384a20f142ee90268183078c30440bf938626ec28f89a6817b026c03582bb218502de04d85071b5500260048c57188609dc62740b38a6e139203bc55f135d018e175908d16fd00ee2598676801f1374271800d820602b2005c2bd1b6500260048def04f63662004c27d04f23642003c2b10d7e0b9a002ccfd15e5000e35086a90a1219da000c001181a36d400140019826000414f8c0f054a30541538c25000e032c3578c1d053230440068c0500c62d7c0028c09018a030407383e50012302c01c900b0e861d1c3bf87c5184612240058ba31a1e308460385fb178a40241cb8c02801700040068c0500c62d7c00380e70012302c805873d1f2603040a7400980020a6411d8c10800b001c08580039822000414d8c15052e303c14c8aa318190006006800701ce018c5af8001000a002466584ed09de000c6108c25181a08d460991ef182900260068c0500c63d12002c001063e001460680c3001a301400380e700c63dcc5af4005863e030c0068c05000e039c0318b5f09b2302c832900a8007000c60c806316be13b41464003801a3014003806309d6332c7a24001801a30140018283000600ec3a2873b0e7a1ecc7e0800d180a06c461081a9180e00240008c0d001e002c6088007000a332c03b833d068202cc60c80b7181602f46df8c0e817b001c073825d04b2196c35686b31a32309205bc0071996032c064806316be001405b8c1708fa124a059c0071996003460281b11842018c0b18b5e80ef001c001803b0e7a3f040068c050352301c0048001181a003c0058c1101ce033c0318b5f000a01dc6df8c0f0f1207bc2e7400380120004606800f001a301400380e700c62d7c02f8f63000600e43d18c0b063e02fa007c0050122023c0ce8c0e800300240068c05000e039c067806316be001403b80bd181607b4000873d1f823e24112831f1826003c60885cf181e02cc1f38c091e5a023c0ce40b380c62d7c03b80bd181607b400380e7019e0024000873d1f12089418f8fc1001e30442e78c0f001a30140598d0f211e06a460340bd80120034602806316be04ac1e980010e8605243bf8c0903460742000c00701ce018c5af86870076000405e414987ce304a095c00f182200240068c05000e033c03b80b3017a06a40d88c07184200ec39e87471f121f140958c190c8230943af8723063e0f3476e85228257001c0068c050346302466581b1184206a460380cb0192018c5af80050b1604ac0a48c170a2a1ad4611414980b60ffc01885911e3104ae003800d180a068c6048ccb00c610845af403b800e003460281a3181200ec66540bd801e30440068c0500c62c0c5af40b3801a301400380e700c62d7c048808f017a303c603832f1ee5003e004800d180a001c073806316be042c60481a31ee6304c18f83e50016024404788b0801700346028007021630240d180e700c62d7c02f88148013001c073806316be017c0068c05182a06bc00487551f7a3e640058c0d06461f74007902a801702cc0318b5f001600e460580bf83e6001c05dc0cf0459002e0068c05182a06bc0318b5f00be001c0738f63001330540068c050002002c0048c0b01761cf47c487dd09b2303205dc00701ce018c3438b5e801300240068c05182a02ec606832316ca1e3478f902a817702cc0488dba816700346028c15035e001c07380cb00c62d7c002831f0166303405d8091012600246078c1b03f602fc60b88c9181605247b8900a817f02ec0048001063e003460281af000e039c0318b5f017e30440878c1d08fa380c03940bf8176023c6038009063e003460281af000e001403b812b199630240a4876b0f5602fa095c31f001a3014857806316be1cf48c140bb863e003460281af000e039c0318b5f00be1f443aa873d1f3204ac05d9183182d04ae0068c05000e039c0318b5f00be001403b8c1d1996043c6048c111c5e172c53b8c068177003460281af00c62d7c00380e7019603240028c1306660cec05b8c0b0072108445a40b783e628ca059c00d180a30540d7800701ce018c8588b5e801b02cc7c48007001a02dc18f86ff0176303416f82d51dba04ac60782f902960a9c61287a70dca28b42c78c18829702ec60680b31f1202dc18f8edd181e001c00682df02561bfc0a5810b1812039c0318b5f00be062c1128c0b001608ec3e88bb103421e720a5c00711060032095c0bb181a02cc7c480b7063e3b7460787cb000e00340858c09021e3074073806316be36a4605818b16ca220c06082a7182a309489187230e2a30842fd85d28177253c05bc00d0eae01dc05987cb000e00340858c09021e307407380cf00c62d7c5168c190b26307c0c18c21034e2f2c38a835f04760f3c3a98c0b182a0e6c1cc818a81671cf4003800d021e307401dc0e700c62d7c60f8487201900360318b5f1822307c00687211845003660f806316be00342458c22801b02cc60c85931842) (ReplayFast.packedGroup 6 0x1cd462640eb89b622b46888d3918622e3407580351df22e3469a8473052d19fe0d581a919cd05466448c8f02a2324a2cdcec30c1512f62af8efb0b01115e394836f816a1364703433f839645420cac389070a3c540ca833f228611442ea85670c063c3c77d8631125e0d065fa8928867f0e140ca914308a217541f48389081e3c542b3838b0b36180c75b86051ae23c3c2d08fa30a223bec39b81cb06d6112c1318e9b002e150c33980af0c6219ec1498207067e25ec89384570d6e191c54b433f867e3dfc22b433f97ea287c7e38a9885ab0e94645419587120e1478a8567071609d40ca86ff05aa0cfc25e836f0cfe0d0424a88f68cff30fc2d588e50bcb2fd491088ec897b065437f8389070a103c1c5856705aa23d424a890a867f103c4bd8a7f067e28545498abf14ce440483785c920390cfe479833f0cfe3c2216ac1950dfe1b9c78a8389070a0e2c1b7840f05aa12f434885e50d011a46497833f92360cfc484468191a20e8c49145e594fe1ff461f44bd91e61c842d388e686df065478a86d912ca33d45fa895e85ab259c4bd8f6f12a9065678a8389070a103c0ca82d512f6103c39c42d587120e140ca840f191604bc1c5838511ea3f5c48e4195832a0b541b743938b9241ba1b7c5670b823c541c4892f070a3c542e4891b072a35d216ac567032a17042e483890dd20b541c990ab0cf60dbc7e285ff11821444360892c86df159c0ca85c10b920e241c2840f05aa0dbc855867b072617a42f291730716169c34086830d962ada1b7c2d50ace06542e085c920d20e241c29173071612f44e9885d1e9e12541c78a2b198616048df840100b2164c889836e897b12f41c982d50ace06542e0906907120e14207838b0d9e16ac3408cc30b02100402c8fd70ace17042f285c920d245cc4ee86910e823d3c25d83a10c3e44f44e346cf87260b543748567032a17042f485e50b920e248b9838b1fae20947e288c12156278433d86ca8cff3b6c64543938712249c16ac567032a17042f485e50b920e241c2840f22e60e2c7a78f5d072a42ac340867b0d960b54548867f0ca62a3c87f8a8c85ab159c0ca85c1187e3d742e490ab0cf63d3c3748f6f05a90dbe1a68f570d210b561ca8399032a3c542b3838507120b542cf836f02ba1ff21b7d1bf11ed0b561ca839920d2112c2b3917307160e241c2840f0b821a042f285e90d961d14910864d12d60b541c94195870a159c8b981850e6617242f285e9115a065400f86cf0e7a42ac33d873f06de30fc7ae8cc30d961d142d3864d15211d163268a848e7f1b3c1c483850e7a1ccc4568927187e169c66189228e7b0e241c2840f0d9e1ccc4568cc30e73259c46889548d9f0e1478a8389081e25ec1c287330b92061478a8389123624bc1b7c3950d9e0dba399c38508a2159c2ce472191e630fc47a46a7872a0e44485440f8bce2e6437d8729081e1a9a38fc6e122a51c7637082fd1add1b2e16586c28c7f1a2455a44c9968a43945a6440f8dfe159c2f38fef17321ca426483c3078a16fc2848451081e40643348195196e00ac6b386211fbe1a922cdc63f07d2175430185370b351ad62ea8ebe8d63159c2f38b990df611442ce46af986e33041a1468b954e1a2c57e46a7837e0aca16ac2c905aa1fea348c56722e6322c1d286410d1b0374845459b8ace2f5c228859a8d0f1cd411682bb10e113262b385e717321bec3948f29037e1f8a226c44d09911a0606e9078874b450c2ea83a48cdf1a4c7f7465d8bde33ea320c139027e00c2295c1a10a55136608684d8846b0d7c11a42a389ea0a8a12ac46f04a918fe25791f6812302448e1463b81e6403220bc10f082d001e08780068c6b07e48cb4629806a46ba2fec2af117517ee28486a68bef01ac44245eb86aa38b22e7c6fb19ed02360468c2c8b97157c8da44db8206136a2ddc1ab0ed10ed61da8e98897f186425f45af8bda35622c8cb930265162e33886770a1a2ee22bec0cf02161596052824a8ac7157c2df81968ab7015c7a4452b81d6074a293c2ad1b6114962de8f168a471b6c5d245158282322a282c7050d963f5227cc12f194113de2f38b9b1f462fba276c6830d6d0ff62f583fc886f04fc21b858489d710942c044e984561a92273cce90da62fba26cc50300151316128800b20050f46645855f07a21602249c64b0c1e469a248c2bb0495115e893891884f337dc63082791c55113e341868916b110865ae867d16b5105e2818eea88130a4c1c291aa87cf19dc33882b70d510f968ea86c887a3180c5508604879f0bb418643ab87560be463f43a78bce2fa21d1cf4f187e0e5e2fc83d887271b0c51b8f4b0c922a721bac3750c510d4630686cb1eea19ca01dc03b0dbe464a1a0c2ed21510cfe378839905d61c742e68c951ffe0dba19dc41d0af90ce634490c4866f046c33b43338dc20bf417d8d6e865f45dc8e48ba8864710c431c409d813a09e462442d985723472163c02b005e2cac629844680ab015403c42b39d0e1ca2153ceff053e125a0a8c0f707aa0da40a842a5811e07bc61387b0853f13f425c42978ab621ea146ce390b26391a141c1b903d2033c1e342818192034c0f4427384523d4a130c1231d8109766a58d32846b07847aa422586b208ac1d78b308417176c30484ff0b4107c61ad81410b061b8c2b18565050107463188c910c32)) (q (ReplayFast.packedGroup 6 0x13cc3aa401184ea0a6c0088d1102e605b40bb8c81197a2e343b08f7123d100460d28038800300cc3028001002205b471280330c0a00440b6816b051e09d45894011806a000401988131d6e061407585f5032a0e2c2d0874f008e004416485a109fe35c42fa80e5002a009404581451dae32cc6858ecf0b6213cc2c84035800200cc6b886051d6e17d40ca8385071200f42d08f0f09fe011c7e78677002217f428990028023391c71f803519b1000601988131ae2181475b81850bea06541c28389000200f42d0803709fe011c7668cff1f9e06b4843876d0f5a010c1e682b9057a00443428ed10d12174a021c4ff098a022c767403d82ba38f40639003079100de6b885a109fe3f3c01e80431a1206b427980370f4a024402440439ae2168427f8fcf007a3c3c25086770352421c3b68f1f0f5a00dc7ff804301222ffc0bb8e72808713d42528ed91012136201ece1919a600d60d6806e800300cc30285f5032a09d400084d705120a4401a81ab007a010c039805f1c3201bc66940739b6e3324037c5b109e62e4c843405f83de096c3ca8fb91f32472c8438049970205dc66f40439c1e36bc67f81ef1072421a01ec16d02d6399c14d81ab179e017c0798e73011e16c42798b84806b3a7c7498dfd035a16c427985d10f9a1e947cc8091210e2f640b58ce6800300cc30285f5032a000474f81ad006a339c2d09087008e1db474987ad006f16c427985d0806b05b4728400184a200cc40986051d6e06541c28389000200d48b480371ce616c408c8912806f00d40198605032a09d401e816b1cce3bcc01b8bcf1cb23bb473040378066065401b403d806606542d08037808e399a01ac0ed053606ac01988130c0a3adc2fa819502da05dc2d084ff006e00f401a8043008f101c77f8e23073d010e67f8bf107be376201ecd0917fe06346f14037857e17dc90d4035811e16c42798b852146017c5c04001853631dc62e817302da05dc0008c2b16d6421c0798f1f21461d0c27984fb20ba31c463c80bd188d00ce019803518ba03ac30080351ac606842ed85dd0bbe17242fa819507160e141c48275012a135c1448291051e136c081803700ce01240728295007a20ac0be815d0792443401c8c93051a38c46f68d971c6a045c021806507ee0a9201ec295034200b4089815702fa048434083c9221a00e466c806100e500e607b81d7058500de0c0818302ae20aa01ac0330c02176c2ee85df011e03ac2fa8195071600d402f8037007a30e464284d705120a44147882b09b635fc6aa8d4d1aba044c6b981ef007234c48e5403d8bea177c2ee85db0c0200cc01a8037034203c401e80471856421c3b58f991e3e3db43be874303b201bc62a828b20163102037c3850712472c1ea8c4118ce0a1c11883c9189a0c9462340478c0200d403785dd006617d42ef85db006e00f40bd805f01d606541c58385071209d404a84d705120a44147882b09b6040c00f811301ca0a5403980471f6a017c0478ce71d2637f46d28e81210e0fe40f7803919d901ce0478ded1b2e38fc71a8cd903de213c843404781e206841ea81d920261df46648f99210d00f61c2838902ba05a41e4800119360a24148828f02a100de0378195070a0e240978117006e05ec034815d0b2638f41e4804701e200f43be877b1f723e1c03985190232319c74584db08d63a0208cc6a7052e24c2023c08f1af235ac0d58c3900be135c1448291051e136c08180e5052a35fc6aa8d4d1aba35cc1fc84f103de03cc7c0403d83422d9a01ac0330c0217d401e80471e3e421c01a403d8bea1804019803d022e17740478195070a0e243be877b0ef23e647c39087023205740b783c916d62f6414487b1176d04665c08c2b09ae0a4426d8cff199233bc1fc80430e5e08e466740478bea1804019803d008e00d608c81a103a603dc01a816f18560a3c66c4119972e05bc66240478f2e045c01986010bba177c04785f5032a0e141c48061035204640f684d705220a3c26d835907921dcc0ea8d7f1a9a011c6b941d583a6075407b86a71c6107b61c2838904ea30e40e980f718aa0a14626825b1fd6319a08cc1a90bea046461c81d301ee3154142828b189a07bc6204119825e051c0bd81a90bea0a24148828f047204646a684731b2d04660f781ed1b7900f60ca83ad210e3e6478f877d007a04640ba8b6b05120a445db81ef173d046600082890522323c0f78c88807b00f41d681a902320184047823f02ea3214239c0f703a508fe5b584d70522136c5f88b9f008e2f8201ec03502ea00041478c92806b2dac1478bc08067180407585f504ea00cc11f81a10a5602843be803d006a3e6484383ad875a05a40ba8b80875b31f40b78b74847f18042fa823f210e33140b783ad172d08fe3b284730e96090411f8d5d20be3532019c0330cfd1a0637f8f8b099500ce1c5827502ae358c0d080a1006600f40a28c9681d706541c2838904ea322c20a84db01d646ec0b38b1281d7105477983d10c02322c4568f7d0bea03ac0ba8d23082a17d464583d11efa180477980eb02ea136c62e8c8b02ea0f4430085f50cff337c8438f990efa14ac6b14297874223e2075c4db01d63be48df83c9052e11cc84383ad170111ce7cc8f1f0efa1d0c2958d89172d0a5e33f8b7d187230ac6388b6b18ce31bc84380f109e23e641ef8a5d188e) (ReplayFast.packedGroup 6 0x57437f80470bba1ca480180b51c0e0f0c75b8d710b423c3c8d9850d1f3a00da023d1e5006600441c58385071200fc02391270396010a037c0710c09011e7a58047025e00044bd8e6f00fd011e0378389070a479402385dd007e01cc023838b0bba01bc174830b11e901fe4aa85a9127d01be1c4838523ca011c2ee803f071601fc021c3590085017e02f8630808701bc01282fd008501fe019801100e3072c8934047870a06548f2815d006600441c583890c063adc6b88c650b42416c787856b09fe011c03f8073072a01c400a80d5011605141e68c9c80ff1bfc3949003078634fc01b4073902201c61ac804280670e143f78359006501264eb85a913a900d637086df20a100ce008838b070a0e248f2815d009200cc01a804305fa416c03785db039603941158b95166100d6009801f00ce00d2037c15d02fa4644025c04b028901260f1860b02124642021cc7f1ea60ae41e6836f200500ce0ae86ff0b963df420a908b0e3e0122008c043006600441c2838900de01c417482eb1fe228aa038c011191604bc185803280df0044645812f1fae00ca021c03307120e140088c8b008604bc7eb885e808701bc30b80110db2422c20a803307120e1478a8411191604bc13a804300e23f5c53e864d1e1101c67eb909314f501be00886d92116105420283891916172c2af87f300de18846f58f1903fe47941e88071210a059430584db05260b24826407187a210542028c8b1df244ac305848f02e60922037c6d92116157c9108bf3023a1674030d12b216900ce1c58389070a274c0088f1513c6209c4128f7d13ca105401989e10086209c4128f7d13ca172c1e885c91e9e0e844e38049a37e45347f84043882a322c2e584050086059408e860b19322fcc80b40438db210542af859d216a177c2ed8ef905961b22019cf5d0cb2194c4ee922113bd00461c489231e2a0e24000804323ca0e240ca80111c4601240ae8389070a06540248e3d0c0635c430285311d6e1314019405f97e6087431c40338c06150c1c480328093180c2a185311ae23adc2d08f0f1dfe00cc37d8729200634fc15e80378cee1a92019c6030a2224c4497842f125900462ee838912620e2449180371e960e241c285df0bba00fc0ae86ff00660042021c92f0b52247a019c001071200cc02185a9125d010e1c4891e806706542ed85df0b9214dc0218537071224bc3f98033215615141318e32806f17742e4838912620e2401b81191e8e23e201bc38507122432008c5dd071224c41c480110bba00dc78a892e806f0e241c285c9121a04647a7401186b20042019c92512563544490401187120e142ef85dd007e057430581e30bb617240ca8011079a1dd407280b722aa138404c887510e621bc33b85591de221e2008c5dd02ba0e2411582c906860e3c15e86c71a9d00061c2838923ca000405a8011007e00cc01b890c807303540ae85cb191610548df817307fe00e201bc389070a479400080b5002200fc01b40439dfe29142cf403f82ba1bfc035806d01b6167c1e686e3168d00ce0088033006f0d648f280010c06182c05a85db03c600441c48385032a0664021803702ba1bfc0bf803f0092167c8b282b90a45012606a815d1e960c7c1c2819503320e24024801b080e0ffc22d840b0b16137435780af04560b241a18293057a085436380051bca351468590751c3501260ae803d00fe44aa01fc1e3007d010e0ae86ff03c6172c6458415211646fc0b983ff007a00fe1e680e50132022c5b140338022057437f80010c16078c30185db016a47941c58385071200cc097817321f600dc2e58415237e0ffc01e83cd01ca0d1c3d48822807b035401cd1130d0100de1c4838502e643ec1c580370bfa0f3461b82b91ea60bf44158b91052500de0b9815d071645545988aef0bee05144158b91002a149c1494033802205747a5831f032a0e1400080b50c16180c2e491e503320e2413a8033123a00dc01e867b0072341c6948d40807b2474855891a80730e1401c8285051e023401e84ef007e045c3b98ce719a630ac07787ed00e100fe6958cbd18620e741cd811501de34ba01ecd0d1a52351a01cc3850d8e246401c86831c9500e63598d470ee6343201bc5fd079a30dc14a82b9057a1b1c48c80371a82347c3598d46806f045c01b8d071c2e41d46f04037806e33643598d0c806f023c0d490870eca3ea401b84ef1a5e03ec6e08d2d1bd900de70e8d2d1bcd00ce0ae8c8118fa32c404781a9210e3e6478f80330bfa0f346498295057a03ec85184ef196900ce0ae8c7d00c2326c0198b7502ee325a019c74301ea1edc1548ca3196a01b4659808b091245e431d8c92802300041c48f150c06172405a801100663ba4837897a8067242c61f8908802300445218c3f14810046774892e80030e140ca91e5033200046918359070a06548f28199000200441478c310516345401f85f5071209d48028d2b006634440d280a0806700041c2819523ca066400882851a3634ac150828f011a30c41c4875102e605b40bb8d43190232f42d0874f171a47a4030804701d23e640198d38806b05140bf4011870a06548f28199000200441ac8d2280230e140ca91e50332000468f85f507124014695829b1a4600447fb875102e605b40bb8d430b421d3c6408cbd171a011c099806101e634e47cc80930067))) (q (q (ReplayFast.packedGroup 6 0x1a4033817b025e0a3c7598172851f04bc0368067093615fc147849510750a3e6c9883d0ca620d2057c1cb0fe201ac03380af048d0a3675988a685170a2c01c801f00260d6c0a2803e851701b4033849d007e150c1454287a1822db20b9cd931079036606e806d00d241e42d040cb80720d6c2b88013003e0514033806902f601b4143403f81b2032c036806900ce483c0bd401d96de007401f885b00da019c83d90ef10a900760b9801d00d2019c0bd8f15025e215c1458f1110910a2e0a0868c82e7007401c81731916212478a88d110ad00e6033806900720604036806900ce0a1e2d08751093900fe2ee8d7080731c4c785806900ce00fc4408039228e30bc0bf4039850e00e201fc05d051a2114145803e851b01b48df403980d2019c0c087f11e1a35c42e485dd00710a2e09781411b2620a2144c9c119c50a1e034806b0a4601b48a48cbb0bba43ea142c67d0d6d09e62b0877684ef0b84002425584aa2fec3fb8eba84c7044c752425f8ce219dc15b91a284ab2dec12a8bea84b7133c6d6423fa20a15fc2ad42398df603ac2cf408f85fa023a10ec69b014d08561e291c884171bec1df80a70d821b0c39283c1209907f61979177014d07be04b8d4881532d247368b1a813b08e404e848f07fe11842cb858f01c60574054409d891e013c1ff823300ce07bc11b87352256118477a844b2136292c06b80e301c208b401581fd03fe0b1c2b186790abe3ca42ce90390dee0dcc64581710416027421d800501ce39dc7298e7917121c5c54d409d87e63efc28b8213013a08544dd89bd1efe26e210acc59228209e45a581130ca21a2a04ec3f312d2355c1ed809d189209dc61d41ef809e123c11483ff209e15ac8958c6483db16e42838a4483b3034c1c183cc83af1bfc2cf90b50dc607566c68d9c83a719042c241b18dca06b62b7856d006106ae0dc81e88247048c5c841a99722207c31b41a58452090a0d0c7350ce506560cb837e831b06fc1bd87e282ef028c5f7406180c23c3a0b7c5a90b4e268a0a8c0051ce904ce5718f47144504c6076902882332d743238b56822f1c9c8bc8728822b043c2a94113889e108207dc53d01ef1b24270810101e9017e02f82131eed03d6270873109b903ce2a18c9907ca180a078c083048503be4d786df190500061c2801101de3c5448d82ed000221344a940019e2a00440008965032a2574077855901e204bc079896d0c1e438c12f893d1cde2422079cf15070a004448d80ef23b63c540088001032a25944ae855901e6251c07a8411214203dc5bf897281ef3bc42518eaa81eb3c5400880f3128e06544ae855901de0e1448d82ed044618dc4b986df1de23e5c2e48c65121103ce78a8011000225940ca895d0c7210442188cf9214103c60088f1501de0e147eb891a81df3c54008838b11e503ae37d83ff0cba118206dc0892321023e0ae88608023023c06d80111fad036e1c2800101b62452074c4311921036e1c280db0022023c39585a71221036e1c2808f00221cac2d5890f24422fd448b40af857e0f72047c001071623ac04785ab0b4e23942f288e6811f0e2c0478ee911c1023e1c5808f032a0e2c474801106b202bc70888e6815f1f9c3f491bf037a1052050c55f237e46e428590990b01024e0dc91c8811f3d44472407fa22600c430f8ff08067195c2824011825e00cc645801100fe39bc47e407f800204bc019801111a239bc480406f92ce169c4aa40338066439a023c64d127500ce019812f1916000449a85a90002252a019c12f1916169c2d58932802300041c2801100663ba42d3891480670e14008812f19162442008cfaf000206541c480110dda0c7c0978701070a3ba464589f5110e2ac455b8aaf00661dc438383890c922acc16b808902b20854109920a806744242e68f4e802309d41c882ef0dda0ca419583d907ae1c1c18b80f705321dac39d864d058900061c58385071209d4000801100663c5403780470722024c057808f00fd02461c9860280ff010c0978c8b015e02441c8807f12aa15d4098878120c6166c2fa85110a6e25241ec80a109a502461c88090818f142425c40af808625ec89381cb07261812049c06f008e0bbc78a838b01260c2c479409380de00440238391070a0e2401980430716395c048c8f5011f0f6419f8e40811b085416b86390d86084c5bf86c900e7136c20440718bb61812023c38500220e24019804300de24741cc8393008d01be1c280330712004478a806f070a23da037c043121601bc2e48e411211011e761860480871bec2ee87291c0e06e4159403f80d2019c0bf403980ba211483788928067057437f8033082a421477c8070806700e4019803f0a6a150c88791e507120e141c5806b0ea2010a01fc0330c16023416b804705761b1a01cd1e500661bfc1c28389007e023401c85dd0ea201cc43b408d80660e242d0875118a100fe8f2838b070a0e24703803f008501ce1e682af1ef101c66288032808f1bfc01980390bbe00dc16b86c90a92150c0cf40398c0616742a18569073d00de27f83ca806700cc37f80010bea06541c2838923ca05740cc80370ae2322c7be841521160f448df83ff0bb63be4230860b08c61d04247803903c605cc2d681b1079a03941a187c70f06009c04c808b1f261d0c0238c330c522e3a023c32119d60da466a4037a3ca) (ReplayFast.packedGroup 6 0xe7c18bc4090b0d02be2b880af058a150c0458c9907ca180a162c6490247194449b40af8246194427f83170ae202bc32882c509fd05ce34981728bcb056404585e3842a173c2e9c40901ca150436444ef9e722bba162c3590112475c04582150b9e14cc2048c4b058a093483e819b20a502be0578123062e0282057c4ef0ca219240918571015e2bdc3808adb187d13be3288649024615c438090e715b60d6404491d70b95053618b84ee815f0be41ac808923ae022c37f815d062e39bc8a48c7f029a08a42998f3f1896117422d8059077211241308f8f222e02bc75445cb81120d6404583171cde46448819217011e45a4154881f189513be37f84ee858b022c16286c88247172c04581230ba605748dc82350549048e1c381228ba7172c2e685708ba30ebc2f583550116140c0728235021240922e6c2e10bd60d541f985cd23ae0aec908412386aa15c417085eb0b961bfc0ae82250d92022c1c4850307360394084808102f2015c091909e8b9b022c364839b07e5172e65685708b7309bc33a429b81160a6c364456f87620ebc299c5330a8e03922b6c3c301c90ee61dc83bb01c90dae2b6856f09760dac2e1413b828604ea02ac4dd00aa13822d8d031020212a22c8c08b0a7a3afc1f285268b0f1524364446388c6161a2bfc2d7208515862b085908187022c06145718c92163a1a1c353011605740448225046a46440ed80e508ba3ae41548f3e862f157c0458359011246fc8dc91fb086e464422e845b0062135c18b82290495066e1a7808b02ba02240a4857f0ae2116c0eb411f823e066a14bcfd90a1e2e9a061c0c302ba0d64044919103ca078c0ee829704560d0c8a48feb04950a5e045829701ca117479f40c384a20f0c06145ad8bba115a2bfc359011215c40a4808b0afe00c409b8868827704ec01844f585be0fca26dc4f5052e136a2cdc2fd22d51646211909e8b1f19344b5458b89ae3c0a2c2c64d167d15fe0458089029215c40aa80308ae308a410782488293085c0a4455b868e0752093c12715a1151615f86bc8a7f4334467452387b2072c291452b9ff224ca293c53d0c15148e7a086048a331a0c8e745179bd609c2282c2f9038a07041b9834c807f1a4c01f818a89ff3c5427944fb84124272279c4f3127913d62f1881289e72fd449b42a18df62da206ec72505421b0201fc0dd007d13be8dc91bf00ea44aa26dd1d101c913661f88e0a88af115c3924187819e061a26bc0cf1e0d132e2f780e4898b178c39444a59dde3da4396449185621242239c24514f209220fec5cf03f90f3616f83cc847f382426f4013802608fa0f7c01303dd075e00981d68363004c0d841ad802606b2105c0130415115e009845683ab004c0ea41d38026074a12dc01304b501fe009807e88c7004c2ad41178026045a227c0130c81017e009805e81e7004c079403d802600f221dc0130e39108600984d887cb004c1f244098026411219bc013066d06f600981bc83e3004c0f8418f8026063a199c013066502de00980b6858f004c1634261802609820a5c013029507f600981fc87f3004c7ce43f7802628ca1efc0131191002e009800a87bb004c26543db80262fca1eac0131b590f3600990468797004c8e043ad802646a21cfc01323c50e7600991768737004c8bd439380261cda1bec01323090dee0098ba8829f004c0a74375802644da1b7c01322790d2e009853e868f004c889433f80264252197c01312c10ca60098c52864b004c7bb4321802640d218bc0131b610b2e0098d3e8593004c5e342c580260b2a161c0130ee90aa60098748854b004c3b142a180261e1214dc0131e750a660098f1281cb004c072429780261512018c01300610a560098ee68183004c2ee825120060f045d4854901810a4e30e8e6885230ad40c5428f883e30a444e428d8dba1b8417a818b0f2620c2145c0f5015a006c78b42878a7a02d2106c20906e9037615a826f01ba467a01fcd05007e20c20b9c84302e61b020f6c4a31ed505ee00986930d82210c72286250ce21e1436c818a82e7004c37e903f0f0a1c92093cd7b15b1046e2518fb281bb1b6c52281ed17ed036620f8dd28197004c30b84b30cee09a406581ad087a3242065c4b30c2e19dc1bc9192815f004c8c9819318e612cc1be83370cea1d8c2a0806d81561382035cc8d0b7d01a657090d715e9019e009811a80bb004c10790950c3a06c201fc61d212100e63498cac8047043c81940138026019c0118069024e0fbc0094023802601ac033835f049500863718586803f08645bf401d8722362c76f401380720d6401c805d002600741b2888e803b00e4009801f0026017442282870072004c02e8845003a00840368069047642d4319402180ba222402e806b00ce33341038209048e0b5c40c401f86b620a200ec05d00262114376870700ba193444640138026007406580af02e600e41b2835b040e01b4033849b0822007c666883c803f333441d8d851069004e009803906b602bc010801d019605cc10f823b040e01b40338023003e410c06e80d9108618840bd849b007e15fc1c2910a82e700e41ad820702e605ee666882c82e701b40338faa815f00e4035806900ce007c009828b015e05cc1ad8247041a345c21a834a82e702bc14580cb003a00e41b28173114a22844538653051905ce01c835b06ca)) (q (ReplayFast.packedGroup 6 0x29ba1cbc0470092074c023806f009216441cb844586b611121cbc591009230fc29180610c9217941cb821313bd148e0308649120501be88b8f8e8093439c03780490706011c2e590e70b9a1784024808b029e00b4030867f0a4617942b58361155618fc55a90c92156462455743618b4e0d822f2c3991d6a1a2431e8ae911dd148e29190bf14a6295c52683a321ca43242e4905914a1178687385cb00c219241cb90e512be169c2fc8a5510822aca2e8cb270b4e2d0a2e6c0470a721b2436088e305c6142407a45cb87020126873806f21ce1c042c880610dd6011c04587fd0e361924344863d072e053c4828ae9009223ba1cbc903167a0e5c5614591808e01842c6c0890ab70d7c170853f849a092c8b186a28a57071c0e185a08a47290c51e8fed147511160448141030606de0bf81b703d10e7e1af82e11f490e6e29986c48553366c1cd4047808e0aa4162437d843218cc370837c8553086431986e101160df2024c2f706f9011e15486510c9227bc0248046860f0e5c61f42a98552011c18384950dbe4832183c65100c223ea154c6490ca2011c0308af11492084e1758f970aae1252024c21322be022c37c8332808f194402386510092023427f4049a1ce194402480610e02022c15488ef088a27244f4838113ba030485c8de885531944873870300c224cc18382a9126d0126291865121ce0e7c477844512fa01242c8825713ce2ecc25084a307d227aa1cfc70300c213fc4998307873e081c31c86330822183461e8573060e1b5a291c6510a56439a27bc15904590e5e8378399072d136e0308a730e1111de2ef83d0831306245d58bdd08f62f9a21fcbc9179a11dc72f443b889e322a1eec2510bba407c1ce439f999a23ea174c3990a450aa629f88fa83370aa41f9415590e2011434e84b8829b136c2f08456815f14bc364406180c202bc1748155029a0e7c21d843519521d0468b8efd07ba13dc318812f11de0ef40cd860d0cce19344bf825713b110ee21d839f815e01840aa855f011608542e7845b22b610248af86f901ca00c48e985d0837700c41ed8d8c833719340dd4155873e066c057839f02aa01821cfc39f087702bc174868108890e7e05782e900c21c0404582150b9e116c20485e5073e039436491d30a22156c3428c8d082203ac4f48cbb0b92179c2ff8a0a880716341a642e9815e0ba420182e9060a01840aa80ae866b093419a824687bb022c1ee8161029d0f7637e808b0c72084421d916c82ab022c1ac815d011239bc0c08ec502aa10e421383dd05920aac40f83438c5e2bba0aac15d01120d640c083430186127c0868155078a07a21d3c2e323a50ba6174855f015e173421f808b085a0d1c7f885d107b50ba603085cd05d217740758eb8873f022c2e7839e861b15ac2e842e985d217342088061074e172a174c0610b9e0854045845b01ca02bc2f28c8d0b9a03ac65d84090d861c8c3648fa702120d640ae8179010231fc097820705d20c322e6c0af0c6218e404586190a5a1b7c2e8455b8dfa022c10a85cf0c7218c458f84090dc218641ed86c3149605846c3872322d9116e1e1869b207d1116326865113e5100e21a8ca9088a18e20aac359011618c40a7815522a90fde0a3818083af06b42df41bb93f223bc2518a0c829b1bfc045861716fe32440d58cf50df214b41ef83f708060be412f406182ba0d6437f80af0116053410d821100c2030c0448e6f030209840eb859d23e2116c0dd8347007a17cc7f382a90c5e127a030c0af029a084410d815d011601840eb863107fe156a2e5c64d0ca22b9457591b715bd05360ae8359029a1734061808906860aac124818104563c0c1c285ca8b9b0574057856f80c218ca296c6f9043600c2199c2950665118e29686068277186430d813a8537033c0718550815316ac054414d815e053414d808b029e150c2b581ab02c23f842ed88e28667113c2c14213802e10fc10986408537028414d4213a2be022c31886df0db2118a039c2130c722dfc03942ab811248520d5c61715dd05360a680af0116053c00b86f9066606ac30b81d4835706ac0a680af0116053c155833302aa0d6437f8ca501b615ac2ce822f0bee1d4436241ab815e053415583590112022c0a78155049a06ac06d42ab81160b8465686c90ade1732136c26d055633ca346c08b064a0f6c318468b8d2a41020e9c43503a51a1637c808b069e0bcc10c8efd0c660c7430c813b22fd174637f916e829b02bc04585d10536457c8ad834702990a6e057829b191a057463291bd00c244ac1ff86308d03022c179837c8cff35a405145f789ae445c2fb86aa8cf3366c7a641d3a2be022c31886df0c36074a320c08b0c7218cc21f83da8c7700c41ed8629885618c2312c08b065318e42158328835706ac8ab45d185c232b436485d10b9906ae17181aa80c31864030429b815e0a6c37f808b0c4a10ac21e83470df232941ac8031045631fc2b586291976453c0e3852f0d82143c896861704b518a677c904b0d8118960ae86ff015e022c31c863119221b7c3708619194a45b4115822f149632ec0e3852f0d8a143c896452f8a8214bc072429b8c4a10f4215829b0a5e3dea312c35502ba18c46489155075e0b847ad8cac8bfb03442fbc0e103d10a6e045834706aa057463f803d076203942a0829a898b1bf41e284c4873f) (ReplayFast.packedGroup 6 0xe44534474d87ce038c35746a5819e0344354466b8d42019c33580d50d491b3e30e86ce8acb0ac4173449189221594354473b95b62b9c5a04459880e11641f34263800a098a19dc44d0b6e1cfc19d47398e721cec592474b8a860872397c28b10161cba3a4ca9716a62b1c87e8b568e8f3acc5374745a3b22cb23a1c2f505591cfe40585a90b6f16dc8848395073228ba156c24d055a0922397ca9714da2d3c177872e8e7b461c53987048e77106420e8b0a8e73106c20e8b068e6f208412b886a8e67196475947319f062d3a397ca971be226fa2f9cb090be51cb6111837504bd173604191068233173408c472b81be03343634721889a1924405471fa406052c340471da21a363c466446588ca3a0a237c46f08d239fa38bc6a10e070a2c40581131ca91b9e6d4824a8acb034417385648db71184825844b01c616e2368c2e30ac91b3e88f867088d72f642358e8a8d97037c6e546c785ce47aa362c78704851ad637d869d1fa11ace5ac8f6116a5173632685cc85370a6c24b46af84d61a12353d20303a91a9630e86811e361aa225ac4b10ced115625a84548917107c596448980ea167a242c41b083a2c1223fc257123511f6280854e88f311e423e848b08fe12145ef448788c2062223cc47d090e120423c8bfa890f2f8c2438eae89071374225818888fb1224241847b08fa3002241cbf909063b4a2f9caff15ae147c576425584aa17ca348c22306ea0112342c0030ce50ade15b826a8d0319cc33a809b00cd12267588ead09122f82238c059088d079e0f3837a84ab2dc434041898312095221fc43f17a239c42388e628d031a24580466784ae26c232ec51b162118fe0718fb68c530ac43524623883a17e62bb86d10c4d17ce57c8afc815339b40548ade8a57102436444a99fb61c1207fc2bb0e4d02ce18e813d016603fc40043278432331c2f8428b80160fd2069c5270a7a1ad475f81e3051612a2060c5dd064e034c40d854301810c9e37d85dd07060aca060c6fb108e09442ee80c120fe0c9c655852a8be30d6c65f45e588121b1a037c21906b60224037824d0716032406a82e68b6316c414c45ad9e2e028a265c5f10995164610c8322855b0ab411645058a661b2209dcc83244e04ec5d643cb86aa0f2a1ddc3bb0a0915f637d85ac858f009c16343f783e60fda298c53d09c913ae2ef881a88bb1bec32e44458c3218a2163c019058d09761a9825c87ef0064425416f82de446a1cece5b1cc61194738416f934205bc2d589aa864f09442ee90050386416a16ec7011d66288a054c7010151076606a81d8829f002c7ae40a780161c2a023c0a70bde0e72005c64d001500461ad8ca08017002c00884cd029e011c045806f0b210046008814f008e0184044835b05ba05041c384450afa060a16ec2dd0016053c2f98e2123b10b76045804700de00420a7c01105ba002c0a784cc85bb00441c3800b029e13ac1ad80470016022416e845d0732210475a832703960fda193c63d064d11765fa8b5485bb1574298845d1d8a12740b582dc829f011c045806f843201bc1ad831d026e053a2e6c64916a913ae3248ac483a7257c4a68e211205004632680470b2213ac0058a1b03a6004462584390b9a3cfc03089cd13c2179422e855d144d173604485cc89d719342c885f90022002c02381d3099a02247ee82eb00c2002c02381d30dd612542ab8ccd0dae188c7be84ea8bf3193400586eb0bf218fc4b882eb19721c2231fc5f9008e00442c8800b0c7d17360f2835f0b9918fe1758f3f01120c2c09785cb156e41b4597845d0ab917e6030800b120d17362e585230289164632680470b22173421a8011189517de53285a714b117ce3248b3e8a6314c42ae45cd801601842e644cd80c219245354011808e00443a080470022002c29b80610c9a1732008c0470022488426645e185d642ec18444cd8c9a018400585cd0a22241c4788ee91b2625444a289710aea133425084a307d2256a2e6c90712c63ba22e5c1e518d50046326800b0022172c4788ccd12d6082446d45cb80c2241a2c8c00b0c9225aa2aecb9d04a1148e0c1811d030113ae5628a6b20da2d52224c2950b0613ac2274397838a070c39442d98be2422210ecf3f23da312a0afc1910b89002e008800a8093028c2e1400b80160124023808b1efa087462d83a71ab6056436f815f0149087610e8591008e002c1d38444843b011c16c83a704390b662e78048843b002c0248047011602942af86fb086e427c0af82cf0572471a0afc6fb01ca15742f8859c8017011c1d3800b008e022c0a780491ab605642b586fb01ca17c40af859c84271fac31840a5a3920dec053400b8092011c0528543011617742e7900304a23adc0058608814b012402380610b22084c1ad83830112022c37d85cf01261024159824b05b20874052409381262aa2109c049008e0e5c109808900c2022c37d85cf077e143429984090d8a312c87b90530892471c00c8bbc8a1b0f048e44213811614e483e8d5b042610221cbc59100c21bac38483970c9214342d3895e8a1b295459089ad17062aca1cbc649122d084e37d80930be2056c625859d19b615ac40f406f8dc20bd417b83250c61012602380490a86431c471850d0a863cfa024c049008e074c023804900de164422283970a4601243248b510426287a291c0610c92)))) (q (q (q (ReplayFast.packedGroup 6 0x6be030870a833f1934535417f8dd615c438341718d26210c3608e1f005e0a7a01fc6930df619bc01f41578d2600fe01f872482a70a2c08fc6931c8a173c16c84091085038e349900280832d3c5858b5721922cca01bc35b0005004656590d31339001e06c8aac800700dc0448003043209ea001c0370a2a000c00380f3002a3d943a54007806e000c1c3838b000e14e483e86c105c603d404d85090812238c33680e3000600dc36080890492010479f4007870e0e2c3898383000e0a2c00882050d1225ca003c003006e022429f82e3070e0e2c28a800701c70c6c032c089036e3282003c2e301120e1c0fd82ad049204dc09e861f0e6a0fdc340871f000e010424c403780061454032803704320df400a8f6522b900de1c383830716000c28a80650e26047c27f83c923ca038c2208037010611641d284650a6a054c361814b1c7a42d49014153859e0c8435f83f90ce900de22084ff04c611e429f80370a920b3c0cf40e381a63d9429e860b1d7e078c2ed814b0bc9019678a851507160e0c1c3806504aa13fc08f8271070e0e0c1c580030a2a019412a811f09fe038c1e483a50266083c10b8311067645d4232800d0a82138c258803102ae08f4361814b02a605f43a885a082af055c2b59119025a135c1c94133863a1b8c36e86e105ea0bdc0d1920304be00c4256807d0d9610241218735228a08b208fc1af09fd019618d8137027a099c0b380650c6612fc85a4065870e0e0c1c58515025e0c6c0bf84ff04e214541c3838309fe099c041817102ce0e2c7e48003025e0c6c0bf813d026e0c4c07184c307920e9419d846522ea138c7e18067023e15e41fc81c90b920194361866d02661c72032c465046e1afc03284691446119c14442678636099c13dc6f90559099e1c383830716000c28a812f063605fc09e8313079213fc133827185161cc44f6826f883a0f9a133c3a50676098a0bfc80b05162dfc13840e3870e1454001838307920e2c1378255088213fc0d7817f1f92099c18e86e30dba038c28b828b05ce1ce413d40e384de000c0bf8267063a0bdc041807d07060e2c12a83870a2a13fc0d784410792038a0bfc3830716000c1378255070e145427f81af08820f24153818302fe098c2fe84d70cf231141d2893884df14541c3800307060f241c5812f063604dc09e915d088213fc22f808304e21164071c3a508ca153406b80e309fa1a54137833684f709ec0b7445f871604bc28a838700060e0c1e4844109fe09c413183a508b30a2c397873907cf192c84943a588961b6c01786ce85cf0a2c39789ed0c96188a153ce3d050205e2133c23d0b99095610c86330dc20c720fdc7430639068600c82ac816713947e48482804331a46ff4003804202241c3800307060e2c389825501660c6c107821723f207ea059c38707060e2c01080890e26095400181a100b204dc05942558516044c00840b384aa02ca0fdc3df04aa1d32001c713000502ce24886730f0e1b9c124400380061a841c3838307921c0a001c02101120084001831b02fe0e0c71e8217041e055c19f866b08b2126a001c1a100420224189800300420e2c1c18387074a04dc09e80b308be00bc30f81fb054e0f9a001c38707060f24001871680230a2c4058f5f0409000e01080890006099c10b820f00420e2c1c18387002205fc14084d702ae019c35741a183420c72133c38b07060e1c17340038042022409e831b062600841c58383070e04dc22f861f03f60f9c0018681044e1e1c13391c504863c143728ddd0302165c24b42718b6e202c13885a70ffa1d3a22fc66b0d8909c62db87210952202a12ac61f0cd5081614589c505162d6c54f8acf170629d2010c71304e20e0c010838b09fe0864102828b15f609544d28e9715010b9e18e86e105ea1b12138c0211dfa13fa010c3870706008410c82710e260b9a138c27100420c4410b8219070e0e0c1c5845f06761c4c238426384c612042354471840e0f2439e80050eb50cee03c875708810b9e350828b07921d52138c73f00431c4c01042639cf62f4c23a8e8080cb39ec7428da118c6349c6e48d6500ca42da113c6730f0e0b9c12140038cd2000c3634021870e0e0c1e480210e2e08165bf8262800717ec00182270409098e131838b070611040d0831d096a11c2131c1a102820c72010c38707060f241c5802106760a2c350811310163a1413186370dea18641388e0108de448420c86d11d1e45c45568b1121d6293a368c4671d450cee010838b07060e1c3a9800503420c7422f833a83430e2c1c183870dc20bd435780cf1d361b440d0824486770f24097833b0eb73a0c74684671d4100860a080208e7f0c6c645402180420c72240c48108ce2f5239ec44d10161cfc32b873c88d33a842348e8a8eb32a5c12b89be8eaf111c36c81a28d8b1b1c35786731d361b120d7c80b089a1cfc0d742e79d360b9a3aac80b04c51a167cd84e485cf1854173810f09c919ae033866b01321a0222fc44b0db6102c22f83e683f7038c068868505ce07ec121447b88f62a0a13dcdf91b4209ec63146d18aca2ef412246c78d4a159436382bb0485199e04386d088f72ab452789a717062c3a237cb290cce2a1a232c46508de39ec23d8e8888cb3a342328e9c8ea708641114731952e2d5c5368731137d12d630e81a3834612d23a7ca951582) (ReplayFast.packedGroup 6 0x7c4262814905e608dc37e80030be205341a584ff00f202ca05dc977068a340c4b6406f863a0bd436e80ff070e07ec122808300dd02e600182190be20c9c37186dd0dc20bd417b842b087a1cb406a40819eae03fa028c387000635b4770867b0a2213742728fc90c2a01440568243005e07fc0688227098101467e4861500a2090c05d80ac80df159405c872680bb0c84148818a8023400c12885dd0d360f1c0dc90e0800f10fc27f4003870600441ad800700060bcc02e806f010213bc1888f528103000c1798fe70ace1bfc1c38219040a08ac898827b08a232ba037c35b000e04b4001405d80060bcc7f38567190e083c10c805d09de429c8ce405d800639946438217041e1bfc1798387054e01741158161035a32ba008c35b000e0044020c00305e60e1c7a980db242e08ac881401186b6001c001801105e601047a9401186b6001c0018f4b06b6001c0018c870a2a01bc03a812d002101be1ad8007000601a637f82f304320c7402cc205008308a411581d88023081c00880358e7201a2008cd950081001e1c580070b9e0d741ad8075101e00d41798237042a102428280070b9e01d41ae880f006a0854204835b05e608dc072801112da020c8f9806e806b00d428a800700ea00fc1ae880f0022173c1ad838700b213fc044813d0126087420485470a66092c15c80a4806b01d4003835d101e00444b685cf06b600d41798237042a321c20482070a0a01be79184fe806b00d40038075007e0d74407801106b60e1c02c84ff1942019426b866680b30cdc4b64035800e01d41ae880f2006173c01a84c5062e0b9a01ac007070e0302008c6fb06b6086412a8efd0c660164202808102b21be4265822e800f0d6c83380070df60d6c03a851500de0e4c18c820700220bcc2778c871ea605240ae822900620984244401180ea001c03783870a2a0d24008817108f6107c01a812f0af615643588dd3167100d61c38075000e14540378393040e02fc1ad831d05ea022401a406f817e0e1c03740bf8a2a038403a80bf034a13fa05fc35b00ea086405f82f3190e203c7a98149026e08a40dd40bf817e086403a851506b6203c09e813707b60a0c0c7802f0ad21bec1ff859f02ce0ab2141c219088618da05fc35b04a900d637d80ff0e56090c15985ef0c52354c393401f977e1aca003c0e106b60e1c00382f3003e0a4c1e4835d0a2a00d409e81371ea6036c1148281006100d6179829306b608dc37d8075070e321c10782170f22103c35a819909720c6433b80350061001e03a801f06ba25b4003864712ed001e1c380750a2a0f241ae835b003e03844b680070112424c20883a5017e19ec141818102b61bec39287270b260a6c1e342838df60a0c39343c986b6145400f80e100ea13fc83381a58882152c00287391d5e2c244bb40e1870e17740d280e10aba117475c41a59efa01d41ad8713003e0c642be418b8d2606940c543a589162c421c9c349177e2d645888b8716590d265a78b530692280a1c8cac7169e2a5c5368b83137d0d263ac8b4e863322a444d88bf01b2231a116c6770ce21a7c6d14007800e2b320b8ca5b165226c45c18a8681ff08b418c80fe82af05ec0ab81710db220c21a2c64712d90cee1c8899480430e4401040d58062035490391ac866f124c23d4011959a004456343219dde3da439340e18aba09442ee80e120fd02fe35b8d6d017d001e5638007157106660cc81bf04cf07043944075871601d2117c03104c204742ce41a59a3a1c920a9c219069e321c09b812b045200c478d855d143101d603a821901a72dfc14540758706145403a40ab8dfe0bcc22d85cf042a1ac42778dd501ca102429784e109ba3f24055842900620cfc0d2407582fe099c11780d300e9015637f82f3070e116c2e78215081e37540a980550a5e00540d141538a7241f417180f480eb099c0a9835b025608a411580750642321c0ecc13703b101d60a982f304ce08bc095921702920e1c37f817f06b6173c10a84ef066e01e427f81a3045608a40a482f30062039429780750106062219bc5cf01b641f414082c885cf13141bd422f8a2a054c133822f05ce0d6c190c20f070e485c095815d045608cc881817909de0762117c15302fe0b9c1ad83210b9e08bc2ee910e845f04ac119822f02ba0e1c18d81790cf21b22190c15305ce05fc10a838708b6085c1ad8320816b150c05a43218e96036c140853304390b9e133815306b6321c17386ff09de0814188c2290456076637f82f3070e052490b815d03b2453c0ea82610062102c2d141ad83b206b413d42e782a60d6c133817f070e116c2e782150102039400a82e70bba1d2c88742e780c207a406d84ff0e023fcc56e873b0b56121486a42a7842e083c17983870dfe1a9c1a483450c3a05840ec833e84cf099c09681528513052c339412d85e60e1c90b812b02ba0a2411581370ad604b41c18f00840b0bcc1a48ffb0409068e014809b019245d407a8539088d019e03381a300610a260a482f3070e485c09581d90452019c0ea427b9e02453c2e04271806212dc19b426782fe054c1c186fd08b61a4c722818b078a1b04297803e82a705fc0a9803684c7047c01b40f181e2039212fc6211fe108161798345070e321c1c18feb040908de37e83c304560d12102c34902ce090a0e4c429207a003a0dbc00d09b9)) (q (ReplayFast.packedGroup 6 0x18401940b9851602e406a8bf501a601844af8ec71299035605c80d301772fd40e940b981a62fd405b804b01720fd2019c9cb1436038c0198a1e817323b4481894d0ae21bb440188050d5a038c05c896f11ae30fc1cc8ccd1082364c1eb871b0aea16a47a7829d04fa03e426940b98afe048a05bc0d300460d02059c001071902a61e28408809701841fa40338dda0ba2011c02301a62fd4019804b035e02a40698389174e19ec1c082971fb20ecc03086eb01660afc16f82cd0d7222f426540b38cf60d7c05983f3044208ac3c384e903c2190c05b899281530d7c1708fa5079613fc2d588ae80970d7c0698bf500061c04375804b015202e450d8133000902e60698bf51d66240a054c35f17ea008c06982e11f4a13fc2d5895e8097034c5fa86eb01721c1477481268067008c0698701006602a40258118815300cc61f86e901a602ec05c835f015203542d584ff026702241248221024e0bac6c9832d025e4772093c061033d035601180bb006602e406985848153000c0698a1a8067008c06980bb00663d745a18ff30b5613fc0698b0d16860e7c5aa851f0a8a0d7c46187470bd6062405440bb8c9200cc9119092815333a405d403381a602e4019858f015102fe61f896e815300cc01180d301523d742e840a98066034c7e2896e8067008c05c835f01a602fc01980610ca6195c27f8089049a0b4c05485f7219a236a054c65309b500ce011803301aa0b4c1af870101523e9457140a9804600cc06a82d306be02a40938b050b563e9456841278b52169c7d28ad48153008c05c803301aa0b4c1af83d306c204cc2d580a906be0b4c7d240a98152049c2174133963604cc7d28ad88267106c87a91a71632183409940d5835202fa019c0bf00460d7c06a82d301a63f144a48fa5006613fa06ad0011f8a08240a640bf8172000c0698a1b000602e4011835f017e3f14001815301aa0afc3418e2681ab000c3808fa513d102fe50b8a09051e27f205cc02300970d7c1708fa5034a441a011c023009607943b380bf01a9012e011838705c2410c05082e1208607941a980b92322062c025414580c23d72011c1490116063c0a2835f1fba433c28081a10492093423b8022828b063c06981490e020d7c0a28004834302240d0414981a605247ae8e430e8d052606981490712390c0d4cfd31eba237a0a4c38900063d740a48e43143d05267218f5d0292260a0a2c00303ca02240a241a581060b7c12641a18212153a0a2c5cb0a4606840a2418f87ea0b8400586c90a6a32b434b808b0a9203940ef818f054a18120c7c2e100161b2429a8cad0d2e022c2a480e503be0fcc2ef880c819747d4065418b805a0c320c4c1bd237d05f6001909e81f303e42e3417183c20fca0abc17b10861a4c16d82d105ca1b041fc83b71fca17b41c0815682a727e4509828f140905364de89a9051e26ca0a4c7071fa630d20a1d1fd207904f62a18bae82770dd40eb41338fea147433d8850825b185c33b868b10e104ae0a2818281c31a2474b40df86aa13a459840db885a1602059c355016503561a981e50c161814280854f021208d48cc8242818344140d440bfa19e3f74087847c8177157c37f815d1d5102ce0598242817307940ae817c81670d5490940ab8d2621c2049c1df03cd01060ed81e1008102463ec8d8880f3070407240758e0e01be5bf800a80d3150c04840658312126427f405d87b606c202cc6fd01be0f148d64041a3ea010202ac3c50ad90146225904b0ce9010e5568acb09462af2020c69f0d3a039201bc257006337c47c8866280431d441f2401f9922002a008c3b51b45000e00880371e96000a008c35d00070e0c0018011006e0e2c179801f0a2a00840208043041e085c27781a30061010e01b86ff069e01646434041806e0d3c034401f870e004401b834f00ea0084021820704321d2400f80410009010e0218011006e1bfc1a780588087004403a8021022600dc179834f0716000c643820f0432085c27780310116208445f88c71e622312010c011025a00da008c38b0006010c1ad801105e608dc01082150b9e014402e80550022000c10c85910c663bf436f80eb2379017600182f3046e08542e780510dfa3fc40a1831b039204ec3108027015501463498e450a5e1792010c35b00220bcc11b80030086321c12a820f042e085401084ef006200a412f81a280431a4c722852f0d810046001804306b601d41c386fb0022017428a840f00ca098c09b802100a241f429c808901260b8c24e81e90566164c0c0402180ea0e1c10c837d0c4a02549038859104221ac010887c80cb010c1ad82550a2a0e1c00180110df601d40cc806f00a241f4171806480a30e44028826f09fd01be1c386fb00ba000c0998e45051a0a4c418833f0dbe452a028ca8714b62ae42378ede80870e2c1ad800300ea010c179812b029208a43c38051026e01bc407803183aa00c403390a7080a003a037c12b04520524179800304321a440a986191cd1014690b83c502ba052409582f30006145437d8387190e39bc2f8823309fe01e48ba8179090602cc7a64043870e103c03a838700060d6c0378043027a02ec1038977125e25b46e986470822014446e4043826e04f40978515070e010c189821900ea28641ed86371e5210442ab857b12a501be03a835b017201bc10380ba8167) (ReplayFast.packedGroup 6 0xec3fc804300920ea429a8f150d860b24045823b05160692021cebf1d6e00ec30185430a6a016c02981e50086000c37c808d19ba0e344ac81ef024a2c52021c1dd0076180c29a8f150092081c14580430d86000c90484088087012401d8f151d6e3afc301854300b6014c35f828b231e092c0b580430116076a021c16b1e2a00ec14581dd06f6010c0cb802d1dea1682029c3ed00920c5401d8ebf0c06150c02d81dd02da0004059905b1e1e12f407d8f2f0329012678a800300a601b4024803b00e648b41f2407380921b02036c5dd00a7180c024c1dd03c618040248cd101a614d401d87290e4a115c165851300e602540294049807614f430085430092016e273805a80d7186431b405b8ff201aa024c04903ba14f42a1819b032e005c8ae40498076034c02186010a6a14f4024836b0b81010e29a85430a7a25ec4b981e50c02184c344805b0086198202dc68900b6443c75a8a4e80b71a2430986ef21921c6c331838f072a297c12789591515014e04581fe807700ec29e86c905ae014c085803b07de185c29e91f5000618c407e86c10856048c07b838d037206d402d40538c2e00ec29e91f521c2014c00182d70c6203f436082e105c610ac09182a5038203dc1c6805b8cda06f2029d031007747d4029803b18f61a5435f84eb081100ee029803b23ea016c8a1819108aa102202dd1330a6a06ca029c03b0c2e357c02985872266185c8fa914303220de41444053a086185c8fa8c7b0b0e052c23b86c90c6232342ef815b1df500ee30b86310c2e18cc01d80e30c2e014c2ea82d50ace0862029c617025a33d40d8403b8c2e2dfc8218631027a36a4096400f80da0e0c1c2800f096600ec06581af037600bc211815e801f028c007840d00da0e141c1807d005e149425580fb043a15840be805300b60a2c38680bc82770ee44ac40bd895604ec05e853109ca144484085c9040503ee0fa8cdc801f0e1403e813b00da0e0c017820701ee03ec211800f0ac2104431a836f0dee0a2c645812f12e623cc6c184d082bf03ec87484dc814701b41c2838300fa00bc051817701ee03ee29c90e9001a138a03ec07d0fca41640b8407d870a01b41088cdd0ace1114036821b22e60cbc0b881930b8a0dfc25581c7081206842e9406d870a01b406586330c7203f436f86e10db2186c66e917300ba064c82c85c506fe12ac36981c70a5501b6100807d007712cc90e803b033a19d40f381910d2e052c297806c80fb0e1403e80fb02b216bc07b852f0277005438881a281f701f41c280fb20d604ec17182cf01ea14bc0c8906882770e14100807d01f641ac83e86c30d921444110815f20d214bc0c982bb048a091c0ba8fc909c6013c1b2828b19860b1c10185c90275057e0c890d902bd08862a082a5057a170c0c8852e8203040489f4203899225cc2ff90e515c501f61008383013612ac25780a30b7a087403e8019040606f210ec0a301361b741bf8203838e10240fd86c280fb429c1c180a3081a12bc04d86e500fa0cba05ec5ed02b2174a03ec5bd0956026c5cc85e911c610242a086c3017a01f41234201870a08742598cdd04ca080c10080990442103411285ed0a5e1efc3604225843a12cc25588e3070a0874259822119ba099404c85e90a5d08861c180a2843b0de483442198b7e18c466b84d50bae31cc471421780c21c1a107c6eb0c8500be017801b043d046650d811880c7018c00089aa8417476c06940639e2a000c4ff820b163a0a2c52990cd00c62c5a105cf4b00962c72102c0990116231444d8e7d1156481400084a30356384a0ffc0091041011e023908883f7143c391912c80af015c01041f19e6a18220f4c0031401036e8ad80da83cf064c13841df8de61bbc53a41db9b8e216208cc119143905265388bf514d502de30b8cf5016d03c61e680f0816f185c8fa83530702052411280b701221aba0c0c181075e0ecc00183811e960e240ed91f5004e005410f80d7013616e43548f65004221ac8d28fc7107d076e0f2838903020ec41d783b30702076c30585b90a0603942a486a483b705740c083b103ca0ebc305823507f106061a9815d03ca09740c041d99cd6131c62f41d7840e074e771870683930d4c0a641bd865e0dfa0ddc1f50a7206ec0d7843300a613920ddc53919e2185c13641b38d2a1b020d8c1f504d636a41789138835f07d4001821e835b081c31541ab8e6e23120d4c83f118a449441041a5971223120d0c2bd0d85067e37f859a81b70ccc14a80da833709e40d98582831f02b400b8053065100fe17e803e831332445bf81ab084e14b20a9cb5b224243120a4c6f90c2e05240a941718df203f431d41538df22dfc0d5911507be32420a6c45b05c20ecc7ec819b0d91052617c81338c6218cc02d81d48247052c36041198c8e2892006c053001903e62f98b490cba2bfa06aceff053e3cfa05cc057043d02de11283b3052e47241e6817101c9024617d8272807f15ac828403397a2024462f40239f7e462a010c0d317ea2504001828b01720084019802300c21362011c001016e2fd4069803f17ea034c4818eb301a62fd440380230ae100fe4af8903060e25ba019cbf501a623b2011c693041600fa010c0b91efa02dc0198c8b025e2fd40698e0b0042157c24a81268043022c01180d307a2008464c82c48067034c5fa8a1f1eba))) (q (q (ReplayFast.packedGroup 6 0xaa003c00507020a2c1c483630006032c3a0808503c214ec1af82df0306148c4158110800b0e241c0801b000a001c1b190030bba07f40498bb4800b1c0400283f48037006c016870104ed00b65fa8ff309fe1c0439d855f0ca2160464580eb047204bc0a3816902ce031a00dc6eb0e0e1c0400588430009001e90c805f000e006c1d9829706aa0f2c04e401b852e018427f8701000600fc027801b005a101c84c81b709bd013e14b80610e021184016c4ff06a60e040168e631ce211b40a8403f80c20084017802306a611841ce4007a4322e9c14b84ff0006105c0038021005e008c11e8486800f0ecc7ac9219070200fc04d8297003611845d382b1082e0ecc37e91ad000e3f2402781070d09001e1f58006807f2e9c1589219082e017c7ec83b3052e1bf407b8199056e026c8d684b500ce01441a380c914f200fc00b8064819307140b1405fa4322e9c1d98003004e0054902821f0042017c20b8e1480bf0d4c02f40a58006050c260407b86be14b40448522801b00340e8407980f2070414c40498d86037439340398bda408a014c039008600a41458908805300e41458049005201ec20885e080f7000c4794049802600e414589528053012437d8cf7000600e4145897311ba184c01b90a1123600a44ae4049800600e414588ef1302278c8508577141e01245c1869913b600a6007802880bb33dc072837b0d860abc393402980761bec01485671cfa0a847f78e4f0d3606fc0c683c7099e064c02e80e50436102403d810a802700e403b85cf20e6114c01c803b051601dc78a85cf20e6488400980c90116224445588c51172226c2a684a30a363b2a009d221007600a437d80130df2056405282e30d920424905406b885a01aa009c0770df600ec0ac915f0a5a029417186c30d920aa40848013148d02962e780a5099603940e18644821718cc30d83352415004e8af844f0c3618c4009863281570d8c0fe82e50d9204242ad40398c2e18c401c90ad1c761a4c055861723ea00ec37d81a700520b6486582b5078e10f413483d481fb075c06940fb8b56018a07bcb730d61039e090911881af2c3c4d382571505031e7318bd108ea03da04ece4907e500de176803681370d4c016409987022a2a04ac099012a026c59a83f500c20234530409b800213ec4db40999e2a2cea04ac0031421023e79b84ba80f3140403c407da1f227da021c03b0051003e71d800e807b03ec1fa40338d6e3eec2ff402d87120b841d9805f029900ae38380fd199a286a012c673018e19da00bc18b05fa329400b834302c2009401580170dfe3d0c7a5848f091a15ac8f8859d007a00b42278137025e462c4198231011e1d9c11582750986071c161803307ca0c3c08c401786b2005a01ec359040e005e17e8161195e067c0168017007a00ac01286ff1e8608bc285809d038e148c072810b049900a602c86fd0b9e0854014840900fa1b0c42180950c6218e402186e102c202648b640958b9e016403e91bf02ba016404a8c8d047102660fd8212812b00a422d85e28053369c08b84c3240a47d4045809b0052009400a8099004e025c35680590e2a0c7c7a5904f02ba0d646708d251bea39ac7318e2f035641d41fd84f10eca1dac3dd87c9094e0a8c32f820e80bf022c04a8099012e039c332881680b3000c78a8059240a035c1c791f500be21ac00081a881af01640918a191e2a01640918e7d240a035c064809b0132025c0018715063e1544092805f107e22e4455886b118e226c17684a30a3e0c2c7068d370b763a42092d1f511de219c10588c4824701644318059022f3c548fa809b040a017e04583f480b3017c02c863880bf017c1de83b300e5033e03081d280bf017c37086fd02ba45b202fc63100b3033c21c8427022e017c30d836f00b1017e21c8427068e1bf419281610ad60d342ce822b09950166015805900be1bf421c8427068e186c3728117017a45646608403094901660158439084e0d1c08b8123017a049402c8194824b1bf413291ac819f045c09180bd0dfa033c8d64123874e029208bc439084e0d1c1de811715de07548ac805f017a3da208bc3c307660e3c78a8435087210c437e86df07b6185c317816101a616742e485e70996021c19a82bf07ae2ae455e8acb1aa22ab2065c0cb0df60eb4023869f09950406164811681fb1334329812681f71d1432691e081ef342c73a81691965032e06880d70d3a011a007c00f0cfd02f68fa818881230d6404840ad86aa0eaa03acccd040e01d2051d1db16fd023686080d280fb11840758c6c80e7000c059406d9e6615f2029c98b06762672024c5591fde283a007c00f0b5900ee02983e91c7600ea021c6390c621864296403b8092010c01d8d6920ae181a02dd13b0c65014e02980430c09014e01d8053218e410c28782b10bba1aaa029c6f90006010c01d85df0bb6023466e80530d921b0c2a4806d054a016c0c581970276377c059405b80a61b0c33d8f150bba172402d81df0e3225ea02dc03b0515014e01d8f150bb6177c02d84088093010c29e80490bb245f48708f65007616c2024c53d00760124080800101fa02b2024c0430a7a438401d84e10a0e238a021cf15009200ec021860107ca1b2404a809b01163d9411d828b1136076473840438c06010c029842100db3c5401d805b8516203a029c6031d7e) (ReplayFast.packedGroup 6 0x144104077800a2d2203ac005150501be002899480d3001451c4065800a2a1a031c00510d501860028a2880b700144c54057800a29c202ac005125d012e002891a807f00144bd403d800a2602017c00511e500b60028908805700144a94025800a2cb2010c00512e5006e325804c800b0014010804b0035008603b8004803f179c02f401185f21b92002c001000a0044046802e80230084002802500de081c00f8411005e0c2436a8577004a018400890be804b00b4002401180563d740088005007e009405b803b007a013432c8906807b001400f803f004a034c8fa842700f500460028011005500960158f5d004a00bc002806f040e018401d8ccd120d0096002806f040e018401f802b0dd200bc32c804d01d200f4012824f00aa09fc03a82c111f10156030808d119500f602a8005007a1be432c804d01361a3202ac00500de081c0308055005d00fe0a7802a805b03f4017402b800a00fc01d80d3040e00bc4bc864d03a5008647e800501a6081c067802e802300bc3748074800b00fc5fa8011135a2c9c0108ab3005a001452a8399005601a46be8b22805700445fa8021156600fc593802d14aa0e641d180628043012c0158021000900ae5fa8011005a00ac52a402d97ea004401f8145164d00ae18f802c8043000c1af80211ece022465080570055004601f8bf5002202fa028c0890b9500465fa85a90b4e0134044805b025e014473785cb0021016e01780650b5201342d3802f17ea016c010876721bd01460448bf5004239bc0c18a6306be014202dc5a9009a00bc29b868f187900be02d807d17ea07a401786cd009900be02d8c3f00b61ba403e8bf503d200bc00188370b4e03cc475402f8e0200bc383407d800601f4475805b1fda239a03ec05b007601f204dc193228501f637480030139016e145805b007e012c04d405b807e2fd402d8003141201f42d380bd11d6274401d86ed013b3eb4478409b800642ca02acccd1f8e23da01cc0550072039204cd1ff00bd01ee0f2807a812b12842df805e809f2d8402f402f80060462010c04b007e072c01081dd03c607945fa805110a628fc1458005005e2624027814b218d013e2098a6a805f00840f28bf500a2072c51f809507b1008605d801b800a00043a080210abe10dc0d7820717ea013c182821f005e07e40fb86eb13e2026400d8050813300143a08a6f029e0c3c33b812f19860352027cbf5009e00143a08021040e1bb40288387003500b601f8bf512de1ba4002858d0e1200b43834095870a1132018c2ef0061024e20c804c810f237423f8972810b2e6402f408380da017a03bc28b23ea1be406d400597ea0012011c37102f90016002801180a2240a002cbf51206013403b801117ea01dc011804d03ca149c00285a914aa1ccc591407797ea01dc645812f1b26240a002c00517ea3ba453787011f8a3ba432c814880470e1c1c4807717ea013401082070046020c2d48ccd082a2952041c00517ea42f203bc38717ea23b2039c64f0099009630b8045004a10046484067883a0132032cd3d0041017e032805f000623a447f8f1512ba0234028406580963d2c4ae405f80ce019400280950dd2085c02f406786ae017a032c3890702019459c89b51156017c54581c9012a019c0708b3680cf017c5458067016e2cca033c9b500063e545074065936a000c507805f1f1a2ccc05b8b371d2a026202fc05f00ce000c032806f040e23fc66688e880cf2fd44ab4065800a3d7404a405f9a022572028cbf5125200fc02890da80b7000c50f405187321bb45fa8eb3000623b44a1863d0e35013e00189ca809b3c54279893d009624f400188fb011a2392023c613006d00fe145803f0df600540bf403f807e0014039403f84a6185c37d91f5007e011402d8e3b07a900fe30b86fb23ea016c31883d506ee403a01ec21b01a500460088ee8805b161438085a7007900563498e45009100462d480fa801b183c3098b4e80170d7c00591f50022002c05b86f90d0e47d4006824a80170e240054011820a032a005c00520ce055c32d800307a6002c00883811c520054016824b0162013462f821f035e03b40f58df50cca1dba016c20703e61e1c5dd8665137e2efc4e140159c5209341228d9f01621e1c62f81311be900460059067000a000c16f80111b3e46940654011800600340138015043d003616f80ca8017022c0f080ca800b0004002802d00160a5c1d98ba70086037a005c38100220d8c00583dd0bba09441f1846280170014008800d007e002c2188087093d002e0068005002203dc37d8381005a00fc06880a5001500fe006800500220e041b180f7005a1bec023803f009e002e2aa80a700160b72027c509014900fe2188cf10dc2063c11f400d800a00441c08363007e03dc02780470a06154c218800d01a5013e1c083630df600140088003021a04240278077018205c41af9118809f042416f80050df6186c07f804f06be090a027c6fb005a0014008838101a203dc05281030c5e138a01fcf7b0a8207f2016c005016e0e0400280d3000a08440028011005a12d48fa856b0a5900b600291f50c2e1bec00186e50606032c1af81e10106039a008c28b01ee0014069838100221bec0018617045a055405b81428057148c09540078e52143c39340058096001400180070042081c375801b8b1a)) (q (ReplayFast.packedGroup 6 0xe3c00a8d7d0175005606d857c801f005c0078c8a80232dfc010400f882a10b478a81390282003c1038011006214b2007c00f004615ba007cb7f001e186c02d400f80761054216815b027e059c0a080ef023a008c78a855f002a025c197825b13e216542cb8563001e12ec01c850901ce07c40768ebd17fa013476a40159e2a0084008803b028203bc097855f00b60bfc26789f10b2a013c00a90c9007d005600a80ce80b710542168f1501be10ea01dc0ef023a19040358001002238f40b280230abe000c0b4815b089e0e34014803b1fba433c03881870b2a3d5c078403b9e2a000c000802301da0e340088e3d089e056c0b381650abe00ec2ca8f5704960f841e6800700b500ee78a8415004603b4008855f0076016c37d80eb0b31016e31f83f3057e016a01dc0230022157c23083cd0b32092c1f986fb0075016e35e80bc8047488400bcf15000600bc78a800101f6004420a8c8b082204bc868806c80272de407d4011814248840018f4b0022322c09c8415237e0ffc09f8001002e1044009807f004203ec02d80fb082a183c208855f236a189c04580688023008c20a80fb0822157c008860d0142030c31340238142005c37f855f0002008c05682ab0b161d9a00bc00101f6322c2af8009014210548da8411084a005c8dc85c900c2434403d806981221122030c0e500c201fc872802080cb02744f480930aed0176049805c80c7033c07e830880930124015405f8ab200aa02ec049214100166808e43000a0146001802e800b017401f838100960e240288021000a0ce2028c389017601440c0802d07420db4378824f0e3619ec43880fb00ce08241a8862a80bb0fc40154051825e014202dc6110c563f8c02380f28037006c07d40118dfe0042021c0430131013623a804c80a7148402640498b4a0132023c6550099010e259805e807b175402f403b857240e201cc4fd011d00a60049020804f43140104019817619f435d40159b26034a006c0cf041a0342004c00900323d2c0048019007203ec0008015004e116c0068029042a02ba006c0090032047c010803901f60004006805f002a009c22d8493013e013433d8215073500e60048038804f002400c8043001200647a582d70012006400a80268053000c06880751f2a033a013c5cf042a1022006c00900321bf41fe800d0e22009c0668039081200a201cc043003100a60048019001a1c4401380cd08b602bc00082a10012006437e8003001a15840148711004e03340b983fd08b61c8c5f784bb207a0cf419884728053002400680190dfa1c4402440278dfa0ff422d8038802b000c009c0fb00f6018c7ca80e4801b002400c80430026002400c86fd002a116c7f782151cfa0a8435f852f0a6601740848f4b066a03ec00680350359004e00480190dfa0ff43648e7d002617b420440138012006437e83fd0d9239f405490228013004c0048c5080271bec014800900060efc01386e119ee1b240098241047a1c3c31980470a1a29e2009c03b001233dc364838100260a04080401380121b241718029004e1b8c040830105fe014c124801302f20e5c01e805c8027000c05c80131721014e00480030d920b8c01386e1077e00a409a8f15008e016a013c0090fae009c13683bf0d920b8c01e8053010e01e41bf402780121b2401383bf05c6016e26580538e4a1ca41e0837a805300243eb86fd240a0ef48248007077614aa004c02900121bf40219205077a0be40b9904906e60eec150805280130e1401480e30df60efc07f82ff00120f041338372801303fc01380490d7e02d4351873500ba14bc78a80088053143401486fb077d00a61c0805b070a00a202dc84302f6043c1fc40299e2a00a2029c1970eee04a479e40298076016c01e8533009a0084029810f00ca004c014802b0b4a02fa032c0fb0c960312029c03d0a5e00ec299805280b700ec01e852f0a660424029c37b22224222023c0fb00f6039486680e0807b3c5406f403181ca333407040299e2a00a200ccf150032047c0104019800202ac0008065006203ec00c82ed007a3c9402d403d80ca0064001800100761ab4023805300fa022437982ed00da3f1c8e68e37039e07341958edf04b246543cf40198006000400c403180ca0004309865b00061bec03480a5007a03dc01840698026184c00182ed014e1bcc02380690051011e37d8046814f1bec01b805a80d3026c03685730dad01960008003014e01a403782eb016203ec009802919720192071c73510621b6430f80fe816343340344019814a029c01e8b830161002600c86c919ca03ec3078547009a192c00491a701a102d637c84f680db00f46c9805a8077038c8088021007603ec05a804d12ea0084001806d2006017c33d8001050e07b407ec0cf04120342043c3c10df60172002c005010d03ee002896c801b001400640d7800a035a029c00500a503e6002815281ef001451040f3800a43b2076c00501f100d6002803481cf001408940e5800a20fa070c00510b1037e002880e81bb001446340db800a21f206ac0051599034e0028a4e81a300144d340cf800a27ea064c0051559031e0028b10818300144a340bf800a259205ec00512ed02ee00288dc816300144f140a7800a276a052c005139d02760028a06813700144d8408d800a270a044c005137501f6002899c80f7) (q (ReplayFast.packedGroup 5 0x1405f4001800200fc00d800100160d9c00a80bb000e3f5c7e3812f041239bc07d8053016e0032003c00b0a3200b2000c01507121bec01280010b92005437d8009001617d4356805f0b6a16cc25080bb002e0e3c1b480070e4e19ec7c680fb004e0d7c02080e907e613d408a80f4802f0bb42948df1049e0084022801880031bec004800b05da1c94394867b071e005c07d8001017637c401080e900a600c200bc01700370e2400a40178df60054394838f1f9a06147ec8009002e0084021805f1b9a00b200bc6fb0c2200dc05d400d80161ab407380f900e613b2005c013001a0144103800a801b02f400a839f005203ec00b8067001a006c00281e50c0a374401e401b81f6019c0018015071227a40b78209003618b200bc0150712000c07d809d002e026a006c0bd002a0e7c01480fb00ce003200ac003002602ca006c01b0bf1002e7e3804a801300241c48003005e00540608023001e0034004802b0176037c1af80330042002c06584f5071e3f340c2808500ba13e400f4009801e000c011800900a20bb400e80c9007200d400685f500460d9c02c80d31dbe000406b4039803a014401182ed00063f1c1038b7f006b03ec0008062803f15641e78dd11f62081c20880fb0236088c010401d8056008c028801f003a046c01080a301b203ea00fc02300720142004c003001a17d400e8009019e0274032805d0126155c00f80950fa5002600685f5003a00240768035004201cc14240358046028c00685f5001203b42a5801d01f6110401a80471d5d00760018023001223c400e80398df60096042801f030a23647e6401d801a002406a80c7001e009402e8009003a0004046401d8046000c00488f105da00342fa83091e4a007407d805900ad0036004800d01ba15f403b400d801a02fc06080210236020a019ce95004500c603986b6801b0004028800d0146008a006c023000603ec3238f8d001a374c7eb80d9082204bc2c4809a80470004008804a80333e3407d4013800200461c08013005a0044004805105d602ec02a803f07323c9407d90c116fe37ec0104011802202f2009c2f900220144009812f017602f4737800901220d6463f803f071e37ec010801901f6005e00d820c802702ec00b82f900a205741ac8caf071e024401f8dfb0042004c00cc61723ea04ca00bc011002b002405e4011870202ec00882f900aa05741ac912f1af900461c08011007e00b48758054802300b405d8051070200540078055017e004416082eb0df60f5c6668f25071e081c07d83230092014c0398032802301441c0801505d602fc02a80c10a3e33347928019040e004407d401584a2) (ReplayFast.packedGroup 1 0x78a800f000600bc00a80050002004c1c4806e800b09d4008804b00030bb4000830b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30712 : (runProg 6 (evenMask 217) (s30712,get4 s30712 0) p30712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h51 h54 h58 h61 h64 h76 h78 h84 h94 h107 h108 h115 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4096 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5376,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z6879 u108 108) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z7659,Z2489,Z2489⟩⟩,⟨⟨(R u84 Z183 84),Z4474,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5530,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1833,(R Z7064 u108 108),Z1833,Z1833⟩,⟨Z2828,(R Z7772 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4959 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z5706,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2012 71),Z7280,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5206,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6760 u108 108),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7476,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5413,Z917,Z917⟩,⟨Z1735,Z6898,Z1735,Z1735⟩,⟨(R Z2556 u115 115),(R Z7691 u28 28),(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R Z268 u14 14),Z4566,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),Z5588,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1871,Z7152,Z1871,Z1871⟩,⟨(R Z2872 u115 115),(R (R Z7792 u108 108) u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4980 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z5775,Z1355,Z1355⟩,⟨Z2047,(R Z7356 u28 28),Z2047,Z2047⟩,Z3256⟩,⟨⟨(R u7 Z707 7),Z5248,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,(R Z6804 u116 116),Z1566,Z1566⟩,⟨(R (R u107 Z2240 107) u108 108),Z7531,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z5441,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1759,(R Z6955 u108 108),Z1759,Z1759⟩,⟨(R u51 Z2632 51),Z7720,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u7 Z314 7),Z4690,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,Z5637,Z1197,Z1197⟩,⟨Z1923,Z7195,Z1923,Z1923⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7828 u108 108) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5006 u14 14) u78 78),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1385,Z5841,Z1385,Z1385⟩,⟨Z2072,(R Z7388 u108 108),Z2072,Z2072⟩,Z3353⟩,⟨⟨(R u71 Z746 71),Z5308,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1595,(R Z6835 u108 108),Z1595,Z1595⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7584 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5487,Z1049,Z1049⟩,⟨(R Z1814 u115 115),(R Z7000 u28 28),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7750 u28 28) u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4937 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),Z5670,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7255 u28 28) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u107 Z535 107),(R (R Z5038 u14 14) u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1438 84),Z6716,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2115 121),(R Z7447 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3420⟩,⟨⟨(R u76 Z801 76),Z5349,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u94 Z1634 94),(R Z6859 u108 108),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2435,(R Z7623 u108 108),Z2435,Z2435⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4108 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5381,Z882,Z882⟩,⟨(R u65 Z1700 65),Z6886,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7668,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4490,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u94 Z1110 94),Z5550,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1837,(R Z7091 u108 108),Z1837,Z1837⟩,⟨(R u51 Z2836 51),Z7777,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4964 u14 14) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5736,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2019 71),(R Z7287 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z620 u14 14),Z5216,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6772,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7495,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z5417,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,Z6911,Z1743,Z1743⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7695 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z272 u14 14),Z4584,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1149 7),Z5596,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1898,(R Z7159 u108 108),Z1898,Z1898⟩,⟨(R Z2876 u115 115),(R Z7799 u108 108),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4985 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5784,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2056,Z7364,Z2056,Z2056⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),Z5267,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,Z6812,Z1579,Z1579⟩,⟨Z2256,Z7540,Z2256,Z2256⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5448,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1763,(R Z6972 u28 28),Z1763,Z1763⟩,⟨(R u51 Z2668 51),(R (R Z7728 u108 108) u116 116),(R u51 Z2668 51),(R u51 Z2668 51)⟩⟩,⟨⟨(R u71 Z318 71),Z4730,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5642,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1931,(R Z7211 u108 108),Z1931,Z1931⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7833 u108 108),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5011 u14 14) u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,Z5850,Z1391,Z1391⟩,⟨Z2076,Z7404,Z2076,Z2076⟩,Z3372⟩,⟨⟨Z754,Z5315,Z754,Z754⟩,⟨Z1601,(R Z6841 u28 28),Z1601,Z1601⟩,⟨Z2401,Z7597,Z2401,Z2401⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,Z5493,Z1067,Z1067⟩,⟨Z1821,(R Z7007 u116 116),Z1821,Z1821⟩,⟨Z2757,(R Z7756 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4944 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5689,Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z7262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u76 Z575 76),(R (R Z5043 u14 14) u78 78),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,Z6725,Z1461,Z1461⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7456,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3427⟩,⟨⟨(R Z808 u78 78),Z5353,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1640,(R Z6865 u108 108),Z1640,Z1640⟩,⟨(R u107 Z2440 107),(R Z7633 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R (R Z4060 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5396,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7675,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4508,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1119 94),Z5569,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1851,Z7122,Z1851,Z1851⟩,⟨Z2849,Z7782,Z2849,Z2849⟩⟩,⟨⟨Z386,(R (R Z4969 u14 14) u78 78),Z386,Z386⟩,⟨(R u94 Z1319 94),Z5750,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2030,(R Z7303 u108 108),Z2030,Z2030⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z641,Z5225,Z641,Z641⟩,⟨Z1554,Z6782,Z1554,Z1554⟩,⟨(R u107 Z2232 107),(R Z7510 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4286,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5423,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1750,(R Z6928 u108 108),Z1750,Z1750⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7701 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z296,Z4660,Z296,Z296⟩,⟨(R u71 Z1165 71),Z5610,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1903,(R Z7163 u108 108),Z1903,Z1903⟩,⟨Z2885,(R (R Z7813 u108 108) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z460,(R (R Z4990 u14 14) u78 78),Z460,Z460⟩,⟨Z1368,Z5788,Z1368,Z1368⟩,⟨Z2061,Z7377,Z2061,Z2061⟩,Z3319⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R Z6819 u28 28),Z1585,Z1585⟩,⟨Z2310,Z7554,Z2310,Z2310⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5465,Z1025,Z1025⟩,⟨(R u51 Z1768 51),Z6983,(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨(R u51 Z2674 51),(R (R Z7737 u28 28) u108 108),(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4926 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,Z5653,Z1217,Z1217⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7232,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7839 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5018 u14 14) u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u76 Z1423 76),Z5859,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2080,Z7417,Z2080,Z2080⟩,Z3382⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5326,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1605,(R (R Z6846 u28 28) u116 116),Z1605,Z1605⟩,⟨(R Z2423 u43 43),Z7613,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4430,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1074,Z5506,Z1074,Z1074⟩,⟨Z1825,(R Z7023 u108 108),Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7761 u28 28) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4949 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1256,Z5694,Z1256,Z1256⟩,⟨(R u7 Z1990 7),Z7272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z583 76),(R (R Z5051 u14 14) u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u94 Z1474 94),Z6741,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2136,Z7462,Z2136,Z2136⟩,Z3443⟩,⟨⟨(R u1 Z823 1),Z5359,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,(R Z6870 u108 108),Z1649,Z1649⟩,⟨(R u107 Z2446 107),(R Z7646 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,(R (R Z4070 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z5404,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1723,Z6894,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z7682 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4528,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5576,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1867 u116 116),Z7139,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2859,(R Z7787 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4976 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5770,Z1328,Z1328⟩,⟨Z2038,Z7337,Z2038,Z2038⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z649 u78 78),Z5237,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1560,(R Z6791 u116 116),Z1560,Z1560⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7520 u116 116),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4300,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5429,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1754,(R Z6942 u108 108),Z1754,Z1754⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7714 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z4668,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5615,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1919,Z7181,Z1919,Z1919⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7823 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4998 u14 14) u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,Z5835,Z1375,Z1375⟩,⟨Z2068,(R Z7384 u108 108),Z2068,Z2068⟩,Z3325⟩,⟨⟨(R u71 Z739 71),Z5295,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R Z6829 u28 28),Z1590,Z1590⟩,⟨Z2332,(R (R Z7562 u108 108) u116 116),Z2332,Z2332⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5470,Z1038,Z1038⟩,⟨Z1792,(R Z6992 u28 28),Z1792,Z1792⟩,⟨Z2683,(R (R Z7744 u28 28) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4933 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5665,Z1222,Z1222⟩,⟨Z1957,(R Z7244 u108 108),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7850 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5032 u14 14) u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5869,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2089 57),Z7437,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨(R Z783 u12 12),Z5337,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6852 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2430,(R Z7619 u108 108),Z2430,Z2430⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4456,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1079,Z5514,Z1079,Z1079⟩,⟨Z1829,(R Z7033 u108 108),Z1829,Z1829⟩,⟨(R Z2771 u125 125),(R (R Z7768 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4953 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5702,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),(R Z7276 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z593 76),(R (R Z5055 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1481 94),Z6753,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7470 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z6874 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z7652,Z2461,Z2461⟩,(R (R Z4082 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4097 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5378,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z6883 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7661,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4476,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1103,Z5540,Z1103,Z1103⟩,⟨Z1834,Z7076,Z1834,Z1834⟩,⟨(R u51 Z2830 51),(R Z7774 u116 116),(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4960 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1282,Z5707,Z1282,Z1282⟩,⟨(R u71 Z2013 71),(R Z7281 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3079⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5207,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6762 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7477 u116 116),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z935 51),Z5414,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1738,(R Z6899 u116 116),Z1738,Z1738⟩,⟨Z2564,(R Z7692 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R Z269 u14 14),Z4576,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),Z5591,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1879,(R Z7154 u108 108),Z1879,Z1879⟩,⟨(R Z2873 u115 115),(R Z7793 u108 108),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4981 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5776,Z1358,Z1358⟩,⟨Z2052,(R (R Z7358 u28 28) u108 108),Z2052,Z2052⟩,Z3257⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z6807,Z1574,Z1574⟩,⟨(R u107 Z2241 107),Z7533,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5442,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,(R Z6957 u116 116),Z1760,Z1760⟩,⟨(R (R u51 Z2635 51) u179 179),(R Z7721 u116 116),(R (R u51 Z2635 51) u179 179),(R (R u51 Z2635 51) u179 179)⟩⟩,⟨⟨(R u7 Z315 7),Z4692,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5639,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1924,Z7196,Z1924,Z1924⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7829 u108 108),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z486,(R (R Z5008 u14 14) u78 78),Z486,Z486⟩,⟨Z1388,Z5842,Z1388,Z1388⟩,⟨Z2073,(R Z7392 u108 108),Z2073,Z2073⟩,Z3355⟩,⟨⟨(R u71 Z748 71),Z5310,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R Z6837 u116 116),Z1597,Z1597⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7590 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z5488,Z1053,Z1053⟩,⟨Z1818,Z7001,Z1818,Z1818⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7752 u28 28) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4939 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1227 84),Z5671,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7258,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u107 Z538 107),(R (R Z5039 u14 14) u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u76 Z1439 76),Z6720,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2117 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u76 Z802 76),Z5350,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u94 Z1635 94),(R Z6861 u116 116),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2437,(R Z7627 u108 108),Z2437,Z2437⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4112 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),Z5390,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z6887,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7671 u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z194,Z4500,Z194,Z194⟩,⟨(R u94 Z1113 94),Z5564,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1838,Z7101,Z1838,Z1838⟩,⟨(R u51 Z2837 51),(R Z7778 u108 108),(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4965 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5741,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2021 71),(R (R Z7288 u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z621 u14 14),Z5220,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6773,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u107 Z2226 107),(R Z7502 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4272,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z5418,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1744,(R Z6913 u108 108),Z1744,Z1744⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7696 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z286,Z4644,Z286,Z286⟩,⟨(R u71 Z1158 71),Z5598,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1899,Z7160,Z1899,Z1899⟩,⟨(R Z2877 u115 115),(R Z7801 u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4987 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5785,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2057,(R Z7366 u108 108),Z2057,Z2057⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,(R Z6814 u108 108),Z1580,Z1580⟩,⟨Z2259,Z7546,Z2259,Z2259⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5452,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1764,Z6976,Z1764,Z1764⟩,⟨(R u51 Z2669 51),(R Z7729 u108 108),(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4922 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5648,Z1212,Z1212⟩,⟨Z1937,Z7220,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7835 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5014 u14 14) u78 78),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1392,Z5851,Z1392,Z1392⟩,⟨Z2077,Z7405,Z2077,Z2077⟩,Z3373⟩,⟨⟨Z758,Z5321,Z758,Z758⟩,⟨Z1602,(R Z6842 u28 28),Z1602,Z1602⟩,⟨Z2403,Z7599,Z2403,Z2403⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4416,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,Z5496,Z1070,Z1070⟩,⟨Z1822,Z7010,Z1822,Z1822⟩,⟨Z2758,(R (R Z7757 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4945 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5690,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),(R Z7263 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 (R u51 Z3020 51) 57)⟩,⟨⟨(R u76 Z577 76),(R (R Z5044 u14 14) u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,(R Z6727 u108 108),Z1464,Z1464⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7457 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3428⟩,⟨⟨Z811,Z5355,Z811,Z811⟩,⟨(R u94 Z1643 94),(R Z6867 u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2441,Z7637,Z2441,Z2441⟩,(R (R Z4064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5400,Z897,Z897⟩,⟨Z1713,(R Z6891 u28 28),Z1713,Z1713⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z7676 u116 116),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4510,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5570,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1857,(R Z7124 u108 108),Z1857,Z1857⟩,⟨Z2853,(R Z7783 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z387,(R (R Z4971 u14 14) u78 78),Z387,Z387⟩,⟨(R u94 Z1320 94),Z5762,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2032,Z7314,Z2032,Z2032⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z644,Z5232,Z644,Z644⟩,⟨Z1556,Z6786,Z1556,Z1556⟩,⟨(R u107 Z2233 107),Z7513,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z4288,Z35,Z35⟩,⟨(R u84 Z999 84),Z5424,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1751,(R Z6930 u116 116),Z1751,Z1751⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7706,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z297 u78 78),Z4662,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),Z5611,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1905,(R (R Z7168 u108 108) u116 116),Z1905,Z1905⟩,⟨Z2888,(R Z7819 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4992 u14 14) u78 78),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1369,Z5826,Z1369,Z1369⟩,⟨Z2062,Z7378,Z2062,Z2062⟩,Z3321⟩,⟨⟨(R u7 Z725 7),Z5276,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,Z6822,Z1586,Z1586⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7555 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4348,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5466,Z1027,Z1027⟩,⟨(R u51 Z1771 51),Z6986,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2677,(R (R Z7739 u28 28) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4927 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z5655,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7234 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R (R Z7844 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5019 u14 14) u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1425 84),Z5860,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2081,Z7428,Z2081,Z2081⟩,Z3384⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5327,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1606,Z6848,Z1606,Z1606⟩,⟨(R Z2426 u43 43),(R Z7614 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3757⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4432,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,Z5507,Z1075,Z1075⟩,⟨Z1826,(R Z7025 u116 116),Z1826,Z1826⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7763 u28 28) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4950 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5695,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1992 7),Z7273,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 (R u51 Z3033 51) 57)⟩,⟨⟨(R u76 Z584 76),(R (R Z5052 u14 14) u78 78),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u94 Z1475 94),Z6742,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2140,(R Z7464 u108 108),Z2140,Z2140⟩,Z3445⟩,⟨⟨(R u65 Z840 65),Z5360,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1657 u128 128),Z6871,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2451,(R (R Z7648 u28 28) u108 108),Z2451,Z2451⟩,(R (R Z4072 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,Z6895,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5583,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7141 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2860,Z7788,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4977 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u94 Z1331 94),Z5771,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2041,(R Z7339 u108 108),Z2041,Z2041⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z650 u78 78),Z5240,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1562,(R Z6796 u28 28),Z1562,Z1562⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7522 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4302,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5433,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1755,(R Z6949 u28 28),Z1755,Z1755⟩,⟨(R u51 Z2619 51),(R Z7716 u116 116),(R u51 Z2619 51),(R u51 Z2619 51)⟩⟩,⟨⟨(R u7 Z306 7),Z4670,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5616,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1920,Z7182,Z1920,Z1920⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7825 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z476,(R (R Z4999 u14 14) u78 78),Z476,Z476⟩,⟨Z1376,Z5837,Z1376,Z1376⟩,⟨Z2069,Z7385,Z2069,Z2069⟩,Z3326⟩,⟨⟨(R u71 Z740 71),Z5296,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z6830,Z1591,Z1591⟩,⟨Z2334,Z7572,Z2334,Z2334⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4366,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5471,Z1044,Z1044⟩,⟨(R u107 Z1793 107),(R Z6995 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2719,(R (R Z7746 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4934 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,Z5666,Z1223,Z1223⟩,⟨Z1963,(R Z7250 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R (R Z7851 u108 108) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5033 u14 14) u78 78),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5871,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2091 57),Z7438,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3390⟩,⟨⟨(R u76 Z790 76),Z5338,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6854 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),Z7620,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4462,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1082,Z5515,Z1082,Z1082⟩,⟨Z1830,Z7047,Z1830,Z1830⟩,⟨Z2825,Z7769,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4954 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5703,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),Z7277,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5056 u14 14) u78 78),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1485,(R Z6754 u28 28),Z1485,Z1485⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7472 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z6876 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7654,Z2463,Z2463⟩,(R (R Z4084 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4099 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5379,Z859,Z859⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7663 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u76 Z185 76),Z4486,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u94 Z1104 94),Z5548,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1835,(R Z7078 u108 108),Z1835,Z1835⟩,⟨(R u51 Z2831 51),Z7775,(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4962 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5710,Z1288,Z1288⟩,⟨(R u71 Z2016 71),Z7282,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6768,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7478,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1740,Z6900,Z1740,Z1740⟩,⟨Z2576,(R (R Z7693 u28 28) u108 108),Z2576,Z2576⟩⟩,⟨⟨Z270,Z4578,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5592,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1885,(R Z7156 u116 116),Z1885,Z1885⟩,⟨(R Z2874 u115 115),(R Z7796 u116 116),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4983 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5777,Z1359,Z1359⟩,⟨Z2053,(R (R Z7360 u28 28) u116 116),Z2053,Z2053⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),Z5256,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1577,(R Z6808 u28 28),Z1577,Z1577⟩,⟨Z2253,(R Z7535 u108 108),Z2253,Z2253⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5444,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1761,Z6965,Z1761,Z1761⟩,⟨(R (R u51 Z2637 51) u179 179),Z7722,(R (R u51 Z2637 51) u179 179),(R (R u51 Z2637 51) u179 179)⟩⟩,⟨⟨(R u7 Z316 7),Z4716,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5640,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1925,(R Z7198 u108 108),Z1925,Z1925⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7830 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z5009 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1389,Z5848,Z1389,Z1389⟩,⟨Z2074,(R (R Z7393 u108 108) u116 116),Z2074,Z2074⟩,Z3357⟩,⟨⟨(R u71 Z749 71),Z5312,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,(R Z6839 u28 28),Z1598,Z1598⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7591 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4396,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5491,Z1060,Z1060⟩,⟨Z1819,Z7003,Z1819,Z1819⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7754 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4940 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1228,Z5684,Z1228,Z1228⟩,⟨(R (R Z1976 u110 110) u118 118),Z7259,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z573 76),(R (R Z5040 u14 14) u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6721 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2119 121),Z7453,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨(R u76 Z803 76),Z5351,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1637,Z6863,Z1637,Z1637⟩,⟨(R u107 Z2438 107),(R (R Z7628 u108 108) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R (R Z4056 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4114 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5394,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),Z6888,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7673,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4502,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5566,Z1114,Z1114⟩,⟨Z1845,Z7112,Z1845,Z1845⟩,⟨Z2839,(R Z7780 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4966 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5742,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2022 71),(R Z7289 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z623 u14 14),Z5221,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z6775 u108 108),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u107 Z2228 107),Z7506,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u115 115),Z5419,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1746,Z6920,Z1746,Z1746⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7698,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z294 u78 78),Z4650,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),Z5606,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1900,(R Z7161 u116 116),Z1900,Z1900⟩,⟨Z2878,(R Z7808 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z436,(R (R Z4988 u14 14) u78 78),Z436,Z436⟩,⟨(R (R Z1365 u28 28) u155 155),Z5786,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2058,Z7367,Z2058,Z2058⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z720 7),Z5271,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,(R Z6816 u116 116),Z1583,Z1583⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7548 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5454,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1765,(R Z6978 u108 108),Z1765,Z1765⟩,⟨(R u51 Z2671 51),(R Z7734 u28 28),(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4924 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5650,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7221,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R Z7837 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5015 u14 14) u78 78),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1393,Z5852,Z1393,Z1393⟩,⟨Z2078,(R Z7407 u108 108),Z2078,Z2078⟩,Z3375⟩,⟨⟨Z768,Z5324,Z768,Z768⟩,⟨Z1603,(R Z6843 u28 28),Z1603,Z1603⟩,⟨Z2404,Z7606,Z2404,Z2404⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z5497,Z1072,Z1072⟩,⟨Z1823,Z7016,Z1823,Z1823⟩,⟨Z2761,(R Z7758 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4946 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z7266,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z578 76),(R (R Z5045 u14 14) u78 78),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6729 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2126 121),Z7458,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨(R u1 Z814 1),Z5356,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u94 Z1644 94),Z6868,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2443,(R Z7639 u108 108),Z2443,Z2443⟩,(R (R Z4065 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1717,Z6892,Z1717,Z1717⟩,⟨(R u57 (R u51 Z2521 51) 57),Z7677,(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4512,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5571,Z1129,Z1129⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7131 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2854,(R Z7785 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4972 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1325 94),Z5767,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2035,(R Z7316 u108 108),Z2035,Z2035⟩,Z3211⟩,⟨⟨(R Z646 u78 78),Z5233,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1557,Z6787,Z1557,Z1557⟩,⟨(R u107 Z2234 107),Z7516,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5425,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1752,Z6939,Z1752,Z1752⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7708 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4666,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5613,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1911,(R Z7169 u108 108),Z1911,Z1911⟩,⟨Z2897,(R Z7821 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4995 u14 14) u78 78),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1372,Z5827,Z1372,Z1372⟩,⟨Z2064,(R Z7379 u108 108),Z2064,Z2064⟩,Z3322⟩,⟨⟨(R u71 Z733 71),Z5290,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,Z6823,Z1588,Z1588⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7557 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4358,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,Z5467,Z1030,Z1030⟩,⟨(R u51 Z1777 51),(R Z6988 u108 108),(R u51 Z1777 51),(R u51 Z1777 51)⟩,⟨Z2678,(R Z7740 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4930 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),Z5656,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1951,(R Z7236 u116 116),Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7845 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5020 u14 14) u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),Z5861,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2082,(R Z7430 u108 108),Z2082,Z2082⟩,Z3385⟩,⟨⟨(R (R Z781 u12 12) u14 14),Z5328,(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨Z1614,Z6849,Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R Z7616 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4440,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z5508,Z1076,Z1076⟩,⟨Z1827,(R Z7027 u108 108),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4951 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z5696,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R Z7274 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z586 76),(R (R Z5053 u14 14) u78 78),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u94 Z1476 94),(R Z6744 u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2151,Z7468,Z2151,Z2151⟩,Z3446⟩,⟨⟨(R u65 Z843 65),Z5361,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6872 u116 116),Z1659,Z1659⟩,⟨Z2454,(R (R Z7650 u28 28) u116 116),Z2454,Z2454⟩,(R (R Z4076 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4216,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5406,Z909,Z909⟩,⟨Z1726,Z6896,Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z7684 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5584,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7143 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2865,(R Z7789 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4978 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u122 122),Z5772,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2042,Z7347,Z2042,Z2042⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z651,Z5245,Z651,Z651⟩,⟨Z1563,Z6800,Z1563,Z1563⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7525 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5436,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1757,Z6950,Z1757,Z1757⟩,⟨(R u51 Z2620 51),Z7718,(R u51 Z2620 51),(R u51 Z2620 51)⟩⟩,⟨⟨(R u7 Z308 7),Z4684,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1921,(R Z7184 u108 108),Z1921,Z1921⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7826,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5000 u14 14) u78 78),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1378,Z5839,Z1378,Z1378⟩,⟨Z2070,(R Z7386 u116 116),Z2070,Z2070⟩,Z3351⟩,⟨⟨(R u71 Z742 71),Z5297,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1592,Z6832,Z1592,Z1592⟩,⟨Z2336,(R Z7574 u108 108),Z2336,Z2336⟩,Z3689⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨Z1046,Z5472,Z1046,Z1046⟩,⟨(R u107 Z1796 107),(R (R Z6997 u28 28) u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2735,(R Z7748 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4935 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z5668,Z1224,Z1224⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7251 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5034 u14 14) u78 78),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u84 Z1435 84),Z5872,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2100 57),(R Z7440 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3413⟩,⟨⟨(R u76 Z791 76),Z5340,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6856,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2433 107),(R Z7621 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4464,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1088,Z5518,Z1088,Z1088⟩,⟨Z1831,(R Z7049 u108 108),Z1831,Z1831⟩,⟨(R u51 Z2826 51),Z7770,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4956 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5704,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2007 71),Z7278,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5196,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1487,Z6757,Z1487,Z1487⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7474,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R u65 Z851 65),Z5372,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1680 u161 161),Z6877,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2472,(R Z7656 u108 108),Z2472,Z2472⟩,(R (R Z4092 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4100 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5380,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6885,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7667,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z186 84),Z4488,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u94 Z1107 94),Z5549,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1836,Z7089,Z1836,Z1836⟩,⟨Z2833,Z7776,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4963 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,Z5715,Z1296,Z1296⟩,⟨(R u71 Z2018 71),(R Z7283 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z611,Z5209,Z611,Z611⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6769 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7484 u108 108) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),Z5416,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1741,Z6910,Z1741,Z1741⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7694 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z271 u14 14),Z4582,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1148 7),Z5594,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1894,Z7158,Z1894,Z1894⟩,⟨Z2875,Z7798,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4984 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5778,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2055,Z7362,Z2055,Z2055⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,Z6811,Z1578,Z1578⟩,⟨Z2254,(R Z7537 u116 116),Z2254,Z2254⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5447,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1762,(R Z6967 u108 108),Z1762,Z1762⟩,⟨(R u51 Z2667 51),(R Z7727 u108 108),(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨(R u7 Z317 7),Z4724,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5641,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1928,Z7209,Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7832 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z493,(R (R Z5010 u14 14) u78 78),Z493,Z493⟩,⟨Z1390,Z5849,Z1390,Z1390⟩,⟨Z2075,(R Z7394 u108 108),Z2075,Z2075⟩,Z3359⟩,⟨⟨(R u71 Z751 71),Z5314,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1600,(R Z6840 u28 28),Z1600,Z1600⟩,⟨(R Z2347 u125 125),(R (R Z7595 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,Z5492,Z1062,Z1062⟩,⟨Z1820,(R Z7005 u108 108),Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7755 u28 28) u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R (R Z4942 u14 14) u78 78),Z334,Z334⟩,⟨Z1232,Z5687,Z1232,Z1232⟩,⟨Z1977,(R Z7261 u108 108),Z1977,Z1977⟩,Z3018⟩,⟨⟨(R u76 Z574 76),(R (R Z5041 u14 14) u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1447,Z6724,Z1447,Z1447⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7455,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425⟩,⟨⟨Z804,Z5352,Z804,Z804⟩,⟨Z1638,Z6864,Z1638,Z1638⟩,⟨(R u107 Z2439 107),(R Z7629 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,(R (R Z4058 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4116 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z5395,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z7674 u108 108),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1116 94),Z5568,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1848,(R Z7114 u108 108),Z1848,Z1848⟩,⟨Z2840,Z7781,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4967 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5748,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2023 71),Z7301,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z625,Z5222,Z625,Z625⟩,⟨Z1553,(R Z6777 u116 116),Z1553,Z1553⟩,⟨(R u107 Z2230 107),(R Z7508 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5421,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1749,Z6926,Z1749,Z1749⟩,⟨Z2596,Z7699,Z2596,Z2596⟩⟩,⟨⟨(R Z295 u78 78),Z4652,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),Z5609,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1902,Z7162,Z1902,Z1902⟩,⟨Z2884,(R Z7810 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z440,(R (R Z4989 u14 14) u78 78),Z440,Z440⟩,⟨(R (R Z1366 u28 28) u155 155),Z5787,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2059,Z7371,Z2059,Z2059⟩,Z3317⟩,⟨⟨(R u7 Z722 7),Z5273,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,Z6818,Z1584,Z1584⟩,⟨Z2295,(R Z7553 u108 108),Z2295,Z2295⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5462,Z1023,Z1023⟩,⟨Z1766,(R Z6980 u116 116),Z1766,Z1766⟩,⟨(R u51 Z2672 51),(R Z7735 u28 28),(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4925 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),Z5652,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7223 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R (R Z7838 u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5017 u14 14) u78 78),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u84 Z1422 84),Z5858,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2079,Z7416,Z2079,Z2079⟩,Z3378⟩,⟨⟨Z778,Z5325,Z778,Z778⟩,⟨Z1604,(R (R Z6844 u28 28) u108 108),Z1604,Z1604⟩,⟨Z2409,Z7612,Z2409,Z2409⟩,Z3754⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨Z1073,Z5498,Z1073,Z1073⟩,⟨Z1824,(R Z7018 u108 108),Z1824,Z1824⟩,⟨Z2764,(R (R Z7759 u28 28) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4948 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5692,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1987 7),(R Z7268 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u51 Z3029 51) 57)⟩,⟨⟨(R u76 Z580 76),(R (R Z5046 u14 14) u78 78),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6735,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2128 121),Z7461,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨(R u1 Z817 1),Z5357,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u94 Z1646 94),Z6869,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u107 Z2444 107),(R Z7641 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,(R (R Z4068 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5402,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1720,Z6893,Z1720,Z1720⟩,⟨(R u121 Z2538 121),(R Z7678 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4516,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5575,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1866 u108 108),(R (R Z7133 u28 28) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2855,Z7786,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4973 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1326 94),Z5768,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2036,Z7326,Z2036,Z2036⟩,Z3231⟩,⟨⟨(R Z647 u78 78),Z5234,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1558,(R Z6789 u108 108),Z1558,Z1558⟩,⟨(R u107 Z2235 107),(R Z7518 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4292,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5428,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1753,Z6940,Z1753,Z1753⟩,⟨(R (R Z2611 u118 118) u122 122),Z7712,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z4667,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5614,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1914,Z7179,Z1914,Z1914⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7822,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4996 u14 14) u78 78),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1373,Z5833,Z1373,Z1373⟩,⟨Z2067,Z7383,Z2067,Z2067⟩,Z3323⟩,⟨⟨(R u71 Z736 71),Z5291,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,(R Z6825 u108 108),Z1589,Z1589⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7561 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5469,Z1032,Z1032⟩,⟨(R Z1787 u43 43),(R Z6990 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,(R Z7742 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4931 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),Z5661,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1954,Z7242,Z1954,Z1954⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7849 u108 108) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5030 u14 14) u78 78),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1427,Z5862,Z1427,Z1427⟩,⟨Z2083,(R Z7434 u28 28),Z2083,Z2083⟩,Z3386⟩,⟨⟨(R Z782 u14 14),Z5330,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6850,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,Z7618,Z2429,Z2429⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4442,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1077,Z5511,Z1077,Z1077⟩,⟨Z1828,(R Z7031 u108 108),Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7766 u28 28) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4952 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5697,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),Z7275,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u76 Z589 76),(R (R Z5054 u14 14) u78 78),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u94 Z1478 94),(R Z6746 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7469,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨(R u65 Z845 65),Z5362,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6873,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z7651 u28 28),Z2459,Z2459⟩,(R (R Z4080 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5407,Z915,Z915⟩,⟨Z1729,(R Z6897 u108 108),Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z7688 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z263,Z4564,Z263,Z263⟩,⟨(R u7 Z1141 7),Z5586,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7146,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2866,(R Z7791 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4979 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5773,Z1341,Z1341⟩,⟨Z2044,(R Z7349 u108 108),Z2044,Z2044⟩,Z3254⟩,⟨⟨Z705,Z5246,Z705,Z705⟩,⟨Z1565,(R Z6802 u108 108),Z1565,Z1565⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7529 u28 28) u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z5437,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z6953,Z1758,Z1758⟩,⟨(R u51 Z2623 51),(R Z7719 u108 108),(R u51 Z2623 51),(R u51 Z2623 51)⟩⟩,⟨⟨(R u7 Z310 7),Z4688,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z1922,Z7185,Z1922,Z1922⟩,⟨Z2914,(R Z7827 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5001 u14 14) u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,Z5840,Z1384,Z1384⟩,⟨Z2071,Z7387,Z2071,Z2071⟩,Z3352⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1594,Z6833,Z1594,Z1594⟩,⟨(R (R Z2342 u110 110) u125 125),Z7582,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z5486,Z1047,Z1047⟩,⟨(R u107 Z1802 107),(R (R Z6999 u28 28) u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2738,(R Z7749 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4936 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),Z5669,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1973 u118 118),(R (R Z7253 u28 28) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u107 Z532 107),(R (R Z5036 u14 14) u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6713,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7446 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3415⟩,⟨⟨Z794,Z5346,Z794,Z794⟩,⟨(R u94 Z1633 94),Z6858,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u107 Z2434 107),Z7622,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4472,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1832,Z7062,Z1832,Z1832⟩,⟨Z2827,Z7771,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4958 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5705,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2010 71),(R Z7279 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5205,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1499 u125 125),Z6758,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2171,(R Z7475 u108 108),Z2171,Z2171⟩,Z3472⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z6878 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7658 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R (R Z4094 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30712 ok30712)
