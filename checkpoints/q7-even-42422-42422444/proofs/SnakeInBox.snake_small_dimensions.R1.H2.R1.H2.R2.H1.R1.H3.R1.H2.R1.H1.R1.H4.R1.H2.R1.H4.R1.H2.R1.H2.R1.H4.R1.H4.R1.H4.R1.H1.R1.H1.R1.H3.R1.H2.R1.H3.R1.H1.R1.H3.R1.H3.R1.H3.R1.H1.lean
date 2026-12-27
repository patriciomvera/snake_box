import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25646 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466154191170060422) (lf 8191264170624869285896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941383) (lf 114362363281476) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13490135177) (lf 1026922978950807610) (lf 13490135177) (lf 13490135177)) (node (lf 10994466657705893576714) (lf 9371909869724328706120) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 107762072190996) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 14027071633) (lf 102264782405656) (lf 14027071633) (lf 14027071633)) (node (lf 1450129) (lf 1103473177297993736) (lf 1450129) (lf 1450129)) (node (lf 47834326425623) (lf 7674755346455666966554) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 101715094446217) (lf 8412670155297269645356) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356162593) (lf 134705074077790) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 114360350015526) (lf 122610245099679) (lf 122610245099679)) (lf 3440961))) (node (node (node (lf 1204363) (lf 1143997877296545816) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 7453178237092054122508) (lf 110514274869385) (lf 110514274869385)) (node (lf 15235375275) (lf 122059347443786) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552868493) (lf 1008916276754251848) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702989) (lf 8265123241897275113548) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 7453205264187376533526) (lf 1712209) (lf 1712209)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 1103490769752735756) (lf 12013854871) (lf 12013854871)) (node (lf 52232909840411) (lf 828755800662294560) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 120409073868947) (lf 9371972904725949218860) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 16443326538) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 122057199960106) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 13422362631) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 918844280247222336) (lf 15369281669) (lf 15369281669)) (node (lf 13758980291) (lf 7453340366678639755276) (lf 13758980291) (lf 13758980291)) (lf 1958063)) (node (node (lf 1302673) (lf 1035944471588290644) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 9150611997831264501844) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 104463671476246) (lf 15101206729) (lf 15101206729)) (lf 2105565)) (node (node (lf 47830433718291) (lf 109962706092076) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814563866) (lf 1103503964563554326) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305051) (lf 7453376406470775062560) (lf 15101305051) (lf 15101305051)) (lf 3244315)) (node (node (lf 2214846487) (lf 14362001472) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 82472499068936) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 909831590682116158) (lf 6913040483) (lf 6913040483)) (lf 3342687))) (node (node (node (lf 319495) (lf 15033524320) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 1026943867054456896) (lf 11208532105) (lf 11208532105)) (node (lf 121509793849541) (lf 828747003763834900) (lf 121509793849541) (lf 121509793849541)) (lf 140753461969072)) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9150612001129799385178) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 7453205266386399789082) (lf 14430134419) (lf 14430134419)) (lf 140204310257855)) (node (node (lf 1253401) (lf 1035922479140831276) (lf 1253401) (lf 1253401)) (node (lf 12685099180) (lf 1103512761596231716) (lf 12685099180) (lf 12685099180)) (node (lf 69825364451407) (lf 12349374500) (lf 69825364451407) (lf 69825364451407)) (lf 3244331)) (node (node (lf 12819095703) (lf 116561923440716) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 891813890416492552) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 15973417070) (lf 125909316706469) (lf 125909316706469)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 123156108132504) (lf 139652339056726) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535120453701) (lf 122054918258696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 7674755370644922777670) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 117656804573248) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 8412724213885960978504) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 909808495569223700) (lf 7449862223) (lf 7449862223)) (lf 2007269)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1103486371437723656) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 8781559990880253329434) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 828750302635278484) (lf 8412679162496524402732) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926222913568) (lf 1103503967247908926) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699579551) (lf 7453277332776530870314) (lf 140202699579551) (lf 140202699579551)) (lf 3195205))) (node (node (node (lf 1597587) (lf 900814492802809900) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1026922976333267002) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 7453205258689818394636) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15168258218) (lf 13959495760) (lf 15168258218) (lf 15168258218))) (node (node (lf 7527046280383705464964) (lf 1035937874518523976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 9150593979034708475980) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 738672809240461334) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577781975)) (node (node (lf 5704458261) (lf 8486403077401597247512) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974287270054) (lf 1103464382010146836) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1558295504352788506) (lf 96767761055776) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293455)) (node (node (lf 981886983751221386) (lf 112162668904506) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 46734412161093) (lf 2007144) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 12349472816) (lf 141302345490641) (lf 141302345490641)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 13690830859) (lf 11074084997) (lf 11074084997)) (node (lf 1324083581831888902) (lf 1117002666804314176) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8043708269824413548682) (lf 7453376395475658784780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718415)) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 8265123247394833252438) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 7453376400973216923670) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1810621)) (node (node (lf 10256777031044749778950) (lf 119858310889516) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559963) (lf 1103472079396962336) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 7674755349754201849888) (lf 15101305037) (lf 15101305037)) (lf 3490077)) (node (node (lf 4228112411) (lf 15435874368) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 7305631303900850290696) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 13154844740) (lf 15369789603) (lf 15369789603)) (lf 3490145))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 1117019159478976576) (lf 12416589989) (lf 12416589989)) (node (lf 121510062301325) (lf 7453205263087864905748) (lf 121510062301325) (lf 121510062301325)) (lf 974899)) (node (node (lf 5435957257) (lf 1035953267949748324) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9372063002007264231514) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 91269800181786) (lf 186922681647172) (lf 186922681647172)) (lf 1153061708849987774)) (node (node (lf 18143619751945) (lf 8043681230626878980140) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 16443031590) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 891802893152731172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244337)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 999900281473581064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 7453376422963449479230) (lf 134155788124324) (lf 134155788124324)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 7453151215494289850380) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 114362497499206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 125351036977163) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 9371972920119112007752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 130851816718356) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 12416606375) (lf 1103496267042521096) (lf 12416606375) (lf 12416606375)) (node (lf 135804116066455) (lf 130852219371546) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 1269787) (lf 8412697176895033917484) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 16443277380) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 7453340383171314171946) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260743))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 872488965) (lf 872488965)) (node (lf 1315075282931302404) (lf 9150485882748046737466) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114362699776136) (lf 91268860657676) (lf 114362699776136) (lf 114362699776136)) (lf 630829)) (node (node (lf 253969) (lf 1144024265844047944) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 9371972922318135263308) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 7010555464011580047382) (lf 123709085573321) (lf 123709085573321)) (lf 206716307161192)) (node (node (lf 117108257235077) (lf 8412679151501408124952) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989973884518550) (lf 16442884116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245066955) (lf 909828290536620064) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 1812111373) (lf 123157785346106) (lf 1812111373) (lf 1812111373)) (node (lf 97926681079912863791333380) (lf 7453115184498247565320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 107763951239216) (lf 141302345375905) (lf 141302345375905)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 14228217940) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 1144026463994478656) (lf 1368227) (lf 1368227)) (node (lf 5167996997) (lf 111060070252556) (lf 5167996997) (lf 5167996997)) (lf 17114718415)) (node (node (lf 1695879) (lf 1035945568885194759) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 9150593984532266614870) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 7674755344256643710998) (lf 6107619411) (lf 6107619411)) (lf 69826975096895)) (node (node (lf 10671562903) (lf 136350985551916) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 1103503965234642976) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 122056528871456) (lf 53332690034767) (lf 53332690034767)) (lf 3309861)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 7453223270889304653832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859779) (lf 13289062470) (lf 1859779) (lf 1859779)) (lf 3506533))) (node (node (node (lf 79791760533807327459983364) (lf 16643981323) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 8412634141893413404744) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 91269397528596) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023669)) (node (node (lf 9731940489) (lf 1144040757645852679) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 9372063005305799114848) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 7453277323980437848090) (lf 117112149942421) (lf 117112149942421)) (lf 2105599)) (node (node (lf 88520954929301) (lf 9371846803936382615596) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732417495893935505438) (lf 16443064362) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195679) (lf 11006705700) (lf 123710025195679) (lf 123710025195679)) (lf 3391803)) (node (node (lf 53330676293663) (lf 117661971955796) (lf 53330676293663) (lf 53330676293663)) (node (lf 118211393167559) (lf 8191210127429340741640) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 111063425695806) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 136354475212896) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 82472767504396) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598295112) (lf 999907975907491910) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5167751181) (lf 918844284206678088) (lf 5167751181) (lf 5167751181)) (node (lf 3288703019) (lf 9150539935839179931724) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 7453178242589612261398) (lf 14966972615) (lf 14966972615)) (lf 7986798679)) (node (node (lf 12013723795) (lf 9150422813661565763608) (lf 12013723795) (lf 12013723795)) (node (lf 16577454265) (lf 1103512759717183496) (lf 16577454265) (lf 16577454265)) (node (lf 1108003719927611542) (lf 738678306798600224) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 9150593961442522431532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 16443293766) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 7674755355251759988778) (lf 53332689952801) (lf 53332689952801)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 524295) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 8412724206189379584058) (lf 15369281699) (lf 15369281699)) (node (lf 12175256455500754599946) (lf 96766418878476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1648378493358686254)) (node (node (lf 647215) (lf 1117004867103031372) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 8043744303011894837332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432137) (lf 999900282413105174) (lf 14027432137) (lf 14027432137)) (lf 140754200477940)) (node (node (lf 954846693886673028) (lf 9371972893730832941080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622809) (lf 1103473178237517846) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 7453340377673756033056) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424537)) (node (node (lf 156132396138508) (lf 139650460008506) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907840311491) (lf 81372987424776) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005126304) (lf 114361021104176) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539291))) (node (node (node (lf 7231862348606289805445) (lf 14630871130) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 981902372551442496) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 130851279847436) (lf 5436448781) (lf 5436448781)) (lf 17248690353)) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 9372062999808240975958) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 10067181590) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310)) (node (node (lf 118208171532435) (lf 918828887084367916) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295844155546) (lf 1103490771363348516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701903) (lf 93469494558756) (lf 69825498701903) (lf 69825498701903)) (lf 3260711)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 93467615510536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 13960151120) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 10268778629) (lf 17046683659) (lf 10268778629) (lf 10268778629)) (node (lf 101166882275464) (lf 9150539933640156676168) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 909828289731313684) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 10805715081) (lf 7379472332187444281368) (lf 10805715081) (lf 10805715081)) (node (lf 1450159) (lf 1103464381204840456) (lf 1450159) (lf 1450159)) (node (lf 1098995421161226388) (lf 7453340374375221149722) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105569)) (node (node (lf 101715631349911) (lf 8265060173910305767468) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325179) (lf 134703463465030) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 104464745218086) (lf 140202833862863) (lf 140202833862863)) (lf 3309887)) (node (node (lf 6510092321) (lf 126458065109076) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044291) (lf 7453376393276635529224) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 12751536190) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 117656804573195) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 125358687682646) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466157489772093574) (lf 909801898499457032) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 122058944790596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379382255801213173892) (lf 109960223064128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520702000933650442) (lf 8412697192288196706376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 108861583835156) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 14027202705) (lf 10201071640) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1103475376321282056) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 111061009776666) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 101715631349897) (lf 9150539918246993887276) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 16443179112) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612367) (lf 122056931524646) (lf 140202699612367) (lf 140202699612367)) (lf 3506497))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 84671790792716) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973761226) (lf 13556842570) (lf 15973761226) (lf 15973761226))) (node (node (lf 112711552835717) (lf 1026930675263766600) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 8412697194487219961932) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 87970996813846) (lf 53331750412361) (lf 53331750412361)) (lf 17114783975)) (node (node (lf 1220629) (lf 7896107267041817853976) (lf 1220629) (lf 1220629)) (node (lf 16577454247) (lf 1103496267310956556) (lf 16577454247) (lf 16577454247)) (node (lf 1558297154224275530) (lf 7453250305681208459296) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535)) (node (node (lf 837756402512576650) (lf 9372062976718496792620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235375299) (lf 16443375696) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 11409358890) (lf 193520556703776) (lf 193520556703776)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 981894675969933376) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 104463000387596) (lf 14698520779) (lf 14698520779)) (lf 17114718439)) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 9371972926716181774420) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 8191210135125922136086) (lf 123709085524113) (lf 123709085524113)) (lf 2105533)) (node (node (lf 10256524826167014998022) (lf 112161729380396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414162721943142426) (lf 134700241584150) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 7674737335355692335136) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 4228128799) (lf 14630469696) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 7453178234893030866952) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 12752191550) (lf 15504023779) (lf 15504023779)) (lf 3375457))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 1117015860944044096) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 7453178241490100633620) (lf 112713566560397) (lf 112713566560397)) (lf 17181573296)) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 9371972930014716657754) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 87971265249306) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 18143619768341) (lf 1144008871808335916) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1103490771497566246) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 7453340379872779288612) (lf 69825364451359) (lf 69825364451359)) (lf 3309867)) (node (node (lf 14966579351) (lf 117661435084876) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 909828288926007304) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788370116) (lf 122058139566174) (lf 134155788370116) (lf 134155788370116)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 10200743947) (lf 548883) (lf 548883)) (node (lf 123156108132496) (lf 123159932829786) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729259987013) (lf 9127657480) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 111063962566726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 123154362794048) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 8486511190180933402696) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 114359142055956) (lf 14027448523) (lf 14027448523)) (lf 2007253)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1103489669972656136) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 114359544709146) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 828746454143238280) (lf 9150548925446248644652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 134702925938750) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 96768432144426) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162439))) (node (node (node (lf 1597603) (lf 963864887317676076) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 7527172404258653405242) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 87970325725196) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857051963562) (lf 130855843250256) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 918828891648401546) (lf 1035937874786959432) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 9371954907919625748556) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 91269531746326) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023655)) (node (node (lf 5704425477) (lf 9371846792941266337816) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974287270038) (lf 1103472078591655956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350219) (lf 792721502327144480) (lf 122610379350219) (lf 122610379350219)) (lf 3178773)) (node (node (lf 8043618172539877081226) (lf 116560715481146) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 16443621486) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 999900284157935664) (lf 123710025113761) (lf 123710025113761)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1026932871938015296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 108861046964236) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 1695883) (lf 1026938369496236039) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8412697199984778100822) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 108861718052886) (lf 1728595) (lf 1728595)) (lf 140753864720572)) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399648939) (lf 1103473178908606496) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 111061412429856) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 6375596059) (lf 16643981376) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 7453205256490795139080) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892579) (lf 107764488405060) (lf 1892579) (lf 1892579)) (lf 3514795))) (node (node (node (lf 1630343) (lf 15435874315) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1144040757645852736) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 87970862596116) (lf 121509793800333) (lf 121509793800333)) (lf 811059)) (node (node (lf 3288604689) (lf 1144039658134208519) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9371972933313251541088) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 828755800259641370) (lf 186922681647124) (lf 186922681647124)) (lf 1153061708313116862)) (node (node (lf 1261025489527685140) (lf 8265042159511796252716) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956079) (lf 134701315325990) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195735) (lf 111061680865316) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 2214846489) (lf 126457528238156) (lf 2214846489) (lf 2214846489)) (node (lf 98531217821735768226848774) (lf 101164197412872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 108864402407486) (lf 1892455) (lf 1892455)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 81373255860236) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 122059079008326) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 126452897726528) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 9371981927318366765128) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 828747003898052630) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (node (lf 12416606359) (lf 16442785800) (lf 12416606359) (lf 12416606359)) (node (lf 1108007568553951430) (lf 828752502127362080) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227913)) (node (node (lf 3959676955) (lf 9150566939844758159404) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 1103503967650562116) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918370892693662) (lf 104465013653546) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 7822338323837052616762) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 7453250294686092181516) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 385041) (lf 963882479503720524) (lf 385041) (lf 385041)) (node (lf 103915728511117) (lf 9150621000632472748108) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 96767089967126) (lf 14027448521) (lf 14027448521)) (lf 206716307161192)) (node (node (lf 83572884127876) (lf 8412724187497681911832) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515673) (lf 134700107366420) (lf 1515673) (lf 1515673)) (node (lf 122610245066907) (lf 12349341728) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 2214764557) (lf 125356808634426) (lf 2214764557) (lf 2214764557)) (node (lf 117111478853827) (lf 76974940848136) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 108863462883376) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 14362402902) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 963886874261880896) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 114358605185036) (lf 42336231399437) (lf 42336231399437)) (lf 17248936145)) (node (node (lf 1433759) (lf 1035945571099918422) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9371972927815693402198) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 111060741341206) (lf 5839151123) (lf 5839151123)) (lf 69826438225983)) (node (node (lf 118208171548823) (lf 139649520484396) (lf 118208171548823) (lf 118208171548823)) (node (lf 102816351084699) (lf 134700912672800) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 10738270240) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 738665112659066888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 108864000032838) (lf 1859747) (lf 1859747)) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 16644137080) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8486421118188385828936) (lf 101166882275492) (lf 101166882275492)) (node (lf 990906280989720716) (lf 7453250299084138692628) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007267)) (node (node (lf 10805715085) (lf 1144040758250029158) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430800) (lf 9371981942711529554020) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 96767358402586) (lf 121510330671253) (lf 121510330671253)) (lf 17249067233)) (node (node (lf 84122774184073) (lf 7822338316140471222316) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070832476190) (lf 16443113520) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025162959) (lf 130852890460196) (lf 123710025162959) (lf 123710025162959)) (lf 3522875)) (node (node (lf 4362346521) (lf 119860995244116) (lf 4362346521) (lf 4362346521)) (node (lf 127007486189767) (lf 855758702970912776) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 909831585313407038) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1026904286984699928) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 139653010145376) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874249) (lf 6272586616372495335436) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040878283) (lf 1071965570348154950) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000834017446539126980612) (lf 954873081225707592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8265105227498765598796) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 84672461881366) (lf 16040714439) (lf 16040714439)) (lf 17114800375)) (node (node (lf 14161207443) (lf 900803493190172696) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 1103478675124649996) (lf 12416508055) (lf 12416508055)) (node (lf 1108007568553853078) (lf 828753601639006240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178765)) (node (node (lf 102815008776339) (lf 9371954890327439704108) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 1103503967784779846) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 111062083518506) (lf 193520556818512) (lf 193520556818512)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1105984) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8486529196882861523002) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 909828289194442764) (lf 120410416455883) (lf 120410416455883)) (lf 1958119)) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 8265105231896812109908) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206733) (lf 101165136936982) (lf 15101206733) (lf 15101206733)) (lf 1153058410315284664)) (node (node (lf 116558232961156) (lf 9372062965723380514840) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 1103490770423824406) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 104464342564896) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490073)) (node (node (lf 156132798791692) (lf 13422362688) (lf 156132798791692) (lf 156132798791692)) (node (lf 125908377182403) (lf 828744803935240200) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 122057602613296) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244383))) (node (node (node (lf 1105927) (lf 15033171975) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1026938369496236096) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 828744804740546580) (lf 114912724082885) (lf 114912724082885)) (lf 17181819088)) (node (node (lf 1187857) (lf 1026940568519524363) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8412724223781565628506) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 130851950936086) (lf 14295916691) (lf 14295916691)) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 954857684640202796) (lf 14429642899) (lf 14429642899)) (node (lf 846779546229620890) (lf 1103492970386636836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701855) (lf 828759099465662500) (lf 69825498701855) (lf 69825498701855)) (lf 3309863)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 7010555456314998652936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 114361558171728) (lf 57731139018789) (lf 57731139018789)) (lf 3309935))) (node (node (node (lf 13490004101) (lf 17046790270) (lf 13490004101) (lf 13490004101)) (node (lf 101166882259080) (lf 9371900862525073948744) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 12349243412) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 11879456905) (lf 7527046284777389129752) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1103466580228128776) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 104463939911706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 101715094462601) (lf 9150503889449974857772) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 134703731900490) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 8191210143922015158310) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 53328528744465) (lf 136353669906516) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023109831) (lf 108860778528776) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 7453376426261984362564) (lf 131407143526599) (lf 131407143526599)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 123154362793995) (lf 548869) (lf 548869)) (node (lf 88521290481808) (lf 126458199326806) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466157489704943750) (lf 8781559980984648679432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 13154189380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 112159246352448) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8486484168583169130568) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7674755343157132083220) (lf 6375989319) (lf 6375989319)) (lf 1108019663920054450)) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532083) (lf 1103478674856214536) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672326) (lf 8191264180520473935898) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 9371900847131911159852) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028256) (lf 1103490773108179006) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612319) (lf 11140923430) (lf 140202699612319) (lf 140202699612319)) (lf 3522881))) (node (node (node (lf 1597579) (lf 900814488306286599) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 828750301761896460) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973761194) (lf 130855440597066) (lf 15973761194) (lf 15973761194))) (node (node (lf 774698310208405636) (lf 1026930675532202056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511147) (lf 9150566957436944203852) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750395977) (lf 7453223278585886048278) (lf 53331750395977) (lf 53331750395977)) (lf 17114783959)) (node (node (lf 1677893651) (lf 8265042148516679974936) (lf 1677893651) (lf 1677893651)) (node (lf 16577257623) (lf 16442818572) (lf 16577257623) (lf 16577257623)) (node (lf 1558297154224275482) (lf 93469226123296) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303)) (node (node (lf 981871590588432522) (lf 12482773050) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 134704133898320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 130853293113386) (lf 123710025212113) (lf 123710025212113)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 13422911560) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1026930672914726976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 7305793435686459179020) (lf 14698537163) (lf 14698537163)) (lf 16040911055)) (node (node (lf 1695889) (lf 1144030862645379156) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 9371981933915436531796) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 855766399552307222) (lf 14027399313) (lf 14027399313)) (lf 2007261)) (node (node (lf 84023517438318590189256710) (lf 116559775957036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559987) (lf 1103512760656707606) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853197) (lf 108862389141536) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 6375612447) (lf 15033172032) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 84671522357256) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876195) (lf 891820490707484740) (lf 1876195) (lf 1876195)) (lf 3408225))) (node (node (node (lf 1122439) (lf 15301640203) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 1035953265466703936) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301381) (lf 84672327663636) (lf 121510062301381) (lf 121510062301381)) (lf 974947)) (node (node (lf 2214731785) (lf 1144037459715145824) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150621008329054142554) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 828752501724708890) (lf 14698569875) (lf 14698569875)) (lf 1153061708850118878)) (node (node (lf 13745439023113) (lf 7527172396562072010796) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 1103492970520854566) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418639) (lf 104464611000356) (lf 69825364418639) (lf 69825364418639)) (lf 3178801)) (node (node (lf 14966841503) (lf 119860458373196) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 936849886690279432) (lf 56630687883331) (lf 56630687883331)) (node (lf 134155788370084) (lf 7453367415764194721854) (lf 134155788370084) (lf 134155788370084)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 10201686040) (lf 548899) (lf 548899)) (node (lf 1008894837821472912) (lf 125358956118106) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 130851011411976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 8191264204709729747014) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 125351036977159) (lf 614411) (lf 614411)) (node (lf 12550791339) (lf 9371954905720602493000) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 122055723565076) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1103490769484300296) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 122056126218266) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 828750302635278472) (lf 9371909854331165917228) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 909828291207708714) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 1026915282369413164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8412616119798322495546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514207752328) (lf 7453223273088327909388) (lf 110514207752328) (lf 110514207752328)) (node (lf 827469) (lf 14899019870) (lf 827469) (lf 827469))) (node (node (lf 918828891447050372) (lf 1117002667811340360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059277) (lf 8486529206778466173004) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 7453250300183650320406) (lf 123709085573325) (lf 123709085573325)) (lf 2023639)) (node (node (lf 10182981044251920580612) (lf 8412634115505134338072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986675349635222) (lf 1103478675661520916) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610379350171) (lf 855785095008075808) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 2214813717) (lf 117660227125306) (lf 2214813717) (lf 2214813717)) (node (lf 55531042054213) (lf 134705073422430) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 7453340386469849055280) (lf 141302345490593) (lf 141302345490593)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368157466630) (lf 1035940071326974016) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436448843) (lf 891789699013197836) (lf 5436448843) (lf 5436448843)) (lf 16040911055)) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9150566962934502342742) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8191246163922941165590) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 10268893331) (lf 125355869110316) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 1103486373048336416) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 909815092638990368) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 4228112407) (lf 17046683712) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 87970057289736) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 909835988728627270) (lf 15504007363) (lf 15504007363)) (lf 3539297))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 7896125307828606435400) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989769924) (lf 7453223277486374420500) (lf 990906280989769924) (lf 990906280989769924)) (lf 679987)) (node (node (lf 5436088337) (lf 1144039658134208523) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 9150621011627589025888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 7453250302382673575962) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148553160883421374)) (node (node (lf 1261025489527685128) (lf 8412616112101741101100) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956063) (lf 1103512761730449446) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 114360215797796) (lf 123710025195727) (lf 123710025195727)) (lf 3326257)) (node (node (lf 4362346527) (lf 136353133035596) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821735768159698950) (lf 7453340364479616499720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 891817186803892286) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 7305586270103599759372) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 13288407110) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 136348502523968) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 9372062992111659581512) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7010456384819777716246) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (node (lf 12819308711) (lf 1103503963624030216) (lf 12819308711) (lf 12819308711)) (node (lf 999917328870719638) (lf 7453223284083444187168) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260681)) (node (node (lf 3959644179) (lf 9371927868729675431980) (lf 3959644179) (lf 3959644179)) (node (lf 13624713411) (lf 134703328591940) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 7453376411968333201450) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069726666756) (lf 7896125300132025040954) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99739700883462732043010058) (lf 93467883945996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438291535)) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 9371981929517390020684) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 909828289865531414) (lf 15101206735) (lf 15101206735)) (lf 25233924214)) (node (node (lf 954846693886673028) (lf 8486511163792654336024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2039993) (lf 1103469879702585366) (lf 2039993) (lf 2039993)) (node (lf 122610245001371) (lf 999900283084193824) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 156132798840852) (lf 126456320278586) (lf 156132798840852) (lf 156132798840852)) (node (lf 125907571876035) (lf 828743704423596040) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976714698912) (lf 891809490222497840) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440987))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 13221666949) (lf 13221666949)) (node (lf 1433767) (lf 981901273039798336) (lf 1433767) (lf 1433767)) (node (lf 5167996941) (lf 122055186694156) (lf 5167996941) (lf 5167996941)) (lf 17248936113)) (node (node (lf 1695903) (lf 1117010364392734806) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 9150621006130030886998) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 114359276273686) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640414)) (node (node (lf 14429659287) (lf 7379535393577343860780) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221098) (lf 1103512761327796256) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034719) (lf 130852622024736) (lf 53332690034719) (lf 53332690034719)) (lf 3211559)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 936859785516154954) (lf 1876069) (lf 1876069)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 17046683655) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 9150503904843137646664) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 93468420816916) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 11879456909) (lf 1144050653854679160) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 9372063008604333998182) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 909828290133966874) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105593)) (node (node (lf 101715094462613) (lf 7896125292435443646508) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325103) (lf 1103503966308384816) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862871) (lf 96768163708966) (lf 140202833862871) (lf 140202833862871)) (lf 3244351)) (node (node (lf 6509830169) (lf 123159530176596) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 7453367386077380771848) (lf 127008023060679) (lf 127008023060679)) (node (lf 65427854647335) (lf 114361960628286) (lf 65427854647335) (lf 65427854647335)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (node (lf 12101532530700077006856) (lf 828747003226963980) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040878251) (lf 114362765934666) (lf 16040878251) (lf 16040878251))) (node (node (lf 95117487743109) (lf 963880280480464968) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 8412679180088710447180) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8191048005539336503318) (lf 16040845519) (lf 16040845519)) (lf 16712130791)) (node (node (lf 12013756563) (lf 1026904284635594776) (lf 12013756563) (lf 12013756563)) (node (lf 16577405095) (lf 134702523580428) (lf 16577405095) (lf 16577405095)) (node (lf 9076798001593970114710) (lf 91270202834976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 120407194820755) (lf 8486529189186280128556) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 134703462809670) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 909820590197129258) (lf 193520556818464) (lf 193520556818464)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 524299) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 9371972912422530613306) (lf 11611185285) (lf 11611185285)) (node (lf 13893214411) (lf 12349177868) (lf 13893214411) (lf 13893214411)) (lf 2089199)) (node (node (lf 1187979) (lf 1008922873824018516) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 8412679184486756958292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556881) (lf 7305766419586253045782) (lf 123709085556881) (lf 123709085556881)) (lf 140754200461496)) (node (node (lf 116558434312324) (lf 102266124582956) (lf 116558434312324) (lf 116558434312324)) (node (lf 1414164371814629418) (lf 1103496267982045206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253801626) (lf 7453367399271520305184) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162395)) (node (node (lf 1302559) (lf 13690830912) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 7305586267904576503816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214430625952) (lf 11812012080) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3277151))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 1117010363385823296) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301387) (lf 7453160227091591118868) (lf 121510062301387) (lf 121510062301387)) (lf 17181819056)) (node (node (lf 1140957193) (lf 1117012563415990362) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8486511200076538052698) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 828750302701420570) (lf 14698602707) (lf 14698602707)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 963864884029161516) (lf 14429708439) (lf 14429708439)) (node (lf 855786745484361882) (lf 16443015204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 96768029491236) (lf 52232909938767) (lf 52232909938767)) (lf 3162411)) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 96766150443016) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778560549) (lf 14899675230) (lf 6778560549) (lf 6778560549)) (lf 3482023))) (node (node (node (lf 10268844169) (lf 900822189384204346) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 8412679177889687191624) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 101165002719252) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 14026940553) (lf 8412490000317058220056) (lf 14026940553) (lf 14026940553)) (node (lf 1450157) (lf 1103469878763061256) (lf 1450157) (lf 1450157)) (node (lf 1098999269653250196) (lf 8191210137324945391642) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3187075)) (node (node (lf 88520954912905) (lf 9371864818334892130348) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 134704134553680) (lf 17114325151) (lf 17114325151)) (node (lf 122610245099727) (lf 108862791794726) (lf 122610245099727) (lf 122610245099727)) (lf 3375425)) (node (node (lf 53330676293657) (lf 139652204838996) (lf 53330676293657) (lf 53330676293657)) (node (lf 7896134315035445444742) (lf 7674755336560062316552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526567) (lf 108864805060676) (lf 131407143526567) (lf 131407143526567)) (lf 3441023))))) (node (node (node (node (node (lf 286731) (lf 136348502523915) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 136353804124246) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 130855037943876) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 116557292929088) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 9371927884122838220872) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 111060607123476) (lf 7449731143) (lf 7449731143)) (lf 2040053)) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 134702523547656) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 909811794104107034) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293443)) (node (node (lf 720660063086346376) (lf 8265105209906579554348) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047604256) (lf 16443228222) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699579599) (lf 130853024677926) (lf 140202699579599) (lf 140202699579599)) (lf 3547567))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 114362699792580) (lf 7305631306099873546252) (lf 114362699792580) (lf 114362699792580)) (node (lf 15973564586) (lf 122059750096976) (lf 15973564586) (lf 15973564586))) (node (node (lf 918813498284261508) (lf 1035937872303685639) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 8412724216084984234060) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 90170020102166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2089207)) (node (node (lf 5704425491) (lf 8412616101106624823320) (lf 5704425491) (lf 5704425491)) (node (lf 855785096216887446) (lf 134699570495500) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1558297154224209946) (lf 7010555469509138186272) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260687)) (node (node (lf 981886983952621706) (lf 109963645616186) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 16443490398) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 909828291610361904) (lf 123710025212065) (lf 123710025212065)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 13690830855) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1035937872303685696) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 107761535320076) (lf 14698504387) (lf 14698504387)) (lf 16040911023)) (node (node (lf 1302667) (lf 981902375571374166) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 9372062998708729348180) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 7305793441184017317910) (lf 15101206673) (lf 15101206673)) (lf 2007229)) (node (node (lf 10256777027746147745798) (lf 117659287601196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559979) (lf 16442933274) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 891800694129475616) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 2080595991) (lf 15301640256) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 828750301493461000) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 936856486981271620) (lf 15369789635) (lf 15369789635)) (lf 3440993))) (node (node (node (lf 1237127) (lf 15301959780) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1144039658134208576) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 828750302298767380) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 3288473609) (lf 1035953267681312868) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9371981937213971415130) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (lf 1153061708850118846)) (node (node (lf 18143619768329) (lf 7896107278036934131756) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244511) (lf 1103496269055787046) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 108862657576996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 8191210140627843104918) (lf 123158993305676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 12349145096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 107764890763326) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943931928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108083344) (lf 126458467762266) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729796874311) (lf 828743704692031500) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 909835983359918150) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 125353386082368) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 9150611991234194735176) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 9932963860) (lf 14966989007) (lf 14966989007)) (lf 8523817079)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 1103492968507588616) (lf 12819308723) (lf 12819308723)) (node (lf 122609976533143) (lf 10335617050) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 828750302635262088) (lf 8265123224305089069100) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5033730115) (lf 1103496271069052996) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194654) (lf 12349423658) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227975))) (node (node (node (lf 1089541) (lf 1035922481355735084) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8486403096093294919738) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 90169349013516) (lf 114362699792520) (lf 114362699792520)) (node (lf 827437) (lf 15972810856) (lf 827437) (lf 827437))) (node (node (lf 139275) (lf 1144024265575612488) (lf 139275) (lf 139275)) (node (lf 103915728511141) (lf 9150611993433217990732) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 93468555034646) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 117108257235091) (lf 9150503878454858579992) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974287171734) (lf 1103489670777962516) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 121510733373595) (lf 891813892027105312) (lf 121510733373595) (lf 121510733373595)) (lf 3211543)) (node (node (lf 2214813709) (lf 119859250413626) (lf 2214813709) (lf 2214813709)) (node (lf 55531042086981) (lf 134706147213416) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 104465416306736) (lf 123709890896033) (lf 123709890896033)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 14227767307) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368627269638) (lf 1117004865827602496) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535388921869) (lf 8781541968785162420236) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023)) (node (node (lf 1433735) (lf 1026938369496236043) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 8412724221582542372950) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 891795196571336726) (lf 6107603027) (lf 6107603027)) (lf 69826975227999)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276715) (lf 16442982432) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 114359947362336) (lf 53332690034775) (lf 53332690034775)) (lf 3227941)) (node (node (lf 6375596055) (lf 112163608428616) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 720650714149552136) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 936857586492899398) (lf 15504007331) (lf 15504007331)) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 16644104312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 8265060189303468556360) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989769868) (lf 90169885884436) (lf 990906280989769868) (lf 990906280989769868)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 9371981940512506298464) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681532436) (lf 93468823470106) (lf 186922681532436) (lf 186922681532436)) (lf 17249067257)) (node (node (lf 1261025489527668744) (lf 8486403088396713525292) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216705567) (lf 1103492970789290026) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862875) (lf 122056797306916) (lf 140202833862875) (lf 140202833862875)) (lf 3359035)) (node (node (lf 6509830175) (lf 139651667968076) (lf 6509830175) (lf 6509830175)) (node (lf 118210990497987) (lf 104462731952136) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616103) (lf 7674755366246876266558) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 963853892201398296) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 7453160222693544607756) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 130855172161606) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 139647037456448) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8412670172889455689804) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305604289999667413014) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 134699302060040) (lf 12819308695) (lf 12819308695)) (node (lf 1108007568553951382) (lf 90170691190816) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293449)) (node (node (lf 6107389979) (lf 8412724198492798189612) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 1103496271203270726) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 108863060230186) (lf 1843297) (lf 1843297)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 12483387450) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 9150548933142830039098) (lf 11611185315) (lf 11611185315)) (node (lf 12175202411205714526218) (lf 7305703363693911605260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826438291503)) (node (node (lf 647199) (lf 1035940073810214988) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 9372062994310682837068) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085556937) (lf 12349259798) (lf 123709085556937) (lf 123709085556937)) (lf 25233924200)) (node (node (lf 116558434312338) (lf 9150593950447406153752) (lf 116558434312338) (lf 116558434312338)) (node (lf 16711622809) (lf 1103472078725873686) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 101165808025632) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 156132798840844) (lf 136351925076026) (lf 156132798840844) (lf 156132798840844)) (node (lf 117111747289283) (lf 7453151213295266594824) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 111062486171696) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 13221798021) (lf 13221798021)) (node (lf 1892519) (lf 1026937269984591936) (lf 1892519) (lf 1892519)) (node (lf 44535388872717) (lf 9396092940) (lf 44535388872717) (lf 44535388872717)) (lf 16040730801)) (node (node (lf 1695919) (lf 1144031962157006934) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 9371981935014948159574) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 122055857782806) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640382)) (node (node (lf 10671546515) (lf 900814488306450476) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1103473179177041956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 7453250307880231714852) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 7453250292487068925960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 13557497930) (lf 7047258181) (lf 7047258181)) (lf 3342697))) (node (node (node (lf 9740205143287027277830) (lf 17046757502) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 8486457146985404858440) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 96766955749396) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 14026940557) (lf 94568200896536) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1103458883646619656) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 12349292570) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249018081)) (node (node (lf 88520954929289) (lf 8043699245025388494892) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325087) (lf 134703329247300) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 999900283486847014) (lf 123710025162911) (lf 123710025162911)) (lf 3277119)) (node (node (lf 4362346513) (lf 125358553464916) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151171) (lf 107761266884616) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 122058542137406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1116976279532273688) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 7305604284502109274124) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040681643) (lf 8191291228506517274698) (lf 16040681643) (lf 16040681643))) (node (node (lf 112709673787525) (lf 981894678989979720) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703013) (lf 9150548943038434689100) (lf 3288703013) (lf 3288703013)) (node (lf 8781650092566125297862) (lf 828750302432985110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130775)) (node (node (lf 14161240211) (lf 1116976278525181976) (lf 14161240211) (lf 14161240211)) (node (lf 16577405079) (lf 1103489670241091596) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 747685506053357600) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 120409073901723) (lf 9150611975841031946284) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 1103512763877933126) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 114360618450986) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 1138752) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 9150620990736868098106) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 101164465848332) (lf 120410282221763) (lf 120410282221763)) (lf 1958095)) (node (node (lf 1187975) (lf 1026937269984591883) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 8265123246295321624660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 7453340372176197894166) (lf 14027432081) (lf 14027432081)) (lf 2105589)) (node (node (lf 1237015) (lf 11543248940) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 16442900502) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 990912328639266970) (lf 107762877497376) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163)) (node (node (lf 2214846491) (lf 14227767360) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 7453160220494521352200) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 130853695766576) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 188423) (lf 15033171979) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 1026940568519524416) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 82473304375316) (lf 114912724082829) (lf 114912724082829)) (lf 15973613744)) (node (node (lf 2214731789) (lf 1144034161180262490) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150593986731289870426) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 7305631313796454940698) (lf 14430134467) (lf 14430134467)) (lf 141304358756543)) (node (node (lf 7895918115861830975622) (lf 1026915279751872556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107373) (lf 134701181108260) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 909828290805055524) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 14966579355) (lf 139651399532616) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 882806691161735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134550210374361710628) (lf 1507432) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359091))) (node (node (node (lf 13490069641) (lf 1026922976333217803) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 8486466154184659615816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 104463537258516) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1103472077786349576) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 101715631349909) (lf 7896161321232462676012) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019321196232862) (lf 2007224) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612375) (lf 111061815083046) (lf 140202699612375) (lf 140202699612375)) (lf 3408193)) (node (node (lf 53330676293649) (lf 119861129461846) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 111059801817096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 8781541999571487998020) (lf 127008828350631) (lf 127008828350631)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c23b3c10f0ec71d8c0d781ad18211d8e61481b118d10bc616380eb05e11d7e14b829518591d763b3875e8eaf07240308f4085e30e04178472d8e221fc43ae8f108abb0724073805d06760b1c7a0872d0fe21c4402e808b1dbe1efc3b18f6305050dce2ae8f130296158439a875706e515762af855d0eee0dca202c06b08093b560ec85948ef316442c9877589ba14fa3adc63d0dd71bc437547578f7e1de21b8c2d100c207241b88ed50eae1f843ba473d8fe21cf2383c00f0e0e1d6a7bec10902c6050a7bdc02907b13de60ea80d89eef05340904f7587ea1462723c04b1c8d092e030824a9ee7123c33047278982083205dc72701753dc6081848d01b13dbe0818f6d891e036238dc71b01353dae26086628f371e2c388472181761e6c3904f6985f203627b3c17904093d9610285b688730e4421c4f63800601ba3cbc2cb1da91e363c687f30f2d3d7604982d701b13bbe17f80d88f1f02ec77781448e4b02ec39087250fe21f84388878f1eba0f9a7b0c4a10cc53d7e25d86629eb707240448f5a9ebb00140394f5b821a3c4a7acc03101353d5e38987608e07039c24285f10e053d5607a86629ea712fc06c4f5181761c843f8871100e53d3e02e816702893d2e06080c71e951c0e209805d0e053d3639080ba8eef1ddc05d4ef980ba3be21b8c33b06e13d2e23380a69e93059c072807780ba01da77cc03500dd16660b380e5058a3b72179c38105e512ae2cc84aa9dbb017476f87bf0eb6092400480031db93b7e02e87170e6a3be23bbc7270fb21dda37fc00f01763b7c37f4f478f7e1d8a38dc71b01751c8e39180ba9e8b0b7432d4f439e620e2238fc7130e3d3d06086814284ff0cec13f4f3f89a2153c2924f3d8a9e2baa79dc1dd1e730b6c1bf4f37811609fa79ac36907053cce3fd87718fea1dc23acc08f01ea0ac43ac4f318fce1e02383c7bf0e0d3cbe2678eca8e1b1c343d34f2d9d021672795c68f0d653ca63fd87b38fea1eca3f3c7e90fcd1ca639480ba9e4f1ebc3e587fe8f471fd43d14e738eba39cc1764f2581e60812791c4bb0cc13c8634b85570db13b460798ed08fef1fe43fb8ebe9e3f264c2af898a9e3b124406c4f1b893a1642384c0f10e113c660c180f904093c5e14080bb1dbe1d7a776c0bb1dda3b5278ac7e10ead1c4e3f087129e1b01847864f1380be02ec777814a8edf1fe43b74f1185320a02787c75f0ece0bba736c0471cd93c36019806e9e1703ac3b2471d8fe61c72387c70f0fee1b62784c2c90ec93bf63f9875e9ddb3bb43ab4eeb80c23bf238dc7210fe21c6a3a9c0e1053a0bba384c08f008a029237ec7530eb61bf438487110f263baa783c72501751c0e05d87210e4a1bf438187110f1e3bae77580729e0b1f843c74f038eb61efc3c94f018ed60bba77fc4950b293bf610a824a9df70e4428183ec8ecb02ec39086fd0eca0bba77cc06f0002050a77bc71d0ecf1fcc3b34ef5812a3bce24580d89de33bbc05d47318fc21cc2777c7311ddb1f84392476b8e121daa775c00507d13b460478ed09dd31fc43964ed380be00d4072816700de02ec76987109dcf107c1ea4ed99db21d4a772c1c702853b8e172832c9dc31fc43a9473f8fe61cfa3c5c7f10f153b7e3f987228eb3013c05247338e661f643ac4edd828601bc76dc72d1db31fc43884ed78e121d6a0d3c091034d3b5610a82489da71fc43904ed1809a029271ece3d0d6106ae04881aa9c831a3c7204ecf8de2190c3734ecd8d160ef42a584f4844b089411386849d9713ac764c7a70d6a1c3638687ec9d773aec3fb4e9f83ea16723d8ce9f0e1e1dbc3d88ec7867e19b42924ec582aa0cb2761c6910c2a1ac2760c19703693afe34786d89d7b1f9435a470b8fce1c2c3c083829d771c3c3f186b49d730bac1c1479b8dfa1e6c2544eb78202082a75ac4cd09d53ace34c83e30a093ac60f2837f01ae164a757c6f51d5b1a847454eab8d5a3aa634386f50d713a9e34786b49d4b08840164ea38b3a13343e387a509d53a8626785249d3f1df41c24e9d8f461fd43e24e9b83f20e1274cc4d10a493a5e040842e9d2b15143654e93897e1982748c7470f4b1fa43d2473b8e1a1cea747c7a11d1b1fe43d84e8b8d0e1ae23d5c7f90f553a2617082909d0f152c1e4846c9d0b1514221846c9d07166c740c7e70fd21f1a2f1c6890bc539fe26684e89cfb005401483d29cf7087c15482908a13143c28481208a370e6c28d4e7982e239de08781329ceb301c2078bfa8d7b1bdc35e4e738fe21d92738c35f06b539be03583ff0d520ff2736c06501f205f40414e6b8f22088e3ec87328443088411186849cd301ac24983fc9ccf01ac35c869d0d3e1012732c0f903aa05dc1024e638cb6198c16e8e61893a036272fc54908dd397633c867f0a2d396e2a9859e9cb305fc09e4e57817e083e066820a8413083c06082089cab1a1c35e4e538d0e1a6c35d4e5181a6082a28dc0950926112228ac51b0cf61452727c5b10b5e1b2a726c5a90b4a1b2a725c5170a2a1aa42c74e45812a0e54722458f891a01ac20f839307fd162e2c780d50b1539260ec85ab091e1642723c06501fa10940414e4588b6122c22447cf8fea1f3a721c5490d9512c625884c301b139063598e3f8dae38f63f18e3b8ff21fda71cc6930d6938de08f81a49c6b136426d802c9c67153c718c4d10a45) (q (ReplayFast.packedGroup 6 0x1d5c23a8bbf00ce03640f18c0108f612245fe8657180932d665a8c3b84de30ea7bcc26f1b8132d610a82cb0e121fce14987f2982f3edc6bf82cb042a022c0308c1717da2ec419d81c9011e0a0c3b08efd0e621c8c3ab8475177e31060338f78982f35fc16582150e5a32d4620833b05061d8439887571cca305a65ac2cb042a1c2414982810ec21cc4732826f1b821d5c65a4fbd839206fc69c4fbb8ec21cc43ab4fb98e1202945e5804d035a2eda7dbc72d05ba189a32cc6590d953ed606e803100dd3ece06b84c89f5f152c3654fa1860a0d6a710c2db03ca3dba3a7c1e51c4108ce10982810e9e08ca7cec2fd0e113c362e586289b4f135476647558c7e0362396c72d0eaa369a781c05707a5399e0f080671e191d5639687551b19398678783d69c430ba47304c298b8a18a21f5cf0307d5304624c83fc8ebf38942448e208eab35fc3aa8c288e5b36dc3968d7f1f3a1d7c0758ced042a0b1461082971ccd1d7e3af8fa118211d7e608875f17fd3e8e2a584f68ebf0854075826d0ebd3e766148d9a8e5b1cb46db4f8d891a0ff27bec73304953c66111800e9a0f1234264472d8e5a366a636c7111e811cb639680f718d91d5614c8f7c8e5b31b46bf8faf0eaa30a43968bc31a020c5c64c81671f3a341a396cc6d185235fc3aa8f8d0e5a058470e8f9d1c451cb618b872d194b059c669472d8e5a3c646528f7c9d0f0e4c1e94ca585260c5c74385991949322601583d48e5b1cb47d18c891f3b036c161841b00ee32167d287108e5b1cb46424c6d9afe3ebc3aa8c2918da2f0c18b8599193131b66148d7f0eaa3e347ce804d009e0c5c636816902ce31727d1c169190d31b678c81ad18d932263968c889f3b3e747d14fb18d86198a7d7cdb71b3601b47c64f91804e09127bec0eb1ef93e366bf8f9118512fe623a847b08f211f46008bf9180a07940358f8c9f232ffc1368f911ad53eb631485c50ba609127c8c0eb1f213eae1c984049f5305fc1024fa780de00c461d4fa5842a3b841244fa381ce3df2614cd7f18523e8607382991ef93e7e11082449f1301cc7b8ced90f2d3d3e38980729e33039c16182951e9d30a63aa8f7101c23e246148bb101c23c6461d4f9d852602927c4cf8917fd3e6e727820a9f2f16ac1054f959f2a393c1064f8b891a10127c4cf8b1afe085416187f29ee335fc7c4821505863dc45d882970fe71fcc1404f719f2e09b410a8c3b052e3dc27cbc2150ebf1d7c7b84f899afe3e247cb8bca9f3312e43314f979f2234541368d309f23085416182951ccd3e266bf8f891f211b7617486dd06fd3e5602780f31f270ad40524f9181e63df4149829517a2013c0524f899f163e227c7c7970e663b927c6c2e901b13e2e14987089f1335fc7bec2151ee30b0c7334f5b81ee119c0544f5987260f5a743c04d027a04cc05280ad004e03dc74382449eaf3c0438b4f4f842600d41408f5700dd1fc6045829504261fc27a6c78507093c3e1cc83970d09394e3778e529df7075c1024ed38de61a942ba86e49ce70b0c14a82131ccf3c3c1404e598dea39523a7c74f0ec136b63e4859a9b13040426447f9899e0ea427447559afe1d543fc4cf182ce3b923aacd9b1afe37c410a82c50f2e1d5477e82830676340a3fccdad19e236243fac2cd0676085414187f38ec20cbe78a8248864f0c9c33e832e849f093c78183e886e707441b947f1858639ca38dc0870e351c0e16287028dfb018c37e47e983823b4a13fc08b04fd12ae23d84aa85e70b1c1794439811a10e23f0c2d11eb51f7e2408efa8fbb1a1c73347db83823df23ecc06b1ee11f5e0e08f4e8b3307042cc47d5810e3d623e5c0531cb101ce02e807280df0174037407580ba01d2038c05d00e1092603082488137021c04d428181160a020ccc08903310fa603183e8886f023421b43e780c60f9a1f6c06307d90fae03183ea849b0184126424f80c2093a0a5c05f0295051602f8144828f017c0a3414980be05220a1c05f028510d604684348507022c14146b98d0e1ae23d6c7e90f591ce63f487388e8b1fd43a247018fc21c023a7c7e10e9d1e1e3f88f4c8df71fc437d47858f0e1e123b9c7870ee51d2e3c3874a8f931f2c3e447b78f961eda3d7c7cb0f5d1e9e3e587a68e931f2c3a447d38fba1f4a3cac7dd0f2919be3fc866e8ef71dec3eb47c18ef61f023cfc77b0f3d1efe3df87da8f7b1efc3ea47518f7e1d423c4c7d90f791d363f987888e0b1fcc3a6466f8fbe19ba007c705001d1c06380800e8df71bec007479780c21e5a772c10d00be3b927a5c0511e953c660eb8f189d13024c74446bd8d0e1af273dc0931cf5112604a8448815b023c05640a9811e02a22f2c6890bc90a46049829089ef1a2c27b43ff80d60ffa041c0650105029e04780a6814b023c05240ab811e02aa0afc06702bd17a634485e88bcf1a242f344fd8d1613f227cc68b09f113d634584f489f71a2c27d46bb8d0e1aea71bc0911c6d069604881a4834702440d141a9812206a2200c06b0801100e035840287fb01ac1fe4f878d3a3aa2734c39b1cd13c361748f1c9ce739cc140472d81d6085404482c502d21cb47864f85979606bc5d84f83976e06c45d84f8183aa05e47924f7f8ba200b27b1c3811a953d060738f0c9e231be43314edf8df216ca616c1d5040930460d78c328d731a7c35c4777835e) (ReplayFast.packedGroup 6 0x305a6f7c1551bd31ab428e4de58d5a0caa6eac4d509f137362ab859c9b8303fc2d981d91cc5367637c84c10b790e5e33f85e50bc6015c1cb83d29b33151c6cac4d509ed179e1e485e69b231ab40aa832a9b1b0a2c7384d638df21b2a6afc5c50c45355e1b183569a9b151422185389a931f142cd4d418d5a055428b4d3d9d021ad269cc5c51a630f0c2f14d238b9200b268ac6c30cb534262a985269a0b02042184d0185c20dfa67ec7c50f8e1e8c3f384eb0cce1ad267cc5c90b8e00b267ac6690d6933b625085a299c3135c29c4cd18d121b2a664c4bb0cb532fe17b8eee996b0d7c3654cad8c7a1b92652c64b01b1328634986b5193b3cc41c24c99897616ca64ac3630709321631e86e698f30a2c3124c738b8a1792634c28b06a9318e0448087036f07e40db47b59e7e1ed462ec7e70d691e4e24784c701b101862678528800f01843c98f051dae3c1c003824a9877023424187869867023c07980d89803151429f4bfd80a2029a5ebcbfd038e2f5a5fecbfd192a073c67e4bfd839a07240e88c9c97eb04047cb4bd7839607246614bd187d21e6e3cd807296f707640808f6c96df017c28187df1cd6052a3fac03701ce106403944538b96188a01ec0e108a600f438d47f39b6610346d84797803606923acc57d09ba14e23a8c1db022e068a2ddc5331c6d16d62dd86c10b691cd60e681428e5b13742a0856b0a710e2e08881d303450b2e1c9850f18210a0e0d181a7023e14e2140cf010e6901d603a8d9a8467393c104407580ea35fc1198bf501ca03746a58dd705023144165838a85030a0c7c08c508467340c03a8d7f17ea08cc1404701806a01ca1efc5d31efd0a061ef8281062e375a37dc6fb08f6121470446fb9c3e11e470645b18bf618043424281994a352a119cd7f00ea058439685b10466075c0ea81d919f2326468282810596018404581cd1dd916c639680ff00ea058477d8d7f07bf1fd46f84283990e0594669423381fe0812118c0d3040905f635386e482e315d42d940b3873e0e7434240af8a9211b203ac72d1afe05c406d80b3015e2dbc676817d17ae039407480dd1a46366461980751da20acc1588f9b1aae075c0ea82111b2208c4656407599da01d46ab82691b1901d66398033011e084411982db03ae1f646ca8d9d082617c403a8ed9049508ce1088d91046232b43bb8d8c84631d5c399824882fb1cb40578758816308c43a88734815f05c405880b301b635fc10a8bf501ca03740578ce1184208cc0be8c62846708cc64c877719e908ce08487970e66050a057c17117ea0374628817117ea03a407280b301b635fc39680af05060f7c6a48d3104d2345401a823287bf2f446eb4283815e05c45fa80e51afe0854059838b1a720cec14187610e621d5c650810f1a6205d40268132871708540bec7f31da102be0b88bf51afe1cb405780e901ca02cc0be8c691a9200cc119c2db1a9a08cc0478419082634f46a08f4b0fb108ce642807482fb03a406d817d1baa01b40eb82db011e036c102820b0b5e16c40c58be3095a02ac1598b7a82fb075c1998204815f05c45fa80e901ca35fc10a80af016601840be8d3918d2352419d810b00660a0c3b087131e2a1c041c580751dd6101c1ef85eb180635020bec17117ea03a405780b301b635fc3968bfd02fa31e408580331b820854030833b05061d843898f150e0201d4775838b080e0f7c2f58c031b9905f606d877701b602cc0748bfd015e30040858033187632fc0be8215015e02c405980611be608cc00c80511bca106403a87111dd23b8437d81451dd60e3427f85eb1f1637a2119c0b301b60294053829308ce08cc2ed8de498770854030833b05061d8438987311e2a1c0403a87571dd60e2c20383df0bd63324601c48d07fd30067c78c5c97fb08546f7833b05061d84398875719a21ddc6ea4bf597ea1cb25fcc4d509e92fd65ff826f1bad2dee5bd86ca97db15e437985d897a3075c7d4417182e2366a1f5c2111df23b64124424d87d609323acc26f1b1905c66bf872d02e21d645e882cb17d92f461658fa50e223be45e84bed9f4a1c447d34be380ce078406c47599ee23be43ac8bd184d235aa3acc7591abd2f2e2d5820c977f1a9437985750dd12ede0298bb1821e05d4099477783aa3d9a3b1cee10f2d1c8e32a86ca82fb09a46b141719afe1cb40b8817d0ec5176632886e48503122423d8d090cae34020bec17d01f603d407f8f8482fb05f41408bbf062e2f8a140cbe305022ec42ec81af179517660eb8fa91f050a063bb8bcb011e071c1658215011601847dc81ad0eb20a4c5db8bd10502013477e80a70e462fe45fe846717ea010c11985d918051dde0e38bed03ae023c58782db08ea2fe406c8bfd00223e6c15980a482fb30040be826f0eed305e2e285e282fb09bc0eb81b1040a05f463c4c058c7a189a600cf9d18752fb61658215011601845e1c32f1e0d05c6396817101f603d407f8f85178505c639681710ec71d8c5e1476780c21f6c39a8ed70f2d1d8e1378cf482e335fc3968c0102e2025c1658215035e1d8c5e58d39008e0cec14187610e621d5c650876702e604ca0b8c097059608546028bed1f060cec14187610e621d5c5df81d502e20812602c7f51ef130063968d7f0596085404580611f6e305c7de8cb517da2ec419d808f05061d8477e87310e46))) (q (ReplayFast.packedGroup 6 0x302a7c2c0d1019a418c81d884d0b2517d681b88e307c617d42f988c90d62410c3f18f8511c90fb666f806520e60fb445ecbf70816302a1f6c86f206e238c45e806520e6302466f840700d6007c00883a707a60fb473a904887db112c032845b17fe01a40328bd518160fb42f888e0a0e721bc81b88e319be103420988bd2093412435b507188261034702506f9bfa106470a4cdf90de40dc471806b1c2a337c30a88e0a097384420d8e14a0931f943d184ee8c1f119c05344358c1e10d410c4f8f8822322a473c69f0cdf1bdc745421980ca2ee210bc219042e19ba437c59710de01ac0328bfb10de412c203903701a202fc0348065180e30245ea90490992102c2f8844b17ee116c5ff83ed11de3e3c47383c9118141264379048a0db170c2f248e78c2a185c473506b8cfe19e428c506980ca09d2833c1f911292f0e162805b1785419661d87108fd302343f4505185a23b72437d04b10de41448298cdea0c71aa481f5053880e034405f840d1c0a38a471684c90896116c1f68e22a0a3104c66fc0d1019a01ac709884d0b261aa481c486fa0c241740358cdf20a221bc8298d4490df40dc0fc886f0c2a224a66fc40d08263814209906120ba337c6a9905382fe40d266fd037080e104c06880bf209638a4264846718ae037422d8e2308fe02340348d851c5a019c66c80cd00b6059c66f83e30be6414c7178df90dc6164c356903899bf337c47750618c1e10d62098c8e87db0e4423f80d1019a17ac42685930b2213fc28f843507d9183e0358c828c17183c33c860aa0bf152c6ca505d80d6371e6e884131bbd337e74186b6984f10346e34c1f983e337c0d88c26983f06cc0d68c1ea0b71bc436550598de2334282bc16718bd1e463548790a0ab1a3c36a504f8886188a825d04f0836412c828505385a20522828c06b1c29413e825904d80ca01ac5fd504b8822103c824c06518152136351884ca08f3cb435b44358f1a10d2822c3691d7d3f3e0e38fce8f2f03343cb50438d4a40fa818cdc517c1394e729903097a300340018bd09b8b104420b8dc49cb30ce472c4c0d80d6019460685f317f540e606880cd00d6019c2c990390b214106034806700ca2f5465581671a3940fe0358067207b135428c5037866a40da81dc06518111bbe34d86ef1d1540de6ee80d1019a01ac03390370dde164c2c8869f2073137428c503781a2033435d8fdf0d36164a5ddc1631775316e81b816702d2316a81bcc6702ca327a81ac0cd017e081a819c6d91b5b36b43ff5031819e03340348067064e1a84196830506fd40be3c288009143228440881fd1105213603580690c86183a404c84d10111e4603580690b861832038c4cd1d66166c3d587c2800b1c543c8841107ce00140384007858a001a37ec6fd049540b633f868304593d3e10882d30495129e2538f4f0f3940ae02280f1010540a600c801f004a00ac71a84f8a04f126c1ff462b8b9618aa812c6f10bb11efe2318799872a112231cc6a70dcd14ce29981aa886f10dc31c87bf0f311d6629081988297071c086814a8877151421d8758a04707f4810cc9d0d6d407e488812913ed407625d83d4909b04a442641bb813206ea80dc64320331a8c37250178d221ac280ac4d520271ab43424f8b885a3e2c21850118d5a145a807c4d70b5614ec1c58ed69f4b075c7d24f158b8a30a478a8622a01b110c238500b8b86178a776c5e50bc6015c77650098b8a0a1c31250078d5a144a802c02d1c6a13dc0978204a007154c29143c7876a0f1c01641bb83763a442764f7b802a3dea800c05101593c3604a80931e193ffe06e80310e353ff62a6859e9ff704a475a4ecf8d463b3a7fcc3910dfd3fce2a48ff29fef18cc36b4ff58c761972630c095012630a2607cc6718c206bc607482d812a024c3168c2910593dd63548f749fe7025404784bb08dd3fc626784ea9fd7025404885431fd53fbe406812910a13fb6047809305753fae26b853e9fd3023c04982bc9fcf15342924fe5812a024c6024fe398fe06c46214fe18aa614927efc69f0d753f7667b8c3d1fb706bc6994fd98c7a19827ebc1b118553f5635286e89fa731ec67b81b118793b6e76d8142845308a411586849fa31ecc3e2859c8e53022c16187289f9f04343c74fcd811a12043c34fcb8a160e742024fc98d2a1b5a7e3c0ff1f8b075c06c4fc381fe076406c4fc19b92105c6ec4fbf8936100a7dec2d7054631f610f8290807330fc01c8c7c8093012404147f78fee1f8a7dcc6151c5e36142f98e14873f137c286839f0d093ea60338fa89f6f3e9406c809106b53ca679485249f5301ac28a4fa780a604e27d2c09305c203627cec0e700dd3e6e3bf83848f1f017c3c74f0180ae00b23aec6f30dc9121e05082ba85db0b0c176875d1e6d0fa624385ed07d13bc62498f008293070477881489f2f0d447444f8f8b361f143e387a30fce13bc275840b0cce1ac27c2ce3b0da93e0e2ab8f211f0316743e487fe9eff1e943fe4f798a8e1b2a7b8c54709e93db626e853a827b04440d14137827a005409b43bf8b8a0efc2f14f6789ea3d2e33f85e29e2b0b8c73d4f0187360ffa1edc23f18e50f461e8801907b53bbe07b80a89ddb0e541e94eeb9d1619e42f24ed98aa6167276bc54309ae13da71bc4430e59387e26687a309d1383626b84fa9c130da41a04df3874e) (q (ReplayFast.packedGroup 6 0x165c2d58c09039e121428187f30e6e1f042b3851f034a2f140d8852117662ffc22f80a6982b19ec3418330981b0194003816102c62f345eac0cd017e081259dc067196d20be032905d17cd1fce0e785030289070e0358dd103864134003806b167636cc3f981c3000e41344178123080e01ac8258bdd02ca039c066806b00d2016c6be8e0b058a3d043888bf517aa384a5eec01f0022116c7228ed707a52f560e78fcc905f01ac0338cca8c1f02fc008860e8fe7070c826800700d61fcc5ea482b858a20aa3f9cb3b00d601a403387f31732332c6be816502123d043888ee90e6a37ac72b8e4f105e3b9467f4b3b80d6048c20380d1017e007c0088b3b209641bc26483d307aa16bc27b867f17b309a42f24bd59bfa105c7084b3b80d6033405f904b0976082a3c8c4191719070e0e1806b1a8919660e690508693106c6a341c3838621a2169c54508dd070e066806b00ce006c16981c1037e070c64b8cbd06920b4c0e0806700d607146668b3b209a001c726806700d6101c06880bf0992333c20c8cc708ce06cc60a42d3a09a001c20380d1019a02fc035801b17aa13243c88c0d05a62f6432c8545034a307a32cc16901ca00cc035805b0d9619643298bdd083201bc38881b3186e313c62282c508b630ec6244bd980d606cc59042d381a202fc20384c900d6119c22f8469173205a4072803300d6016c36586590ca62f641698c6d083237ec832806e98db0b4c0b480e500d6016c7078db5187631b2606c06b00d235f25eec1b318991e463c8904d000e05a4072803300d6019c02d806f0e223ba40d987db18291e4605f80111f2602fc008879105fa02925eccdff0832386a5eac00717aa06cc0358c4a97ab02fc00880a708ce1524091806700ca061c27e880897871ab419848bd9f522352417c0cd00360d261a481a28fd3007c0088547105d1f7e2f1867f09f5026e14e809a8beb1be42dc44658ace1f0439b4009858a039c5e180091e250f86108824884331c3435b4007800e101c00f801b002208642a4854707a604ec2fa42198432001c20380d1017e132423283e10beb01ac0328bb91906103464043e1800e101c10c80d1017e13242a5801b002204ea10cc00700d6006c00887e911c6413470884171bfa13cc09d400790d2019c0038bd50826336420383e10bea001c10c87df17aa10342098bd920c615347d48c8f1b7a22f40008e4f02ce354a5ecc0691b092f5603580691afa01ac0338ccb0bea01ac6d983e10bea001c10c87df0a9a01ac5ea816719062e646a288bd1c9d2f56162800701ce0f840e78edc8003121402d81cf0a06200c07382c50f0e1e3c388800100dd1f7e20380d1017e1324034806700b6006c0088bd5082641c46478dbd1b0a336422d846701ce0b140e78e230fbe315a5eac40701a202fc264806b00d2019c02d801b0022320c6d98ccb1afa41bc07381cf058a116c2338e0b18961f7e7e680310e2201bc0b0813284334174003c06517ce17d41f08219080e034405f84c900d601a4033806500b62f745fd8bc117aa12140e78c0b081617c45fb845b08ce2ffc5d987df01c2001a10cc3e100d601945fd80671782140c0348bd51626153410c88bd1f52302c2f888d30c16194c36548bd8d8622f42db45f580ca17d45dc85f520c11fa603582191f1e320a2fac3e10bea21a40358bd91b8e1b0c2a68fa9080e034405f806b00d2019c13488bd0b6e132432b860b0fd2104c6c28cd91c5e140c2f988d28fd301ac034806720de116c6b38d45199635f470b8e0b09120b4c3f44bd980d6019432b8bfb00d201ac305854d1f52019c0328bc117aa303428188d28beb17d443448e387da10d22fac5f50d7e19622fac40700d61b2c2fa88e320e22e62434c43507da3e1221ac06b00ca39d460543ed8822104c71443e1880e10d41f683e120921044206841310d22f64714841300d641a46e3806900ce09a46b88d531b0a336401a80e502ce01bc3888ee10cae38bc2f98f4e90d321a470185a51c012f661f09049082210d41f686f920ea2f646ec5075886a0fb41f0904920d2104c03480671aa641ce6c28cd90b3236f2834c5ab117a3772831c5f51721412621a83ed07c21be4824806b080e374470884171bfa21a45ec504987da0f84824806b00d2019c2d58dd1199635f46a280e502ce385483185991b65418e03582691ace00d403580691afa01bc3888ee10cae385c2f78f4ea09301ac7094f8580d6412a415c1cd1db90f861f6843500d601941f08bfb105601942038c0708122fdc43486f917b1337e3fb8f2a97b316f445ec17f10df006c008813290d3007c00884f3105f15241e9482b80ca2f9a1f0c3ed086a40ec41583e08f2301a483445a9853a1d921f0c06b00ca2fec45e8065080e337c5d9801f00220f5460585a50b523e142d58065179a03341f0835f027a1e421f0c06900ca2f540358bfb0be216942d48f850b562f341f0886f0cae182c43443e180d201945ea806b17f617c406f808700ce2f040e080cf003a0b141f0829717b20a441a68791835e2f121f0c05b105e1d943c883e09f0b019458986ca99bf02fc00880a691c70194589486f80ca2f72415c4bb07d917d600f80110d161a241eb43e187c220aa1f6ccdf10de0fb44718411082617d482988e08beb01a42fa8d8491c70fb4437903711c601947c288e10c2a) (ReplayFast.packedGroup 6 0x445624a858ca227145c28c84990b21444606285929c7f38fc35a47b58d261ed2887c4df07de0e9284dc7c50ff6426a886c4df0d09426e34b85572135442e1e385e2a2130ea473f5107894215342cd510586663b12881c54d0dd144062a68d7c9d073a0c35a50ff82aa2f0a87ec01700560f4a7f0c4cf1fc143ee12085e8a1f31a445124811800e204287bc06500ce063287ac30b06a9352679f854f1a9143ce8788a130a9e2822878c5570aa627fa877c35706b2024c18550ed8122024c1ac430b86160c3401650eb9a2e0e046ae50e986aa187434250e78d56095c2e18608a1cb157c82a50e38c1a1824870c49b07f9437e1e1900aa1bb0c141bc8356a1b707e42ce50d98792178a565c5531595435e35590d58b9e1a12568c55f0aa62b427e6c1f91f992b3e2af8acea1a71a041aa50d19e5a1ad2867c54309ae13d476b839500aa0f52866c5c904721792865c4d70a8613d2864c5c904761792863c6a90d0943164f480991299430e182837506a943062a184d700ae014c27d4d579d7e06446ab50bf89a225fa85ec63321770bac33050b99d063caa85bc30506b9426e36a909b0b3542d61d684e8a1670bf46ff50b180ae0f5a857c6f90cb542b633886730c0d42ae26085b4a153155c36a45f787c6185435a87eb0fa617da853c3010cc5429650f86131445348e2f485e5079a348a80ac3631d713d167a286628f5f1f243d787a70d2e13342ab9014a1471aac19650a189ba401a2dcc4bb0b713da61808f68a13f07e40f9890ea13b12e432d509b89424266319865aa12f18cc3305095809e02b2849c6f50cb54246836860b04ba197a847c1e90be942361758f60a117125c06c5089809e029a80bc611202d421e3a5878503f20d7c738835503220d8c0db8387012e0bac15d5085856e0aec331823d1bf5420e24584970cc1420627281a10a753a8e2ab8ea29e9b3afc7a688009f4306947d0507f860a41f61bb8354a0f739c41aa81dd034941e61748660a0ef07e40f989329aa307e46a850718a9641c283ac09520ea13d2565c55715953f460fc8fd0a0eb0e5483a802c98bb1a3c62e438b871616da83ac11109ed41c61e484f4a0df001c4564883800e220a834c1dd06fd30de61b83889a931ecc6a4506589be00b27a1cf430d69418e17e82be8dd70de4375506189761be480d505d997e198264cc5490df232621d1c3a3072a178a7dcc22b1f71414e0aa8514a09b076c08b81a4a09738cc7478eb4a0930ddc195469d8d3a181a55cc5530aae2ae280dc2fd0cc1405627485050812166a807c02d061a3036270868497bb30345ee500d86c6337a7f1c55319bd3f5e07787209f9b0e2479886b29f833f045f34fc788e61b043314f2f82523cba765c4cd1d953a0674086b68fef1fdc35a4fb9843e17927cec4b70b653b2e3498eca9f27074c06c4f8f85fa3e620a4c05f02913e162f8888a9087001c4214f6b847e17a27a7c23f0bc93d1e0fa891c9137001c44d4f3383f206d2772c11102753b760e9820a9d770bf43314e7b85f60afa5b7cf330dad129e07484a6886f120c21b400581d200120e7c4dd1a81026e0e78b6e807700ec04d4e75a0e241ba3acc1cb0eb139362a2900c9c7b151c8074e1b8d164052701c2db1f8d37fe37c8f6a84ff0b3413f44ab81da12aa179c0eb05e510e623f8438905f077c417443583be10d26fdc0f7014d2fd60ec8bf49b8f03fc3bb47db80be1f6a3eac0dd0fa914ce0ef8532841f0b84107482d8c6220b26bec6f12035351e137865e999b1274665c2e301b11c363868e38998f0c141944bd18d060cb237ecbd10df932f624e81e50dc6164264bc57f1ed931b637986e8989f014c09d4c499fc633ea1b9c3731fae338a622c54709ed1a6634c86930d2e2bd261dc10301fe16d260fc6ad0d561002606c3ed1ce92f7660583ed87da412a299c11f0a65092610882d10491238e26b853a827b077c09e48e181c611f438d48c98b9e00b2445c68f1c7a1b52434c3931f1920be24a85350b2120662e884410c4520160198f9c90070064099479785160ada0e1c0510149001e03381c3000e1e5c2098cd88f2f019c0328bc08e5319d4338851c8e17133c27446b1981a1fb2307cebb0da915a638586b6886b14d40d2420f868e39ea004cf371e8e1ca2003c1c311c6083c0e18413081a38140e18007041e0024209860f1aa601940918067030e0dcc3cb8ed710110dce0d981ad1845002600481c3041e001c0b285ab1f520dcc40b85030d610dce00380090b563ea40f485970386083c0b28413021220bc02d86b1039e121428187f3086a200c44487370f821adc2b385690fde1e141c2838906d60da407383728d63070c2098e2c886b140c21a4009800e083c0b281c3105e0024358854d0a063ea421a88168d630024107800702ca048c0338065206e207c72b81868013070c60f88c900ca001c0918067041e059440c818703d2101c434907117ba2014209841100d601a46c28e2308fe414c47083e31f721a4432b86b11b7a1fbc0048785111607341c248c98a9a140c7d488c8983f21a40e1820f000e104c20886b70fda1f24838860f18ae06cc2d14c0d8f92168a21ac33911a9083e0328007041e2f340e184351816102c5fb860f03662eca107c1c311c602fc00381c3181a307c1074c378f921e0a60fc109019a02fc032801b0022)))) (q (q (ReplayFast.packedGroup 6 0x22f481b86ad11a922f6407854d17e21a8445e4bf18d42203c42e84ff23aa1a8c5f8850319552fc6407885d00d6419c72b8d448d37217444a90370d361a7c44b85571111203e5f8880f0a9a21747d488890aae1a9c44b4bf1901e2fc466144299cfe10a42d14d7b8a9a3ea2661c6ad0d4e231a5f8c85d17e21b0434686b50fde1e143f687c903f20e2484685a297e32fc40fc885c97e3203c346885d0d6a1fbc3c283890fda1f242d180ef00b60e1416381d108f619ec2a687e50e8a318c29d8191000e1c8422c81b697d30d8c3ad480f901e034406691df09fe1a9c2c9883b0d1a1ad43f7878500d2019c03291eb070a0e0c0f482eb17d20c646bd8bf10b32330a8f5c06900ce0d8c8f4c333064d47963f787850fda1f240ff85a123c703bc1c444d38212134c28351df81a2033435686a723ca164c8ef480f901e1a3442e91e30d69203e42e868d101e1ad43f691e78f92436a8f2c6ad0d4e235a8f1c7ed0f923a7a8f0c4330c45477e03580691b06384c7c286ab11a51c1e31d8706a3bb065c79f48cd90260f0c316881a91670f0c459862d1199476e26685049f0b17cc7c24cab91de01a40338cab0be23362214c3a7094210a246fc68d0daa17cc35588ee918f217446f85570aa6231a8ecc8210aae205a8ebc89d0aae22ba8eac8f50aae23528e9c54b09e947467968ec2a39f1a0433c832ca39b150c36551cb8c7a357a8e4ce1f0fc9461e035806900ce1aac8c38681066131a61af8c688e0f01ac034860a8493084438382489f3b15247ce400588f2001237dc54d0df5471e37a8f988f2f0d7c3cb403b81c200ea5ddc54117751aee35086f70d753f3e0448fce826b015473e8134a38b07cc74851c38bc643341e34f1d82023c7264ecc9d0d6532963248ca49d23133c09484eb1d223b028e0c2dd1f8546fe0408155031546f663d8be702ca32da828cbc519f633a48288c9aa377023c04a8470a2af024404a853e9ceb39d45fb9157181546e60ad851922be145a8dbc15b065946d67168e13082630228d9c32b04be0cc28d8cddd0a063742606cd77181946be18c8684a35b09a48cb51ab829a0cb28d4c1551a821a0c6f251a784c20cb28d2c67b0cfa04828d1c3cd21f51d063a0873102954686355825721c502a607880a8a33f171c1dd85e2a33b0da44d3519b879e43ea8ccc2630661465e193825d0bca465634086790655464e128822c95ab1a3c56a51918a9a16da00fc011003e0f4a8c7c6ad02aa14628c6c5c51dda45ea8c5d06d0b86095c8c382411d0d46260f2837ea30f1aac3064adf80aa04e2568c30903552ae65688ab915bd0e9626f83a4a30b0c14762513f85461982886c6ad22191a6634c913e98b727d43858a0a977715ac7b64bb598b62f1c5dd8bb4a307289430a89dea3030f8c56c517f8c7618928bec6690db145ee8ad8c72a2f30244049835aa2ef363c6d482971879459e04a9166a2eb07941ab4d598d86197214dcd591b1630e414d8d5c9ab3356414a829d1869356661782971ab145ce1b4833ea2e335dc809516f891e164a809c4dd202545b63bc853c85af0b5c16e8624a2d7076c0af516980ae178a8b3c395005945961ca90830891415e0b18c6b20ae2ee28b1c1090289058e0b18bc102d2328a0b1c16302ca2f3237dc4810df50e861d08448a2c30cb419481e102bd44ce060913295ab1a6456a515f89320ffa839cd5320e6302a8aec3690709456e2e28d5f0c52087c6d551599af236bc5f78d3b0b3233028abc40b17f5455660190270cbd132633184c90cb9454e0a881e6a2a31aac6bb86849eff3dfc277514f9b5e359414a8d92a2830cb47adc11b0d0938fe06180c106fd35866d48d61052a363a5f0c40f08362f82606c6ad181936ae3148641052135de1838d769b4701a40679140932b01447ad498d933626542a7898c899312442644d77861200b269ac48f099129a63478e3e947f368c6fc833b1a1d1b6e36a86db0d2a28fc1b48a688c1f1a3c3074cb98cce13a25f4cd7717d236ac65c85991a692aee25285a29573155c56648e595722aea46fc8e511be153c46b514d8d5a13841848684a29713442af8eb2978705546a0851509be0ffa576ccbd0b22162c0f18bc295cb1b6c7e48ae50aa62bb2762c6ad1d892dbe0aa8326957f0da45b78340867b0da419e4abb9576157c55f514983c60c9a8a3c15d1bd1451608981150d09450e0eb837ea283019c066837f064d14762bb815d0a3944fe3488ad6a1f31acc79590f8a27b12642174827800e209a56ac69515a944ee128832ca2730e4c2004fb7896a131c7db513784f201241395135898210ba52cc4cf099a296253ac3af14e905c637981709e4f1a5c79386d4a05f40bc36b4f298d2e157c2688f290da944ce0628594a11f15348474a75875a29d285fc4cf217d44c63178950897b12f425680d892ef18b44bb512f8c5a27924bec62d12f944b633f84d921c544ae35486851193173446451298abe261a6abc55f1aad449e1db84fa9e4f3c9c2834d578fca1f8c3d98e3b1aae1492892c7a321351fde34787f698bb3c8462e87fca20b1ab488246438de2190c6be865d1c42196a004c2c30011448e18084c50cbd448605d87890acd447e34b84d10abe3ca436c4a9b8abe2a6a7c0cf810db144760298f90a2373a7438546bb866e1aea88cc3ad0e15445e2c383f10a29) (q (ReplayFast.packedGroup 6 0xe361c683e8a4f31cbc77e827ea4ef015c1ec5275809a04ea91bc0510d121a2c91b527380aa04ea91bc395246d497e92f82bc96db2db42f785f1173d2db65b685ed16c549c61668720a4df01447ac526da482103c20d8b0c91eb18ec47a400b80160f9a935ce7103ba0d52934c2010b6936262d78d88a4cf08042db452d83be14b40d3524f81ee11a469a51ed8b2245b406c5125823a068a863c62f12ad3fe616b922692cb18bc3168964986f07f461b859c984b449427448e9882a384245bceed07a122c6230852b23d920c6630883091571354863487d91620da443e4831a49e219c30888ab012618bc8bf88309157024c455924f10ce18440498ff9097245fc45b48aba2fe493c45588a50c2a23a245bc62d116d0d6604a809301220d641ae86c90d0614fa1b9c3731849499601080130265498e1e18f4b1ee149861e18bf8a4bf004c011925e8847108c33148aba49e185c30888aaa4bf0bf4122525d812a023c237525b8de2427292cc67f246545b606580c7012a02448b65257811e024c36182bca4ab097c15c51fb85fa19727fcc2fd1d763fb2315c095012618aa3bdc0310c3247ec3bd87188dff3184122419588fe3fe20c9c193032a1bfa8bcc30522f1494e0498091060a39c2928c5410a7d493e75788729d771b0c75d524d9de2300c23751d784ae0bf41398275066640ac15f86c31fe94356097814f03151a8e35190d486b700a42718c0123ae14e2153c35f054e0b6c1ad81dd01b1492e01681a121dd49262e2802905160c3463c8c291ce2125c0d08448a48f0a2c1af8797057a03d4053502f86d240bc8ae5241962e49045d2471f8e3e1f52922c56b0b65490e35f8662a48310445ce523f87e2146291ec109028d48ee316892e8dab425c36a52398c5a279a91bc46307b148ae216842f01e2129e2338bfc889f113c2535225840215dc2db45878b0e4092462d22b244a19c433a88c501b148d633992338126025431452318d7e196c7a292250ce219d473180d90936144a7acc6890d163d62917c49b0cb548b606a86bf091e398a915c6710cea07640ea8516a45318b44f6464b8c9619728dfc333237d489e320865ca14f1afc26290a6a44b19c433a806700d61462911c2f904aa09e2910c63b0cb5370636286bf1b81487e8e0865a9b8313046ff8dc11b3903c607b80f1085d48768ab858ca4371aac1985219a28a00b290bcc01242b04f429c4c89802e322277cc0e71df1484e0918d94981b303401651c1893a4702908c6a50b121ba28bac1df22e92ef602e805f00c62ef205dc05d01ce0b0c05d520f89aa463a8e6c68b239948362a99054a41715040d240a9808a02a2904c04f1ddd481e26a8d9509ea01545d8520589aa35028fecd990a8e47d602a84f4a2ff172c8bf4c1da3fa47d460e520388be013477752018222045429d40af897602ba8ffc63b08a53c7604982e31e3947f60d98c1c849f17c4168824ea3f7037403951f9891a100a8fbc5b3020216da612cc1318ca06bc6354c1d984a06b460e51f5836233728f9cbe702ce32da8f8c027026547be01283d4828b04340a24f6f8b8a0b5c7b751ed892a1e628f5c5470b6d479e1148e88a3c32f142098d0e8dfb17c437e51df883e21a28ecc09911fd472600a91c8a3af077c0d151d58ed60bca60dc08b0112306a176c213052a0bb28e4c02907a9461e07d8662a2d7391c2de5103921e242c2ab8916a11b1bdc2de5083822e45aa833c0471ced124e249839b080940ee244847d0b3540de2218c00a06b150c64b4f8582aa06327bec0e71eae01ca386c70d1cfd3d4602b82449e7f13048574edf8a8e130476f4f19825213ba779c5cb0d0938ce2e683f90c19354635286e50afe330e24a844899571a0c33e851697e3178c6d5845b231923d62e5860891bb420c31f862291af138428c48d580ae459a466d1c91d4d231e03390ef022e00b2462cb7b091a144a461c1d301220404779400f871e010c00748bd80ba3d423b6c0ef05de12a43cf876c85bf024c16f80d8916711fc1c883e684570a441158622840f07540bc820690a703dc245845f014e006422448218b8a1892403c63d0cb91d5e31e86248e6b150c471450186c6440a214c13320ad0ce61de88cc842f0d8c8c340d18b9631e202dc0d1019a164c42e88b300b6019c032818b237a47646ee405b91660344066859310ba01ac03480670852016c3478ea70fc638ec42985571e4240ec7098d8319ae323416885011f0a04240e681650286085c7be405b885222cc06880cd0b26019c032805b11aa0ce440b903520ad016e42e806b00d2019c032805b0aae1a5c81b903b1c26360c66b8c8d100e00cc28081650212207c0c381e90e6a230c76b88dd0b3a1f143e187b31c76085c7198f3f1e420e4478c87568e6b140434b85570b3a1f143e187a31c76085c73f8f21071a3c6439a44299166019c0328821030e07a4214833911e910a600388af11ae217403580651c721f943f687a30f9216744638ed708522312410c0cd017e019c0328821041a415a459c8770036004409d88b3118e034406685931179237e31991e0917b22f442e48b390ba03440668593116622f672b8d51107522ce42e855709ae432c00391d7101f3b34459469b8d4e2fc440788bd01a213fc0668593206e23d442e869b00d601a47098d8311be479c3ff4bf1901e) (ReplayFast.packedGroup 6 0x230e26e91571b2a0e2c97388a18d3640fa264c007114103f61ed80fc82070da43fb40fd9eda040c287857d0ad615fc38784dd0d92455c2c0862d1d7632fc26e86c922ae1b0c331865d0eaa131407e410391863db42be84dd0d92455c2c0856b0afe1c3c65f84c90eea3aec36184471a0e14641ff863b22fe198415482ad0205341e3878cbf0c5a1b0c286865d01fb112c1e886c30eaa198c07e8e7513b1230e7b6857d09ba1b248ab85810ad615fc3878cbf09ba1b248ab86c30cba1b0c683470f8d3640e2264cf6d0b0215f42bf856b0a9a3aec316844b09ba1b248ab835f0d860644417813d0ea24b0c00d8cbf13661c3c977901f0d861324331810101fa061a387c62d0e1e230a97ac6c70d86146434283ff0bf6197281ac6c30d711c3e50a89c723fe0da47998a1d0e861a543874f6d89ba1b241af8f6d0ea2404275dc4dd06be3aec2bf90351e9b1a943a885169d771b0c364835f1dae0e2c26e84f51d7615347a64ebb8d920d7c26e8f6d0ea2392c75d438b977615ac1c54f4d8c5a230c50a8f4d1d56287a979c5d322e13d361af89b3138e0da40fc8f4ca5e332fc977c65d1a0f198c2628754918718b451041038c76230c0818d59057d230e8bf828708960fec8ff851b1e1a0fd403580d91a0e160437c8bbb0a82230c2db52eda58614fa975c11d03514ba6268855f0a092ba655c8ae8a5cf04bc098802ca5ab040496a50a983fa4b8a455c697215110fe34588aa86b710fc1ad40bb811602ea957c0e700ed2f2e0ec8bca8c87190c767528b88364a2a261c4c3255d32163788c84a5671aa4959524f8b4a493a893c54b224d419e0b99066a3fb0b6c8a14e338d5238ca16fc06905bd2b563668ad48d331abc34c4ce18a8633822c3c6a50b0d306e0438c1aa0ab13548fe44a781ee129a36dd0550db54506184914095db127457645f78d2617da321c84d0c851a6634786988a3b1ab428e50d7860e435a84ec6f521390e761c9839d09f5458e232916290d339a4434846e9997188c314849b1995445629a91149d4b014c75242d985b23f0a972c133026e01548654145838e0512942c05302654246028839508c60f522d4c0e10b510e36205838c97a319ec5e843f3896619141f990908dd74a143758dfca06340c46e746f78a8e1bdc2d94ee787263b9a740ce811d3d4b8e8ae8f311d4d40ce2ab90329d9b3b3433d8ea8a5c30da47c14f2d9e5a38e296fc4311f5610ba96ec131078a13e296dc1fd1d4e183c3f686330f92197c25085a0a5b3152465a52d786c6408296ac4911f89462e5df8fc51da53de68c5900a9d9704a47654bfb8d163de22dcc6f90a9216e2376c19706d24b1a375cbfb1c21194635485188b071614375853d0a72077433d86ec850703642c1865105061bae3608718850714f43758282a43f487c3314f1781163c5a969c333026d4b46147822c9fef06b47f8466589ba35322dfc5bf0cca3fdc3124fdfa53e19fc81b416d80be01740b64337866e3f7a967c3691e414b361ef8628a597059c5d952c98d020c24183910a8947128c2ac90b8a58f3afc3fd8ec78ee21ecc76352c598ee317c5dc8c6b0b3231c2961c1a30352077c29c50fd81660ff2118c0c30461348e013802b21fa348c1eb52c193b24afe4e783af13a1398602a8e60a30f461c04152bd93f204a44894cb999721ad2176c0eb07020cec1764fbb891611223cdc79b116506560468194842b08547dd827e818f02f4063820aa0cb045483252bb8ae616d42468514a0f70d7c145924920f5485690a8774814f013405352b58c7a264635286f10dcd1efe318862d13210af631482bd092e1efa578cab915e14ac62218c04a387174c94f50e785160d7c15e50498df2390a7bcc6f91ef12b766398057182d2b2611e90628c971bc417c864a878f470c8668cf9078e43ea550c151060a4122068c63b01a11d563208754931f0ccc5b748d9a56a4aec3488add1d9e4aec3488add2562439c56d92bb256a0df41bd88d90d262b2442e92b10d1a18bc316898f15421bc42c38cbf1d263dca95dc693256a4ac476989fea57307cc81052b787ea095c30552b58d1e284a912c6c30d924892959c5cd07f2181a958c6910d1e18f431d8ae6a55f080c2da48038052200a956c12913e5422e04a806905ce422a88ac1df22292b461828ad0a55719ec341832a97f74a1420b8bfaa3e747cc69952a99e9613e2953c6791a614a9631988209aaf13446ab4565859215943b252a383ca164a950c28b0c514a7e2218628998f0c9c66390b70d5a420a94ec23f20d94a6e23d81d10f0d3f161748fc4a533058409b8bb4a52f117c055529587260ff23cfc5ff0c0a1a1238cc6e50cf2188a127c47d05aa3c1a126c7190f3e12aa006c5f10826140c127800d04994a4e20d80e908f622f2948c0e911794a3e301849b08094a363cf87369eb703fc6204733842a092c399814a823304647ad4f019e1e3c02945c03501d201ca944c15106553dce37880d9194a3dcc81252878d4e1bc41bc8c84a50b4a145fb84111c014a16204840d180d28f651e8938a50718b44f74ae58dae1a3c572492da50623f647e8631125925f6317897c947b2b0c51e8e9115c54a0e317862d11f5303e60e8c0ea5030e04692526b86be49aa4bdc62d12f549fe2888684a4fb35dc6f2527b91ee04a44a24c678de248421f4cc1d18cd))) (q (q (ReplayFast.packedGroup 6 0x10e02181af1945010e0d78d3b1a4a085468e400f831a129c09e812f02c2326c6718d0318462f140e080df0062003c2c7806b00860c3c1889050808713543638d0f106244aa007cbc509fe33fc8f0879a8013007427f835f0d921b1c361829306ce1b3400490551b321f54099886f1006009c0108107021e044c088800f1936036c7228e47094e010c6818bc518461c7467140db80be1f5482a84d50b6616f468585770ae608c48028c3306fe3f0c06d80f9184633ec6798bc5058e073401884591a061e642258da70e36238423c8d1119fe16c41ff400f852600740048d9910de003c36186c906ce1b3482a8133021e010c2d98021243d010e7248d34801f366482a81330226043c08380210faa135427f86c90d8e1b0c2db85bd0aee391472384a7001e14342c791450b62170c773844b097a0b040218ca31a962f34615805f038e11dc7ff4043811206bc0df8c1918a231645d992cb090603943c7400f9b324154099810f0d5a40f2004c3670d9a00741af86c90d860a4c09b800f0aee15cc0d3810d00ce143c0928c651906022403181270b7a0dcc6358853055a0ad415984a7037e321c63a8c6f18ee320423f83910586084c02180eb03260022093c06306be069c6328067052608c42d582051cca30cc1bf8c8b01b603fc5dc8c49182611e463b803103920b1c22c871b0492321a092c35f034e04dc36682cd0502065c67f812503d208c4619838f06fe3122092c06306be0b3414081971fde069c09b86c90d8616f41b98853055a0ad415980f701b20b046718d0319e633bc67380eb007e084c09381eb024a0652093c063120624240f6812703290a06956890c821b0d7c00e800f0aee069c09b83670d9a1b24361810d1c7e0dfc680820505d216f41b988530c4d04361af801d001e15dc0d38573026e0d9c36684ff0d921b0c149810d0b7a07a410280db01e603fc624838f18ca317c63b82c70502052a1c7c2cd06d2270c4818e91137d0b3639989008493112c22b8799190104361af801d034e04dc7248373011e214c15682b50566129c07b810d01b20924173862684930b341248ce3193633bc3b38ce8849302240d6810b194634ec6a58d171a7e347402f838f007e0922166cc6b18ca31fc6378c7505da31da086c13700ca01a440492c4801f04dc1b3801d09fe0d7c36486c70d8614242d985b71e7603540ea81d7059a1d0404486d11982312402f810d028a214c15682b5094e088c6f88d931aca379c109800e8da31b1c1af83670a121b0c36485b30b6e3cec06a81d503ae007416687411cba32ac28a81370d5a0cc488686d10e7e32340d88c5510a6188a39fc01d09fe1b4c6488cdb0362042491e8c590e5e214c156873f1c4a369419d87588e83397465585151a1a33ec3698d110d5a0cc488686d18c0613041ff42cd8d921b0c2db8f3b03ae07a409b82cd1a1a33ec63286d10da604a4399902f137d0b3636486c30b6e3cec0ea851503ae06f42d9813709fe0b340cb92ad18fe0da44e142cd8e6631fc62f82cd021a1d040cc4733825226aa166cc8d18be1b4c2908c91190e187c28d844110a631d425b924d059a17ac301873318e11f5626a8f708e3b1f5c397871d08aa1f5223bc6c708fe120c6a28d550b62163a22cc45908ee1c6a1b3c01d09fe0d7c7b2854d0aee15d42b981a7139a284c43d8917137221e443b81f31d22065c4fe8ce320aa366411885ab040a04cc0918e791f860dfc68580db020e3b0464d8cf319f61d0c16383671d1a3c4c23b85269ecb00741af86c90d8616dc79d81e903aa075c9088cab1cba284c48b89b91d22386c4fe4f3ba3ee3d9269ac4d51c963dc2683c1e9232133d63d18ff08e1f284c8e289168afb3fc40cb87a10f4e1dbc3f68cf5067d142636486c323ee16dc0e98204886b245409489fa87170e2c6cc41a3824646fa07ec22521fd02ce1b4917d22e502760fc915c803b3db42b5801d0b0215f41af80fd09ba1b248ab86c30e1e4bc200ec6ad09ba00740aa85190d920d7c7b6809d0eea3bc407e856b0e1e16042be91570d8632fc7fa409d8b0203f435684dd0d8e1b0c89280b322be230c2d88f3b0cb900761af80fd1eda15ac38785810afa13743648d070a1200740d187752072111c156835f01fa3db42b5870f0b02137436491570d8e10d48b88625013a1d5221ac6c30ba6186c0168661013a34d20d1cf6d0b0215f42b5835f01fa137481c81a2803b3db42c0857d0ad60d7c07e801d09ba1b2481c903f086a4bb281fc209026e0dca81cc6c90e1e341c356802902b60c2497a45099eda15ac00e813706be03f438786ad09ba1b248ab86c706b640e494e90d7207e485c28c921507ae35dc0168471105e142290bc15b005a485611e91d6a07f40e415a91d6a0731b241af835b1eda15f435684dd07fe14643a890369e9b07e48174c97942a07e44e348c38d8e1e7c19840fd8d9203f22bfc4dd1dba082c2c0853a81fb13742bf8f4d192d00761af801d09ba1b2407e921720bd03f6221801d86be1b2481c8ed70d860e2c5fc83c507661ae407e903f1186007426e86c922ae1b1c979503f9dae4b94900857f13da27bc4de9215135140e681c835f0d92433c81f521593ce42a4483503f89ba485497691c909f540e6364835f0d863dac1dd90392192230a81cc6c71dae4b9475dc5c52299341e17a82fb23d9) (ReplayFast.packedGroup 6 0x348415683e884474bac0d381dd1b21071e35b87e50e8a1e8c3d9870b00c23f841d38451086627344f781b7012e11c20d1c193003a068c11181c70501088e00281930346086435681af137e24240fe90a913fa0704111864313f1088e30883db13ed071e002819303460864356801d035e04a448181c703f21c3c0e082230c86244a111c61107b6244210cc9f50252243a0c1c9fd06d2060c00442158d5a4bac0d3904d01aa077c8a381dd11860ffa0f5c01323dd07361b481708393185c10c90b4838f154c08141c18d6e1fb43e486c3204214042ce41af82461b246ca81ae82ff0d7c00e8005136226bc48086ad06be20dc0bf89b5038230dc17592db0c8626e20e0c54d0aa635f44dc417f86be07e44d386c302fe47440e09022835f0d7c4d2801d000a1b0c35689b1135e26ac0fc84cf035e0e9c27487a90f461e143e290db1db215344dc81bf992a1ba20d7c35f037e06ba0e0c54d0aa60d8c37489b8837f0d7c4d5801d135e133c00289b1134a06fc4d390b50c2e1e9c3d187ed0f8a3b0c79590db136a44044dc41bf86be068c16641af9ed626ca071c6c301c506562a9800883271b24909418393ea154c4f9417f8c2218541ed89d882ef17143424171870a3cc4795414586d20e143bf877d0e8a38ec75f8ec1142104ee0cb8280824f0a1c313411382b6048203ac0110036019403a40c9a29a386c09980c91aed04368af906a81c732fc33140c98726483a05dd0c92215003e035842f110500260cb92c6800b0d7c3648009244a003c0b880c9000a26941af8009244a003c3648171019202ea067c51b07421462064c1550d5a01a403580cf0a320dfc34190fe800b002400280bb8666002491286c30d92003c2d985bd02e215cc1af801d034e032405d40dba5560b945e840c982aa1b0c12a82f520f20c9a05dc20306fe03640498831147d001600481550d861b2400785bd040616cc2b98171244a0d7c002817f1b4602ec82a87d5241e0e4c021883701b1010e0648d77008502ee1af817f1b4602ec8fe837f1a020b94762830924ea313c15c40bb82fe0554363919516de453416f813b24ea313c00982d90571001600481550d860cdc00e835f0d92003c0b885bd0b66153491281a702c213fc1498005137202ec071863301b633546858df5028a06c41b5872f18a63bf415682b51b3e044c6b640e39372183c4db40db8526036c15282b3055e306c086847d01c6049c0d88c18824f05140d8872f189230d46178efd06d6044e1098f3681c733ec64d8c2306da0dac08480e30f1d043662c81b11a21036e3618660817747f483c837e800b05540b084ff18ca317c6458089038e05143988223000a47f41bf8c7705820ba40778fcf08fa3242002c15518be017c0b084ff18fe00145dc818318f5001638a80e9000a093c6418c9100d6323c418841b23824abc63b400f86be00740049225034e003c0868cf680eb04ec0c5400f80120554089807500121b0c36480db24ce3ea48fb8191001e05842cb801d09fe145472e8bd7024e02ec17a8515091a3ea40b0859709fe03640098021106204ec7168c8f19b2388c290848122c5044e03a80090d861b2406d92671f5216dc8fb81610b2e007427f835f02aa145472e8127017647f432b8ed2817736ec6db8113196501d600486c30d92036c9338fa90b6e47dc0c8801d06be02ec0aa85151cba05dc24681271f4a064c1bf82e500e9064e246918b1062388a0bbcfa90a2a12347d28e5d086618a2089c1cb035d02ee00486c90d86036c2db81610b2e007427f82930226214c15682b5017607240bb8193037e06546d081af195d06fe6b78ca7035f14842408465028906560b084ff042609fc3b087130e623be40a28bc1030632da0c9cd9b1ad6334c1099279028905de27f817902ee375c16381c917ce01740738ddd024b02242908481224102ee6fb8df11b26072c29084810ace1eec3c48731017605145f78e651981044e00486c30d92036c9338fa90b6e47dc0b08597003a13fc0898df70396049466085151cba051409387371be21f0429084810acd04960bc8dc28227002436186c901b6499c2db91f7022604948d441278d8606ba092c0e1058e072400486c30d92036c9338fa90b6e47dc0b08597003a13fc0bc81830a2a39742468127032604940ca81af9dea0e6c28d8f9d050e18943278c02832b334c5ff86591afd064e66b8c091056360a093c2eb05be4952092c0890a4212048908fcf00ba2f02089c2c702c213fc62a8c3d02fe05e40c18c1318322ecc0a280e704463f3c38a848109123d046288c59211630c206dc0db021a30f4004800f0b5604342b98577011e03dc0928065008a0364089927502aa0622089c029029e06240898042824b06340c7814f24e90436199800881b716ac0048fdb035e16ac27f80da81bf39f493940db812e06440b080db028a328c0ba837281b7025c0c8816101b606041b940438d5a3b8c93e400f801200741af86c90526366490287d5027a16ac253800f240e3f72007c7d51c8a48142d58d99027a4154007818119ee1f5482a8d99240a16ac722800f0302129c61e8d99030248142d58fda801f129c363800f0086483a06dc2230e2a06bc7da8bcc80871354035850d0b1e0e4c779818d02c20c3c06d92e7044a08a402140db81260c44021c0431832310c61a82151861)) (q (ReplayFast.packedGroup 6 0x3541298e3525ce31141058188844b0e4c28486050c063d641fe84d50a0204bc112862b005908a6210804b1eb20e4c1308083017a031473783ff07fa17fc12982290a03142482f85008a1341b41eb4501a0da0f52276c40b11d1120e7028e15081238a223ece131c4e103c7164477810e023461042e58a6212541d041ab95a20b940d5446b832e2afa232c197223d0d561af835488b31ab428c906b0d06115a1d8c72f0e9a0ec221cc78d0871115e8868c0c88a337dc2818dea889b134452a443f8d0a109e27284e300590fd60eb820a87d30454627438f8b7a07642d943878982109a1b3c6f318da16dc96a85b2867f11ac5fe4337a542125c63c430f84060412138c25104e10a262e982890c490bd61af828b05750b960d2835c85b3068427281208573024c66642b581ce3d5c3fa42a59436157c5004281959e2baa13fc5d10ba64b9a124ce85220e353211ac68b1f5d04360868e5c845301940239218844f137428b4223982631d414b8c76843349648ab421588fa3f5a109cd77235d071e1358662838700cc072816900dd070637c8549097606fe33181b988de03d40d141af8de2201a09ec533027a14b427b41a388de070c236419383262abc318899e832718bc4bd41838c5e18b44a1417f892e1e620b5c2890ba6464a0a7c6c305fa3d7a0a2d0710cfe179a063c3091eed007634a85530db1002619980c70161001681a814500121b0c00e800513960d7c4db8a1903f228440cb814f142228640b58ec70efe1f143fd83870b3e0bac25086610c6618f45728a2682d70d8c1b492b5144d053e002854d0d86002400e8a111432154c51386a50dd20d8c4e581f91f360d7c4db81970ee21ecc19f83410cda09f42948433180905160048005003a40d450c8a11028a15342a98d7d144d0516004903506be26dc00e8a11032e272c0028a1903f205143d8414783be069a0a2c9b713960d8c1b48ecf144d04ee2e5843e8163135427a920f0162481207eccf50fc9031e4508bf90276483c06384211f09038e0408f84819305541998de4807700ec77b875281630e4c8af403f89aa365490792e7072613d2004c03f000a00741af86c90d8e1b0c0a38009136226944d780b1135613546ca84f503f203241c287830f9205ac90240c9906e20cc07e40b183f23fc467e90db1db21ea42a689b90f0a1a940df4009800a007401f8009141602c44fa80c90f423fc2064c6c906be0074002803f028e002405880c9141627d426781971d1a018429284330a9a038c3f287450372025c22a847113cd038e0a28d4120a61384071414593ae3b0c7538a171afa286a071c86110ba0fd450b9017078e2852064ca0b13ea133c0cb83a709da1e843d48e8d0e96018429281b9086611542a6809713ce11bc06480e303523192071c4e1029e392a064d27309c2043c72540b1800a00740048a0b032e218442e81470d921b1c26a8d95025e13d409880b101c61f94064886110ba33e44648a15202e285a071c7710f660cfc3368fe71a8102c6430885d01f900260a3801d0d5e00fc3648009138607e407192050a9a051450986a502fe02c40e0417f9b4e49844f2862d1419038e00e8009138607e442c8855007e1b0c4f992e319fa284c2d1859d0d4a12842a686e90b0e0df40714009828e001400e803f0d86065c0bf81f9030600244df8ff11d1e3a82004c6c3007e00140a3801d02fe060c0fc883f10761b2436384d51b2a13d400480fd86c604c426a86ad241e03241c9868101fa4b9a004c4d50d92051c27a8d95026220fc41d86c70012273435281550a320e4c97382251aee44120c1c1f90a9a154c4e686a50dd20d8c2be9205137d05fe76087470e961d243d287cd0f063fc40bf89bf0b3a1534902417f870a0e241b181830a9a05fa0c1d2051faa060a0bfc2eb1ec2167a0a3c005003a00fc1af86c3028e2404486890f1206065c0fc8f330e961d243e68783013a0e1448b83630d4a1ba40b5c54d21b5051e002801d06be1b0c0a389b1134a26bc0f9816b0f021f1c1c28e9f1db20d8c2a68fd5137105ae1af8147134a07cc00e89af007e1f9c39c87a50d6a05ac7f8817f0d2204fc4d589b509aa3dd20a3c005003a00fc3618147138a282c0f981971d821d0c3a486ad1d1a1dbc3c1838522ba0d8c50d86e90a9a1494293866d08660d0c13e8c04828f007401f81f5028e270c8548a13003a21640c985a30f8e1f9c32186b50d22283a0c9c6c3094205be31e865a828f07d40cb8ec10e8e1d0c3a587e70e723a343b787cd0d6a1adc0b6816f1d3e168c3338669083603a42aa85510a520cfc1a1808d089a49c209dc4d51b2a2fe496e83b301924b9c6bb82271d89047e7e88ea0807f1ab40c98005003a06bc364803f1062218441f885910a207e40cb81c1038d00fe0c98005003a06bc1af81a3023e00fc10482190276338c095c1f503f2240a01fc1a3025607a401f412b86be007408f81af02460ccc67b8fd3032e0ab44e180b11b1e0cec810411f8352047c01482148163275430b8615141a4a74507403f86be0074199822302aa05840d184ff02560a4c60e81ad055a0ad46498ceb19ca04240a3803f042602c2095c15506660d7c00e822302c2064c0d784ff0526327c66e8109028e1cbc382822906c6065c60e89c313e6275415a90210256185c11a8d12845333740918d2d0676) (ReplayFast.packedGroup 6 0x10a3d2c001199502ee00080ba8f43000496a47938002487a3c7c0011ed11e3600092cc8f130004964476f8002348a3b3c00120c91d5600087548ec3000477a475d80023c023acc00111a91d5e0008fc4854f00041534753800245423a7c00124951d360008cf88e9700048f647498002403a3a3c00124591d0e0008f6e8e83000478e473f800243d239cc0011b811cde0008ca4878f00041e347338002459a397c00122e112f600084bc8e4300047db471d800235da185c00106151c6e00090ee8e33000483a471580023d72389c0011f851c3e0008e028e0f000465f4705800230ca36ac0010f251b460008b7a8d6300043a7469b80023882349c0011cc5036600080d889630004258402d800200b2337c0011c6901d631e828b00e9181631e86f118f20a2c3408679180a39c488a86e482fb15340be45838c7a3b4a08fd287023d01d603a86e4850f04a448242838a9e3cb208fc11f0c0a033600086f10c7a3f9422192b1019a18ac2c18287197e3a4c141462b8c7a110c958904f045619e41708c848c0b276431689ce819b000406b80c501aa03322ffc63112d9046631e86a70231167e3178940823f27444d385e70b3e17fc30290c70de218bc4b5863d032e047c2a6854f0dca1a944b3460b886647fa302c6f1148a2a240cb811f0a9a153c53e86a5195917fe541862f12d1167e2f389a70b3e275400086f10c7a3f942ff860505fa198425f845d180a188c38c82870cf23dcc0f28c848c0b1b2c00289bb032e275c08f854f13a517fe0008fe50c7a1bc4338867305fa3214372875711ba19840f282e11ea5179e2cf80011fe612ec378863d0cc205f42bd85791ed105f631e86f102f917661b1854d0eb5168600086f117da1e4c82e4075980a01d43ab459f8b3e273a2b7c1af0ade196a2cfc62d0c6225b42b9c2fd035d15be00086a70c72388437242e58cf60e8417285d88a6700042e284430c520a3c29991a3084d14ce00084430b8a18a41479037085213241a683cd0772492a264c001206e067c6a684430a8a02bc74284bf0a661d5414686268853000481b81a11a9a110c1a892cd0c4e1d3c25f809f05a50f7e14590d325410e1e0569001009a13ea1a3ca7914ea2a3a19ccecf068e45fa10bc1630d09069e0fc892482c700041ef41198ade1d72066c445050502fe7fe875a80eb1744661406b876e474a034c351034d019e08c815e80cb150c706401f8cde19ec622401b870a11ec07782c703a200463b286310e41003e0fe8f2c800f07f42d0400180220004003800f019a02fc035806700ca006c42686ef11522074477842f00ea128442e820d03fa058c2d187c719fa1f9c4608e392086234a00dc0110036007c38388f2803f0044003801f00ea41bc454806900d6182c319821714d1007e0088001000e033405f806b00d2019c032820d003e41bc40884c91152182c8208d5319462f346a286330c1e29a4006c4850019007e42e801100d6019421784a10e0e003c000881d11de07f43588ea68037001c7c388a900ea006a008ceaf0022001c4568075019a000405f820d10ba003c0358069103e07f419c401b8d363aa2008c6911d7a1e8c00885731085004600883a70d22000403580650036204440d842f00ea0f0c250885d102a39fc7418d7b102d006e3488001001e033405f806b00360e1c03a885d041a07f400f9040870f001c451889b079222641ed8631104d0ce668e801f9a8a17c46a9401b874e003c00384e70d6a1c2c00d86f900ea007c44f87e9097632642de854d0ade07a419c88ae8037000406680bf00ce0194106816309dd00461c38001019a02fc03380650036004410284288ae701ac032842c870f00040358065102210bc25c85fe80030ccc00043398fc61fbc71d878507120bac36a424f8e26093a03ac06b00ca44d2000c59f00d600041c385e70ae6167c03a8339102917fe31688128003179c03a8573102a228472985e70ae6207c42e88171c721fb43e48693001e07e400090da8ae717fc2cf806b00d2019c302857317a2483c4078f708ae7181403a85731175181603280670b3e0634035860523622cea302c06b00ca2fd421745ff9cae43da000c5e7001e01ac034806700ca395c64f8d2f1a362f1c0008f4280eb019c03280750246062c2738808827303940738f4280eb139c00d801100ea04e463d407580ce01d22f3c06700ca47cc0b08bd48b3f167c06680bf040a033405f820b00ce01a4193836303d2003c729906f000e15cc650889c8b3f019c032818d23e620422b9c06700d22f4403591851bde15d46d1405b8a8e16ca007c57310ba220c02d8897109a224c03580650d363aa444a8691001e10b425084b9074e2214316888f0786221c35a8e830fca15343d18fa91cfe22222b3d04f0cfe3532228c4511981016e02d88891d562254347857310ba159c2508fa90a9a3a0a2b9c573110515f62a38d9c8ae713042b3c065001d016e27f86cd1106019402d84c1001d14ce25784bf23d914b61e4854b0fbd149e1e18e8b0d823d9a290c6f51dd513c6345914509e23a9228ac309019114361be8c668a131afc32d450181223e4a152d2c113ee0ea44f44253a1e60a9450542298132304a112c267044a095c210804b072644e41ff80c502aa020a112c421072609948aa82290842012c1c9826100ca142411280cb018a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b42c58a5f181236ec0ca8197255e039c1b78f29049e35220b6ced70c0e432c1ca87a8801f01dc0078a14828718c4553400f82da01dc0a1800f0f031e04569400f80ee10ac0b681430f8618543e28557001e24423e2c8cf002224c23e1c91d14ae296c2ab8ffb1d3a3a7a0a1c14300ee28820a1c07702da271c0a183391579050e0b0842b0d2201dc4138557192e436c7c187c50f8e1f0c1b687a30f5a38ec0a1482780ee280a3efc63115391db62138d4d0a8a110c39dc81b034505b603b8a1500ee28841ec816d0aeb10ac30a80771222219400843d980ee271a0b6c16d0856185403b83d913b105b6215861500ee15d451c8aeb14c22a240b6893303e64b8a2bac42b00ee15d45108615138e2444854887f002115d6215861500ee27640b6c3330102488c0b6439f8d161c4c902920f073e457a215c0770bae28720f8c631155901de2eb8611144a18442eb8077142d040e2eb8a1680ef01dc30b86110bae07c44358011122501de08186110bae10ac1ec807715ae1f7c56283ef0c5a2ad203bc5d70c2201dc50b43ef89720ef46824077820610ac0f8868f0bae0f64040833302c2185c30883ef0aae05844358e39068a2f9c3fb87ed23ca0b5402e807706da1f24388903b0f0d0fbe43588d102710f6618283330102488c41886ad02aa1c4c8df91851b222a84128838d1d2e34141f7805507b21d9c214911288570ccc0818081244618442eb816d08562bbc2eb861111e229ac34c8081066605844358617027110ae0f8810306660204911816d0c22175c50b868f0c22175c4da8a0506d2155c0fc8f8083e318442eb89c882db020419988310e2646fc7c291430a2a46a436892731a09040e2eb86110c2e291c5458a93020610ac49441039d4e1fb43e485d70c22185c5458a47020629fc2ab90da8207040c18283330bae184430b8a8b1b220d8c3fb854d0aa6073c54241038bae185c30888a71516291c4358a2f06d205b43608c5d14fe02c453b857525c6040c53480eb059218bc0f885590ec905b630b86110bae291c1b48a690c5e18cc8fd896e81df1a3c7a182eb1bfd00460fe8ea70fda1cec0b687ef0f0a1f2434790db0b463d0c1c2855b0ab203bc1b5801088573a9c3f787850fda1f240fe868f21b618bc2d18f43070a1564316836b0ed901ee1e2807b08551916548861515e50a061408ada845708ac313460789ae150c97681110a7d0fee32283fb0c0d207e33f8538903b0304062859090370304888437b86fa0dec1c645078d16135c34244d38d1619bc3a9438d8966131406c43299c3e1fea0a1c8ab1d6a133473f84d30a0a141c0a18e6b071905ee194817b0661205e02682be902b0dd41bb80d88e33204438c45cf8a96173c27b84f5076e1ea22e7c54b09b219bc3d483cb09f917362e785cc9027164c0ef853e8b9b19fc2e687a909ed19462a282d30a72027c21346038df233222fec6030bfa19440ae832120263c6a408d1f509ed203e37c8c3b0fd1202637c8831097632643c9811e8a030c0428048078d8219723f4c4c70cc50f5682a83d50fa91f9e3d884fa8aef15dc2c08aec8f0324e47658ac28c9f135c327448d891a43f23bfc4b90cbd175e12b86ab11e915d61c1877f0f021e8c3f385d71971130e0f280d8896320c40aa84b1066602045df85751da6445c7c284c30ead1c4e26a883106660204907920521aa4b747c283f107de00b43da871304a209e23efce390fca1e8c2eb8e7e8963055419980811f0a080c10084b104aa0c9c8c28f3904f112c641884b101b20fc474b47d78ad642821d9c3b30f511a8e18491aa86cf1bcc1b3464f8d1643047cf464d86d229a209cc1f91e861ad45f387ed0fde04e403b87c90f0a1c442d190db1d360b1c94d45e7a282458213fc67f04fe4b740c5814d02c515e638e8456868b155c307433983f2155c79642839fc23fdc76c42278ad6089a139c6f923d5047e37c811e82fb0a640fb8f16823f12ec05fc5490b7901d6326864f01b1002637789dd0de2047c1398009148a1f5c317835f12ad0026139828300ea0d7c004862f12ca23e4414863d0af225ac05f833912dd02fe0fc863d0de2184434890171f9a1fb43f782eb0f921e143308e9b09420d8c05f400984e601d41af86c9023e0a0c34588a5124e25b43188a710c7a20642bc8a8903f205f426a89911b2a0d1400486a30f5100261418927023e1a2c00445798d921bc425d85e7193219842bc878e80eb1bc408f8bfb046a47343ef807512c91f7e378811f239a08d45fd8a710c6225b403ac6050d4a01d22f3c57b24cd09ce378811f13b2179c13987df12c909ce31686f1134e273c066823513aa00140cb82728fbf0d8411a417d82fa1f7a141d28705051f7e5448f2d14f91f5e3168235148101d63788074850727742f3811f13b226ec2b987d7050603344b247d78d1618bc4b2896b256a0d8c2a587d720450a0e0f9862f12d6259c14189688faf20c435286f10c7a4ad436581af0dca1a6c68a47cd8516421a3e0c66f09ed0d9e1b386e48f77480497247b581863942278c0c501aa0812139c9d713a61ed44ea40fb84ee09cc07d80828003000427842b980020ae2280c0010a0111660008458887f000421f44278002109a1b3c00106cd115e000845684ff000413f403f800200fa3d8c0011d491ea600092e68427000410940438002) (q (ReplayFast.packedGroup 6 0x15720f8c699182e0e9c0f8811a8abb178c2f48f8b0cf2469a1a8c011001e20c4197c3c70052005486686890b8a15e2177c9b106d22712001c2ef00060cbc3b4425b83ca444a0f8c6b50fca1e8c73f80ac823727843188944815b278c318894680fb1aac323825b0c1100460f89183001e01f40f8811b0412433441880ad06a215748cf919b0cde00b42f689d71d4e1fb43e487e50e8a436c0088557124515764eb81371d4e1f943a2801103f224841438c6a87b30e5c1ec85190bc60e4c2ba4351948218c41ed8956815b003c03e81f10236082486688310c2a15748cf919b0cde00b42e485ed080202b46998d4506a2104c5e645ed8d5a46e22e4c615139115761048137257a157463580ad83e607e449a407d801e43344188333015a467c8cd866f0f521c74016814d00fa048222ac1f9157501f60c4818b00fa3b72056c1f12306003c0f8811b0bfa0ccc4dd85c913b617fc00c85c70bc63d3c7768393015a375c6e88c3d0bda11543078a6d0aae29ba2ffc5c50ae917f600786150aba0ccc2e485fd0032171c7a78eed015a375c61e845513d517f62008dd10816104c6e48be700f20f4a2e4c397066605548c783d90b920e4c2f145c98d1e1ad43f78785072e15d48ca83630fee15346f48eb922a915d62f18f030bc91576526863107b62582296c10f0266014c0914259a1120aea0bbc4a70cbd048e41885e90bca0f3c3a6411b83e2003c344812306ae43348d1820908fa0c2412c92d30a260d4482b811b063e05da1a8c26d18e509660f88259001e43348d1847d024608241a89083021e144c1fa902b06e50d4600790cd234611f4184812303e20d5c104858f047e04dc2898bb5205601241358261018603041938bd106fe04841a88c7b22ee49ea289c9050c2a244a23ec8310645116634488310e9a1d742f143f597ce31ec0b48d3286af0f247a5907084b307c40078831219a468c12c815b064700b43a682798772178a091c00f106214b41dc83cd0e3a4334199802d029a163c091818b031201f41308edd17a20482091c00f08b2144c2c7823f0a5a0f341dc8831219a00b40a6833303e244e41d3812307d23b9413c807d04d60984384832706c60c8c331865f0d8218cc358846f0a7610cc23e8a6915022a1c53d904b15190c8e007852d079a0ee441890cd005a0534199858f04f20984193807d047e116c257881522b509e6007852d079a144c41883b90e3a3b9422c858f047e1784866802d029a0ccc0b08689244606348a2857507ea09e47d8832306ae0a443b6858b04a634346048cd71b7637dc2ae8da087eb0fd48cb4575801e163c22c8513066614b41e683b910624334016814d031a07c489c8ee507d2048c34c845b17ea30042e4857513bd172612991b48b1f31cc007447d8d5e185423e858f15ce2b5c2a78aee8b1f2b947bf88e487eb0c041fa45759d4e1f943d183a70942116c600858b09de23948da8e8313ad14b600788310bd2178c34086791ed643ec199874d0d46053412a825d04c20634195818b1da2075c1278fc68a2720c48cf83c90a5a178c2e487a888b3003c0f8815504b31a2441883d90bc60ee41e690cd04b211621ecc5c702190966778858f22aa409c32d830105fa1b040d1424f897e12bc06c41f1801e20c4355900b20da170c02b81f104b2003c7bc81f1049e003a13fc0c501aa082a0f8c00f201641b402b85c30d1220c40f8900b20da015c41883b90e3a015c2e18689106208e422b4259a33e438c12c84d2849f402c2e183b9234107c60f8919f09aa1d4a0f8c6ab0d120f4c1cb8e3325660fe42fe8512801f05b400741958d4e0df42bd86e881df1e3c3f4400f84fe065400780ef0a8e1a2c37c85d707b2093c322880903e10dbe8e4813284ff0654077800f0bae09fc1cf8645049e20242a3868b0df207c60f882fd196a1974319836f0c9a28ea0f8c1f10c2a10ae2ff8a7083e307c44ce43b380b61e4c2be41958c2e1844077800f0bae20241d9819507b3151c37c8831098215f41c784f10f1e37fa1d9c5d7001e03bc40486170c2209fc1cf819484ff151c25880b0833326843188ab081df09fc00781992166175c1d9839f101210ac3c088fd03e603ba1d9c27f001e066426090b3096220241d983d88adf26043188a968857257c3188a4a87b3407c09b90c518250ece80080a908610e7e26086f91d2e34149178faa84ff003c0cc90b31012060a0ccc19904fe0dbe30a89d884ff175c0cc8a1c849f299430a8a448333185c2eb8611001e20240cac62d14e5003e007816d8de220c431e856e8103123c32d40778f1e09d2007c077001e285200dced70766432a007c42b0d22185403b800f14ce23b4475808112721ad43f787850fda1f240fe8e9f0b46006c7a1410b82160662040c077001e23ac4768a6708561854548869102c20ccc040401198c6004209cc2fd0f2d003e1ec85750bae04e40078305073e0ccc0b6842b00ee1a4430a833902c2233c465808114f904e60b6819508561a4403b8a030aae325c4d983691f0102060408138832b003c215861500ee175c3899205145a02c42a685430dda2a0a0b6c333001e10ac30a8077148a1c4c0b68615148a0fbc52580810666175c418863112be0bf417a828b04fe48ac249862882db29141f78a4b14b6155c040888d112205844188a290c62257c17e827b046e) (ReplayFast.packedGroup 6 0x151c1c7805a820b220c1a3407f80fe04123b4c63d0ed122b631286270ba21122454c02d0ece043c28b48a7a48e013487342f1853e0bc22cccc2b18722ecc61885991831229625c81b91f31228e32b862291431d54312419992fa066244fd069231214ea44ec02d088e1e3234dc6a70c7a1bc47f28c850dca196c34d81ae871f44cc1c741639fd6058a44dc0750c4917e62e085f8913309a40d741b583e606d244bc63b256d2256316862f12f1224e86782b08f7f1efc5514891991e354c0d98c568a0f18b4317895882c7058c283488f8a9a18cc2b3488d97e6059c66248899cd2114a442c4f71b2a19ec896484390862eca43bcfbf23f2196a06bcef101ae00ac43b4121833a04823f4c04904d61fa239dc04b1c8e461a1c7c38f040a16f2276d16f0e75120e27684828adf15bc316862f12e510ae4b2842a89db13b4700840f1bf9220e44188851581221e31d8f3e90ef174443b488587520eb4557488387560eb454c41f583ea07cc53143ff8cfe48cc337422b926e07e448f41a7834e246a06bc3ff204e3bc406b822a90ef36ac311486f8052150c22392ec90d73cf4571485d888218a242ac4950c4d153e55c8af115d2153c56c4853932618bc57048518faa3c3c1ea48439086314a426cbdd1d0e105a414c02907ad105e414884d082a105c605484d980e106471448438822312a41dca9f156e157c55248339e3e268a415cd531816059c66c48299c0a380420d8bf6904f01541eb4031806600c460943fb87f6209a204d0310812309c5f2482797d6376c2088dd2901320246e444099b8a10245ef480997ce10346e842278d5a055411341f1878607c23a6c74d0e3a386a3f3c38f1e490d6e182835b0e391f1e00489de8f8b024c047925f05751f0e25d90ba8247467c091444d94b211323c0c2091aa50bbe1778a1a8edf07a42dc476d881a2faa3b4c6f10cc11d4e11887048e9f323c60581691aa51d1e39f8d528e8712ec84b473fa0ee3d1c53044b5804212d21c5c54107151c9634b92e88d4b008c352401b9fd6006a034c1dd00d10f7e1af83de86b715141ad40cb818a032a2e3c10117950656379819484f3171c13c4477811211da389c4d9224d0b260318724857b0af4312421585920852153c08f054d1bf620986fc8d4b005c3b7435986b21d3a351c1011189191e87688c68197032c3a3464598c21d0a303d0ed0e7d17fe34585470bfb1be465a45c381462b222d4c5951e75163e0508e7a8aeb0eb41d58a32810f021c2d4444d889a294a0c7c18f021e06322aec2c51ef914b61e2805309f90a0656582808a3b18445104513833e134c29e868322e9134e0cf853e896b0d7c01480150e7e1c6c142819b01b10ece35280d917c60eca258c26b08610ece2c48516861b130437c83b285b30c3416c447d8ae21e3a22cc38d0cbd0ac63038ed682ef0ac40bb43fb97c22f942098dce87f313542a5806b0f523652077c6f9106203ba0a1c143132d0fd61af825984b20ada1f9c6f91ebd05b60e28f0a801f05b400743d989e216d21e3c38d0cc503be07780d8873f0df4944432d814211ba192cd932502362a0bdc17b25bd0c8613d831504e90c4627085ec80230eec00841f19ee217a426c84db030b4334120802c824719bc091407d86220c840c540118b860f3c269400f801e004403e8dff0602130479f8831078e1e2437c8f45030a07c49318c730eaa09a412e815717a20c9c0ee8137024107c6258839e830b0c041e386ab20da0fcc12b8269065a036203ec00f07b601f2091c7a9188901f603e800f00221be40c2865b024607062a3849d0b65048e37c85470246467c41890cd005a198c1808f450d12036463981571ac60c948d64123802a0f3c0e08122830b003c03e919f0022151c37c8689106212ec26384b5219a466c337802d03e206141ec8c730bc23fe46b180d906c2055c40a819b07ea46b432e86330c3e49448c181410c2a183c502855f141d0fd685b836117f50f668668831233619bc7b84325902a0d820f8c6891062170c3a941c1a33e1a2441885e30cfe19e43f34185a33e151c26a8d9920aa02c404dc5ed026501f600783db001e004437c883100fa07042c7809b0cc6196c7a2830104ba09ac1348c170c7e46343aa80df102a0f64193409b801e004403e81c10b1e090486686f91062131c25a83f50cba18cc0f88fbf0b8a305c8c687551dda39f406f8305102a11640c28333063e460c289860f013618540a0c9410c62273a04dd2bd140a317c6418c870282026a0c2c18502a20c9489b4185864e09840c291bd0a2507c6263883103e21d521fac4b5001e090441882f904ba09ac134878f07ea178c06f83d9030a0c9c28981d725310fd634086790e9a0cb60ab832c83e305740f843d990623d6c0a883f50a25070686686f90d1220c43018f5f0a9207048d18301092e11f46398d630eaa09a41b08157102a465a03ec6ab2016170c12b8f79077201f48714185840206120f8c6ad09760f6203ec6f92442170c03e86ad07f620c425d84c7072e15d406c83f90a3900460f88011001e20c41e38015219a19bc1e1855d029a14b427c455d83e2004400788310f120f1c01490df07860054866866f1a6219e42f491b30aba096e5fc854304b6145a2e4c6891d750d460f2859083e3003c1ed83510bae004400783bf03e115762f48f8b04da))) (q (q (ReplayFast.packedGroup 6 0xc14474c5e30bca015c22b43cd87720f3438e48478e6611ba355c6ab108d23963aa865a91bf0a2c634908706c6200479048d189aa435c01f439d90060e72457c1971421229e18491b680ff028403f471390061c4a0b5c30702d512b6062843d095a068a2f3c67f0d06179a1bdc3ad13c105be3538c8506f605ba428c309021e2142194c32911550cb600281270659223e1828c6890d339a44348470821b174408644b5902a12d20b5c23702d521be6a6904f253e40dc40d81df057121764578af490a3095c851484b80a60912423d0a3021e4582416ceff0345207e18288e48227138408944df89be00b23ebcda70a9602c203cc37d049d016603c8058804b004c01283d7237501660518131079601623c6c6f10c7a3f6464286e503ca093a1bfc37f25551d36341845682df1bc40b746f3848a087c7d646ed888200b22eec71f187916865f5871f187d161e40c8625051e00b22c1ce41111e337a2bec1971a1110ee21e8626824f110c2a2916d09ba10ec3ba8d4d03be15f423780a10e961d54093457d8ca6049c127456d89761be431d901a8acb3fcc25d86f90a92110c1968e8508de014405082b3055a19847ef878d033a1d52066cfe50c7a0334827867f0cf210a4642450d8a9a159a27dc54522da0ce2196c54508863a5433a86730a72300482781df0c821d54127832c8783028c1e08e4c87bf483446f90028673110c95083df0cfe10a219bc44305610b9627d8053054b3e4409941a599123d4209ccc7300ca04e44f440cf8cfe0b92032c63100ca04e463981a5019e0a9419b8305001e31cc379879711d231a219bc95f0c0a299a152cc730272003c18282a51e561fbc3c28565027231cc4cb833913110a9652d895f14c231a42ab900c819f31cc09c8065034a271c152813918e6033c2be42a593660da428641a5854a18c409c8c73034a2532152c2a50c6204e4639856d0b422882152c68f001e1acc3f787850fc638ec19b82a50a8e160c37c874c8b0704e463989b2854b1a3c00786b30fc638ec0328337027231cc4d981cd208a07a42a690ab140627dc152870c8afb38e450140cf8fde1e143f687c9019d14365018c5d1429033e51088c51429019609c8c730afa325c4338337019e18c44a680651366003c2ee86ad000a1a2c31e864b0b0e1bc4286905b0dca036438382bf1fb2448c927457d819e31cc356868b0df22fec0028361105a0c144288edf0afa13043c94453800a2fea067cc7302720cdc06788f1001e285464b90210d6e0d8c3f792b50f0a2884229809d1365114e1828564819f18c419b87d7044e0554356800f18e604e44a68a0d0b06069451089b3039a1bb41b481e90a9a390495d90ab0c66033c2298bc28faf003c6398139026e407c3eb82090e7e31aa3ebc33718e604e4318856d034a26cc48885a103e617760e68a208adb31cc09c894c866f31cc09c89c6854f00141b040fd81fa3caa09cc1390fae0cdc31682a70ad90cde153862d001e0cda153c2a70c5a1772153c139054e1f5e03281828e5b003c2f642a78c5a04e40078f2b0fde1e143f18e3b0a8e26f437c874d135104e609c82a70c5a15b600789bd2506279c35381f925ae321209cc2a70c5a003c09c83379e561fbc3c289bd059b279c04e89a8834b0c140d242a78c5a0b342ee41a5a1ce491c6c68c690f2e0a9c00a81dd034a482c19b856d088a207a379d2870331177631785751285168637c86a7032a18f47f285a08aeb212c4f786a7032a1bcc3eb42cd82720b322b2cc69202a1e5a09cc13903050b36007862d137a0b3431789a91e561fbc3c287e31c760da40e690451e6a39040fb81ed1092211c4f285611e110b362a0800f1e561fbc3c287e50c5a26f437c81830fc638ec3d190b323ae1cb4166874d11a10b360078f2b0fde1e1431689bd03060bf485986f90fc638ec31785dd059a0ccc6ad857506d207348228e4103ee07b442488470aca278a2bac57514550b3609b8c6f0e9a0b323ebc63d0b43192c2d086e4867b09f419e472d8e5a3bc43eb436f89ee20441b784f48a67318429940e38666038a328c4d710dd0c4601483108b131be447944d98ba22172035c4d900d5149e953852684b7135412d43f581820fd20e5c0bd0ca104960e581248aef16242bb47bb8d2e40ca153c0f5054d11a62a187bb1dad0196145924711a6229c00a801900ca248c34084691b19248e950833708910d3e1a78720923718c44f448fd813227ba47cc091012a14f23dfc7bf0c5e25da479c4c10a824912478c62d0c622532008c6891fd6135c86590d7002123be129904491d71ab40ad84e1222523a61b182eb0ad1239612892d091c31714314817f10411d368228d0722b917b61998dde879f1a9c64242e585ca188a1ddc4d5077617b41e783bb0e99164e2c9916f093a198204dc4d51b2a2044401809a91ab18f441042bd86be0a2c15e471f8e3e3ed2469d24700a2439a468ca331cfe28d2467c20104061d52465c5410a751f7e3ef8988897b093c7d840bf897a22ec38280be91933bc481386268dc31b8437185a088d349ac0d242f781860bdc1708259057611a433047df8c5e1f7a463cd191952059c5e948c5a1b607e42a68be90709230e5fa8792896f12dc7dd48c1849e197a45dc4bd1cbd22be8c08a94873f1a9c1cf473b8e7609d2441d13d25bd0e3e1308326868f) (ReplayFast.packedGroup 6 0x1fb43e48a1b19da197a0e2c25f18e50526639851c800f003c347826304ce097c12386b30fd61fb43e987c906660c5418d82bd18e6001c41e8903138e20e42fc86330c6e18d432e865f0df212844e2862f0b4642e40f481c503f61b4c3b288a6800f1a3c35987eb0fa631cc3f18e3b000e24442fc86330c6e18d432e86f9121e0524447829f8c5e23da0a4c80b120207341b492cf03fe052466240078d1e1acc3f587d30fde1e143f687c903e6457414f85f90c660b7c32e865f0df212844d880070da6408a16fc68f0d661fbc3c2888f05be0e14369862f07e63a044a542df911e060a14fc68f0d661fbc3c2915d18e626cc447894d07120a7c1f9891a853f082414f88c6857b272448982bd05be31cc50e42df911e18bc4a742bd936a07341b4888c843b005c8f841e7944627746398613143d05ee0bd8bcd0822353a0bdcd4306922f220abc02d0e3a44ea0a0c2d311762072078c5c5051617a415e929f11a5031e1488c728187172c444869c8093140c66c4041952a29241b48a30800300041d180410892305c639849700ae238432f8d151f723ef432391ac80830e8c00080950d12055c32f861b0bc6179431d8057008209843978493009210bc1e940498002055c32f861b0bca01041d1863b04c2097c2f180570d120254397849307f63d3c1e181408083030c00081570cbe186c2f285e300ae0e9c1d1863b0cc61bd4360861f0c663ec408e849500920f4c20380950d121cbc0f3804080931254000811d02ae198c7d8865f0c66125c30d83a30c3e1bd42f1863b0186031c2f280570d12025439784930e6a0f0c40d804904b22f740a040c78bca015c344809507461cbc38e86c1018e179402b83a707a6101c020867b02f501062ea853b0a9a206c12c80410c1e0c2a020c21d0c620102061c3a30002055c32f861f1f6203c4344861b0bca178c29b80c30cfa404c346811d092a20bc02b860706520b7c23443299f6217942f180570c0e3ec415d85e3074e197c33186f50c660c2c194834513963d3450c42df8ea247a2078c00102ae197c31d86890c3617942f18537018619f48098493211203c416f434594d20bbc1b4834513810ca64d589b7119a26b2185c9530c6227ba16fc0010cbe186c33186c11dda3d3c1c342afa33a26ea10ec98b1332260c19489a280832a6455b8ab31552010454f415785fa31cc0ab852f043a3ef434483610e46208210ecc7302ae14bc08e8495105e0e8c04a90810309056633c8681233246520abc5c50bca17141d1809502b21b0c36481570439067647e895282b300040ce86550746125c91091cd1dda02540c2826b0f1e09a48cb815925bd06761d1819c843b14ec0f3c4e5030906762e28c170c4a015c38d8fbc82af14d42958c730002334432d861b055e187c04a85e3072a015c1b0812186160d7208ec001012a1be4331865b1e8a125c30d85e30bca1e6402b811d0a8214d428085f4823b11f44658239084d000604a848b0b8a305c63980010f320e5408e84c10df2131c45b8ff90e6a1d840ce8184823b305c639848b0f3200042e280950baa047469884c52112087486687590242043c90081110d823fe41c681e70f9610942038ddf17ce30f4007877a824319ec2e28789098a04841c688a105ae0b7c21f412182ae048221fc6a10cf6131421f91a50a76055c3aa8806887f13142e28d31182e10940ce8117071a1d5419390091dba0ccc10fd0570156003c839421d982e31cc02b8689012a17143c484c51a621a1421f84e50a6e087410f8c15114205440ea8fa706e519167de865c8b7f35e45f78deb1bee37e43818dae80df00c4037411d98e608e408e4505890a1bf208ec5c5182e122c3cc88b709ae000439a85430e31030e3428221023a1d62000c5c5012a141400086f91ff21b52000c48b182e1e642e285bf116e3b5c1ca809518e6000433e84950a0a191429a88b1018645bc33586530c3e33441ae82a68cd7305c63980570b8a1a246ac8f4f0d961c6c3298c7d0c4916fe282848b182e1e646398057072a171424a80950d121304397916e8a0b122c60b87990a6a22c42e281e30a0a16fc329861f19a23d3c85b83608b7f034c60b8c7300ae0e542e286251ab21c6c7a78c7c8a0b17145ec9196892b1bc43ad863d092a305c32d865d0f32161432243e581e64222031c063011a11fc783428190d60a0456943b1896623920a1c89502850a4610f82911f7a489a19ec66b067a16fa020c4cd0d2a155c45583291e4e1fec3fe87ff0f461eb43e48eb50a0a167402087db07ca0ec23f9ce6923f244e4236478b8fca1f8c3d98e3b07bd1bf607382c50df9002e774878b0a06121400587f290d70a04435445d88ba1b2a246c417091a39d2453cd271962059c5ed4829802a20a2061c0c31f6520b633784f8900b10d463d45e78cf6179a084ccb717ce46f463d880502123b6a0c9c13903251b966808f3905750dfe401902881b7036c1bf46938d5a229a089c3090225163635891490d2508a6899882c815723fc4978137086a02ac1144531871a23921ddd0cd0d12171447883ba86fb1bc434486a70c7a321446a86e51abe0df41bc91e7092a14c42c64323a19a468c19143bba19a31cc2e4915b0eb2305a120c54508864bb2063c2410472467c3d4866f018e0612008d0cb00220eea058c8d1016123ce2e2904e91e3)) (q (ReplayFast.packedGroup 6 0x175475790730b324564007800d0131031e0bf8dff0b8a178c02485470a82238437c86630cba31842638755037a31cc063904d00d20c9c13080df0211031e37c817f0cc6131c02485c51bfe178c2a088e1067e16942d785470cba31843aa8c73018e04d460740c7a2a60ddc11f80c6809305fc37c865d18c2198c2e28ff918e637fc7fa814111ba1a242ea86cb1bf604743148f151f720aa4107834b069a067c34281231d5a012204cc099181101262638755030e06f40d784030df2165c2db8c41119e020c5de8049063a0cd46ee8dd11b8636a46eb8cf7196e140c16380e10249012623b85bf0092003c0068c0918aa02668da877a801b20cc41d809918322ecc625800d186101266878dbd1c46315c6c28cd91c2a38b4070847f00921f82091c6890b8a1be4365811d0c5231cc78a834b02fe37fc7dc819f0d0a19746308663098e1d541548dfb037a178c2d58eaf03c60624091916b034e0c7419a91f31bbe003c0d141a7a0e6166400789ed013225420d1d1d9125d062606f81890666097c136821e831306248b58109821236a20cfc3ff072d061e2b8853c823b05fc37c865d18c2198c26387550b8a3fe42f18dff023a22dc8b2824703ba238a0bfc5c518c2061c0cf8f3f0bc61304000863f02fe1c3c2a085f506021ac20cfc1870b8a318437c8c730bc6047445b854717f6083c410863f0cae1c3c2de418798c2357c31f878f1abe1714639825d0cae2f640608c610df2163402d41418d1205042e28c61060a44348098923077505062e285e30b8a17940a086f90b8a061c2b5838b09ba07fa0c3c6f90b8a23847a78290828317146398dff0bc616247de88e0814b1914410409f813e080c05286f90a8a1bc48b686c308860504264851309ba13b204fc203014a1be42a286f122da1b0c35f8443013e05041478187132a01440d18427103610a481b835906a60e6480941878a8a029437c86f122da1b0c221809f0a2611bc146824e8283151405286f90de245b43618443013e159c289828f0ca6072c3aa40a5814a0336066853281eb07e44ad40a5814a027e2a2844304323f7c8e192b10c52189c077819f0cfe19043aa824f0a72027c0a040a58886151414286cb06960d3429e8c010cf6135c05282d308e212e45fa8e6106e502962a28203050a1b2c1a6853d0eea300427182ab09ca135c384927501ea02940d18051097612e45fa83550572078c2c28e75030e415c4e989251242071c49581a71d450d56600867f209d03d614285450d9603d425f8fb08557126445283fc850b151433a84d30a720a1415582d2850b19d42a2853909a60a14155c4af097e1c5415c865c850b080c2a28f550345080e2a2835f06ca110c28983d319a21f1417e8203057e0adc05082850572093c3304203888615141af83d30d9633443e2851306ca0d5414282ab04050d5617e867706be1f1415d835501421ac432e43d38de21be427d438787f21c4a1b2c54511f20ce20ffc5410a72353477641b783fe478c2d1403d832e436c0fc81b700c215442aa838507120d94150803c86931714950823b04864924223802c868b133c3c540798c961bc433080790c7106560d78eaf122a203432189130d22003c35987ef0f0a240c0ca82eb213e0e220cac6a7101a06545f6878e84930d8c1b4888f1201001e8ca8007066100ae50184cb074e38dc1248a14803300ac00c8244866b097c61e43298a9204e218ac1751f4d0c2e409858a822b04dc099811509e90a1e2d8865e840b2ccc3654203849e0b4a0fdc78f0979071e14389d082cb059438f41bb860a0322082c4d7048103be0d0889c80eb3c3403a40ab923224ec817891e80b706ec0828c990df203bc09c805b101e198c0558755004220c46278c8e8157016c934813704d231ea018c1bb020a16d464c86f90b6603bc09c83e50156071c2a0805b0b2e037c02b817f07a60e4c6098c8d19162ee464386fb0062113a0ddc6f9015632640778139038e016c0dd8057109906ee64c86f901de04e40e38416820b02ac42286f900b602ac0fd85b481df03bc0dd810483f72744467828683771be433182690d7904160828c992451041607780ab0df216cc2a0805b193216d40f48a1f142227b44fd89dd099e0ea408281bb047e2542082c6f900b621cc2da88cf086903be6398eaf0df2326478880ab00b60f4408280ef093621cc3c79269026e10d464040ef89062772055cc990b6a02ac101926901de04e46ff8e5905f23a5c24d887301b102ae2da80ab1bfe0c0421882051cca099413781d7064d02ae2da84f10df2016c09b8c9901de04e46ff80ab085e09bc35e8804815716d437c8dff060208140eb81d52166326402d813701de04e41c984210fba02ac8de8263182a404444381fa81df1be402d8c990b6a37fc61d830b01de09ac217839324ee09a410281d503ae465a077d2691bfe0b741348e97093603bc6ef430b896237fa16fc88f13650af62ab8dad1155091e24784c283f74b7c44183d883cf24440e2c62d120d052619a81fb038a287c5118149144e1a540f3826304be091c1f984b91432197c31989cb1e9a26dc3cb9130848f07ec0e29229143d079e0fd825f066a079a0fdc0070293098c0d740078666001c5128247038a2884348825f02921acc3f587d30bf22734131891703e607ec1f9928283f718cc34881490d66) (ReplayFast.packedGroup 6 0x4635680290042005401388a903ca056c46b8499062201dc0218309026e026c008800d0c860d4204dc0151eb2138401080271ea2472400282bb0b620b844604077808613840ad83090d5a04dc34584f311ae026c42885b100ee391c6a34077861204dc04d815b0d5a235c0148021002a009c454849904ae0cc40f28076817f1384184879f0d25010e013802100521ea40218e7d105202fc8368310817f00540108027010d010e18491050b92056c0108027002a010c12e86ad11ae108420f84e1247e145c01487a91ea249dc12f851501c609540f2870501b20c3c3c980bf024e062a021c333008502fe371925a80870c240ad8de50d2600a400a8043004e008435688d71152126411281e5031e036407f827a810f1a241e685e108ad01a61f888d709be1462023c4fd008e045202fcbdd2272105a018d2771f15007e364800509e2010401886ef041213c4098801f1cda003436186c9000a010473a805506be0ac41a388032039007e364800509e20104018801f041101061ce83fc80631b0c10480050262033c0208ff3015e12ec83080bf00610106361835f019e04c41048005038a04c408c86330d8608c41af80cf228647fc104800d09e21b2400285ab1c7a195c2d4836f037a075433f862904fa0aa4156813900be274c020845080bf288c03490a51c3236d46f68ccf1c1e31346b48481058e017c04341198412003436486230cfe0dba067c131041218f483086c3041204643648d5f019e0dba0e2c2b1068d04c6104800d038a04c4364836e838b13c426b83a1026304c4104405780ae3e7a07ac0f513e9062e0c587672225029e0479275070e029a072cd53181603946b88df9191e1d3c0e187170ed6377c0e282f11b7907161318d8505a20faa0b1c4f10389045608a84fc82630bf41f940bf846213c40ec8595088602fa097c131025e194438e816281c3318407041c583a61d4a0e0cc61065d04362e5810c8353152425641a78ba6207a0d1c09f0c55067e07b9296832b15ec37041898df21fa20c3c7d504b505fe24881c081631b04058416f86d20cf20b6c305069241ea0a0c64105ed04d60fc8c9c814b02946394121902a223a081c1210205049697189b08243048408e8125143204d450a861305fa275c8e39238826b049450c811d047e1482092c11d0c220f6c50a41218bd63abc0908a1921f21fbc3c287e31c76286c34a89c5023a0a4c42d885f024a29a475f8c9d070618d431b816c824b04741b1888f05dd0486377812082470c0c3424121943227144308121142a405c353864b0fde1e1491c8c85202a1e32090c3db023b03c47578a1881e3252c090811d250e04744a5836101e21a24378863d11aa41646af845d08c21da47de85e8823b252c090811d182d04863178a14823b252c07883a714361a3c1e481091d92316a084c443019a45ea078c63113cd03b61bc830521d216ec86e40e1869203c206fc16b0b9d031e58b8b9d081a2e52032c44b00c9030e7f2816e81330654038c9170186242406380ed1222003448780710132241406f89150d1e1ad42e28345121a048447940df81da2444006807101321a2440686f50d3e09e472a85c515ba3d3c5ec90cd0cba198c3a48bf0818f030c48b80c703ce003408440c7920e245406f891118e618c406340c38186241c08e80e1122a037c69c891081c3241c29380e08187030c091891481873b3475581250c76030a092c905023a241c09291031216244c1f1806b0802384c2c5809f066d04962a5880d001a1be425d891101be245437b879321190476225811d121e00340f3411d922e241422581c51222129408e89150dea1ae448582bd0f7618cc1b180011abd0476482868f1a7a0472091c0df06ae2442090c9150242135c31980df122218ec48986151c82222c1b1854d1a9a000467041218c66245406f8911001a243c03884dd0c76244c30a8ec311161fb42a687c91a9a241c08ec45512050426755807081db037c757891481333aac48a80df1222026469c890881333aac48a80df12223a9c006890f0d1220342e28c17068a02641da872f121901c6484890f0d9a242c88184cd00e2042437a811d1222309437a8407099a1a5c1d78907213a426c31987a311560af47938eb50ffa1ffc3d687c923b6167423c80ed09521e7439887da823b242c84d87a31be639fa084c90b122a037c4888df3119901c6484890b0d9a440c48789050f5e1fb40388ea7122901c63d787ff115618cc7c3891300e2128484940e18c5a244206fc29f01be065448b40df920609240708cdf02e2037c2a681e9121a154c48785b90389038630880e081bf1abc481824901be337c319854d0ace0712070c5d71225037e48a890304923902063c23f11ed02668b485e4801b1be400684bb0132198a055c93b0d2a02aa04cc2fd013203fc00685490d12171437c84bb0d9631842f191a30cb60ee447281bf06c2075c0e980c68133171400686890a921be436584bb18c216e404c82fd0bc6468c32d83010772239435881df037e0d84063c61f024102661f9800d95ba0032034c85d07c62b545668a5d08d628da02dc6f90b5e01262d3805b0cc100360bf86f90cc6131c2e285e31bfe3fd40a088dd080601242a085470b5e169419f9165018e003406f8372801b31cc136825f0b8a178c73e81a925422384034904d035e)))) (q (q (ReplayFast.packedGroup 6 0x35cc14e80e11b7d047624484811c4a37841498c91023a043462c81b31aaa04040bc81d50e4d047624480b5080e121470b841f1c0e00dc03987170f7a38bc6b985db001e1862070c26307c2361a037c0670912336a033c48105260384033806f1966334c08cc61f195e0a5c14a8c19021a329a037c06701c2120403782931bae187c8bb8d61021b013c03b406f80ce0384240847500de36dc0868d9b01260b8c08c81011a960e0418b8df08233399c6208f631be104365d08297052a31446b5808f01ee399c6f883811a9605e40ea8f9480df02d4149806f1b7a04344ca845f241236c430f8d5d0832362c38087110ec60c6c6ba410d80de30e430f810d053501d608081d5062601d4088cfcb24fe124a086cbb718ee03c40d98d2881e304043bb406f890a120407282a10736187c04a80b50c3603c422f929f186a0a6c037831718860e04615810103aa083444d84b71de103c630d82930c3e02d428d810d052a03c414d806f062e310c1c08c2b020230b2037c16102ea01bc388825f0ec630c2085cb250a3e033c18b8c2318860cec08540f1812a0a4c07b80772412399c00a8b5d229e03c4875410d812a2dc461a80f700ee399c00a832501e305e40ea83132026057a077c09705360a5c86580ef0446043c18a40ef96e206c467780cf02f206cc69240ed812e0a6c14b929f209a2edc67781b1044503967058db301ca312c14b861f1b2d03961498077009e187c6b382951b2d019e0708481090a11ec23a8cd500ce38447e58e1d092614446ec8ba301c70c4c30d868480cf37646dc8e11174618042fd80e3062e37d41c08d4f02f2075403340e39746142c18985b081c3195c23d8cd50cae11ec6ec854d0902387404a82dd08ea3d6c2da8d4f05260ccc04c81fd0239033e84183132025029e0078434811b0a2c0778d8c80a704dc27985e1043a0034029813302221a2c5db92651006451404683c30bc20f24136826904be06bc337868b0412084c60f90730002003c29f89dd0a9e162c8da408d87861aa418840898d1e07bc2ad90d0810b029c04287e5017d0216042874510460224006862f10c9022641e80a718c603c2042c089010a1d1441e85ff01c9022e070907a810b038c04687b31092033c042833901131dc441e8089011620d4704834110f20d8c1e7408d811a1d1441e800d01cb318c081408d811a18bc411408d8f661dc441e8089011a022c45f88b500c2236c0d1809f11da382443f40e38c5a038c318882281c7112c0718139014d038e22587b30ee220f404280890116219406786890b8a090c11d816d084e20d4704887906861a9c09140cf81120234427806110ad02fe00786b6816318bc4ec40a79d5e21c203bc45f1ddd01a60f2874a80a30f7421b403f915e26da008c01102650086010830706120144034803f012a00b41cd920f026500fe0108681060e0c24028806909aa18a4049802d007e0e4c8c78132807f01a4010830706121a043148093005a188c0288077060a1ab434587d5074a443c1fb80bf240a04bc01f80b1197a029c1518155066602ac0c68d890cc5029e05f80210d0218a40498069060e0c2401686ad00a20c1409792050faa188c002863d103a029c83140bf80420c240288069026502ae136838e80ef01dc3148093005a0fe44014077812a1bb2034c051009a01da028c069015601446ea40ab80d201de0028ac880d30084340923300420c1c4168021060e0c240168d99060a1a0432880690d5a135439983930c4614640ae863d1e3501a69028021060e0c2401684d506fe0e4c80340218042386c2e885c50ba61ab4002868b1baa01a40ad80771fd200b40288ac880ef1f143ae4069804213546ea8e1b0b8a1ab4002868b021a01a41e287c5042d00863568e1b0ba6174401082fd00ed026e095810280ef001426a868b1fda1ea404d402182b6386c26a901100221ab446b8499004201dc0ac82db030e0bec1d9409b9fda200c3d88817026501de18484d509ea386c865815b0d5a40443ea8005100e32f430e91b3056d01a6034815b0d5a235c20f807705fa490a03bc5c900d21a2c7bd867302b61ab4010802709c20044089851703be0c2403b8f970c4a4a7c37187391e3501de35f86ad0662379412a8263078d01a60ad84e10022044c356851703be01a46cc8ed71b2a04f447586c10d920de407686e680d3056c27080110226172400a8027004200a42bc86ad11ae107c034809b0a2e077c7bd80771f3e00148df87070156415c04c40ab82c6082472f8621057501de00a80270042056c2708f7502261ab403481df237e3abc05f815b0412415c08984e100421ab43c781af0cbe0c8488986330342033c51180770155033e00780e4817f15246ce85ad1185026e21088d680871784344914c8023026c0088043026e0ef401081f111ce009c8598f510325026e008815b0d5a009c270851700860444184809b026e1a2c27983c31ea246cc00281e50d96363436f86dd02ee1b9204dc01102b61ab446b842109c2145c0218137077a0f0c0ad8021002a1ab40138069013607943c7832081371ab40ad84e11eea0c241988de51d5e04e41048a1f027248ec0a4882a80ef07d4115401180ee056c00a86ad11ae0c447ac801104d202fa008c0770022056c18486ad236500460ad86ad11ae0c4400a8f5909c20c2400884a7050d) (q (ReplayFast.packedGroup 6 0x19c433b8687012a04340588a230132043c117827701ae2dac58b8035019603540ae8b430662059c3878b5281972c5c17c86750f1e11d40658bad02222e746f485f3062e2ebc5c5865705a2074492080e51749035e04a808f0d0e04340588a230132043c17c80d7160200d407180e90f1e04463ec849b0a1103a6338867701aa05741988b390e1e059c5a540e389fe19dc33a8b6316da104c32b8b6701d21e6c5b284970f1e15dc8a340d7812a023c343810d0162288c04c810f045e09dc18082f90be217bc06b815d062e1e3c0658111006a045c5cf8b851736195c16881d101c62e5a08bc7d924610446586849b1631035e343810d144617bc2f8808f060202c417e84ff0ce219dc198811702222c6457c86570d62126c5888b150f1e205438781dd01ae2bf457d840709564a340a54117973e1ac43944111811e19dc33880950d0e04340588a230132043c198830102222d1432b86b109362cf45a0870f08364a2c1268b348223023c33b8671012a0434058809906620be435f81670222196c5aa81d70fb1044604786770ce204340588331060219d43588516821f19c433b810f16fe09a457f8b570be217bc5ac8b6109361e3c0ae8b370662059c0eb8b48821f2d7c1348b82821b003c5d4410b826e0812070c41b171d02c63438872812b023c33b9104811f098c5bf40099d5e042c058810d011e276431680e1139e12ec4a089dd13b2025404c86f9001226ec087856d0c7645fc89f8138821f1be480d89dd017e1f8c71d800f0c661b6c720864d0a9a21f451588cf0b7103864ee810b01620434047830512820a2c447835f218649ac1b1872114d218cc857408f93b218b44ee868f017e1fbc3c287ed0f921f8c71d800f0012043c412896b12ae023c2158e9b1f9a07e404f836d12d248340708e5a821f040c4ee80bf0fde1e1408789bb013a269a087c9dd017e1f8c71d87ef001e0c14068828b111e421c1b18a41148e00742c18a42821b1f1c085c9dd02160a4c05f87e50f6618c44e7810f021a31ca087c9cf001a040c02a89df108202fc3f787850fda1f243f18e3b001e027c4dd89d503f248340b883891cb60db4070410d801a040c02a89df22b6269c21984430afa2752085c3db1281040671b832c81fb040c64b90d08027008c00986fe81ef26fc22684e881e31c344ff4031803200c2052c02300260912040c081243a0292077c00f1116040c2a989c30c9a26ba01ec0bf0fde1e143f687c90fca1ecc3d18745142627f408189cd137221d401e870a81771714924828b185202ec77640d9858e02da02ac3db00a9029604086f101b21cdc32e82db0dcd020637886490102409202ac05523960e8c31e86f1001a305c1e48d5106f901562e285e318c218f48e583a30b8a1bc4052805518e606141f481371dca06bc44c80ef021e40dc222878f04d606340eb8000814b472c1d1863d2396171463086f118e6178c32d80ef014a06bc0c2845b09160b643c781e1000103be2f18e450cb500466cc905500221f52076c68b00af088402b884b09f1021604282c881cb021494840e3810a4a4a070c0850429033e04288bc817302143c340b7810a1d9205ac49d0dc64a8a04ac6f9012a18bc2ea80090a8e1a2c00789df128232d44dd82af25710256007859f02c2071c2ea8009108a277c4e889bb01fa18b495c89d5139e0ce4157408f92ae25c44b5809d12a901d66e5876d1ba501be047889080cf0f2c337404fa57e0eac1bd404d8c5e2832017c06700de038401786570902121407280751bae36dc23a804f009a314414e8d6b012a352c0d98bb7190d02560ea8740809b0b8c30e809301ee1e9462081db1a96340c0d68c8702ea013473b404f852630a46cd8297052a31446b5804f0de501d605a829300ea2dcc30f8b710fe20a5c5ae810d164901d603a861f22fd01d6242848101ca01d4320849302a63bc404a838c80eb186c30f84850902039423a80b922ee01d405b80ce80eb186c03a40cf98720a6c8bb8d290366038a05cc293033d02de05b84750a9a45dc07680b90886033c61580ef1846045c0ed8317035503be14d81ad01c72edc11140cf812a04040ea83131136044205ccc3518ae0a6c149851b019e1cd40718c47182e1fd405c871104461cf408540ed8a9a03b428d80cf01de1cd4071c41f116d00be070806f0902121424480b508ea15343af8bab1c2e3784078802f022e043c68881ad192100be18d8313063e361c017867f0c123f2a017c0950d0a085c2e58621005e3bc46d284071f1103862448cdb0902334c03782930cae046465940b9a23a3e9a037c06708f63354242847b05263764708806f0a16144423d8ba30902387424480e31c5501be242847b1c22120470e839b091238ac6ec806d1cd20c5c9478df51b0210c4037817902ea353c64581b318a6118c800406fa106342c1b8861f1b3d019e23d848900ce38ac0338481090a122405c8475052601bc7128de11c2e0e6c0708ef11cd239bc28581231922049c0868c59036603c60788d54824f0e6c7788e6f1cd2142c0918c9122fe0c6c6b985eb00da361c108824b1dc21c440e18d550202075438a8274824702545d58293021e480c3d88c591ae60a746df811d84c623d2070c4850912385c6f084811c4a02d405c8293080e107c703803700e61c44770811d021e05d49018c59250a) (ReplayFast.packedGroup 6 0x4e401084d50d5a015a00bc5d3004e005c144858706c1009679f8008801700940868b7f001600d435f826708462da45d486730ce21a1c5cc860d008900965bf8333021a2dfc00580350d7e1a1c345826d205610d401282670e7600d436382bf0d8a1a2435f8687040a2cac5968b2f1826176c14e899e804b002c3458181026d002e0178025001600d436286bf248637fc853848f00661972017c031004a002c01a86c50d7e19d4331865d098a00bc8ab85810ea900be01a80251bfe1afc32e8677005e002c57692b5006319c40188c850cee00c401280770982002c017867122de078c19840318016009403b84c1006a1afc05a865c805f00bc0128407001601dc24784c100622c3401d803703be20bc8b78591161e13fc28f8439116500de0128077098a00d435f804b006e422c32e4037809600c457d8035160a002c33886770d7e07940f181d916122bf4195825f0cba187c01b8afe809700ec0178031161a00d4582802500ee1304005848f080e1b1433a8b0f0ef20c2c23f8391037a07940ec84ff07ce2c2457e8f05058e03ac031403b8186009201bc2ed160500c6012807709821314005848f005e00d436286710cee1afc33a82550cba00cc34d874b03c646cc018830b085a48dc30f8b7316ba012c7398b708063002c0f1802f0ce219d428c402f962600940178077083e00c2019c6e305d201a2018c0350d7e197401284c500162e445b98b3f17521fd407388310e2e1ac43b58b8705e62d3c36885c705ce058432c8b68805f00d4921800b0a1e078c01280350d8a19c435f8675098a13040408592804b2c4c00580350d121a2c012802f16e62e441e8926f07260b2c2258b25104e42c459f8b31011e2d72017c0e3001100965cc802f0011002e589800b001200945cc802f88262ea2012c00b00122c4c074802f001601dc36286890d160f44233839323be112c012882721622d745928b31007606cc16086a3169d00be01a8b728017002c01780770972101c5bf8b1300ba00d4344868b174e2dcc5c38b9901ce0b1c0e8848501721c442168ba91ef64abc2828073010a05845b480330a062b7c18d8b2880172ea40178077096613142038b13006a1afc418865d1cce1d5c59f8ba7169e2e640b38f4900161c42017cb1300ee107c017803117222ea401a86bf0cba0ba425984c510621d5c1c681dd16e61fd43888ee9167e2d3c6788b4680632e1c03b841f17222ea401a8b73162600dc03b802f174e074435f86710dd219d428b80350cba12e426084070d8a1a2434580e7058e0ad40678293090218ec018849316b614e42ed8280805f00d403b841f098213145bf8b13062e00bc5ba8b93175a2e243fa87170ed60bcc1038b50805f01dc5898b7f098a130401a86bf0cba02540178207169900be03b8b13006a04fc20381d1014e00dc5b980e7058e3df401780ce814f107c5c84095883e2e4401a8b73175220c43fa8e670e2e47545c3408f853a059203bc0352485012e01a80e701ba2c6a022c5f1144500d601a80a70012012c0228077012a126c94a808f1616195c072409580ee011402580a705fa195c04a8b0d172e09ac05480d2812b011405380770cae012c004840f01962c4203bc04b01ad0116025804504ca098c583404580ee029c01a86bf10ee01dc02280a700121a24343809516da0bf451186171339025606a804b0ce6188c58b804b006a029c7348b0d00121a24345840f01c202545884077a15a19cc01a80a71cd2188a025c0a7006a012c73486bf23fe21da025cba9014e00242098b98808b029c00480350d1219cc338868b0526011400c826b216209748718401018d011614980b10096011458980a7006a01dc8ef800901d32e44071c419175101de02280a7001201dc4ca80c7818e03843c88b0c81c3102c2098b0a80ef2c9c590841315ed011613780e1163a011403b40e18ce6228a025c0e10096032e1378b7c80970384058804b014e00240658b11172e104c5d240e18162012c14980a7001202a493680cb814e49bc0538417001102a605380350d8a02a40658e6924de11b2065c26f16f209bc0538009081e2e0a025c0a7001200d436286890d162c8c0658b1f07a221a42378b21072a10441eb804b15ed032e0538009082a2c9a058c097014e002401a86c50d121a2c0588ba90196034c43483d101c603940708b0a81cb106420a8b1081c71a2434580a70d8a00d404b80b11752032c069886907a200241378b77082a2e8a069c0090d8a1a243458b97082a106c5c680d31619032e5cc80a7006a39a48ff91f88163029c00480cb082610342088ba301622e52065c0cb01af2c5c06ac26f1705032e04b80a700121b14344868b0816103c0658b8f1622034e1e888290d4a012c42340cb814e00242058b910163029c34486730d160f4422d88a2814f48d4343868b0162032c5bf826f0132034c09b80a71661034e36286c70d7e1a2c5a98b1702d2042a065c0cb01a619c433b81d703aa0caa069c67305ae03fc35f8530819702c413180ff0ce219dc6e38efb066102c605886bf01aa03141d840b18e721e3c01a86c50ce219dc343867501a60ccc5508151073e2e0c195800f03ca227c2a78b80806b00d4338811d006a1a2433886bf0d162e0c44b91ff11ea48840048265160e10645bb809588b60f4201ac035011f09bc5bf4035811e))) (q (q (ReplayFast.packedGroup 6 0x223c1b187f71c8218cc14485ff007600a47f18a9a80770c14929808d218204e2012c69b000e18b44f780bf0fca00ec117800f0f9e00f431680450df21f8c71d8771000e012c4d4816f004a177c260804e80971be4009835f060a223c1b1837706ea29a43909098808b001c4de403d800e18b44de80070c5a1a6c4f78007017e18b400987ef007a0c143e68102807b02fc3f78785059900ee00381388067494c068828b0242011426c88c9087a18fc257849e805b0d7c182828b024241f4861863f08b1009605f87ef0f0a3cd485e864c802b15148b68100800f02fc3f687c9002605ac17e85d7007600cc0128339088615940808103000e005405183c1020a09041698009099612840e4859b13fa155c4f84007888615141ad8427206e14e443787511d6219e4003402580260bf401d802505160d7c83f82f51f42028425a87550875009600982fd007600cc0b58051000a170c02580250ea2051c808402580260bf401d803300a200142e18073020600840b5803d01de0094319836310321ab4016871d0226056c969832a80a300a42eb801305fa02fc3f187ab1c761f943d9800f00ae1be4081806500a203bc00486330efd01964dc91dd1411015e01485d700260bf405f87e30f5638ec3f287b3001e3e3c00480511372289450485c123ba17dc3a1810280a300a402b8051136a452c4d640579392452c4e04051a08a07342a6876f04a500ee05f87e31c76004c2ea80910126494c3e28fe51fe621ec41b883f1fbe0a9c4774025817e1f8c71d800f14d23afc7f186330169004e3178013127a18bc34d8953004a18bc05f87ef0f0a027449f40258026040c1b080730305004e01d92870026014400880570052004c317802480af01440098bbb0322015c04f80bf0fca1d142ea856f0a0e24b409481b480af38dc03240518026014402b809f00cb135c2ea813921820a946224057805218bc05f87ef0f0a1f8c71d8305002624fc4a98947013207cc8728d5703060e2431986c30f85014600980510c5e17542b7862d11f63b2c4ba40518026027c3178029004b02fc3f287a324f63fc44a2401380ae02fc3f287e30f6638ec009813900a21a6c0328329004a1be404f84bb005218bc4c2897f217e43942af85230c6610cc0dc8f22804b1754012811e80cb015c028869b137e02fc3f787850fda1f24182862f020603d44c28e9b1b9a0d8c064897e80a34a1c1828013027202e4053804d00ca027c3178009017e1fb43e487e30f5638ec3f287b3001e02ac028899b21b6258a05cc13b0fad014601480ab1d7e222c16a805112ba436c4c3405189a21c9475980511c61029e7f981a70b9d004e31780a7002618b405c8017128502e60c185d70fae0ccc0079287013e162c6f180ab805226342a9912880fb01f423940a780ae18bc4a2407d8e12102202bc1830076152405f87e50f461a6c2ea81a9013e00a488c80091b3a32640128ed4807702fc3f687c90d3618bc081862d128624fc86d80c3014d009601d80bf0fc638ec199869b00ae0c146c8836300fa3afc2a69205001e3904319822700521fbc3c287e50f4607a41c289bf004a44644e3407d86661a6c01d8057060a36441b180bf0fde1e140f483851399015e0aa83330402036c80885a70b5a0a9c02b403b817209fc03e803b01e603fc17a40818b1e04e203ec69b010202fc3f687c903d201f401481031db200f203ec7b5018a1a6c8a180b9000a020403e81390b1e15142bf407d8a2a1ab40aa83330656313c055807c818b1a6c3da9143131d02e634d80b90a9a073c01480c31442154c08140c38c5e040c2a98952817307a400790470205020634d81550d5a008490284d503b2444c7f580810c9e1f5c09c40b58a1a00a2058ca61024a2baa040c543010102a60cb8028814f027c01440958fce16f2005c00b0465023e005848c810b002c2f340818016234203dc00b11d101e600585fc80ef002c22b40758016084a039c00b209101a60058cb480c7002c721405d8016393a02bc00b0d95013625c804d077a152c1f78114809b369c1de854b08da110421e85d7080a01ea025c00b0cfe1d32022d253111e0a2c09086b110a900ee9298815037500de0048fc10faa3e3403a403589ae150c09c81a505c900a601a8029006e1aec022803a806b002c0228029009600d4570862d154a053c824404b80521aec01bc03701310116014804513861a6c5098029017e1f8c3f7862f0c5a38ec3c2894913ca1be425d8549005e26bc8ae908f2089005e2e7800b2092047c4678016808b0034506403b806a214a01bceaf0052165c4e18a1103e623647a182eb006a283489783f3005100d600680299d5e270c0818029142100c60108604805307e401889af10b2003c9438a1302e20d8c4478949005218c42e289e50646178c86c85c9074e03c44f94031942207e405f800f0fda1fbc0e687c90f0a00c2019c63d00f100c686d8e9b0bb2284a017c00b25b100a60268948804f4a1c0178679004e02fc3f18e3b0fca1ecc014819902861efc1ef84d1015900a61af888f0516248c1bb80291f4100be017835f250e009c05f87ef060a003c447828b01a20d8c34c82fd04b2031445686331c8200c43168aeb210e299a018c00f14a204d4555402f80164a1c09c80bf060a06640a1802f0d0a132c3c587be805f19fc07640278016) (ReplayFast.packedGroup 6 0xee37c835f00d2017402440398c5a008a000c001143d00de000803e806b0004511402b800222e2013c00110d900960008a06804700044f6401f80022a7a00dc001149d00660008aa8802f00044e54011800226da007c00113f5002e0008ab6800f000456340058002289a001c951000300040058139028a1cb40018209000e1cfc0078d528007002c09c80010a96000c37c84bb037e000400581390e263fcc00283cb0e3a1be4008860302fe000c5fd8361034e187c30d86410e66019c03a835d033607ea002c00b027200043898005009a180c87084bb0012152c00184730e121baa008c001001604e400284bb009a00242a58003002202bc734807c802300040058139009a0f2c00b801104ae03ea00bc001001604e41e5800509761be4026854b0006020c06080f900c616e41b09287013e08a2008c001001604e40028713009a100400f800880170044005800d00060292008c00b00061be40008547002201cc1f98603097606fc1b0830104d2097430f8497002e205466340118022002c05f87e31c760034007800300321be400081a507aa1cb401a818900522fec01b836104d24a1c32e8633007a43940cc40118016000c00680010a8e14b412280230619002e007800b0bda010a005c00100164aa400085e10016000c0089095017e1fb43e4919f00aa003c11c919b09ce040c630871d030a01ec083801b004a0584199814d007230fc65d812d033a1cac0568ee90fb63732012c00f0412026c6a9401b801e323a005c001233e08e48cd8c6107fe305c3d484f3001e000435784f709ea014c6ef4003804a00040058139047e008411b800705fa42cc0078003003606bc140858b0666378a001c02521660824003800b027208fc39f82fd080e0a4c69b8d2b04be09b468f8bcf058a15740738002804b15cc000800b027208fc0138893000e002c09c823f000200840148a03004a2882013c02b06be00048bc8305001604e411e8237047e01e40468026805700040058139047e151c2a180268017003c0058dde803f12ec1fd400b8056000411e8237001e152c12f826904da002c8398bb100de1f02005c001001e00ac0268009004200ec1368c0b0a9613c402083ed003e002a021c0070e7e1e0201dc001005608fc11b8333000e173c0488feb24a622040548cf6805700042a58045001e0134010803b012e21a402185ed0055010e000804d17ba0022015c0010a960114021802b0022003c0268007010603e42de87468077003c0238c5700020134815803a808f011c000804300d6152c022925d0e3a00ac19985cf187a2f9c1288235055a40b41168fa320ce473a023c0010a96011492e802b009a00840368235008e0acc01d833304e2173a023c00910d2210a01dc0010086152c08a804500d600ac0348011009a00840048007012a424439f8209056205ec3f990e11822406401d40458976128405f8011000e01143f687c90e7e168c081404580860004035804d00423e3402284a7074e128405f87eb0f2a003c004844b0526058419985dd08390116000806b009a00242a591bb23a613f408a867b09b60ccc0ab81731011010e000804d004200242a5805907962044023867b0d06023a015c0010086095c92b802b07960edc38e86c3010200440078021008a012c02780511762486c1b18efb00ae001c17585691056247202bc25704e90146000804d0086095c2a58884809f02143558fa28097000492b80de808b0004021925700560f2c1db86c301020134010854b010617348d04043800200ac1e586c30102495c026804301be020a021c0010a96013401087f30526010c000804d00420f2c007844b0526002402f8ddf1816129c0058c570e3e1d3c5d8882a80870004007804d0012112c0b0833307f6129c2d0402b8d86495c0b5800123a6170c337401186ae0002002c01100031a6c00380450d1e00044fb8005129a1cb4038901f1e5e33f40148ea70c621f944f487a31ff63c6401584ea800b001c00089c70526001c0008863008a1a3c34d800f017e00143f687ef13d21f243c28043001242cc0818c9701fa06dc0448559071203648104043817e1f943d1800f000e00044fb804507521fe4021910909de00a45018227203d010e00389c71e561fbc3c287ed0f92218c3478103192e06dc04484a320423d0c1b580b680030f6c0008c610b8a02fc3f687c90fca1e8c022800d18e60c8c2f18103008604241d380f721e2436a000c5c515ba318405f87e31c76011434781390472178c00083a7060a046c46680770159011634d80071442171456e89fd10f631cc2f18f4f219a0e9c3868a0900f607040438305231900160038a2110ce02fc3f78785000a280c0128029067215944d98103013a271a012c0bf0fca1ecc003855f0fee3a641b1819705bd00160038a2110ce0084002810113ee01cc0148025020500ee00380bf0fda1f2439f803b00420a042ce80b08077001c39f803b005100f600387de807728f476c80b0804b3a9c3f687c90fca1ecc3d182828003456c00083631d124a9436b40138756372a003c62d008a009401d80070aea004a01dc025000e02fc3f687ef0f921e144f788c5020500960078007004a004c0108f2b0fc61fbc71d8785007641142a6803d02064b3c4f1403da2ba07a4139403b8076001c4d4403b801e001c01280130042)) (q (ReplayFast.packedGroup 4 0x5c1b480130f721edc3c287730ffe38248b980b30cd2086c2b085630dae0b3c8ae817d1e69004e008801706d2119401282a7004e004c13e917f006a1a5400d86330dae1fec40087710f0a457479a917303ee07b414c82c30cda086c00c85611e2d006e4108627000210cc31780611a12000c00784530205004e008836906821dcc400801b003a1b642a98103001a01cc009401d8cce1b3c00c401b86d22afc7e48667006a182c29440198a4a1ee43db87730ffe02ca005c54d0aa6155c01486650049001e003802b0062001c145835f0016013401982ff090d002e003802b060a008404580010c5a006c00c800b11be007a003c0070026318405d401380720002003c00700260d7c1df87c509720bf403f802c800f001c004c3db0001001e004809f00520a2c015917f006a184c2e08007001e007411785df0fa21e9c88c401d86be163c019400786c60eb44fa89bf03f20e143be8e3b003a0de4003402b85fa00ac1af86f900f205040179085069e198a015c2fd0df200bc14583f480270bf401d802b00260c641998efb0462016c05e8e3f032a0d9a01dc01306660822015c03b0079004e0eb802b0026198c36e865e8027004c01ec1d7041603cc17a402b8026075c75b40139e22003400086f9098212ec004865d0f4220c401581eb0025) (ReplayFast.packedGroup 2 0x1d5e1a6c0028017000e000c31786310002008c00681030016436c3e48783013a004406680290206171486c8c17001e0e9c88d90da800f001c011862d0011001e34d8005000e1be42b2802f0025001e00b8015000e223a00ac10303f21a6c002801100264b8400a8024802700a401b8011004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25646 : (runProg 6 (evenMask 217) (s25646,get4 s25646 0) p25646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h44 h46 h54 h64 h78 h84 h90 h91 h96 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25646 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R (R Z5383 u26 26) u90 90),Z791,Z791⟩,⟨Z1815,Z6871,Z1815,Z1815⟩,⟨Z2656,(R (R Z7808 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u84 Z187 84),Z4400,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1046 u53 53),Z5679,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z7148 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4785 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5978,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2204,Z7383,Z2204,Z2204⟩,Z3321⟩,⟨⟨Z586,Z5271,Z586,Z586⟩,⟨Z1614,(R Z6558 u28 28),Z1614,Z1614⟩,⟨Z2440,(R (R Z7623 u44 44) u108 108),Z2440,Z2440⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z5407 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z6926,Z1848,Z1848⟩,⟨(R u117 Z2764 117),(R (R Z7837 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z289,Z4486,Z289,Z289⟩,⟨(R u54 Z1092 54),Z5725,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2030,Z7196,Z2030,Z2030⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z436,Z4839,Z436,Z436⟩,⟨(R u91 Z1381 91),Z6074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2310,(R Z7424 u28 28),Z2310,Z2310⟩,Z3382⟩,⟨⟨Z644,Z5302,Z644,Z644⟩,⟨(R u65 Z1703 65),(R (R Z6658 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7682 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4265 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R Z5587 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1903 117),Z7003,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2855 117) 120)⟩,⟨⟨(R u71 Z320 71),Z4570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5777,Z1129,Z1129⟩,⟨(R u120 Z2073 120),(R (R Z7261 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 Z3202 126)⟩,⟨⟨Z497,(R (R Z5196 u26 26) u90 90),Z497,Z497⟩,⟨(R (R Z1471 u30 30) u61 61),Z6222,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z7468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5343 u26 26) u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R (R Z6760 u44 44) u108 108),Z1751,Z1751⟩,⟨(R u57 Z2509 57),(R Z7735 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5632 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1955,(R Z7058 u28 28),Z1955,Z1955⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5826,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z7301,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3256⟩,⟨⟨Z546,(R Z5242 u96 96),Z546,Z546⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6398,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2415,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2415,Z2415⟩,Z3521⟩,⟨⟨(R u71 Z748 71),(R (R Z5363 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z6841 u28 28),Z1770,Z1770⟩,⟨Z2596,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2596,Z2596⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z5389 u26 26) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1819,(R (R Z6878 u44 44) u108 108),Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z7818,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4434 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),Z5687,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z7161 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4789 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5994,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z7387,Z2226,Z2226⟩,Z3326⟩,⟨⟨(R Z595 u108 108),Z5279,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6590,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2446,Z7637,Z2446,Z2446⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5515 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u108 108),Z6940,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z7844 u44 44) u108 108) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4494,Z296,Z296⟩,⟨Z1107,Z5736,Z1107,Z1107⟩,⟨(R Z2053 u56 56),(R Z7213 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u14 Z453 14),Z4844,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1389 91),Z6102,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7440 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R Z650 u78 78),(R (R Z5329 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1723,(R (R (R Z6694 u44 44) u108 108) u116 116),Z1723,Z1723⟩,⟨Z2488,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2488,Z2488⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4271 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5596 u96 96),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1919,Z7016,Z1919,Z1919⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5789,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z7272,Z2078,Z2078⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z518 u27 27),(R (R Z5200 u26 26) u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1476,Z6294,Z1476,Z1476⟩,⟨(R u126 Z2388 126),Z7474,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3456⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5347 u26 26) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z6786,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4294 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5645 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1965,Z7076,Z1965,Z1965⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z341 7),Z4676,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5837,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7328 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R Z3260 u125 125)⟩,⟨⟨Z557,Z5250,Z557,Z557⟩,⟨Z1557,(R (R Z6434 u44 44) u108 108),Z1557,Z1557⟩,⟨Z2426,(R Z7550 u116 116),Z2426,Z2426⟩,Z3547⟩,⟨⟨Z758,(R (R Z5367 u26 26) u90 90),Z758,Z758⟩,⟨Z1788,(R Z6845 u28 28),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),Z7776,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5395 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z6895,Z1825,Z1825⟩,⟨Z2668,(R (R Z7823 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5697,Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R (R Z7169 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4793 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1369 91),Z6010,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2235,(R (R Z7394 u44 44) u108 108),Z2235,Z2235⟩,Z3351⟩,⟨⟨Z599,Z5286,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z6614 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z7654,Z2451,Z2451⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5530,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6967 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z304 7),Z4512,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5742,Z1114,Z1114⟩,⟨Z2061,Z7239,Z2061,Z2061⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z481,Z4870,Z481,Z481⟩,⟨(R u91 Z1393 91),(R (R Z6154 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2332,(R Z7447 u28 28),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R u14 Z657 14),(R (R Z5333 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1735,Z6725,Z1735,Z1735⟩,⟨Z2500,(R (R Z7708 u44 44) u108 108),Z2500,Z2500⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4276 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5607 u96 96),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u54 Z1930 54),(R (R Z7023 u44 44) u108 108),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 Z329 71),Z4601,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5800,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z7278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3230⟩,⟨⟨(R u91 Z525 91),(R (R Z5206 u26 26) u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1487,Z6338,Z1487,Z1487⟩,⟨Z2403,(R (R Z7483 u44 44) u108 108),Z2403,Z2403⟩,Z3495⟩,⟨⟨(R u7 Z725 7),(R (R Z5353 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,Z6800,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3782⟩⟩,⟨⟨⟨Z163,(R (R Z4307 u26 26) u90 90),Z163,Z163⟩,⟨(R u84 Z1017 84),Z5657,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u118 118),(R (R Z7103 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z361 71),Z4705,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),Z5852,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,Z7347,Z2171,Z2171⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z573,Z5257,Z573,Z573⟩,⟨(R Z1574 u27 27),(R (R Z6478 u44 44) u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2431,(R (R (R Z7562 u44 44) u108 108) u116 116),Z2431,Z2431⟩,Z3591⟩,⟨⟨Z768,(R (R Z5373 u26 26) u90 90),Z768,Z768⟩,⟨Z1796,Z6853,Z1796,Z1796⟩,⟨Z2623,(R (R Z7783 u44 44) u108 108),Z2623,Z2623⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z5401 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,(R (R Z6913 u44 44) u108 108),Z1834,Z1834⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7830 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4470,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u54 Z1080 54),Z5715,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2021 71),Z7182,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),Z4824,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),Z6026,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2239 u108 108),(R Z7409 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3359⟩,⟨⟨Z625,Z5296,Z625,Z625⟩,⟨(R u65 Z1695 65),(R (R Z6638 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z7673,Z2463,Z2463⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4261 u26 26) u90 90) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z5566,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1897 u53 53),(R (R Z6988 u44 44) u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u7 Z316 7),Z4548,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),Z5753,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2068 120),(R Z7254 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R Z490 u90 90),Z4893,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u84 Z1440 84),Z6182,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2342 u125 125),Z7455,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3434⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5339 u26 26) u90 90),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1744,(R (R Z6744 u44 44) u108 108),Z1744,Z1744⟩,⟨Z2504,(R (R Z7723 u44 44) u108 108),Z2504,Z2504⟩,Z3741⟩⟩,⟨⟨⟨Z87,(R (R Z4284 u26 26) u90 90),Z87,Z87⟩,⟨(R u91 Z958 91),(R Z5617 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u54 Z1940 54),(R (R Z7033 u44 44) u108 108),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u71 Z333 71),Z4624,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5816,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z532,(R Z5236 u96 96),Z532,Z532⟩,⟨(R Z1497 u125 125),Z6374,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2409,(R (R Z7508 u44 44) u108 108),Z2409,Z2409⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R (R Z5357 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,(R (R Z6825 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u54 Z2573 54),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4311 u26 26) u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5670,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7131 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z365 71),Z4772,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5962,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2186 u108 108),Z7364,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z578,Z5261,Z578,Z578⟩,⟨(R u91 Z1592 91),(R Z6542 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,(R (R Z7601 u44 44) u108 108),Z2435,Z2435⟩,Z3611⟩,⟨⟨(R u14 Z774 14),(R (R Z5377 u26 26) u90 90),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1805,Z6863,Z1805,Z1805⟩,⟨Z2635,(R (R (R Z7792 u44 44) u108 108) u116 116),Z2635,Z2635⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3939,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,(R (R Z5384 u26 26) u90 90),Z802,Z802⟩,⟨Z1816,(R Z6872 u116 116),Z1816,Z1816⟩,⟨Z2658,(R (R Z7812 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z189,(R Z4422 u96 96),Z189,Z189⟩,⟨(R Z1049 u53 53),Z5681,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R (R Z7154 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4786 u26 26) u90 90) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2207,(R (R Z7384 u44 44) u108 108),Z2207,Z2207⟩,Z3322⟩,⟨⟨Z589,Z5275,Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2441,(R (R Z7627 u44 44) u108 108),Z2441,Z2441⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4191 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R Z5410 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,(R (R Z6928 u44 44) u108 108),Z1851,Z1851⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z7838 u44 44) u108 108) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4490,Z292,Z292⟩,⟨Z1103,Z5726,Z1103,Z1103⟩,⟨Z2035,(R (R Z7198 u44 44) u108 108),Z2035,Z2035⟩,(R u121 Z3055 121)⟩,⟨⟨Z440,Z4840,Z440,Z440⟩,⟨(R u91 Z1385 91),Z6082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7428,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩,⟨⟨(R Z646 u78 78),Z5312,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1704 65),(R (R Z6674 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z7683 u44 44) u108 108) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4266 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5590 u96 96),Z909,Z909⟩,⟨(R u117 Z1905 117),(R (R Z7005 u44 44) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 Z2856 120)⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5778,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z7262,Z2074,Z2074⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z514 u27 27),(R (R Z5197 u26 26) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6226 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z7469,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z6773,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4289 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5636 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z7062,Z1957,Z1957⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5827,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z7303 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨Z547,(R Z5246 u96 96),Z547,Z547⟩,⟨Z1553,Z6422,Z1553,Z1553⟩,⟨Z2417,Z7533,Z2417,Z2417⟩,Z3524⟩,⟨⟨(R u71 Z749 71),(R (R Z5364 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z6842 u28 28),Z1773,Z1773⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7766 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3987 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z5390 u26 26) u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1821,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1821,Z1821⟩,⟨(R Z2662 u116 116),(R (R Z7819 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4442 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),Z5688,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R (R Z7163 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4790 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R (R Z7388 u44 44) u108 108),Z2230,Z2230⟩,Z3333⟩,⟨⟨(R Z596 u108 108),Z5283,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1659,(R Z6594 u116 116),Z1659,Z1659⟩,⟨Z2448,(R (R Z7639 u44 44) u108 108),Z2448,Z2448⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4218,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5521,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u116 116),(R (R Z6942 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7845 u44 44) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z297 u78 78),Z4496,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,Z5737,Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R (R Z7223 u44 44) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u14 Z458 14),Z4848,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u91 Z1390 91),Z6114,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2323,(R Z7442 u116 116),Z2323,Z2323⟩,Z3412⟩,⟨⟨Z651,(R (R Z5330 u26 26) u90 90),Z651,Z651⟩,⟨Z1724,(R (R Z6698 u44 44) u108 108),Z1724,Z1724⟩,⟨Z2489,(R Z7694 u28 28),Z2489,Z2489⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5602 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R (R Z7018 u44 44) u108 108),Z1924,Z1924⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z326 71),Z4597,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5790,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R Z7274 u44 44) u108 108),Z2083,Z2083⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R Z519 u27 27),(R (R Z5201 u26 26) u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1478,Z6298,Z1478,Z1478⟩,⟨(R u126 Z2391 126),(R (R Z7475 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5350 u26 26) u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z6787,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5646 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,(R (R Z7078 u44 44) u108 108),Z1968,Z1968⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),Z4689,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5842,Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7333 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5251,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1562,(R Z6442 u116 116),Z1562,Z1562⟩,⟨Z2428,(R (R Z7553 u44 44) u108 108),Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u14 Z759 14),(R (R Z5368 u26 26) u90 90),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1790,(R (R Z6846 u28 28) u116 116),Z1790,Z1790⟩,⟨Z2613,(R (R Z7778 u44 44) u108 108),Z2613,Z2613⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z5396 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R (R Z6897 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2669,(R (R Z7827 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5701,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z7178 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4794 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),(R (R Z6014 u44 44) u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2236 u108 108),(R Z7401 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3353⟩,⟨⟨(R u14 Z602 14),Z5290,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1689 65),Z6618,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2452,(R (R Z7656 u44 44) u108 108),Z2452,Z2452⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4258 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5532,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z6976,Z1871,Z1871⟩,Z2825⟩,⟨⟨(R u7 Z305 7),Z4518,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1116,Z5745,Z1116,Z1116⟩,⟨(R u120 Z2062 120),(R (R Z7244 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4883,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6162 u116 116),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2334,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u14 Z663 14),(R (R Z5334 u26 26) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1740,(R (R Z6727 u44 44) u108 108),Z1740,Z1740⟩,⟨(R Z2501 u108 108),(R (R Z7714 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4278 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z5608 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R (R Z7027 u44 44) u108 108),Z1931,Z1931⟩,(R u120 Z2912 120)⟩,⟨⟨(R u71 Z330 71),Z4602,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5806,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R (R Z7279 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3231⟩,⟨⟨Z526,(R (R Z5207 u26 26) u90 90),Z526,Z526⟩,⟨Z1490,(R Z6342 u116 116),Z1490,Z1490⟩,⟨Z2404,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2404,Z2404⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R (R Z5354 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,(R Z6804 u116 116),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7752 u28 28) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3789⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4308 u26 26) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5658,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1976 u118 118),Z7112,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z362 71),Z4706,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5856,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,(R (R Z7349 u44 44) u108 108),Z2180,Z2180⟩,(R u126 Z3293 126)⟩,⟨⟨Z574,Z5258,Z574,Z574⟩,⟨(R Z1579 u27 27),(R (R Z6518 u44 44) u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2432,(R (R Z7563 u44 44) u108 108),Z2432,Z2432⟩,Z3596⟩,⟨⟨(R u14 Z770 14),(R (R Z5374 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1797,(R Z6854 u116 116),Z1797,Z1797⟩,⟨Z2632,(R Z7785 u116 116),Z2632,Z2632⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R (R Z5402 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1837,Z6920,Z1837,Z1837⟩,⟨(R u117 Z2757 117),(R Z7832 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z270,Z4474,Z270,Z270⟩,⟨Z1082,Z5718,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z7184 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z428 65),(R Z4826 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),Z6058,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2240 u108 108),(R Z7413 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3372⟩,⟨⟨Z637,Z5297,Z637,Z637⟩,⟨(R u65 Z1698 65),Z6642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7674 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4262 u26 26) u90 90) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5572,Z897,Z897⟩,⟨Z1899,(R Z6995 u28 28),Z1899,Z1899⟩,(R u120 (R u117 Z2852 117) 120)⟩,⟨⟨(R u7 Z317 7),Z4554,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),Z5754,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2070 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3120 u108 108)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4903,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,Z6206,Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R (R Z7457 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3437⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R Z5340 u26 26) u90 90) u96 96),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1746,(R Z6754 u28 28),Z1746,Z1746⟩,⟨(R Z2505 u108 108),(R (R Z7727 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3753⟩⟩,⟨⟨⟨Z88,(R (R Z4285 u26 26) u90 90),Z88,Z88⟩,⟨(R u91 Z961 91),(R Z5619 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1951,(R Z7043 u28 28),Z1951,Z1951⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨⟨Z334,Z4627,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5817,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z7289 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u91 Z535 91),(R Z5237 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1498 u125 125),Z6378,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2411,(R Z7512 u28 28),Z2411,Z2411⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R Z5358 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z6830,Z1764,Z1764⟩,⟨Z2576,(R (R Z7761 u28 28) u116 116),Z2576,Z2576⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4312 u26 26) u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5671,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),Z4773,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5966,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R (R Z7366 u44 44) u108 108),Z2187,Z2187⟩,Z3317⟩,⟨⟨Z580,Z5266,Z580,Z580⟩,⟨(R u91 Z1597 91),(R Z6546 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2437,Z7602,Z2437,Z2437⟩,Z3613⟩,⟨⟨Z776,(R (R Z5380 u26 26) u90 90),Z776,Z776⟩,⟨Z1808,(R (R Z6865 u44 44) u108 108),Z1808,Z1808⟩,⟨Z2651,Z7797,Z2651,Z2651⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3947,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5385 u26 26) u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1817,Z6873,Z1817,Z1817⟩,⟨Z2659,(R (R (R Z7813 u44 44) u108 108) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z4426 u96 96),Z194,Z194⟩,⟨Z1051,Z5682,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z7158,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z386,(R (R Z4787 u26 26) u90 90),Z386,Z386⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5986,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2210 u44 44),Z7385,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3323⟩,⟨⟨Z593,Z5276,Z593,Z593⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6574,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2443,(R (R (R Z7628 u44 44) u108 108) u116 116),Z2443,Z2443⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4205,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5411 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R Z6936 u28 28),Z1857,Z1857⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7839 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),Z4492,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1104,Z5730,Z1104,Z1104⟩,⟨Z2041,Z7209,Z2041,Z2041⟩,(R u121 Z3056 121)⟩,⟨⟨(R u14 Z441 14),Z4842,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u91 Z1387 91),(R (R Z6086 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7430 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5327 u26 26) u90 90) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1706,(R Z6682 u116 116),Z1706,Z1706⟩,⟨Z2482,(R (R Z7684 u44 44) u108 108),Z2482,Z2482⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4268 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),(R Z5592 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1911 117),Z7009,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 Z322 71),Z4586,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5782,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),(R Z7263 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 Z3205 126)⟩,⟨⟨Z515,(R (R Z5198 u26 26) u90 90),Z515,Z515⟩,⟨Z1474,Z6230,Z1474,Z1474⟩,⟨(R u126 Z2382 126),(R (R Z7470 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3452⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R (R Z6775 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7741 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5638 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1961,(R (R Z7064 u44 44) u108 108),Z1961,Z1961⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z339 7),Z4670,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z7310 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3258 u125 125)⟩,⟨⟨Z548,Z5247,Z548,Z548⟩,⟨Z1555,Z6426,Z1555,Z1555⟩,⟨Z2418,(R (R Z7535 u44 44) u108 108),Z2418,Z2418⟩,Z3545⟩,⟨⟨(R u71 Z751 71),(R (R Z5365 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z6843 u28 28),Z1779,Z1779⟩,⟨(R (R Z2608 u116 116) u118 118),Z7770,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u96 96),(R (R Z5391 u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1822,(R (R Z6880 u44 44) u108 108),Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z7820,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4445 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),Z5692,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),(R (R Z7167 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R (R Z4791 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R (R Z7392 u44 44) u108 108),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R Z597 u108 108),Z5284,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,(R Z7646 u28 28),Z2449,Z2449⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z5526,Z859,Z859⟩,⟨(R (R Z1868 u108 108) u116 116),Z6953,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4506,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1110,Z5738,Z1110,Z1110⟩,⟨Z2058,Z7232,Z2058,Z2058⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R Z464 u26 26),Z4853,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u91 Z1391 91),Z6126,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R Z7444 u28 28),Z2325,Z2325⟩,Z3422⟩,⟨⟨(R u14 Z653 14),(R (R Z5331 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1726,(R Z6702 u116 116),Z1726,Z1726⟩,⟨Z2490,Z7699,Z2490,Z2490⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5603 u96 96),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u54 Z1927 54),(R Z7020 u116 116),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5794,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z7275,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u91 Z522 91),(R (R Z5202 u26 26) u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1481,Z6314,Z1481,Z1481⟩,⟨Z2401,(R Z7477 u116 116),Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5351 u26 26) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R (R Z6789 u44 44) u108 108),Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R Z7748 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4305 u26 26) u90 90),Z141,Z141⟩,⟨(R u84 Z1010 84),Z5654,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1971 u118 118),Z7089,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),Z4691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),Z5845,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7337,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5252,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1563,Z6446,Z1563,Z1563⟩,⟨Z2429,(R (R Z7557 u44 44) u108 108),Z2429,Z2429⟩,Z3551⟩,⟨⟨(R u14 Z761 14),(R (R Z5371 u26 26) u90 90),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1791,Z6850,Z1791,Z1791⟩,⟨Z2619,(R Z7780 u116 116),Z2619,Z2619⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z5397 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z6910,Z1830,Z1830⟩,⟨Z2674,(R (R (R Z7828 u44 44) u108 108) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5707,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z7179,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4797 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z6018,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2237 u108 108),Z7405,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3355⟩,⟨⟨(R u14 Z605 14),Z5291,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1692 65),(R Z6622 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,Z7667,Z2453,Z2453⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4259 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z890 u20 20) u26 26),Z5533,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1893,(R (R Z6978 u44 44) u108 108),Z1893,Z1893⟩,Z2842⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5746,Z1119,Z1119⟩,⟨(R u120 Z2064 120),(R Z7251 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z488 u78 78),Z4884,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6174,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2336,(R Z7450 u28 28),Z2336,Z2336⟩,Z3428⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z5335 u26 26) u90 90),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1741,(R Z6738 u28 28),Z1741,Z1741⟩,⟨(R Z2502 u108 108),(R Z7716 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4282 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5609 u96 96),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u54 Z1934 54),(R (R Z7031 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u71 Z331 71),Z4614,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5809,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u91 Z529 91),Z5223,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u125 125),Z6346,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2405,(R (R Z7485 u44 44) u108 108),Z2405,Z2405⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R (R Z5355 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,(R (R Z6814 u44 44) u108 108),Z1761,Z1761⟩,⟨Z2560,(R Z7754 u28 28),Z2560,Z2560⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4309 u26 26) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5661,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R (R Z7114 u44 44) u108 108),Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z363 71),Z4730,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z5868,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u108 108),(R Z7356 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z575,Z5259,Z575,Z575⟩,⟨(R u91 Z1590 91),Z6522,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2433,(R (R Z7584 u44 44) u108 108),Z2433,Z2433⟩,Z3609⟩,⟨⟨(R u14 Z771 14),(R (R Z5375 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1799,Z6857,Z1799,Z1799⟩,⟨Z2633,(R (R Z7787 u44 44) u108 108),Z2633,Z2633⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z5403 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u44 44),(R Z6922 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2758 117),(R (R Z7833 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z285,Z4478,Z285,Z285⟩,⟨Z1088,Z5719,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z7185,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z430 65),(R Z4832 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1376 91),(R Z6062 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2241,(R (R Z7419 u44 44) u108 108),Z2241,Z2241⟩,Z3373⟩,⟨⟨Z638,Z5298,Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z6646 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7676 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4263 u26 26) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5576,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1900 117),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2853 117) 120)⟩,⟨⟨(R u71 Z318 71),Z4562,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),Z5755,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2071,Z7258,Z2071,Z2071⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5194 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6214,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z7462,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3441⟩,⟨⟨Z705,(R (R (R Z5341 u26 26) u90 90) u96 96),Z705,Z705⟩,⟨Z1749,Z6757,Z1749,Z1749⟩,⟨(R Z2506 u108 108),(R (R (R Z7728 u44 44) u108 108) u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5623 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1952,Z7047,Z1952,Z1952⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z335 7),Z4642,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5818,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z7297 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3246⟩,⟨⟨(R u91 Z538 91),(R Z5238 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1499 u125 125),(R (R Z6386 u44 44) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,(R (R Z7518 u44 44) u108 108),Z2412,Z2412⟩,Z3517⟩,⟨⟨(R u71 Z745 71),(R (R Z5361 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,(R (R Z6835 u44 44) u108 108),Z1767,Z1767⟩,⟨(R u54 Z2579 54),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4376,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,Z5674,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),Z4778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5970,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2188 u108 108),Z7367,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3318⟩,⟨⟨Z583,Z5267,Z583,Z583⟩,⟨(R u91 Z1598 91),(R Z6550 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2438,(R (R Z7614 u44 44) u108 108),Z2438,Z2438⟩,Z3614⟩,⟨⟨Z777,(R (R Z5381 u26 26) u90 90),Z777,Z777⟩,⟨Z1813,Z6869,Z1813,Z1813⟩,⟨Z2652,(R (R Z7799 u44 44) u108 108),Z2652,Z2652⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3967,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R (R Z5388 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1818,(R (R Z6874 u44 44) u108 108),Z1818,Z1818⟩,⟨(R Z2660 u116 116),(R (R Z7814 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4430 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z5686,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),(R (R Z7159 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z387,(R (R Z4788 u26 26) u90 90),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5990 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2212 u44 44),(R Z7386 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3325⟩,⟨⟨(R Z594 u108 108),Z5278,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6586 u44 44) u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2444,(R (R Z7629 u44 44) u108 108),Z2444,Z2444⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5417 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6939,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7843 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),Z4493,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1105,Z5732,Z1105,Z1105⟩,⟨Z2052,(R (R Z7211 u44 44) u108 108),Z2052,Z2052⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u14 Z447 14),Z4843,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u91 Z1388 91),(R Z6094 u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7435,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R Z649 u78 78),(R (R Z5328 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1712,(R (R Z6690 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2484,(R Z7691 u28 28),Z2484,Z2484⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4269 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5593 u96 96),Z917,Z917⟩,⟨(R u117 Z1914 117),(R (R Z7012 u44 44) u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z324 71),Z4590,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5788,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z7265,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z517 u27 27),(R (R Z5199 u26 26) u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1475,(R (R Z6278 u44 44) u108 108),Z1475,Z1475⟩,⟨(R u126 Z2386 126),(R Z7472 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z6783 u28 28),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z7743 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5642 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,(R Z7072 u28 28),Z1963,Z1963⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z340 7),Z4674,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5831,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R Z7316 u44 44) u108 108),Z2136,Z2136⟩,(R Z3259 u125 125)⟩,⟨⟨Z551,Z5249,Z551,Z551⟩,⟨Z1556,Z6430,Z1556,Z1556⟩,⟨Z2423,(R (R Z7548 u44 44) u108 108),Z2423,Z2423⟩,Z3546⟩,⟨⟨Z754,(R (R Z5366 u26 26) u90 90),Z754,Z754⟩,⟨Z1787,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1787,Z1787⟩,⟨(R Z2611 u118 118),(R (R Z7772 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z5392 u26 26) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1824,(R Z6891 u28 28),Z1824,Z1824⟩,⟨(R Z2664 u116 116),(R Z7821 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4446 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),Z5696,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4792 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),Z6006,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2233,(R (R (R Z7393 u44 44) u108 108) u116 116),Z2233,Z2233⟩,Z3341⟩,⟨⟨(R Z598 u108 108),Z5285,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1666 1),Z6610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2450,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2450,Z2450⟩,Z3645⟩⟩,⟨⟨⟨Z35,Z4234,Z35,Z35⟩,⟨Z864,Z5527,Z864,Z864⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6955 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4510,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1113,Z5741,Z1113,Z1113⟩,⟨(R u120 Z2059 120),(R (R Z7234 u44 44) u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3071⟩,⟨⟨Z470,Z4857,Z470,Z470⟩,⟨(R u91 Z1392 91),Z6138,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,(R Z7446 u28 28),Z2330,Z2330⟩,Z3424⟩,⟨⟨(R u14 Z654 14),(R (R Z5332 u26 26) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1729,(R Z6710 u116 116),Z1729,Z1729⟩,⟨Z2495,(R (R Z7701 u44 44) u108 108),Z2495,Z2495⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4275 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5606 u96 96),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1928,Z7021,Z1928,Z1928⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z328 71),Z4599,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5796,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z7276 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3228⟩,⟨⟨Z523,(R (R Z5203 u26 26) u90 90),Z523,Z523⟩,⟨Z1484,(R (R Z6334 u44 44) u108 108),Z1484,Z1484⟩,⟨Z2402,(R (R Z7479 u44 44) u108 108),Z2402,Z2402⟩,Z3491⟩,⟨⟨(R u7 Z723 7),(R (R Z5352 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z6791 u116 116),Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z7749 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4306 u26 26) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z5656,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1974 u118 118),(R (R Z7091 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5846,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7339 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5253,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1569,Z6470,Z1569,Z1569⟩,⟨Z2430,(R (R Z7561 u44 44) u108 108),Z2430,Z2430⟩,Z3589⟩,⟨⟨(R u14 Z762 14),(R (R Z5372 u26 26) u90 90),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1793,(R (R Z6852 u44 44) u108 108),Z1793,Z1793⟩,⟨Z2620,Z7782,Z2620,Z2620⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5398 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z6911,Z1831,Z1831⟩,⟨Z2680,(R (R Z7829 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z247,(R Z4466 u96 96),Z247,Z247⟩,⟨Z1079,Z5711,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z7181,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4798 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),(R Z6022 u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2238 u108 108),(R (R Z7407 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3357⟩,⟨⟨(R u14 Z609 14),Z5292,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1694 65),Z6634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R (R Z7669 u44 44) u108 108),Z2454,Z2454⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4260 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5557,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1894 u53 53),Z6985,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2843⟩,⟨⟨(R u7 Z315 7),Z4536,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),Z5752,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2067,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2067,Z2067⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4887,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1430 91),Z6178,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,(R (R Z7451 u28 28) u116 116),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z5338 u26 26) u90 90),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1743,Z6742,Z1743,Z1743⟩,⟨(R Z2503 u108 108),(R (R Z7719 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4283 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5611 u96 96),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1937,(R (R (R Z7032 u44 44) u108 108) u116 116),Z1937,Z1937⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z332 71),Z4618,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u91 Z531 91),(R Z5235 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1496 u125 125),Z6350,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2407,Z7506,Z2407,Z2407⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R Z5356 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z6823,Z1762,Z1762⟩,⟨(R u54 Z2572 54),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3800⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4310 u26 26) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5667,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z7124 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4768 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1212 120),Z5954,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u108 108),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z577,Z5260,Z577,Z577⟩,⟨(R u91 Z1591 91),(R Z6538 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2434,(R Z7594 u28 28),Z2434,Z2434⟩,Z3610⟩,⟨⟨(R u14 Z772 14),(R (R Z5376 u26 26) u90 90),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1802,(R (R Z6859 u44 44) u108 108),Z1802,Z1802⟩,⟨Z2634,(R (R Z7791 u44 44) u108 108),Z2634,Z2634⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z5406 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z6925,Z1845,Z1845⟩,⟨(R u117 Z2761 117),Z7834,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z286,Z4482,Z286,Z286⟩,⟨(R u54 Z1089 54),Z5723,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2024,(R Z7192 u28 28),Z2024,Z2024⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z431 65),(R Z4836 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),Z6070,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,(R Z7421 u116 116),Z2295,Z2295⟩,Z3375⟩,⟨⟨Z641,Z5301,Z641,Z641⟩,⟨(R u65 Z1701 65),Z6650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7678 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4264 u26 26) u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5579,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,(R (R Z6999 u28 28) u116 116),Z1902,Z1902⟩,(R u120 (R u117 Z2854 117) 120)⟩,⟨⟨(R u71 Z319 71),Z4567,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),Z5761,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2072 120),Z7259,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3200 126)⟩,⟨⟨Z493,(R (R (R Z5195 u26 26) u90 90) u96 96),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6218 u44 44) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R (R Z7464 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,Z6758,Z1750,Z1750⟩,⟨Z2507,(R (R Z7729 u44 44) u108 108),Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4287 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z5626 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R (R Z7049 u44 44) u108 108),Z1954,Z1954⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z336 7),Z4646,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5821,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z7300,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3247⟩,⟨⟨Z541,(R Z5241 u96 96),Z541,Z541⟩,⟨(R u126 Z1535 126),(R Z6394 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R Z7525 u28 28),Z2413,Z2413⟩,Z3519⟩,⟨⟨(R u71 Z746 71),(R (R Z5362 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,(R Z6840 u28 28),Z1768,Z1768⟩,⟨(R Z2584 u58 58),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4399,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,Z5675,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z7141 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),Z4782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),Z5974,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2189,(R (R Z7379 u44 44) u108 108),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z584,Z5268,Z584,Z584⟩,⟨(R Z1603 u96 96),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2439,(R (R Z7619 u44 44) u108 108),Z2439,Z2439⟩,Z3615⟩,⟨⟨Z778,(R (R Z5382 u26 26) u90 90),Z778,Z778⟩,⟨Z1814,(R (R Z6870 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2655,Z7802,Z2655,Z2655⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25646 ok25646)
