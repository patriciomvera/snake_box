import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8781532965983954173972) (lf 90117)) (node (lf 11476983971) (lf 1008926169741606919) (lf 1044943978355015748) (lf 11476983971)) (node (lf 1614019) (lf 8486484153190006341676) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 747674506507681800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 136348770959384) (lf 130854232637462) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1116987273641295896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027415749) (lf 1008905281033994292) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011328954544) (lf 999889283538255880) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12013707411) (lf 819754097288069172) (lf 7305676353091263610912) (lf 12013707411)) (node (lf 16174686381) (lf 125352782102552) (lf 16174686381) (lf 16174686381)) (node (lf 1728661) (lf 105561572507706) (lf 1728661) (lf 1728661)) (node (lf 3383707) (lf 720652908340887564) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 123151745236999) (lf 7674728331454972461094) (lf 88521223397517)) (node (lf 12953559221) (lf 8412697168098940895260) (lf 12953559221) (lf 12953559221)) (node (lf 15101321377) (lf 981894675970048072) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 738671705165316116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3449251) (lf 882790193923571734) (lf 1597573)) (node (lf 11611185315) (lf 1080987064931844192) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 8264961099116549947444) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081641) (lf 792714901499052040) (lf 16712081641) (lf 16712081641))) (node (node (lf 385041) (lf 900805696441352220) (lf 127557308121110) (lf 385041)) (node (lf 97318390292645) (lf 981884780365135896) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1080963973643714614) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 936842186350477320) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 1008905281906409524) (lf 7674728328156437577760) (lf 99516339626117)) (node (lf 12148170915) (lf 7084360458003596869660) (lf 12148170915) (lf 12148170915)) (node (lf 2040033) (lf 1117012562409111610) (lf 2040033) (lf 2040033)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 900825483422728203) (lf 891813892698193962) (lf 2214846487)) (node (lf 3959873583) (lf 810742494819418156) (lf 3959873583) (lf 3959873583)) (node (lf 15369789603) (lf 1026930674659786824) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 9060171787) (lf 882795691481792534) (lf 4630618117)) (node (lf 30239724199971) (lf 1080990361923141643) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 7379562419573154644020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574767) (lf 107756703105032) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 1116978478555529244) (lf 7305658335394219212826) (lf 1695879)) (node (lf 3288719403) (lf 105558888153112) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 8486403093894271664182) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 130854232637448) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 864791188308672523) (lf 1044928583044513828) (lf 18143619768329)) (node (lf 103916265447573) (lf 8855256896282189807644) (lf 103916265447573) (lf 103916265447573)) (node (lf 794715) (lf 8043681241621995257920) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 8191102043237306908684) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777241) (lf 1116998268757737483) (lf 882806693846089776) (lf 53328528777241)) (node (lf 141300197695665) (lf 8855256905078282829868) (lf 141300197695665) (lf 141300197695665)) (node (lf 127558718603460) (lf 125352782102614) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195211) (lf 6125057704176870785044) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 105562176487448) (lf 891806189405683734) (lf 1368199)) (node (lf 12416508069) (lf 85765799510040) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 981883680853770292) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713584) (lf 747685501624123400) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 7453376403172240179226) (lf 10805715085)) (node (lf 1450033) (lf 126450683002904) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 8855464076158700388406) (lf 15101206673) (lf 15101206673)) (node (lf 17248952545) (lf 666609712141336588) (lf 17248952545) (lf 17248952545))) (node (node (lf 711654513434574986) (lf 1116992771199516683) (lf 7674611237864660615206) (lf 711654513434574986)) (node (lf 135252279746738) (lf 8265006121918684200988) (lf 135252279746738) (lf 135252279746738)) (node (lf 123710025195727) (lf 8855419045659984740416) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 127555697999884) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 109960223506504) (lf 127556503666756) (lf 123708011454609)) (node (lf 13624713411) (lf 8265006130714777223212) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 8486529217773582450784) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195229) (lf 7305703368091958116372) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 1044943975133790228) (lf 548871)) (node (lf 15235113123) (lf 1035947767908483083) (lf 1044957172494745668) (lf 15235113123)) (node (lf 15369576645) (lf 8412724198492798189612) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803303) (lf 882782497342062600) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887580933094851559428) (lf 774704906874748956) (lf 999906875724562454) (lf 9887580933094851559428)) (node (lf 11611234467) (lf 900818886352863256) (lf 11611234467) (lf 11611234467)) (node (lf 13960298692) (lf 8855473082258443518004) (lf 13960298692) (lf 13960298692)) (node (lf 811059) (lf 101166210138120) (lf 811059) (lf 811059))) (node (node (lf 945853788618653843) (lf 98959939239947) (lf 7305703374689027883040) (lf 945853788618653843)) (node (lf 12953460881) (lf 774704901707366428) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 1026930672914726970) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 101164465176588) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 125351036928011) (lf 8191246172719034187814) (lf 103914386186381)) (node (lf 12685058205) (lf 981870489130188828) (lf 12685058205) (lf 12685058205)) (node (lf 15101206689) (lf 1080973869248593992) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 882786895388655636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3187075) (lf 738678302235164694) (lf 1335435)) (node (lf 125905692565667) (lf 123153758814215) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 9150404814656219037748) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 909808493555515400) (lf 16040878251) (lf 16040878251))) (node (node (lf 647215) (lf 981870486713761803) (lf 6125039693076896153626) (lf 647215)) (node (lf 95119232770189) (lf 100064014286872) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 864791189785149494) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 882802288551657480) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733704834072708) (lf 1080962875676033076) (lf 8191246169420499304480) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 8264952078723155656732) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 1080987063388209210) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1044919785340747788) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 105562445103168) (lf 127555698245674) (lf 253979)) (node (lf 8523276335) (lf 8264952087519248678956) (lf 8523276335) (lf 8523276335)) (node (lf 1859779) (lf 1117002667207360584) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 6051252713483388846100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 765703198936973334) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 126452897923174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 8412580087702768582708) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361578709332299202606) (lf 122052099096584) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 85770362912779) (lf 7453250302382673575962) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1035933474257109016) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 1116992771199778870) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018089) (lf 127556502716424) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261025489527685128) (lf 900819985864507403) (lf 936849888569327652) (lf 1261025489527685128)) (node (lf 846777897163571348) (lf 900805692213379100) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1826911) (lf 8855337980866691924032) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191120057635816423436) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 105562445430848) (lf 999900284157935664) (lf 53330676293657)) (node (lf 1153027620096901296) (lf 900814488306401324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 8412724223781565628506) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 6494001592850987663380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 109960491499544) (lf 101166881308694) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 1008892084880637976) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 1116991671688151092) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 891800691847462920) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 1008900880973791243) (lf 1044946174559731738) (lf 14027071633)) (node (lf 62125695672337) (lf 1026940568519524376) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906933904) (lf 1035927978309894198) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 100064887291958) (lf 7305703377987562766374) (lf 981871590588432522)) (node (lf 106115288719541) (lf 9150449837458353291292) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269373598) (lf 8486511185782886891584) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309867) (lf 7453376395475658784780) (lf 3309867) (lf 3309867))) (node (node (lf 8265006124671624773776) (lf 123154362794070) (lf 999907981276201030) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 900814489246040108) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1080987064327864416) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 8781442893991406600212) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3539313) (lf 1044946174157078548) (lf 286739)) (node (lf 55528894275619) (lf 1117012563415990362) (lf 1044957172628963398) (lf 55528894275619)) (node (lf 125907571875973) (lf 1026915281496997932) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016103) (lf 999876089398525960) (lf 16712016103) (lf 16712016103))) (node (node (lf 11611021453) (lf 819740903148535836) (lf 936857579513495574) (lf 11611021453)) (node (lf 26941055131685) (lf 1026919677798285336) (lf 26941055131685) (lf 26941055131685)) (node (lf 13960249484) (lf 1116991672091082804) (lf 13960249484) (lf 13960249484)) (node (lf 2023635) (lf 936839987327189000) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 864790093830291508) (lf 882806692772347936) (lf 29139004497941)) (node (lf 1466419) (lf 8043555121041219354652) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 109959619084346) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 936825693675896844) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 136347495383047) (lf 1044946175365038118) (lf 103914386137229)) (node (lf 4362559535) (lf 9150593952646429409308) (lf 4362559535) (lf 4362559535)) (node (lf 1859683) (lf 8855419050058031251528) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 999880487445118996) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 882793492458504214) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1035953265466703883) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 98961818337332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973761194) (lf 1071938082556772360) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 7305631313796454940698) (lf 1302673)) (node (lf 103915728511117) (lf 119852807700504) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 8486367065097252634678) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 999895880608120840) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 1116991672963498036) (lf 1044946174962384928) (lf 47830836387863)) (node (lf 169328347856916) (lf 819740897981153308) (lf 169328347856916) (lf 169328347856916)) (node (lf 12765570287405265141786) (lf 1080989262411497530) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 7305631306099873546252) (lf 3293463) (lf 3293463))) (node (node (lf 778271) (lf 1008911876090232843) (lf 7674737340853250474026) (lf 778271)) (node (lf 11732696716321784971294) (lf 9150395803058917769260) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 195719848542244) (lf 119855223881814) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 828750302298767380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 94567060045848) (lf 891803990382395414) (lf 13221666949)) (node (lf 12282290339) (lf 131950456062064) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142154248) (lf 864790092957876276) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194287) (lf 792718200033984520) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 819749693805658123) (lf 7453277323980437848090) (lf 3288473613)) (node (lf 7449468967) (lf 981894675969933336) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 8486484158687564480566) (lf 14027448521) (lf 14027448521)) (node (lf 2105533) (lf 127556636950536) (lf 2105533) (lf 2105533))) (node (node (lf 85231410240267290920763402) (lf 1008906378532012043) (lf 7674728330355460833316) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1026906483658801180) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 1008911876090413120) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7305703363693911605260) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919787536) (lf 109960491614280) (lf 8191237171017337569328) (lf 87046201075363972919787536)) (node (lf 9445602263833815416992) (lf 1026915279751823404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 1008926171754922074) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293521) (lf 7453232284685629177876) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143287027277830) (lf 119856096296984) (lf 936845484885409814) (lf 9740205143287027277830)) (node (lf 15637881009) (lf 1116978477548142616) (lf 15637881009) (lf 15637881009)) (node (lf 14698537163) (lf 8486484157588052852788) (lf 14698537163) (lf 14698537163)) (node (lf 141303419314385) (lf 127554086502408) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 828752502127362080) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 119855223881752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151123) (lf 900825483422728250) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 109955995090951) (lf 882806693175001126) (lf 15944730714125)) (node (lf 136902151184567) (lf 8855337961075482624028) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 8486529200181396406336) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7674755338759085572108) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 125353654517846) (lf 999910180299456586) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 9150485875051465343020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 1117018060370149476) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 999900282278887444) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1044957169273520148) (lf 1106053)) (node (lf 55528894275589) (lf 119855223881739) (lf 8781650092559614853200) (lf 55528894275589)) (node (lf 15369543813) (lf 819754092120686644) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 720657306387382280) (lf 16175145189) (lf 16175145189))) (node (node (lf 11611119757) (lf 85765799510027) (lf 999910174259494934) (lf 11611119757)) (node (lf 1351106279510458404) (lf 98964502642712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 981884780365168694) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 101166478606344) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 981883683873701940) (lf 999900283084193824) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 8855211860285916020764) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 8456421434) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 5903651734897633214476) (lf 3211535) (lf 3211535))) (node (node (lf 846763051944411276) (lf 9060728890) (lf 7305703380186586021930) (lf 846763051944411276)) (node (lf 4362526751) (lf 1026906485403975708) (lf 4362526751) (lf 4362526751)) (node (lf 6913024067) (lf 8855446071655795523656) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 6272586620770541846548) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 999887084514967574) (lf 2483101701)) (node (lf 125906229502117) (lf 1117018059967332363) (lf 125906229502117) (lf 125906229502117)) (node (lf 927851487757353094) (lf 1035926877187293236) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 91262015422472) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1035913685262712860) (lf 6493992588950267789338) (lf 1433739)) (node (lf 846773498580123788) (lf 131948912001048) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 900819986804178998) (lf 16040714439) (lf 16040714439)) (node (lf 136356019617974) (lf 111063023042568) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84023517546408279848181766) (lf 98965375664180) (lf 828753601907441700) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 8043600157037493141532) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 126452293746746) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522841) (lf 1044925282898968588) (lf 3522841) (lf 3522841))) (node (node (lf 122056529404058) (lf 1035933476472012864) (lf 8191264189316566958122) (lf 122056529404058)) (node (lf 106115557171377) (lf 8043600165833586163756) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 1117015860944044118) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 7674566191972782178324) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 100064618266648) (lf 127554489204758) (lf 73735)) (node (lf 15503646887) (lf 136348771008632) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 8486403092794760036404) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080995317645164718) (lf 909811792090447880) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 94567328596012) (lf 936849887898239002) (lf 5435957257)) (node (lf 16040468655) (lf 109959619084312) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 8412724203990356328502) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640414) (lf 127557308121096) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87421711769747) (lf 1035927978913873974) (lf 8191291207615796346916) (lf 87421711769747)) (node (lf 101717107957927) (lf 85770363158556) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 105561572687936) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 891813890684928012) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 1035937874518523976) (lf 8191291214212866113584) (lf 123708011454623)) (node (lf 5570601027) (lf 94566456180780) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 1026940570264436826) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539287) (lf 8781397857995132813332) (lf 3539287) (lf 3539287)))) (node (node (node (lf 352267) (lf 125353654517784) (lf 111063023042582) (lf 352267)) (node (lf 127555698213028) (lf 900814488306286616) (lf 127555698213028) (lf 127555698213028)) (node (lf 1794251) (lf 8412724202890844700724) (lf 1794251) (lf 1794251)) (node (lf 1153054011731804368) (lf 101166075904008) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 7305658338692754096160) (lf 1812127763)) (node (lf 12953460911) (lf 1117015860944044056) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 1026926274868150330) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 2214830093) (lf 9060401210) (lf 999900283486847014) (lf 2214830093)) (node (lf 16711688377) (lf 1026906483659030556) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 9150620994035402981440) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 1044957168736649228) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 131948912230411) (lf 127558248497246) (lf 11208532131)) (node (lf 1459221259681832964) (lf 1026915279752052780) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9076870068535266394278) (lf 76967290437640) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 7453367392674450538516) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 7453376399873705295892) (lf 155653)) (node (lf 12013854883) (lf 1008926169741606923) (lf 1044946177378304068) (lf 12013854883)) (node (lf 15369543875) (lf 8855419034664868462636) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 765688905285599240) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1663115) (lf 9060728856) (lf 891820483057057814) (lf 1663115)) (node (lf 10994520702001000833034) (lf 94566456066072) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027415693) (lf 8855464075059188760628) (lf 14027415693) (lf 14027415693)) (node (lf 974947) (lf 127554354970632) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 819754091852234763) (lf 7453250305681208459296) (lf 14161191059)) (node (lf 106114751766673) (lf 131949851967512) (lf 106114751766673) (lf 106114751766673)) (node (lf 14161584277) (lf 109956934729786) (lf 14161584277) (lf 14161584277)) (node (lf 3178761) (lf 738667307118805004) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 123154362794042) (lf 8191237165519779430438) (lf 103914654638235)) (node (lf 12953559213) (lf 8486484144393913319452) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1008916274136924232) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 747678904554274836) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3473785) (lf 891797393312530454) (lf 1204359)) (node (lf 12148056227) (lf 1117015861950873696) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 8412535051706494795828) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175145161) (lf 101165002031112) (lf 16175145161) (lf 16175145161))) (node (node (lf 647185) (lf 85770967367708) (lf 127558247759894) (lf 647185)) (node (lf 103915728511147) (lf 1008906378532012056) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1116992771199549494) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 999892582073188360) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1026919677798285323) (lf 8191237162221244547104) (lf 10537312389)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 119855223881786) (lf 2040009) (lf 2040009)) (node (lf 3178773) (lf 7453178237092054122508) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 900825487919087680) (lf 909828291207708714) (lf 270367)) (node (lf 8523309111) (lf 7084360466799689891884) (lf 8523309111) (lf 8523309111)) (node (lf 1892579) (lf 1035937873914544200) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 7674539170375017906196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 105562176487435) (lf 891802890870751254) (lf 2483200005)) (node (lf 56628540137507) (lf 1117019160485757030) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 864790090273521716) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 108856348950536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 1116978477548142603) (lf 7453232287984164061210) (lf 1433759)) (node (lf 3288719399) (lf 981890277923356696) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 9150485880549023481910) (lf 62128917192777) (lf 62128917192777)) (node (lf 3080313) (lf 891820483057057800) (lf 3080313) (lf 3080313))) (node (node (lf 18143619751945) (lf 864791193341919286) (lf 828759099465662500) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150404801462079504412) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 8265042170506912530496) (lf 745501) (lf 745501)) (node (lf 3293467) (lf 1044926382410612748) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 1116998270033264704) (lf 891813893100847152) (lf 53330676293661)) (node (lf 141300197695649) (lf 9150404810258172526636) (lf 141300197695649) (lf 141300197695649)) (node (lf 127558718603428) (lf 126452293746774) (lf 127558718603428) (lf 127558718603428)) (node (lf 3244363) (lf 6493992585651732906004) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 109955994812423) (lf 909820588183601174) (lf 1630343)) (node (lf 15637733541) (lf 900805692213133336) (lf 15637733541) (lf 15637733541)) (node (lf 15638012101) (lf 1008905279020646452) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792661942320) (lf 792721498568917000) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456909) (lf 981879286095626284) (lf 7674737332057157451802) (lf 11879456909)) (node (lf 62125695688749) (lf 136347495612440) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 9150611981338590085174) (lf 16174948497) (lf 16174948497)) (node (lf 17248952513) (lf 5682263784414951669772) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043492070650799079562) (lf 1116992772475125814) (lf 8191120071929467584550) (lf 8043492070650799079562)) (node (lf 1107986675685277862) (lf 8412580074508629049372) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025195679) (lf 9150566950839874437184) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 1071957875780075532) (lf 3195179) (lf 3195179))) (node (node (lf 864779649745649808) (lf 109960491941960) (lf 1071964475802632260) (lf 864779649745649808)) (node (lf 14161584323) (lf 8412580083304722071596) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 8855464099248444571744) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 8781541973183208931348) (lf 155659)) (node (lf 8338730055520019054755) (lf 1035947770391609434) (lf 1044946177512521798) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 8486511174787770613804) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 891789696731021320) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 774704907143184412) (lf 127556502716438) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 98961818288152) (lf 11745452195) (lf 11745452195)) (node (lf 114362766885004) (lf 1035926878798266420) (lf 114362766885004) (lf 114362766885004)) (node (lf 679987) (lf 882796790993436680) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 98965375107124) (lf 7674638256163890004000) (lf 1220629)) (node (lf 16174817457) (lf 7084324429206577840156) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 1035937872303685690) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 882782497342144524) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 125353654517818) (lf 1044943976341749798) (lf 88521223348365)) (node (lf 12684992669) (lf 8412724189696705167388) (lf 12684992669) (lf 12684992669)) (node (lf 17248821409) (lf 1117002666804428872) (lf 17248821409) (lf 17248821409)) (node (lf 3359035) (lf 891794094777614356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3219847) (lf 747685501624123414) (lf 1335443)) (node (lf 12148121765) (lf 123154363039840) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 819754096684089396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 936830091722391560) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 6272613645666841002010) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 105557411708952) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 8043645207327418089526) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 891809487940616200) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 1080962875944468532) (lf 1044943975939096608) (lf 30238247673875)) (node (lf 1482805) (lf 8486313007608072929308) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1117015860944044090) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 8781343810401557757964) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 981890280943468608) (lf 7453367404769078444074) (lf 6375596059)) (node (lf 11732417493144888000542) (lf 8412526040109193527340) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1859747) (lf 1008926169741606998) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 792724797103849494) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 126452293746699) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 8486367063997741006900) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 15569436680) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 85771236130844) (lf 7674611231267590848538) (lf 1187857)) (node (lf 385067) (lf 1080969471201902616) (lf 385067) (lf 385067)) (node (lf 12396716465226540187664) (lf 100064014549046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018041) (lf 909835981346619400) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527668744) (lf 100064618528822) (lf 127555698196516) (lf 1261025489527668744)) (node (lf 828761849185206420) (lf 85767678803996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690034775) (lf 9150485886046581620800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 1044928581433901068) (lf 3244321) (lf 3244321))) (node (node (lf 87045020344130017658339344) (lf 109956934729735) (lf 127555698294832) (lf 87045020344130017658339344)) (node (lf 1153027620096901280) (lf 94563771826220) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 61029808365639) (lf 8486511200076538052698) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 828753600833699860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 9060401176) (lf 882802288551657494) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 1026906483658555416) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 98964502921268) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419363537) (lf 909815090625380360) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 8191291202118238208026) (lf 14027202705)) (node (lf 62126769446929) (lf 1035947767908483096) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 105562176487482) (lf 7453277330577507614758) (lf 1286173)) (node (lf 12416639157) (lf 864776898818342940) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 8855446067257749012544) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 8191246158425383026700) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453079184) (lf 123151745466379) (lf 127556637884486) (lf 1008911880453079184)) (node (lf 15235342531) (lf 8043681230626878980140) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 1117015861346893920) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 891813891221798932) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 8781559987581718446100) (lf 548883)) (node (lf 29140078338053) (lf 1117012562409111563) (lf 1071984267951456326) (lf 29140078338053)) (node (lf 1876165) (lf 1035922480751755308) (lf 1876165) (lf 1876165)) (node (lf 15638257865) (lf 127552744161288) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 999907975236206614) (lf 95118293049477)) (node (lf 26941055131661) (lf 1035926877187244056) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 864791188308705334) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 999890383049900040) (lf 2023603) (lf 2023603))) (node (node (lf 29138736029701) (lf 900818890580885556) (lf 891813892027105312) (lf 29138736029701)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 123151745466426) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244301) (lf 999876089398607884) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 136348502523962) (lf 8191291208715307974694) (lf 720662262378037388)) (node (lf 4362559519) (lf 1008892086894460956) (lf 4362559519) (lf 4362559519)) (node (lf 6913040483) (lf 9150566955237920948296) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 127553281114132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3408255) (lf 891800691847462934) (lf 1089541)) (node (lf 15369412773) (lf 1035953267949748324) (lf 15369412773) (lf 15369412773)) (node (lf 113812943986883) (lf 981883680853540916) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973564586) (lf 84664140349448) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433745) (lf 1008892087766876188) (lf 7453205266386399789082) (lf 1433745)) (node (lf 103915460010125) (lf 123151745237016) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 8855301946572114755638) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 127555160375304) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 98964502642695) (lf 1044949473497317408) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 7084369465202851627036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1117018059967332410) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7453205258689818394636) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 1026926274868150283) (lf 1044943976610185258) (lf 10805829787)) (node (lf 1581121) (lf 810742499382820908) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1026943867054456918) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 7231844334202947633172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 909818389160312854) (lf 13221798021)) (node (lf 15503515811) (lf 131949851967499) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142137864) (lf 900818887292551220) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192058031) (lf 101165404733448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 819749699509993516) (lf 8191147086930162090010) (lf 5435957261)) (node (lf 909359) (lf 1008916274136809496) (lf 909359) (lf 909359)) (node (lf 15101206735) (lf 8855419040162426601526) (lf 15101206735) (lf 15101206735)) (node (lf 2097340) (lf 999910174259494920) (lf 2097340) (lf 2097340))) (node (node (lf 85232590831888008332066826) (lf 1008906381418037302) (lf 7453376408669798318116) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 1035913683047759900) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701903) (lf 1026926274868330560) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 7453277316283856453644) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972785569808) (lf 1008916276754251848) (lf 7453376415266868084784) (lf 87046201075363972785569808)) (node (lf 1597507) (lf 1035922479140782124) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 8486529214475047567450) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 7674593213570546450452) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 123154362794008) (lf 127555160375318) (lf 1138699)) (node (lf 101166882275492) (lf 85770362912792) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695947) (lf 8855419039062914973748) (lf 1695947) (lf 1695947)) (node (lf 141303419314353) (lf 747687700647411720) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 7674584212968361459744) (lf 1812111379)) (node (lf 11879702701) (lf 1026943867054456856) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 105558888153146) (lf 6107586627) (lf 6107586627)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 1946378261) (lf 109960223064122) (lf 891813892429758502) (lf 1946378261)) (node (lf 16711622839) (lf 9150485866255372320796) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 8855464081656258527296) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 8191264172823892541452) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 126452897726550) (lf 127556906319946) (lf 2886000675)) (node (lf 1613893) (lf 900814491930394668) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1117019159881777254) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 127555698065428) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1071984264596013076) (lf 1138821)) (node (lf 10773132750418740527108) (lf 119856096591962) (lf 1071984268622544976) (lf 10773132750418740527108)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 738671705165299720) (lf 16712016101) (lf 16712016101))) (node (node (lf 6346382602072256233604) (lf 85771235573788) (lf 127556905418774) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 100059450884120) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1008906378532044854) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 882798990016725000) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 99516339626131) (lf 981883684142137396) (lf 127555698163744) (lf 99516339626131)) (node (lf 3959873587) (lf 774704906270769180) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 1008926169741606970) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244303) (lf 6051225687487578062860) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413179532) (lf 8456192011) (lf 7453277332776530870314) (lf 846764701413179532)) (node (lf 8523358263) (lf 1035913684658733084) (lf 8523358263) (lf 8523358263)) (node (lf 15504023779) (lf 9150593976835685220424) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 6493947549655459119124) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 9059893259) (lf 127554086502422) (lf 4630585349)) (node (lf 125905692565637) (lf 1117018061242564708) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 1080962874132086836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574823) (lf 93461307113480) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 1035913683047514123) (lf 828752501724708890) (lf 1695883)) (node (lf 846771849111306380) (lf 136347495383064) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 8043681236124437119030) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 114361557975048) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 100064618299446) (lf 7305658340891777351716) (lf 84023517546408279781031942)) (node (lf 103915996995749) (lf 8264961085922410414108) (lf 103915996995749) (lf 103915996995749)) (node (lf 122060489244826) (lf 1117024657037197370) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 1035933474257109003) (lf 1044946175633473578) (lf 1318945)) (node (lf 106115557171361) (lf 8264961094718503436332) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425509) (lf 123153758814294) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457353) (lf 8191075026037589147668) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 9060171800) (lf 792726996127137814) (lf 188423)) (node (lf 127005875298467) (lf 774704900767711256) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 8855337974269622157364) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 999883785980035080) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 999900282681540634) (lf 3288604689)) (node (lf 11745452199) (lf 119852807929880) (lf 11745452199) (lf 11745452199)) (node (lf 16174948553) (lf 8855446061760190873654) (lf 16174948553) (lf 16174948553)) (node (lf 17249018097) (lf 127558247759880) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407194837147) (lf 1035927976698888203) (lf 828755801064947750) (lf 120407194837147)) (node (lf 135802102669479) (lf 7379562406379015110684) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 8265123235300205346880) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 909828289194442764) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 1035937874786959432) (lf 891820490707484740) (lf 106113677893777)) (node (lf 6644342851) (lf 7379562415175108132908) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777123) (lf 9150666044325327929434) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 7231889370199221420052) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 126452897726488) (lf 114361557975062) (lf 614411)) (node (lf 127555698294950) (lf 1008900880973791256) (lf 127555698294950) (lf 127555698294950)) (node (lf 13893198019) (lf 8486511179185817124916) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731804336) (lf 882795691481792520) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3422740499) (lf 94566456066055) (lf 7453232291282698944544) (lf 3422740499)) (node (lf 16174686383) (lf 123153758814232) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 1035933474257109050) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 1044916486805815308) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 5771837451) (lf 127555698212902) (lf 1946329101)) (node (lf 1116998273120780468) (lf 1116978477548617756) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457250336) (lf 1035933475868033088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 8781650055176219508748) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 136348502523990) (lf 1071978769453793374) (lf 11476967587)) (node (lf 13490495683) (lf 1080958476085805100) (lf 13490495683) (lf 13490495683)) (node (lf 8781695141208057757862) (lf 693631310173929480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 7674728321559367811092) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 7674737328758622568468) (lf 286725)) (node (lf 15235080355) (lf 1008926172627337306) (lf 8191291225207982391364) (lf 15235080355)) (node (lf 15369543875) (lf 9150566939844758159404) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659657) (lf 792710503452475400) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155085) (lf 8455913483) (lf 909834881834975254) (lf 1155085)) (node (lf 10994520702000933650442) (lf 98959939239960) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13624713357) (lf 9150611980239078457396) (lf 13624713357) (lf 13624713357)) (node (lf 974899) (lf 765703198936973320) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 98959939239943) (lf 8191120068630932701216) (lf 12013756563)) (node (lf 132504104607917) (lf 136347898544152) (lf 132504104607917) (lf 132504104607917)) (node (lf 1613973) (lf 981894675969933370) (lf 1613973) (lf 1613973)) (node (lf 3211529) (lf 747674506507763724) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 123151745237003) (lf 7453376409769309945894) (lf 86322065875085)) (node (lf 12953559197) (lf 8855419025868775440412) (lf 12953559197) (lf 12953559197)) (node (lf 123710025113761) (lf 1026930672914841672) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 792714901499068436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3506553) (lf 909811792090447894) (lf 1335431)) (node (lf 15369281699) (lf 1117015860944044043) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 8486322028001467220020) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016073) (lf 882786895388639240) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 85771235803164) (lf 130857453862934) (lf 385055)) (node (lf 97318390292621) (lf 1026920777309929496) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 100064014319670) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 127554757672968) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 1035926879402246196) (lf 1044942876427452448) (lf 12147990677)) (node (lf 12282388643) (lf 810733700605444124) (lf 12282388643) (lf 12282388643)) (node (lf 16711950537) (lf 1026943867054456890) (lf 16711950537) (lf 16711950537)) (node (lf 3195157) (lf 7674539165976971395084) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 105562176667712) (lf 936849888971980842) (lf 6375612447)) (node (lf 8523309103) (lf 7379508371979579588652) (lf 8523309103) (lf 8523309103)) (node (lf 15504007363) (lf 9150666034429723279432) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 8191048004439824875540) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 909817289648668694) (lf 4630683653)) (node (lf 56628540203047) (lf 1117019159478976523) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 8043645206227906461748) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 111055640641544) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 828755800259641370) (lf 1695903)) (node (lf 401455) (lf 1008911876090232856) (lf 401455) (lf 401455)) (node (lf 62127843385361) (lf 900819989488533558) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130793) (lf 936856480001851400) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261025489527685140) (lf 900819985864507399) (lf 7305703376888051138596) (lf 1261025489527685140)) (node (lf 103915996881045) (lf 819740902544556060) (lf 103915996881045) (lf 103915996881045)) (node (lf 794653) (lf 8412616123096857378880) (lf 794653) (lf 794653)) (node (lf 3391773) (lf 828755799320117260) (lf 3391773) (lf 3391773))) (node (node (lf 35736342700049) (lf 105562176995392) (lf 909828291610361904) (lf 35736342700049)) (node (lf 141300197630113) (lf 819749698637578284) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909249589412) (lf 131949851967574) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260747) (lf 7305649324896429572116) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852209157) (lf 109960223064088) (lf 936842186350477334) (lf 40133852209157)) (node (lf 12416589991) (lf 85767678558232) (lf 12416589991) (lf 12416589991)) (node (lf 15638077641) (lf 1026919677798563892) (lf 15638077641) (lf 15638077641)) (node (lf 202317723467824) (lf 101165807435784) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940557) (lf 1008900880973791239) (lf 1044943975536443418) (lf 14026940557)) (node (lf 62126769446959) (lf 8456421400) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178546321) (lf 1026920779055136822) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248821441) (lf 5903624713299868942348) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590655615114) (lf 100064618856502) (lf 1044928583178731558) (lf 981871590655615114)) (node (lf 135252279746726) (lf 8486367050803601473564) (lf 135252279746726) (lf 135252279746726)) (node (lf 123160269373646) (lf 981890280339488832) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244331) (lf 7453367388276404027404) (lf 3244331) (lf 3244331))) (node (node (lf 1008894837821505680) (lf 119855827861590) (lf 909835988728627270) (lf 1008894837821505680)) (node (lf 15235326147) (lf 8486367059599694495788) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 1026943868799320160) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342687) (lf 7674638249566820237332) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 7674755343157132083220) (lf 286731)) (node (lf 1351717) (lf 1080983764853276683) (lf 8191291226307494019142) (lf 1351717)) (node (lf 15369576645) (lf 8855446056262632734764) (lf 15369576645) (lf 15369576645)) (node (lf 16175145191) (lf 909804095508938760) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731940485) (lf 810733703893778460) (lf 1071964470836232214) (lf 9731940485)) (node (lf 783720904639398026) (lf 981883680853491736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13960298636) (lf 9150666023434607001652) (lf 13960298636) (lf 13960298636)) (node (lf 1666396739890462770) (lf 891803990382395400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29138736029715) (lf 864790093561856052) (lf 8191147090228696973344) (lf 29138736029715)) (node (lf 16174686353) (lf 7379472334386467536924) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 1080973869248479290) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 891789696731103244) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 126450682773515) (lf 8781541983078813581350) (lf 103914654638229)) (node (lf 864795044384964764) (lf 8486511165991677591580) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345375905) (lf 109959619199048) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 909808493555531796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3416479) (lf 792721498568917014) (lf 1597587)) (node (lf 11611185285) (lf 123153758814219) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 864790088797077556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 999880487445102600) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 1008892084880637959) (lf 6493974574551758274586) (lf 1187979)) (node (lf 103915728511141) (lf 109955995090968) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 8265006136212335362102) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 909823886718533640) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830433718291) (lf 1116991672695062580) (lf 7674755349754201849888) (lf 47830433718291)) (node (lf 29140480991253) (lf 8855247889082935050268) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586587) (lf 123153758814266) (lf 6107586587) (lf 6107586587)) (node (lf 3227927) (lf 6272613637970259607564) (lf 3227927) (lf 3227927))) (node (node (lf 253975) (lf 981890277923356683) (lf 7674728333653995716650) (lf 253975)) (node (lf 11732696719620588290078) (lf 8486313016404165951532) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 1876069) (lf 1080983764853276758) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 6272613642368306118676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 9060728843) (lf 101166210138134) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1117024658043895920) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142154308) (lf 8855301945472603127860) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194343) (lf 130849265860616) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 8191120065332397817882) (lf 1140957193)) (node (lf 7449468971) (lf 1116998268757737496) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 8265123229802647207990) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712016057) (lf 936857579513495560) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269787) (lf 981884783653765174) (lf 7305793448880598712356) (lf 1269787)) (node (lf 846776247694688404) (lf 981870486714007580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690034767) (lf 900825487046672448) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 828759097855049740) (lf 3277089) (lf 3277089))) (node (node (lf 87046200935750735069642768) (lf 109960223178824) (lf 7305793455477668479024) (lf 87046200935750735069642768)) (node (lf 1153027620096835744) (lf 981879282807029804) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029808365607) (lf 8855446081551400173658) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 7231871355800711905300) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 9328836632) (lf 891809487940616214) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 1035913683047514136) (lf 15637815461) (lf 15637815461)) (node (lf 1486230763019452426) (lf 8265123228703135580212) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 141303419363505) (lf 936836688792256520) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 936845490254913676) (lf 1026915279751708683) (lf 1044949473094664218) (lf 936845490254913676)) (node (lf 11215908654132681342992) (lf 1080983764853276696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 1080963974583681078) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 105557411708939) (lf 7674638259462424887334) (lf 18143888236565)) (node (lf 136901614297269) (lf 900805693153017884) (lf 136901614297269) (lf 136901614297269)) (node (lf 123160269275294) (lf 9150593972437638709312) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 1044943974596919308) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880453062800) (lf 123154631229526) (lf 1071965575314260038) (lf 1008911880453062800)) (node (lf 14161633475) (lf 8265042159511796252716) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1035953267077333092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 909828289731313684) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 8191291198819703324692) (lf 548899)) (node (lf 55528894341157) (lf 1117012563684425818) (lf 1044949476315889738) (lf 55528894341157)) (node (lf 1613957) (lf 1080958477025542188) (lf 1613957) (lf 1613957)) (node (lf 136905372803301) (lf 81365337014280) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537246853) (lf 85765799510023) (lf 127556636950550) (lf 10537246853)) (node (lf 24741897609229) (lf 1080962874132037656) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 900819985864540214) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 127554489204744) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 900818890849321012) (lf 909828290536620064) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 8412490002516081475612) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 125351037157434) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 127552744243212) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228692) (lf 136347495383051) (lf 1044957170481479718) (lf 846764701413228692)) (node (lf 8523358267) (lf 8486529180390187106332) (lf 8523358267) (lf 8523358267)) (node (lf 6778806339) (lf 981894678385999944) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 1071938082556788756) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3441023) (lf 909815090625380374) (lf 872488965)) (node (lf 15369281669) (lf 1080989264223535204) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 1008905279020417076) (lf 127007083520195) (lf 127007083520195)) (node (lf 15168258218) (lf 87963077885960) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 7674566195271317061658) (lf 1695889)) (node (lf 846773498580123812) (lf 125351036928024) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 9150449851752004452406) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 107764488110088) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 98965107228724) (lf 1044957170078826528) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 7379517370382741323804) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 125352782102586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 7674566187574735667212) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 1026926277485690944) (lf 8781541985277836836906) (lf 14966595743)) (node (lf 4362477601) (lf 819749694074175532) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 1035951066443415638) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7305631310497920057364) (lf 3260743) (lf 3260743)))) (node (node (node (lf 882795696851353733) (lf 98965106622488) (lf 936839987327189014) (lf 882795696851353733)) (node (lf 12282355879) (lf 136348502573176) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 8043681235024925491252) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 882790193923571720) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 94561892663303) (lf 891813891624452122) (lf 2214731785)) (node (lf 11879702699) (lf 1035937872303685656) (lf 11879702699) (lf 11879702699)) (node (lf 16174948559) (lf 9150566945342316298294) (lf 16174948559) (lf 16174948559)) (node (lf 8523800671) (lf 127556905418760) (lf 8523800671) (lf 8523800671))) (node (node (lf 85232590957989897477251082) (lf 1026920779659116598) (lf 7674737337554715590692) (lf 85232590957989897477251082)) (node (lf 3691307031) (lf 1080949679992553500) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701855) (lf 1080969471202082880) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 8191147079233580695564) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 1026930675263766600) (lf 7674737344151785357360) (lf 106113677910173)) (node (lf 4765294659) (lf 1080958476085575724) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 8855464095949909688410) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 8191102047635353419796) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 123154631229464) (lf 107764488110102) (lf 106507)) (node (lf 1044936280432230564) (lf 94561892663320) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698504387) (lf 9150566944242804670516) (lf 14698504387) (lf 14698504387)) (node (lf 132506789224625) (lf 765702099425329160) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 1116987274648551468) (lf 828753601639006240) (lf 3422724115)) (node (lf 106114751783085) (lf 1035951066443415576) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 981890277923356730) (lf 1794259) (lf 1794259)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 109955995090955) (lf 909828290939273254) (lf 18143888187405)) (node (lf 12953526453) (lf 900805695837372444) (lf 12953526453) (lf 12953526453)) (node (lf 6510338081) (lf 9150611986836148224064) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 1044946173620207628) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 126450683002891) (lf 999913478834339920) (lf 3422871587)) (node (lf 55530236715075) (lf 981879282807259180) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805189808295) (lf 1117024657439916144) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 1071957876316946452) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 720660604922314774) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1035951068658057312) (lf 1071984269562069086) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 7379517383576880857140) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241481) (lf 747678904554258440) (lf 15638241481) (lf 15638241481))) (node (node (lf 139275) (lf 864776899422322716) (lf 1071967769371164694) (lf 139275)) (node (lf 1351104630041640972) (lf 864791188308672536) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1026920777309962294) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 891806189405683720) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 1008905279020367879) (lf 1071957877122252832) (lf 10537312403)) (node (lf 3959840803) (lf 6715425576528734748700) (lf 3959840803) (lf 3959840803)) (node (lf 12618104422856248573974) (lf 1026940568519524410) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 9329164346) (lf 8191147095726255112234) (lf 1302559)) (node (lf 8523358255) (lf 9150666010240467468316) (lf 8523358255) (lf 8523358255)) (node (lf 1876195) (lf 1008916276150272072) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 94567060045835) (lf 747687700647411734) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 125352782102535) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1116991671687921716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856897071) (lf 96760244649992) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302663) (lf 1035913685531148316) (lf 7305649328194964455450) (lf 1302663)) (node (lf 846773498580074636) (lf 8456192024) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 122058139484168) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 100059450884107) (lf 828755800930730020) (lf 18143619768341)) (node (lf 103915996995733) (lf 8412535038512355262492) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489179290) (lf 136347898544186) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 7305658327697637818380) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749209) (lf 1080969471201902603) (lf 8781559999676346351658) (lf 35736342749209)) (node (lf 106115557105825) (lf 8412535047308448284716) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1035953265466703958) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 1044923084412551188) (lf 3490121) (lf 3490121)))) (node (node (node (lf 319495) (lf 3892510731) (lf 101166478606358) (lf 319495)) (node (lf 8486322024707295297670) (lf 810733698323546136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 9150485879449511854132) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856716849) (lf 127553683800072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 864785695783780396) (lf 7305793443383040573466) (lf 5436088337)) (node (lf 16040452267) (lf 123151745466392) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 9150593966940080570422) (lf 14027399313) (lf 14027399313)) (node (lf 17249018081) (lf 1071978764487606280) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 1080963975187660854) (lf 7305676356389798494246) (lf 120407060603027)) (node (lf 101167352135846) (lf 864776896133988380) (lf 101167352135846) (lf 101167352135846)) (node (lf 69825364418639) (lf 8412697187890150195264) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 936849886958714892) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 1117002667811340360) (lf 936856486981271620) (lf 123705863938193)) (node (lf 5033746499) (lf 864785692227010604) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 1080983765792981082) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 7453250299084138692628) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155211) (lf 131950455947288) (lf 122058139484182) (lf 1155211)) (node (lf 127555698294948) (lf 1035922479140667416) (lf 127555698294948) (lf 127555698294948)) (node (lf 14698537163) (lf 8855446060660679245876) (lf 14698537163) (lf 14698537163)) (node (lf 1085498367650955440) (lf 891802890870751240) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5570224147) (lf 94566456066059) (lf 7674593220167616217120) (lf 5570224147)) (node (lf 12953460909) (lf 1035953265466703896) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1080969471201902650) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 119852807700491) (lf 1071957877524906022) (lf 10477894764999764770828)) (node (lf 3959775259) (lf 85770363387932) (lf 3959775259) (lf 3959775259)) (node (lf 15101321425) (lf 9150666030031676768320) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 1071984264059142156) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 9060728918) (lf 130857454469230) (lf 12013838499)) (node (lf 13490495683) (lf 94566456410156) (lf 13490495683) (lf 13490495683)) (node (lf 9076843046387410583718) (lf 720652908340805640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 8191237155624174780436) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 8191246162823429537812) (lf 548869)) (node (lf 12013887651) (lf 1026940571136852058) (lf 1044949475913236548) (lf 12013887651)) (node (lf 1646789) (lf 981879285223211052) (lf 1646789) (lf 1646789)) (node (lf 15638257893) (lf 101164465094664) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 9329164312) (lf 936856480001851414) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 864790088797028376) (lf 11745468587) (lf 11745468587)) (node (lf 14027366541) (lf 1026919679543509044) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 792724797103849480) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 98965106671668) (lf 7231916398394055458848) (lf 14161240211)) (node (lf 132503030833297) (lf 6715389547731715719196) (lf 132503030833297) (lf 132503030833297)) (node (lf 14094467220) (lf 1008916274136809530) (lf 14094467220) (lf 14094467220)) (node (lf 3227913) (lf 792710503452557324) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 123154631229498) (lf 7674737338654227218470) (lf 103914386186389)) (node (lf 12685058221) (lf 9150566931048665137180) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 1035937872303800392) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 101165002047508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3539321) (lf 936833390257324054) (lf 1204363)) (node (lf 99517413499043) (lf 1117015862219309152) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151012419) (lf 8855256909476329340980) (lf 56630151012419) (lf 56630151012419)) (node (lf 9150666052579048063176) (lf 891794094777597960) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 647199) (lf 981870486713761799) (lf 6051252716781923729434) (lf 647199)) (node (lf 103915460059301) (lf 1116992771199516696) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7379562420672666271798) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 101166881308680) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925125) (lf 1035926877187244043) (lf 7674737335355692335136) (lf 12147925125)) (node (lf 12282388627) (lf 8043591149838238384156) (lf 12282388627) (lf 12282388627)) (node (lf 16644833480) (lf 1035951066443415610) (lf 16644833480) (lf 16644833480)) (node (lf 3227925) (lf 8191048000041778364428) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 105558888153099) (lf 999900283755282474) (lf 2080595991)) (node (lf 8523309087) (lf 8043591158634331406380) (lf 8523309087) (lf 8523309087)) (node (lf 15504007331) (lf 1080973870188331080) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1044919785877618708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 936838887815544854) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1117019160754192486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584177088541343790) (lf 114354578178056) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1695919) (lf 85770967695388) (lf 7305676349792728727578) (lf 1695919)) (node (lf 7449485359) (lf 1026926274868150296) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 1008906378532274230) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130745) (lf 999906875724562440) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261021641035644936) (lf 900819990092513334) (lf 1044931881579446308) (lf 1261021641035644936)) (node (lf 846777897163571364) (lf 864776894657544220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 191321466421276) (lf 8486403099391829803072) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 53328528744465) (lf 105561572507659) (lf 936849889374634032) (lf 53328528744465)) (node (lf 869298094524989600) (lf 864785690750566444) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 127558718357668) (lf 136347898544214) (lf 127558718357668) (lf 127558718357668)) (node (lf 3293515) (lf 7674584206371291693076) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 109955994812427) (lf 999892582073188374) (lf 40133852274697)) (node (lf 15637815463) (lf 981870486713761816) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249747652) (lf 1080962874132316212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192074449) (lf 882793492458504200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 7674755346455666966554) (lf 11879587985)) (node (lf 62126769446957) (lf 1008926169741606936) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 1157561459784024256) (lf 6051198665889813790732) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 981870491076804746) (lf 100064014286859) (lf 828759099599880230) (lf 981870491076804746)) (node (lf 135252212596902) (lf 8855301932278463594524) (lf 135252212596902) (lf 135252212596902)) (node (lf 1008928926708908190) (lf 8412724209487914467392) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 1044942875085275148) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079196) (lf 119856096297046) (lf 936857586492899398) (lf 1008911880453079196)) (node (lf 13624729795) (lf 9150449846254446313516) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1035951068054077536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 1044931880505704468) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 8191264177221939052564) (lf 548875)) (node (lf 29140078338083) (lf 1080983766665396314) (lf 1044949476047454278) (lf 29140078338083)) (node (lf 13490495621) (lf 1008900882987483180) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 936825693675814920) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537279629) (lf 810733704162213916) (lf 909835981346619414) (lf 10537279629)) (node (lf 1417261) (lf 1008905279020367896) (lf 1417261) (lf 1417261)) (node (lf 13557596300) (lf 1080962875072053300) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 909818389160312840) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465171) (lf 864790088797028363) (lf 1044931881311010848) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 774704903586414620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65427317907527) (lf 1117002666804314170) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 909804095509020684) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 131948912001035) (lf 8191264187117543702566) (lf 103914654638221)) (node (lf 4362559543) (lf 8855446047466539712540) (lf 4362559543) (lf 4362559543)) (node (lf 1153045214564843680) (lf 8265123239698251857992) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 936830091722407956) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3359103) (lf 101165807435798) (lf 1597603)) (node (lf 15369347237) (lf 123154631475296) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 900818886352912436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973761226) (lf 127553281097736) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 828750302701420570) (lf 1187975)) (node (lf 97318390243469) (lf 5771837464) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8412580088802280210486) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 936845484885409800) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 1116991671687872523) (lf 8191264183819008819232) (lf 30238650343447)) (node (lf 169328347856932) (lf 810733703289798684) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1035953265466703930) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 828750301761896460) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1008911878707740736) (lf 7453376411968333201450) (lf 6375596055)) (node (lf 11732696719620319854622) (lf 8855247897879028072492) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 195719848542276) (lf 1117012562409111638) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 6493974571253223391252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 85770966892568) (lf 882796790993436694) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1117024657037197323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477220814650114056) (lf 9150449850652492824628) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194319) (lf 720660604922314760) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 810742500255236140) (lf 7305703371390492999706) (lf 2214731789)) (node (lf 385063) (lf 105561572507672) (lf 385063) (lf 385063)) (node (lf 101553901350691461298454544) (lf 8412697182392592056374) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153058410315186360) (lf 999907975236206600) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 7453367401470543560740) (lf 50031738724379)) (node (lf 846777897163456660) (lf 1008892084880883740) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825498701915) (lf 981890277923536960) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 7231916387398939181068) (lf 3326241) (lf 3326241))) (node (node (lf 87046201075363972919820304) (lf 109956934729739) (lf 7674728336952530599984) (lf 87046201075363972919820304)) (node (lf 1153027619828400288) (lf 1008900880973905964) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 56631493189671) (lf 9150593986731289870426) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7305658332095684329492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 119855827861528) (lf 909823886718533654) (lf 9740205143286557491204)) (node (lf 15637880997) (lf 1080949679992307736) (lf 15637880997) (lf 15637880997)) (node (lf 12175256455500754599946) (lf 8412697181293080428596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507191877809) (lf 999887084514967560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 8781650062872800903194) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1117012562409111576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151171) (lf 1116992771602710582) (lf 5839151171) (lf 5839151171)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 105562444922938) (lf 8191147093527231856678) (lf 18143888236557)) (node (lf 12953526455) (lf 8265042150715703230492) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 1008911878103760960) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457325) (lf 8781541968785162420236) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 125353386082390) (lf 936859785516154954) (lf 2617548835)) (node (lf 15235375299) (lf 8855337969871575646252) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1080989263351119972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 936849887495585812) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 1044949472692011028) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 119855828156506) (lf 1044957173300052048) (lf 55528357404677)) (node (lf 15369543813) (lf 1116987274044571692) (lf 15369543813) (lf 15369543813)) (node (lf 132506789388489) (lf 693635708220506120) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988677) (lf 85770967138332) (lf 936859778536783894) (lf 11610988677)) (node (lf 26941055082509) (lf 1116991671687872536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 100061329965110) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 792726996127137800) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 98965106901044) (lf 936849888300892192) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 8486276978811053899804) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672326) (lf 136347495612474) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 1071933684510277644) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413228684) (lf 136348770959418) (lf 828759099868315690) (lf 846764701413228684)) (node (lf 4362526767) (lf 8855464061865049227292) (lf 4362526767) (lf 4362526767)) (node (lf 6778806307) (lf 8412724213885960978504) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 6051225691885624573972) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 936836688792256534) (lf 1409359877)) (node (lf 99517413499013) (lf 1117018060974129252) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 1026919677798334516) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857051963562) (lf 90162369576968) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 6272631660065350516762) (lf 1302667)) (node (lf 792728653582860428) (lf 126450682773528) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 864791192469504054) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 108863999754248) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 98964502642699) (lf 1071984265401319456) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 819740899860201500) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 1117019159478976570) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 828752500785184780) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 1035933474257108999) (lf 7674755355251759988778) (lf 14966579355)) (node (lf 175926222913568) (lf 7379517379178834346028) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 1080987063388209238) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 7453205263087864905748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 98965375057944) (lf 999890383049900054) (lf 1105927)) (node (lf 15503581351) (lf 136347898544139) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8265042163909842763828) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 891797393312530440) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 94561892663307) (lf 909828290133966874) (lf 3288473609)) (node (lf 11879702695) (lf 1117002666804314136) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 981884782781349942) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735135) (lf 999913472794427400) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929483) (lf 1044943976207532068) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 1116978477548388380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 1116998268757917760) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 1044931879968833548) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 1026930675532202056) (lf 1044943977012838448) (lf 123705863954589)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 9150612001129799385178) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490135) (lf 1044926382947483668) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 125353386082328) (lf 108863999754262) (lf 221195)) (node (lf 127555161342116) (lf 864785690750451736) (lf 127555161342116) (lf 127555161342116)) (node (lf 1663171) (lf 981883683269722164) (lf 1663171) (lf 1663171)) (node (lf 141303419117745) (lf 792723697592205320) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570207763) (lf 1116987273641295883) (lf 7231871362397781671968) (lf 5570207763)) (node (lf 132503030849709) (lf 1080987063388209176) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 1008911876090232890) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 2214830101) (lf 109960491499578) (lf 936849888703545382) (lf 2214830101)) (node (lf 16711622837) (lf 981870486714236956) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1026926276613275712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 8191291194421656813580) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 131950455947350) (lf 127557308973136) (lf 6644097059)) (node (lf 1459205866317692932) (lf 1008900880974135340) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394310) (lf 666609712007053320) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 7305793440084505690132) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 101165404733462) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1035951066443415563) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56629748359235) (lf 8043600170231632674868) (lf 56629748359235) (lf 56629748359235)) (node (lf 136905372803273) (lf 765693303332175880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 253969) (lf 864776894657298443) (lf 999913472794427414) (lf 253969)) (node (lf 1351106279510409228) (lf 900819985864507416) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1035927976698921014) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 909820588183601160) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 1008905279020367883) (lf 7305793446681575456800) (lf 12147925139)) (node (lf 12282405043) (lf 810733698726395932) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 1080983764853276730) (lf 1843401) (lf 1843401)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 900825487650652224) (lf 1044931881982099498) (lf 2214846491)) (node (lf 8523358239) (lf 1116978477951549468) (lf 8523358239) (lf 8523358239)) (node (lf 15369789635) (lf 8855464086054305038408) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 100064618266635) (lf 792723697592205334) (lf 2483134469)) (node (lf 1368103) (lf 125352782102539) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 98964502691892) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826572574799) (lf 12348211208) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433735) (lf 1080949681536499740) (lf 828753601236353050) (lf 1433735)) (node (lf 1433647) (lf 900825483422728216) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 8412616117599299239990) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 15570763784) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 100064886734902) (lf 7453250307880231714852) (lf 13745439023113)) (node (lf 99517816152213) (lf 8486322014807327686684) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410617757850) (lf 900825484362317888) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 7453232280287582666764) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 1116998269764829248) (lf 8191291210914331230250) (lf 35736342732825)) (node (lf 106115288670369) (lf 8486322023603420708908) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474179749) (lf 1080989262411497558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 8781370836397368541204) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 9328607256) (lf 882798990016725014) (lf 581639)) (node (lf 11879637157) (lf 819740897712504856) (lf 11879637157) (lf 11879637157)) (node (lf 15638012103) (lf 900818889976905780) (lf 15638012103) (lf 15638012103)) (node (lf 202317723713616) (lf 738678302235164680) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436219409) (lf 94567060389932) (lf 1044942876024799258) (lf 5436219409)) (node (lf 16040452263) (lf 125351037157400) (lf 16040452263) (lf 16040452263)) (node (lf 16175079633) (lf 1008906380545622070) (lf 16175079633) (lf 16175079633)) (node (lf 17249018049) (lf 130857453862920) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194820755) (lf 1116992772206690358) (lf 7453250308979743342630) (lf 120407194820755)) (node (lf 1107986675685277862) (lf 8043645193033766928412) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 105785658228184424395685918) (lf 8486484164185122619456) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 999900281742016524) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 1117002668079775816) (lf 999906881764573252) (lf 123708011454621)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 1117012562812010586) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178845) (lf 7231916391796985692180) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1269899) (lf 136348502523928) (lf 15570763798) (lf 1269899)) (node (lf 1400875) (lf 1080958476085461016) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 9150593965840568942644) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731607728) (lf 936838887815544840) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10403094675) (lf 94567329153068) (lf 8191102054232423186464) (lf 10403094675)) (node (lf 11879686289) (lf 1117018059967332376) (lf 11879686289) (lf 11879686289)) (node (lf 1728709) (lf 1116998268757737530) (lf 1728709) (lf 1728709)) (node (lf 3514795) (lf 693631310174011404) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 119856096297018) (lf 7305793449980110340134) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 8265123215508996046876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821471) (lf 1116998269160849472) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 720657306387398676) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 8456421387) (lf 8191246189211708604484) (lf 15235063971)) (node (lf 125907571876035) (lf 8265123224305089069100) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266164902) (lf 738667307118723080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162479) (lf 1044942875622146068) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p37002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c36883c6a74f45d49d2c35520f12fd62a88bf48f931e743e453a389b612229d0c8290e754d3e16180d1252e0a4c9a75319802e4c643ae539f81e204f409a539580fe06dc9ca5305a60a0a129cec05d04914e6e06f849901554e662c481e48e3b1c7405552b7819e4ada9cbc0eb095603229cac0eb272712b406447558eaa022a598cb3107362d1a9c8c2f901914e3e17d80c8a71b11249b847298e5220a43918114a71701e4978535b81564d6c38b5389827e01a29c3c6f50e05204640887a90f4e0eda9c2c58909d14e0e0b581e288d70f74235538181561f0438c446b815611ac38c537f80fa020c246537d87ba11ba95dd2bb01554dee16492968f8320ac3e0537980b202ac38b88290e0601b4002935288d720ac3e0846aa6df15c426452bd81564af409b47b380fa123238dc0ab0e2e1c6c41488190e061ecc9b7842aa6ef1f2c264537580c20b5c0645373889613229b5c1a900ee4daa9b8c65d09954dbe003806ca6db0d54952536b81f24da61aa92f0a6cf00d40455365a5f21d929b1c059089210b297fc2c925fd1c8639080aaa6c302ac38b88290e0601b29afc059028204da9aec1510a86055a9adc8290f96132a9acd2f90f9d4d5e28892f0a6ab1c5c0555353a532092299ad33501554d460928506902b20b440a868ca69f021c972d2e50eb94d0e02c9342a69b0df41d5534ba5f21dda9a4c57d0ac94d1e06a807180b201c29a2c5710ac94d0e01c8068a683050406a82c325494cfe02c92aca67b0ed4178533b8aee133a952c05925961f8c3ae82470022001495252cb80b21c2c39892caa5774aec126533999ae4cde1ca8c98a66b1c743ccc8010f311bbe00b80ab0dde1bb2999c7e30ed14cc606384e8a65f07ec15c47b98f3a1ee2996c79b26571f8c3a147558eaa02aa994c71901554c6e98d83b6a64f4bec0e55325a5f21c4a991c0f902694c8628284668f1b20b43c6531f90021d9a98ec76925cb1f8c38a42af80fa038c15792e4a637207c3d146f98df21f4a98cc7e30ded1f6e41687da903f208440f48398e3e02aa3ebc7d70fd620e2971c31506611e7e0f992e3252d1e2e3cf878aa62f12b4259848ca61f08349875315a5060cba989c4df0cfd4c4618a832ea61f0cbc986c7870f52209c915530b8d3e4baa984c59324694ace07092b2a60f12ec2b5528f816202dc947530581561bbc3b1476190521d82981c14100d14c060f985d1049d4bfe05592bb252d4bf640c8758a5f71d2c97cc8190e0d4bde0b681caa5d3017497452f58ae2073a979c14103954bc602d80ab257a04ea977c8310f154bb603a829701154bae94186bea58b1d8c96282eea5d300dc034471190561c423b9c77305dd4b9e91787eca5cb012c04d52d380f201740f992d325c70a04970c75725bf20ac3b152bba5761d6296ec05d25a54ade0cf816f015602243aac71710521c3a37dcb17165608545ca46f981561bec39046eb8eaa1d7437586f90e061edc95b52db8e3602aa95bd2b700d94b6640c87b2a5af1d743f187b6a5ab12cc2b752d383e60922968c3dd0a2210c2967c0e9259b16240f552cb80d2000c09a52c9810e0bb4963c711258b20ac3ba52c381064b0625480c8a5734ae405552bf90321cb295ec72d2577206438d52b98e3a493c09a47798df21de295bc00708594ad620185c0a56701f40c5928ea56320a439452af80b600e406a8141255b01a4948c0ab25221c0a955c8010e814a8695087548f8b069c09a47af90521d5239ec82b0e791bd641487ae8ddf20ac38c400982a61cf43a086ef0dea1c643e280ab001211aa954c74110021f12953c7470399059603f81648e5f1cbc400875aa54b04d403492a38e524a864148702a53f20ac392529d8df21d7294dc1df0b1d4a663ae80ab0df21c7a94bc1f3048d4a5630e85c0a5270bb43b9c0ab0ee64a464148716a51f012404d480d86e61b3a37ec6fd10194a3620985c0a4e708cc92f416980fe05a2937c4d90cf10816939878a8407080c102869a905f0e1493747018e0220ba945c08f09214a2635086bca50f0c54942c6c106624a0e40e877f905a1dfa3eac7d50e031c0440d86c0a5030e24369527f8d5a109428b527d863e0d2293dc10b066149e636d86210d9d49de34f86c08f3f1c043cf478990621e2293ac61f0cf149ce418877c8e6f0c4c19846ff8dfe1cda938c8310fa91e064108780a4df076c0478196a4db1ac4935c1330a3149a617581c5076d499e2098488a4cb11e424448078db2197c4178831100d1f9e40f88210fcd498e0fd82a70519498619f81010251497e1ba925d87020d1a92dc2ef24b31d544148772a4af02c405a856aa4ab0e0c3695253816a03140f2443980c610e2928c7b5249f200439745dd8bba179434d524d8176030401841ff83fa07fc34d524b80c612c421c5249836a159a0f6c0af017a07a20f3c1ed0162079a923c585248b12b4274524381ce0c3a920c4c90f5e20a43e5523f85b219622c6c58d0da5160e2c186d2a47b1b9436945698956018c22a83df087515962b480c50ac948ee0da8585095a15aa91cc38b0da548de1c286d28403080414652358d7e16c4919c81d0fdf20b43f752318d321a441b0522f906220ba916c6a30d8148ae35286c0a45313dc27c8030a44f1b04342832ea44b0b9c332522384020b6c12e522185ce0a6290fc4250899) (ReplayFast.packedGroup 6 0x205e24f92d0902706849cf480f80c64e5a402c1a126bd200e0d093409003125c9b147ff80ea4d9a3fec2c925a501b602c806c80d30164034406f80b201ba035c05900d5054603b8150848f0174123408b80ea022a140c0790501054e03b815282af01dc0ab442d80be10b2043c075010d11b603d846c8857017c215443180be10c2217c05f085d092e02e824a849f0174127424d80ba093209dc05b027504de02d81368273016c09c413580b604d2044c07501110a1603c828488df01ec237428380f20a0a3fdc8210ff51fc641087f08ed720b43b54745905a1d12378c8190de11d4e40c87528e4f206439347eb90524d52374c8290dd11efe41487fe8f5320a43df47a78f521e9a3c3c7a90f0d1dc63d487708e731ea439c47e98fd61fa23eec7eb0fb91ef63f587bc8ff3203c3fe47bb901e1eea3f9c80f0fe51f7e41887de8fcb20c43fc479d8f3a20123f1c79d0fc91f4e3ce87d28f5b1e743d647e18fc6200a3a6c8010e991bde41586f68ddb20ac37647ab90561eaa3a8c82b0ea11a3640b868c8fbf204c34645478fbe151a37bc7e10a8d005e37b80168de71bcc00b46f18de2005a376c6ed002d1ba637480168f3f035402c879ea36f0df40d482cb075546ae02e937a8f8b03e402d87c4a31f0d0c02781288f37067c3cd50fb809e4982837c08124c5414e074924684bb018412e428d81020a32100c081040110ee031843a813701f404d416380fe058a0b0c07f02c1059e03f8166887b018c21e443f80c610fa7a9c3e724953ab603092228f3f4c9c034479b80ee03cc0b681508f2f16a4018476f8dce1b4a3b4c26f23751d8e06b92e90e4b1c14415872502291d763c18759901e1dba3a0c04902524a3c1a1834105691c6606b92e88e2f0f0c36946d581c201f404d81e30daa0e0c15a470783ca156c0f146d581c201f404d81e503c60acc91e456980f206a41be875d02a1156e37292548aaf06a402e83552645109e2c481e6875b01dc98f40ab884e02ac124d16b22be3a3c861905300f20df40d480f926ba035c02c837d00f20b1439f8741103220043838767050a0a0c002828f04924c0c87d424980b24acc9c48fd082ab0554978813b0ab61cc49d583b082ab15642ab9335076102ae213807d00ba0b3c36a93a706aa40948378e4520c601dc0d480d706fa07cc14287650ec61da440c882b0fc61c1c3a987590e321d243ba87950e86092405585c909260554294856921321c5c81a83b5267a0eb4176865b0c7e0a3c148909d208a196402580b30186026c2b5816b25e91cee03b816b031605440798f8c8ad3035c05584932736156c25184a7212e0eb4847909d01ca15a41da9085206a00ec036844321361c7e333938482ab01dc0ab815501de000c079816b1f1a0124094832b06864114148821a8dab0b3c02e86d51cb24344864902501ae01e40f981ad26824a5c95290b30eb204fc40c8fa10eca4acc14782808dab0b3c02e80770f2e06a4167919b20c63a7c9a080d722064a9407091a3027e3f740c5872d0daa1c7c0f385890a0a1222396c1b50b02079236ac6d52671109e213872d22d6457c74790c31e7e0b1403c837d01ae0a4c14187690fc61c549b3472d86aa4eb481244278f3e1cec03b81a9084e45ac8af8e8f20a63cfc162837d00b2035c07c803505260a0c3b287630ed2206441587e30e5a1e5438a932302764d341d88087028215641d9816b21f6463c2a6c58103cd109e0d4807700ba0b3c2a68ead233641bc7a9837d03e603e40668035050a1d943b1881910561bc43ac8719002e093c05583d3084e172424991d30883018c220454d859e017403b854d0f2f0df40f982850eca20643ac92968e2f06d42b7454d859e06a403b852920c63a7c7a3934101ae440c2a681b50b0246f42b3454d806a46e406b932b03520b3c9a0910300ba01dc2a689650b1246dc9cd84990e2e4dac95d88290a22172438191af00da110c225843d07be46aa38fc2cf035201dc1d9871f277246e238fc0f9059e01740d4807726560ebc3cb879b10321f8c396871f0276155c055532b859e156c2ac936a8a9b0b3c995936b0ab6153466f532b8ab2152c66f473ba7621cec3cfd0c321a23c8c864805d059e01d4149879e8e774ec4995807703524ebc0d48077059e1cec8cd906f06fa07cc07c931f82ae1d7698f82848e770b3c0d480770e760ecc3ae80d727524ecc9a092a5220604fc36a93b9a37a4ede2c0932d836a15b28dec05d092612dc25d92bb235e17448de46d5a37214f464c837506f2307c66a92e30f0e1ea44138cd70daa1b023aec1a900ee3a7c722837d269a03e499681568e7706a499c873b0eba4ea49d99341220606d42c081eb276b02d42b6475d9d3e0df4649473b835201dc1da93b301f21d7474f8f472206035c01a858103ce05ac0a9873b10521c3c044475d859e01740d4807706fa1d729d9c2cf00ba01dc8318f0f06fa4a5c14992e105054ec69d890c306aa40929d8c07703524eb49d7d16b22be414c79f82c506fa03e4149815705064c7e98f8740a75b01dc167835520de39148318f0f01ae0df40f9803505260a143b487e30e2a022a995d0d7274e4cac8ba53ab8fc61e6a9d4c2cf00ba06a49a693a9252d4cae167805d035201dc8d1907906fa03e43aed29702ae4cac3ae53a98eb220643cb53398a7a0f3e99c8caa878f)) (q (ReplayFast.packedGroup 6 0x125c07c8355075a04ec8db83b10d5213b428b83b70f4e1f620aac1a9059207cc02e807906fa439c7a3939f01f205041aa83ad02aa44ba7a3c1a903e6017487384930ade3cfe27a853e8e7702ac87480ab26ae403c39d8f471e7e06740da82c903e6017403c837d274e47c494b90789e8f09c484d81f305920df4142876525fa4e6a39dc0ab013a4d5c96b873b01ce403c7a3904503c605ac0f9856901f241e27a3cf47208b06740da82c903e601741be90e7050a1d9497e939b273d3d1e07381e302d6062c16481f30ad203e47878f4704d64112807c2c903e646ea39dc7410e760efc79f81f3033a06d480780f3259b15a42c4816b03cd403e16481f300ba01e47c69305201d4a5e07c92969e7f039c9664741a75241e239dc74103e63cfc3a080e70e7607cc164837d050a1d9c3cc81a907664e941d553a9827e3fb2957c27121351d0616481f300ba4ea41df837d050a4b7c3a08079027e4e34806816b255e079a9d4c3bf01ce1cee16481f300ba0df40d490e7050a1d943b392fd25564e6c39d81b5273f425c24c90988e771cec0f1539b86aa46aa9c6c0f90ad14e2615886d2a6c707cc164837d050a1d9c3cc80f906aa15a40df91b6a60b0df4950c0f906aa4a5e0aa83aca3770df494b936287d70fac1f4869aa27f0e241a350e780f20b2c1be9304813b02ac04e8f75a37609c48d142afa5424e7204ec2af013e4d5c05592d701aa0364066809d2166439c7918f751f4244c6959818b056216341de81e69eeb40941aa80f123561cbc09a409d855e4b5c06680ab013a3d6c1388f74813b027415792d701b203549ab80a101560f140f992b303160a3c15882810eca4afc97e91ab27124e9c2abc3bf0b1a079a1e2d11504e244c204ec2af25ae02749ab43bd878a0ef4369409d814203649c6809d227e03cc01b81f300ba0df4142876525f24afc97e86f100de155c96e83d30886107c2e4908f272f12ac21d513fa27e3e329c6c1f306fa0a143b292bf2713155c84b537d88b610fa96bc0ab1d7209c476a513f86aa44fa157c2af23460abc96b80aaa6f707bc9a192a1048d4b5e13891ba84974b5c125536b863e0d1a9afc45908754a960b781caa2a712643f5514f806a453a157c2af015643a686b827121d10ee61dc86d29ecb00d4225876900d53cfe9bd8f5a8e833c3c3a08f8c855f06a49ab936b059207cc1578f651e7d453e0b780889ecb0b2403c805d0eca4b7c97c92fd265201a403892dd092600ec01a8443084617247b292a51ed10abe0559357055e4daa336c2d9061e19b436942af859207cc03c805d06fa4d7c142816b0eca4b7c15792f925fa4ca49a1806900e24b74249803b0886108c2e4914f254a454a9bdc7411fd94dce2ce85c0a6d739649ab82c903e60df41428765257e155c7225327806a4c9a33bc6770da54d9e066803500d14d962c281e8a6c70ecc1df93a7236d4d7e9ae870300d2000c0028568a6bb0df416593a10ec20544008828482a30df40d48150a6af02ac8ba827123214d5632c93538b4618d29a7c3d50855193e32780c8a69b07349a0c0890e221d2299ec03502de1e7a99dc59d0c694b5e96b842ea673168c2fe5335a5f60732995c4b708713d1e14a8f46a64f1da40345323895610e298fc6710da54c763818718a6070acc36953018a2204ea953c7eb254d4bd6015823ca5d30734393874a8c8f1f8432352d38c6a16742d5823ca5a30f7c22052cb8a82054a964c1ff04794b160f1818f251d4aee97c806ca55f069c99484990b02403a952c3df08754a3e2c586d287b30f642d7526387aa10b28dcc4db0d0146be16092c50501466e02580e10566457e0c7809aa27f46ac39787c4a2074be403850d1a5f201a2864c19f02da00dc3cf5063806e1c9639280689e8f00fc0f88087263a0a02393c72702293a7e07481e49d1f4a8c03443e5a6ca01b21f1c3e507c61a6a1b2c1ab0fd5092603492a30f8902ae055824906ca43448cd81f305960df41a88e8e8e8305c486146d581a200fc14b926286cb02ac124836521921b543a08f468ed31c1438880888eb7117c21f47418506418c1a880d1058606a403b80f91d3e00d43b4805d048e1d6c94e924f0e1620e409d849300da005c221842107a61d021b2c24903e60b0c36a80ab06a20d94791829305021d9497e91aa86cb07cc16183651e7f0df414246d5849202ac1a886d51e7d3f760a087c48dab0924055915f21923a7c36a910306a2200c831476983de1da489f46d58586035c36a4741887246ba36ac0e1035201dc1a8828320c603e4952813f1fba01240c5872d0daa46e40628741005a0c9c1b386b7088246bc2519356a2bf0924055915f251d4a5e14292df0f294a3e0f982c306a246ac3ab92df050a0df472c90b3100640928afc35122bd45ae38b81eaa2bf07cc16191ab0eae4a7496f828505020df41478e59204a4acc06b81ad259604fc7d050c381e615a279fd0d123360b2c1be81f31d1f0a141b2c76506bb4bf4123428386ba1a4c1b24249a186457c8b5837d0596092479f829301a20a0c99987150ffe3a3a0aac1b102a9002603d8008a4c701d4964526180ea4d3a3aac0750ea9492e02e9352a48f017495d522381be4e32375c05f0dd546f60d092ae8ad30b2c2b4483181b24dca416c499267520ae162933c905301ec9be4821859e4daa40cc05f2601) (q (ReplayFast.packedGroup 6 0x8f450382151f5205bc77350a785260a540ba90ad04d6429a7cbc07d00fe3b8c14982951f3609ac7cb4fad903a1dfc9884f2d810601f426f848c92d302044b48f2d02de05c47d64f2d92d201f40408eeb02da3cb285bc1df032d23e608581989103265c44088f9118a053c7ccca151e7f020c03f8f3e91f30e14041807f27f6077c51385412801220603e807f110223141c283751262500c9ff88f91f32020c04090b7042a4cec51d50b780fa020403f8f1b216e0a4c85c540386ea020c00d80810052272499d823ca8033cfc50a53ff870a01f4040807f056e3e661df819691034ffca00816b00fa009c00d808100fe0dd44408129126204447718f97052a3e62a00c16b00fa009c00d808100fe09ac1ba8881025224c40888ee31f360a4c7cc53ff91f201f404090ab11f20e0c03e808104d60ae2855c2fd056d176e2ed869a93930e0c03e808127fd25a603e808100fe3c7485581751f31250e4e48969072a250a4e4c38f074627229ffc2fd057122ce2a188b2a7fb13a424648b38a8222ca9fdc07d00fe065a792c17502da3c924adc38312b54fe62a7897ea7ef1a0c3438516a7eb081c104869aa7e716042b653f180ba07bc374535f87be4d7a9f7c4a107ba174421853ed81f24af29f5c07b093e1faa9f4c2cf03624b6a9f3c0d101b637f29f2c1ef04354f8e07393e1836a03229efc4b9087d0a8616a82a127bb07ec14653db81f2069c02d932925b64bc437692fd0852093a913cf61007a3fca40fc81f244d48ce2db92330d7d4f6633093d78dfa208a3ecc7d908554f5607480e11ded3f6616182c71fb14f4e297846ea7a31da403653cf8e4e1c4a9e6d0d10e254f2e9928086a04b033401a902502d602229e4c0f101f23b8a9e3c10502d14f163768704a78701a438287110ffd4af602d92bca783014c01853bf87ae0f548e953bb858207c41488280a58f4b1c17753af8cba0bc2859c4b7087d292e25893ba948b0c7c1c4834894831e043d14a318132066a50fc5930b6126ee2eb898d8fca1fb24adc2fd07a1249e115834691e31b7c36948bb91e222ec4ad8a450a8a148450f48f192b6291447886d30dbe26ec4c68395149523c64ad8a4500ee01d403c838b071223c4493898d062a0dfc3c8875921660a74520820d042a4ebc51853bd897619629ddc3e708754ee636d86d2a75f185484e53058f0e0cba4fac6970b89256e525895b103a49da4adc7db0f1a1fbc4ad8a31260a01dc03c89f50a0e0fcc4c6837f14131a242d749f5949601dc03d84eb09ea27d450452af8ab214c24add305255e20743c693af12b6287a9d6c3f324c9256e4ad88bb0a864eb29d9c4f50a0d256e4ad898ca75f4c149d753b18c2e17029cdc69f0b3a11e429c939b0c5d4ebe2a093ad941213d49d4c4130a0d4e9e371830b0cf54e961c08233069d4e7e37086d2a73718e49c9c5490db14e361c086d2a7070c7c1a5536387020d229a4c4790a7d4c169a49305141213d423c9362a6cb104c2e253639176151450f9305141214e429f856326af03fc0b05349824a249c08592af103a1dfc971898ca60b042c525807700f6150c45d8125124e4abc40e877f0fb60cc434589f58a6215644fa478f8f1e1e04971495b949601dc03c837f07460c544ad8395124e26ec1b483890dca4b5e0ef83caa59b11e429c52afa4ee292a950c7ab0f994a5e37186d2a4a30fcc2d751f18246141a8ddc5a10b3e00c28a7c479225f13d429c50e98b1e439e0ee81d70191430e092834ca16701d403c8385071626ec478829b85ce0a6a84ec59d0b85426e18a837ea1330bf41e447b780ba1edc96c929d210b4b6c006939ca0f301ec25087eaa08b01f407080c8905f20bc1c280c900fa065a81ac3df08ae10e2812c0e926c93e86216938700d93dd60da80e927253dc602d8511102e494409d4f33a5621c3a791c5a30c5d3b4e16283b510724eac1d54e0d8076111c21687d9a70e01aa3a0c7411cd60334799474181aa033c706473b820a058238ac3b503461e7a2b4c1ad06aa04d22abc16102ca041c29c43c58e22022a055c29103e246ba04ec0ab013a3dd21d6c70300d9055698c939c813b0274055935702aa0eb406a80d9019a0f142b485570e2a44c47ad47158e82155e38a8f230aae3e8409f90248e2b0efc0f987150aae3c3c07c92cc8aaf4acc0c582b10aad1c560f9858903ce05ac9c690c31f1915a67b891ef077e425c09f900d2566062c158928f03cd0eb672c83ad26ae027473593631c890eb675c8e5902aa027c065935701560efc72280f903e60eb42b481b527050eb616481f31da60df41aa8285075a1d943b392bf0f3204ec2ac83b082ab027496b873b02aa42cc0a0902482ab02ac04e935725ae1cec3ec815503721c52407c099032d1c560d482c903e601741be90e7050a4ccc38a90350282426425384a3213a423c16c880f00fa453c787503586fa0b240f9805d00f240d4950912e8fb31cec0d480ab013a4d5c96b8155208a05043ec47978b561e5a822c1f305920df481a80f9075a14a49a4500f8afa3d1e256856c8fb34abc83c415582aa03140d482c903e6017417081b906fa439c2a482850eca4be497e87d90282425c24b908f25ba3d1c2e4803b08820f7c8424f4785924b7403685c9088610fa2f4c5e90bde1a6a3ecc1f305920df414287670f321d9495f912d206a) (ReplayFast.packedGroup 6 0x1824a0d54518d9a5074a285449a89e3adaa23d453129d274ea1186cd00c20a0ca118625017a510c05781eb28461b3403089d3128e43d41aa902ea847508ca23944928aa04cc291894706e65092a2ad44728a95126a2380bd288602bc0f59449018202f42b690389f4300540028fa0a8ab148c4e654498a46274aa23c0bd0c3e03042b69448a8870de4a21861f0a462194a2394518c4a1884a208864a897018ca25844908963fdaa25c0631c4e11147125443a8961b34030828328961b3430f945128861124225806320ee476c09f85051fd5510e2919442a8a3148ca259451128e51544e65451a8961b3430f806328a2130ca2b945512ba18244ac84251d6d51560999454a8af18844fb54558d9a38faa28c94f28a227a2a29c4c312b951460998e3e825704bc09586eea89f112422591daa8975134291944aa89b1ad41b88968a897510c1bc9446a893018ca229210a88f187ca1f9427288b112476d5443928e510c1bc943f20f9510e09989cca88321cc261887c848b4d0c38182450fd538361ea8e0c918b231450f534ba6960bbaa1fc0c1017a15b2a1ec6a7287718ec403461f818202f42b6861ea87350dca1c8e23027a38faa1cce65286f50dc0a081431f0d50de7d8813f205d50d6127872f027544d609f907a8c3f187ca1a91350d961b4a89ac6cd28623b6c8518141226950d6291861f018202bc8fa84e90db61b4ca1894339d7a41f40a09118a86302f405781eb070a0792a17c0bd015e07ac0f2838501824c7c274542d827e05047dd54299c9250a4737542b86f207aaa14c13d1c59487675e907d027e3fc28cad195243348442e8921c8c3f030405f80bd284650a42e4942b0c3e119432c887d0ada220c31d9218a857508c36680c1017a01842b69179284650a405e80c10ada1b3403191f511a647a42e891faa853508c36680c1017a02bc43d86090c1e13a42b691f4a84f018c8f454239106508ca1288590746216aa12c0610505508e44186c721760dcc430839b10b128c61c58a30a84305040a18f9293a7274c43281c9133d507e0a081431f1d507603190771d6e0504889541b90f62194212886a93eb08e44fa8346a833166c2fe48d3818202bc46954178e121ed4224842b000e01aaa0ac62b0c5a17da09cd2a30271504e161924a8dd71bac9ce54118d2a1a64105540f83de5036168939ca577132495d87cea81712e421d54098b4618daa03c6550b4617daa02c2c701a24b6a3e3c46d0c8a1f843e35403834e03e409d540187de1a6a9ffc2c9049d1ff60d6813a8ebf174403d81f324964e743fe875f05d21e74322533d830e4d5a986c50509214c1640e87ef0b5d478e3448332a1770de44b450b988f2123a38bc59b0e2d28265048330a15f11cc24650ab8b0e1242833c323023e0d327ccc11d033510461c5809905710ffe1ff841100613c66041808126a53bfe1708660944f478c760844723d928167449171088e45ca4f6c7f11015279e35989698dbe1b3a462d3050fed229603e80812155224e449809c913701f404082390575224e03e808105fa08ac15b488184560d3a04ec09d1126261c78d889b0a862202157c2af00d9224e2a088819e7e25fa43cd1a91ec20a4c8e5486da4e2146204ec09d0a4202744408f991e36150c462409d910202745138f3f0a82285238bc6050b81053e14b8f44813b1c5c04e80bb016e020403f8f3f0ace436c1be91a6813b020c03f85490a7a053c38b88eb13ce1b7c449808300fe020404e852f016e02b403f89ed114a21e443648eb870a23c20a7c14f0a9223ac4a9c08300fe14f2443c2c90fd5053e443814e929b067c99e48878e2e02ec05b856d110d224e05c802904ba224c47cc6b30d9d221e040807f21b60e8c1be88870266419a475c8eb140a154450d48eb8a96156451748d38cce13a2449c0b90052184412e414f9e3222044b1871711d61b7c78d8893029e3bfc46948eb9e7e2532440c717110223e44b488eb1126254c3728f3f129a053c77fc08300fa006c040807f218a3c7c14a90bb271a4b4a475c88111f225a43528f3f11d6150c50286e50da60e0479f891b010601f424783f308263bfc50348eb91d61a94041807d0da60e04447848f07e6104c45b8eff842a48ca4b4cf1b12a61a9478d838500fa01fc0cc810b024a4a1c49048f98a8a3bfc79f88f90a8222aa47ccf3f00fa01fc1c28199021604942a08969123523ae05d80b90106020437188cfa6aa18ca445c30b0d01220679f88e30a8615044458f1b11d521e60f281c1215d214e40e877f25c51c5e1bc88810e2e21e44e488d31e7e238c4298f1b0a8223aa429c375119e214c18d88f9111542de2d890ad8fe61e0a43cc37910f22202853c38300fa020418282b89f2f0c4c0888330927f01f403f81988e2f0de4440871710f321e449f4f1b870a01f403f90b690f30dd442f890b062621e444d88f982224c34198487992160c4c03e807f070a48ac40e877f11f20cc238bc71710f13c664a98eff9e7e15044a64717870a1c5c9fd487990f20eec38b487986ea0de44408083010221e4449888f267622dc10a930d262125a698692e290f3009c00d837502520a3c041807d010200a403f8969215a3e5c8538eff1e3204f442b933b047a21e410a8f1aa15b0dd40a78f3f1236053c013801b02520a3c041807d010200a4438933b0222)))) (q (q (ReplayFast.packedGroup 6 0xebe031836f1d6d073e80a80631c86018474681f71d6e514c76785811cd2068406e8ed10d9a406c2828ec30d461af440e882310361dfc3fc922f24e24fdca3c851709de018c76880611d1a3adc0e782c304e23aaa0e7c0631c8604cc0968ecf285a03740d081f72922015c0e7943f0e3a1e641d883af25c606fc49a8125118d50fe0318ed1093613042ea8a510c1a29220e7c0631d9e50b406e86d90936073aa16c06300f601dc76585351cad073e0318e43034201847468eb700ae1fac96d8747039e0d0c73e804703de1bc20e7c0631c8606840118019025205ac0e783950662241a80dc057107621fc43588830d4649dc40d922f24e21b6428b82cf06aa126c27892b8a02b514c0fb806300c2405422584470a42406c90691872122160489380d5028206847e8501b80c615f42c4858723d2424c894814110fe21ac35186bd103a206c3bf927128f21b4c1a0833110a94056a2981f7203615f403190150a0a513c8ee501583ee514c80d857f202a1484435887f0d461b4c1a08855250e216a993d1170892444a8e8d11f0892448280dd01b23a2112428291dfa40a162489151d180c6474280dc0632036474628291fea037035480a80610a421414435883b10fe482484491df2306109421086a30a1a1af440d9493292a0b0c80cc27123a140562828063202a11248ff90830b0251da80ad015240a421c2c08141224140562be8589211205048914ffda3ba15f48ef4fcd9f8e44927dfc3410da538b606080af1f99288e7e3912a91cf0e2c47345ff872a260a0fbc5ff03ee018c7138feb1f16524405e80af10e605044f4d4651f6917fe0fb80631c4e17fc802844b01b2512c0318e271f16401c2c08fb5028240247f586cd00c23f3c43f883b00ae104c43588770d461af440e881b0fde49c49fb85170b6613bc278803903de4f149a145ff80c607dc803857d292207dc2ff84bd0886030405784e90c1a28744e98a230d421af4411881b0f7649c422683f30a0e13ac93f89e883ef07dc2248e2d202e40642be943e9f4b3efc80d4e2d83ee111ca4884431c5a1d0422480bd015e01847c78fef1fa621cc0a08fb903d60dbc1aa894e9c5b07dc22384491c5a15f47f786cd0b023ee406a941f00c23f4c7c7886b107621fc212850d0a2a108435e881b29260b3ca4a4e2da02a3e447fe85891f7650b42408e2d1f4a518c27f85389c5b03542438ef90ba705bc99341f79c5a110ca2880611c3a385471185811c3206842be8e2b289638bc24b844501ba1b342e984250a1a14540fb8a37292a525e03a807b1bee12147144a3780c2387416182711c4107de71186cd00c238740f781f72926386c3f6881b0b7e16cc35e8a36a92b0684925549383ee07d43ef45d380c2387470a8057108a27ec167835525b64bc496c801301f603f421885d30b9e1af43ef881aa92315c4a29548f80c63b42a46c02300321b8ca45c6d3271a0e1409452e58886149a854c5051d69404e361887ea00301842828e8a9ff31b0c2298fe98f7a20927efc2c300ae4ca441c94130dda4a742e985cf01f603f412387df0256206c35e887e9fb701dc95b424980c6015c1248f0d20da4984830424981aa05044018249219d3f663e087569fa30b3c9b64fcd8c1a13a27e3c7c728624a5a7dfc66f0cd63f9c36982c31f7e50c47de4fbf80ae50840d092ac9f6f1dfc19a45ff80c640222fdc5ff0d1e17ea7cdc4831de53e561378fc68f8f02f405781ea8eeb09c47f24741818202bc27488d30e8201847e690010ba20b44252865b0eea1f1c7fc477580c23f3433a8fdf01ae4004168865b017e0094241931f1de201d43ba828d1fb60a4c96e92e50ffd1d0633a865b0902121c98f8f9528621d023bac0bd015e015c011828f07160e0c0b081e90eea3ebc7768fe91f3600d416892b68eeb015c06b82c30ee60bbc3ba87110ffe3b940d08ee09f2b02f4057806100ae008c7e48f831fa23ba406b8fd9093a00d47ca828f07160e0c3aa816103d2069c0d090a89f2b02fc0128f8d851a18ca3a0c0570e823e547f48fbf20263bf406b82c30282068403d849d006a4ab23a0c057094a522c3a08fb71f1a3f8c77a8141034201d401a948c8f8f0f743e3548d80d24be4a02548b893a0f7416885d10f8d522683a948782824442a42d1e1088e47aaa41c06300c2015c223803b22e641dc88991c305a203540d080690e061c1438590790e221de48f282f10906070c0448f58a903479ca3fc44723b951f60c8809aa8f74c7c33b827aa16305d49e74f219e4242c40b88f309e4305d40b68f20a8f31a2c3428516a8ef050488f547580c640cca39c13f1f6951c605e80af28c951be34f86d8a8db11e4317546b8a6a15aaa34c0990921519e0f79412911307ac1e18888a8cb50c48b5446b80f611aaa31c0bd004605a2a30c2710cfd517e1a0838506f5517647a892d042a28daa2dc77f065d51662c985ae90a7214c36148898da602f4057802300324e341dd8383070a026c0b0888928af22d470c8df702de385a45ac8b51bfa05c472748b582ea05b46fd48899182223444486c30826207445a87ef28ab08542db5453888651464e98526a88702f405781eb28714f3e9e78088a84701d403d8e07090a3ae2334c2d105863b043348ea693a702f4057861f2886508c36689d3088607aca288449088a3ad428294392882) (ReplayFast.packedGroup 6 0x14240328447027203ec011801913d214440a091250da60d0485489f7025209c446f8385220e0b9c4d249e98946422c8188061209e015c01180190da60d0485481291cea09c40c38f0b20d6408403a82c3256d143e2848449088e04e422189e90a1e3dfc0a08e2d21153dfe05e80af1efe4484742916a9eff030405784e91f9a38b6366852693d3110c0319481290a41d4a1794868a1303ec2218139088e112428488898a2221aa3a0c271239d143e7fd87411ffd142625180c1015e018483a9087209e422c366883b10fe2224274887d0d861624411881b20621bf406a81a528361724435850f0a12524ca0986649113018482784df0cce42342e88e2d10f5090e8a891cf03de090a40bc1410fc7162488842438486107ca09477585861744424924a8273141409c45d3834a06bc71a413981f627a425193c30a9202fc05e80af00c2015c3f18775111206bc28881391c5e405c7eb8481090e137c2c490111df63ef403d81410ba64a647d38fe707720c3c5188556827303ec4f493c30fc61dd4444851107e61b3409c84530f76208c122c6c313f504e69e186cd01f627a43f18775111214440d784a300c209c409c8245090e12147e98fe5201a01ec1ee8242848b018402b8ef71dd23bb424085891dea3b9403d8141253104e62518889035e09c4288806100ae01d40668f7f090216241378f831f923ebc7e1881702824d0c12281389f07033401a807500c2015c7c18141253201a47e083c58e0a0a5c1e24f8380c2015c7d58e551f51205e02b8faf1fc63f0c0a08817270e4d0a7bfcf951fc922267c784870b123e4c7708f7f034a22241388f849113385406680351f2601847c180571caa09bc7c047758fc627a422183f301f61dd42888e151f1e1d047c947758fc603ec4f484a32786110c1f9806111123e9436687411f1e3f4c0d787751dee121480683dd04e23f9403d82438586035c02b929925b6019496c8fdf0862004412192f08eeb110c1f987411f2a1dd21dcc3c107713e56066803500c23f4c02b8e551f293e9644484a3018202bc03090171fae3e4c240848709d2404477d807b07ba00d40668fc527de3e927e2c7b11c631f042364889894638ac70a94970902121c0d78e291bee38bc06080af09d2018470e805711a619d47188e2127de4b64a0247e38826222237cc6f90999157e0308e1d03de28dc70a81af00ae1c843f1855f2496196c06080bf0b9218ec32c8e30911327a422493c31c5e28dc36680fb1c2a14440d780611c3a128c22188891f8a196c26286270b9209bc3db8e1b086207bc007924a9f8b38bc51b86cd1c2a06bc02b8fc51c32037426687cb27d61fac7148075090a37da7e2c1bb10d627ec0a58739104e1b0a444d3c313d2112471786cd07e603ec05e80af0ae215dc4448e1893d34f0c07d80bd015e018c9fb8505200a3f142b8857713d13f160318e2720123f843668f8b035e126406c80611f9e110c02b946525b61c8497e87d32916133432d86270b9209bc9ce81ef1f89522e2df8fc503de51f61aa8246a8ef07bc1234fe180c2018c7e782c304e23f82a32c06300ea01ec77984852005514631d85d4a7ef03ec9fb850500c616247da80631c4e3e2c0a080d5035e15c42a480bd0902121c77980350ba63e7c2ab816b2699174e0a085d2a7ef110c07d8549018202bc27484810a0a13fc29c93f6a87f152c4fe53f780c63e2c7138fc71f6a050443788730a9e220a9e1d3c3088603ec03185051fd63e1c2888ff327ee3ec4a16c589285d4fde7c38e23028221aa9e1c0630a0a4bae7118feb08923fba2e9c0d50ba54a6606b82c30fd64af4381800300d142a60118019070e0e2c094501b8ba2503a80ac215066a400685685b69f7f035c031806122763cf401c829727853b160d6936c9d2f0b0c0d0805706aa0ed4123884325313a160118019068206340944e5782c2395a72ac2c303de0a5c72a4e75815e0064a3e4e558eaa022c211871325fa4e72708c06105860b0474241f7817e0094147828d03ee37fc1488e029c1f1a942e6d2eb0e6d07de14982971ce9073e4fb89a505ce237a07ec2951d2d03eea2981f7202a03ec2be85871d7a3b6c07e82711d6103f6011801929161b340308e93017e015c0118019004a141476386d3068204a41bd816b071606441a88e11051a01049308ea281f740540fb80fb01fa3b5c22285051d8d03f60fb9453202a03ec2c0857f01fa111480090a9092e073c00080050a0a015c01180191d92390473386d30d9a068406e8341118e04a4164945f25b60d441ae41cf8b9a1b4c36681cf118f02fc0118019004a0d04094850507160a3474d45cd8a0a3b220e7c5cd04e2073a2e6c49701be0ebe7df81f3059201e40118019025214143698e41030e517c72a835127b5073e2828ea881fb514c2bf81f7202a02fc0308057004600640128e911d763b6436685051d8a1b4c1a0812902d60e2ca2f8191051a0d447078ea1008209c49308eae81f740540318ecd01f640540318ecf018202f42b740fba02a018c75b8ed10d9a514c76785811cd2037472181a100c23a3402b942d039e27ec4fe869f24ee207440d922f0db20b3c1aa849b25e24b6c00880fb01fa4bf440a85cd049d073e80a80631c8601847468eb728a63b3c2c08e690342037476886cd203604cc0e7895f075e26fc13883b51d55)) (q (ReplayFast.packedGroup 6 0x1847468eb700ae0fcc02288170d7a09c440d8eab29260b0c06f92db25721bc41a983db0fbd386e07e852100c639a443f86a301f604e40bb80fb008a018c3af8ecd01ba390c0d080fd0ae203c49744e1580c6390c0d080f100c23a3470a81cd0e96386695f85689c2b02f4031802302d628760b68e5690df05d49a6475fa91e018c07e85890ebe39a2424c03d019e42c23afc0fb00c6390c09e84bd1d6e1b34287845081fb03ec03180fd1d6d157e20985c104871a5428341398d7a3fa422740fd80c6390c22180bd015e149c4e980fd1d9a04e4a158e68827304f42bb887281fb018c29389d30a92390c08580c1015e13a47e38e69027a21cc2a5886f09ea14e4240850681f7110c07d8139048603f470c875f0abe38b4a47455f888638b476484431c5a128c06080af09d2018402b802300320f547178e4b0a223f1c0d78e711d2a2124337866b1d660b0c36983410abe04a4709818700ea010495b8e5c9093018c03085fb1dbe015c16885d1143a21ec424843125b2071c96d475f818203f405784431c3213a4121813901f6018c03080571c463adc7448e3f1d6a128c75f81af0a220f5446986750cd2289c75385d108621ee470a8e0709064c7c75c8e750ebe0aac74c4e19848604e40318e191d6e3ad42228eba9c3304e4121881701fa3dfa70bc063146f399c73684451cd1205e0318ed104933b242228ed8825701d402b82c301a207dc94940fd848604e407d8063049203f451b812b1cd23a14713412b825638947428e668257205c2c48e71025609c4731412b902e162471a85111c3239c42e9858709460b0c369826f0abe07dc9f3812a902f111440b8e851cd9385603a82c301a21c8251bc0fd048604e40318eb71d6a399422285891d7503f61248243027203ec03181a501fa388c75b8eb509463afc22283d51d760ebc51b8e070abe288a51bc05700ea033c1678720875f018c75b8e3f0a22128c06080bf0f7210c42e485d1075e3b0207ec249048604e407d80bf00c6015c01280fd1d86389c76886cd146e382c0208e15068242a47c5827102d6517c755828d06a2498474e4e15946e38265118490946f018c72181bb0a92157c511858f1d9a1b9424c80dd04de09c473e8eab03de3a5a511c5870da5157e8548e7481fb03ec09c8243049203f4369858713de14442af49ef9c82231e2228e468abf04e412180fb049203f43698587102e1b8437284a30abe124240bd44b1c55157e4d280bf015e21ac0df81c5114651a40c2830f039e208472843af8cce196207ec0bf00ae009407e8e411c2a392c1a08f8b0d9a09bc854816b0322517c71b8271051a37e41a880471c7a498471d40fd8a2202fc01280fd075e09bc7178e1304d642a4759828d11be0a4c75243af856639d41378e2e81fb14442a481bb0da2163c25181a50ae20ebc07e82710906205c2af834103223e2a2afc1a500ae386c51b8e211c52036c03d855f0ee5205e05f8025051e39d470d8e21051a0a4470f43af9c5e3a0c2e383412152237c48b821513dd03f636683af04e202fc0128e211cee381485488df051a03f21d7c6d101b60b0c0fb812b1c4a382473d88c7007e0eba095c0bd00ae008c1ea88df07160e1c7c581611c3637dc70b81ef008e01d49ed812b27d90926121813901f6018c0308e8d1d1238e470e8e8b0a2211147488e950b0e1b4c854826f1cea09c446f81f71d0d090e221806300c2090c40b844b049245cc7e79051230e462c71685890b0e43e40a086d300c2018c854826f1cea09c4428913b1e7a0a5c8b44249902e00ec12180fb017a018c7c78a230ae216242c38f3101aa06941248feb20ee1b4c7c48f8b070e4cf473a8f8521aa05bc7ac4f8b804600640944f8980c641dc06a8f88849303542c3857100c6008c00c824920124254369834102523e260b58f84849303542c3806304923e2c7f08f8884931b3405f8023003200943698341215204a473a827102d6061ca2f828d06a20922798c0bf00c6015c0118019004a3ed4889912b0d9a1b4c1a090a9025239d4138816b28be3cc4884828d06a249848804a239f1e090c22180c1015e018c2748f951f3638b45114f9b848604e42218063290a50bc8894f9581823e3c057844309d2196c40b803b048604e407d806300ae06ec06a81a51f2a5214a0e88d30cea01a48f694830e06129c16888470fd53e560d280d500c6015c7ca8f8b201205047f088d32016129c034870327d61fac80180751f353e562a48063004600647169095028221cc29386cb0a021b4c43583410a9604a44378f93830e14ea7c7c8170896090c07d844300c6479c8029091241e06bc366827123aa3e3c293480386aa200a7c7c2c301ae018c8488e85224e3e260a0936c9f0b05047c1d33500d1205e121813901f6018c8ed8ff7102e3e0c7c2911f1d0b3a149474f8580c6476c90090830a9206ec0a0858f0dca09c443083b523993e0e03192011eff1b34972481780c604e412191db0886205c7168063240127a62cd85c0902f04e412180632106162488f8141097a476c900844d0d9a143e3dd887f0a13208c36142438272018c22384490a12143c1219481102e41d2121c50900ce112422380fb094604e403089e9210e460490381af0a221b34422826f04e2090a4f4c50f0a12111c09c858913d23e240a08fb293d3143c2c3858909be) (q (ReplayFast.packedGroup 6 0x1c443bc81af05e247a41d99024843f14ac0a941a98886388407d80fd07720efc0318e1f1c521b34137821f027e019c848906d20861b547868e2b0352060407990228dab018c030813f20a200dc057805700ea0a5c2cc816b02221cb49f290930ea612649f44599852e07bc16186d507320ecc389875325fa4f94123832b06a20dea0d4c06300c2414416184431c3e424402b8e2b0302166481192ab00ee06a438e8495090a423a715c0bd015e00640f181e50ab6026a2ccc06300c2414416180bf00ae00940b58181204601dc0d4815120c21214146908f051e125494983b31c350e6614b8086843f03f407d83b9077e110c0318e211c3e38a436680371c560364034870325620e6410f8e5720d90e6622180631c3e38a413783bf006e01848b4806300c2414406c883b00ae01a438182c5035a1fac24a8fbf090a461210fc0d910fe00dc16187190e061c1438592b10f5e1d443bc826f1ca21a9435e88230ff2399c3d782c303de4e7441d806300ae0d541cc85d50b32164c9f8821d043e03cc14b810f20463c340c0884e87334ebc24d83990fd5399e03190431caf03c42b44e5180c64dec1239043002215a2715c0fb01fa0ee422180631c42387c71486cd10fe0fcc1df8061230e475422682c301ae1eec411826f0d7a4554352937a9c530efc714813f1c52018c030918b241e475c16180d91d8938a603190949c430ee407e80630886388470f8e1c9c43110c366852707723884713c58b0da60eec70d84909c4b0b9c1db4e218886387e06080af0b123f1c2744e1da402112c90743bf84e238741df80bf017a02bc01287c703c6162c369838b051a09ac031909522ae46cc7b6813f052a214270ec3bf1c3702f405792c50f8d221e0c786d28773018c1dc9113110e442403182712255221e07d80fd0772018c81980f1021651d403090f90ec71c6438192b10ad10ee61dc8e1b110e068c07e80fb028600dc03180611c3a461c84891d501e21d8a70ec0fd01f6050c06a8037108a3e0a443ce1b01fa035407d803700c638744228e1f110e41da70fce1d108a03f470d80fb01aa00dc4438e1e908b15c44224e1f80c609c484a479f83421e7a70ece1b077203f407d8063212203c40a180d520c5386e1dc80fb017a018c011816b02da386c0b090e29c37008c0b580bd01f603f4225816102da050c06a806300c2015c79090c121aa408c86e90e503421214870827100f612548678a1d8e320b0c948488783423e123eac6a30faa145a33bc845115d0f6e05e8023031205821dcc1a301fa03ec22180c1015e0f6c27483b9110e2874031931f0cee050c01b8f6d23ae38562898e0ba64a1c6250ec0c1015e110c274848300c61b4c98f86770cd6484c168814301aa018c02b920b23ae41e498e4887818202bc22184e900c6018498f918a8773110c06080af07b613a407e80fb0772221c33a865b0286035401b806300d21c1438587110ef2144c4158f50910f0ee407e80fb0286035401b80631eda142e9e6851287730304057844307b613a407e80fb0286035401b8063017e0064012848709060ee403487030e0a1c2494f874d0396142c159809b07120a3411e8619110e420c0788114910f00dc031806100ae462c84a920b236603c4443450b81aa018c05f8057004a142c180866f0cea0a3450e8e0b242641e49054e0b85a20b248da450b806e0ed403191d300f6142a50ec06300c241448c2915d2276463403d82cd094246f2285c06300c245a483691cd228a03c49df93f087b703f407d814301aa00dc1ed84bfa1a21d2a1edc57101fa03ec0a180d5017a018c01181cd02d60f6c0b08f2087b7121c2418a23077302bc0b58019013605b40a180d5006e02f4031806100ae008c15582b302c2438485e90c721ba430481183d7268603c440b870481fb018c07d80bf015e3adc07e83db1cd212fc2858ecd143a033c06d8e0b1d56288c1dc82b109be0c3a50ec57100c6390c09e8e148a1715c40318e43027a037470a44bf80c6390c07d8eb701fa0f6c73481a101e204f409b92bf0e961cc43bc872b0886142c76680dd108a07340b58175097e382a422c57728a512fe06e80631c860684078813d026e1cc43bc924f00c23a3405780570032026c25f8e9d108a0a9426184c11d56211c161871c897f03740318e43034203c409e8137257e1d2c0308e8d017a008c03c82c9257a12fc50e81cc8a17018c73480c1015e13a432d850b1c3600f40228e0b090e3b0a70dc71100c6390c07880611d1a015c2898e0b090e3b0c24188451d963a74443c3d7102d2116057801901360a3c03080631d1a0a9475582c301b60bba289c1750a251d7e05780190552026a285c71100c6390c73480f100c23a3408580bf00ae00940b58a310ebe382c24384831d863b2c02283d70a16205e03c81f30dd91d7e01e8513819e02221edd47100c6390c07885890b023b34767884507b63aac1388ed087b7018c72181af0932018474682c301be4da209cc0bd0046060c0b040fd80c61d7c76680fd01f6390c75b8139026604f40988e690b161604767849907b61b4a285c28d1d390f6e03080631d1a02fc05e80af00ae00941dd81e3031e0e2c705828d00ea034c97f8e9c86a7221c387413980c61d7c76680fd1c86386c2c08ecf035e144c28584990a4221fc41d813900c63b3407d8e4301e2) (ReplayFast.packedGroup 6 0x4bc1ae41cf8da21b942bf86e104e239bc13782bd1cc614440e74817817a02bc2c585810da60eec0f1816b03064a04044837b0e260d4495f9403027606bc72d47e384e23a1a210c1a101e2015c21083b503a11efe06e81a101e2015c210876382ee07323afc0dd0342125c1aa92b882ab07bc0aa47298afa1c2e29485668dab14d4a3146738a6a058a334c26f1cbd19160d080db2579187e03b807500f202fc05e8023004a187c6fd8e03051a0e2c0b0461f80ee01ec1ed84831cb110863a58747257e1fac21081368773144476d43af84e239c21a9c0f10ec509060d080f104824afc3a581cd02ea3d9c1388f4e85e303542438e8f04830efc80c920883db068406a80f10e320b0c38192f925621ebc402842508424212052c447089200dc078806300c2015c8e890fd226607b479a8075019a09bc87981ef014a4d0c20e93c483db07b413790f283db018487e803700ae07bc2428271225a442c03d83dd278a1c62052c1ef00ea03349a1870325621ebc9f88137083e02949ce41e98af60efc2a287288353042c45a8193109d04e6348812b8d320d9a08bc0fb0216045ca1c80fd088604ac71f84491c3e44d2095c0fb022e04fc09580fb0216045ca1c80fd08863ad475f8445285a3aea095c1e9022e03ec09f810b287203f422180bd015e387c75d84970256510c0f1858b0b023af40d794230da605ac0308e89017e015c012818f0716381c14680d301120d4c74c412b822e03ec09f8443021650e470f8ebb02720ecc08b80fb027e110c08594391c3e3aec0d480fd092e0184744858103be3af471581af1c0e0ef40958ea68273045c07d810b027250e20d4c11701f604fc0d48e0700ea07a40308e89021650e407e80bd015e015c24b80d303da510c0f1858102d63af404481af0e1e0b3c3f541ed822e03ec09f8ebf0b7e045c07d810b287207b409cd431252e04e20f6c019004a162c2ad938d047904e6030811701f604fc09c8e888353018408b80fb027e3a240859439017a02bc0d441e980c2045c07d813f1d12042ca1c80bd015e00f402280431c0e3ad473c81a9a336121c3698ebb0b1607ac371813985060d54a234117822e38fc07e88890272045c75e858128a504e608b81391d7603f424b80fb1c7e03c40308e891cca20ec06e8e191c7e06840308e8900ae0b3c96d4139822e018474480fd02723afc75a83d503521ccc92787b903d2399441d81ed0afa0ebc75e41ed9c7e068407e8ebf00c23a2422180c1015e018c02b84e911a619a433a8a271d4e129406d871c83d303f475a83d51d7e38fc0308e890886030405e80630b12234c51384a50ba207b421841a9822e01847448e3f1cae03ea09cc0fb022e38fc0308e8901fa110c06080af00ae121c70384811d7212741ee81a909d207a47328e310e5609040d38e53027251ea120c11700ae03ec0308e891c7e121c70380fd09023ae424e83dd03d2399407880c1017a04dc0f6c51127e63af20f4c03d00ea03c40d08513019e1c4c38792bf0de21fac12081348353045c71f80fd10d614442be8ebc822f03f40318449022e03340d4948523ee121c7b041a9822e035c06680fd0892111c0d491c72382121c7a641a9822e035406680fd088e110c06080af035219d427481e9090e1f8a0f4c5891e5d06a608b80d5019a03f422480af00c600647ae9327035219cc36982b122bd06a603180fd0892045c0668f5d01aa4c9c05f80af077a0c3c04c82b1251e07b208bc0fb006e01a407e844900c61c0c3d48117290a47dc24091f3093a0f7423641178e0a07a408b81a901f603f42248711006e02f401184851eba02240b5817102c243620d4c0fb01fa112483d80f100c245dc382929f0e0600dc02b91ef00f60f749f888172292469408a816b0ebe123208bc1e905e21c0c3df80fd088603040578061022e41342c484e911a6196c33a9081035241a208bc4430e0a4a7c06080af0b1213a433a931f01f603c401b8061003200942098115022e05ac19581ed070608f413942f1877203ec41d870325621c1407e8449006e018402b911720f645dc40981a101e204dc20e842105e21bb21dcc0fb08861c1438880fd089200dc32284870daa0ee42a4861f0a4d1b5681785131e111916384874d01f615c42c3857d0da60ee4817907d034a07340ba816d1e120f6c80f43b981f620ec38192b101fa03c41dc9119077f06bc2888136877303ec078870325621c1401b80fd00c2015c40288130342107428884210dda45e4178c2410fd507a638192b101fa112422380fb23ba41d407881e90b123ff48888511100907a607e844700c245c422491dd0e061efc22180c1015e018c27488d30cb619d451391c1035312942e882c70c8903f607d8443018202f4057806300c203f401b83b9035245cc83b813f077e513ca4291e70b1213a4469865b0cea47b48e182c701ae1c64382870b0e221de417883b303d205ac98f8089031e3d621dfc063035247ac0d480fd01f6018c83b813f01e2110c01b83b9077e479c06c86d50b0220fa36ac0fd0352018c22180fb006e0ee483b813f077e479c06c80f10daa20fe8f481af0932018c83b806122e6015c14182cf06aa20fc95c46d58a92514a1dfc06320ee030405e80af00ae162424384e911a63d64240865b0cea47b403a80cd23ca01a48e182c709421c0c382870b0fd6))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c38c8077252109260308057090e120478a8f051e263c3c13884a300f6287478342458286035401b857102ea3e0a067c1550afa162405280fd01f638d472485d31446091430f80cf1bf10916251848707b639042418e3307aa3914079816d0a5e11bc9548152819f02940aa80fd022e16242be8e490ba6128c71a80fb007a033c0ba8e4b03db018471c805704e238f416193290e220e641378e3682ab02940aa8e47022e03f472586cd01f609c471e80df00c238e41618497017a02bc011826f1c6e07bc12286d3004a07b42ad838b070e078c0b0837b1c6a38cc1a8816d033e491c21288a283db02940aa80fd025e391c08b8e4b0d9a03ec1388e3d00c238e41378e3703de091436980250086037c161849700ae07dc6fc829711ea21440f688de843b1c4c3a9821c83ef0094057805700320f6c04d8e33090a063c0798e451c6a0f740cf86ee804b02fc012807900ea38ec0fb8df8848b037c24b80611c72162c37086e50afe38d472485d3048a1724a0983b5108509160308e39018202fc32c87751c9907b61618425083a1a8ca09939d0d7a1d5c40d88250dda49c437f80f70292069428c415581fa029408b80fb021600dc22490a10d9a055481b941f01aa029407e84492142045c43f81ed048309c483841ed9076029407e844900c2415485080fb006e045c02b82c30e321c0c13787af208e07bc9bd939d0d4a107c2e786bd0dd2207407b80f510290556366826f0b16411c138907101ae018482a80bd015e1b4c1dd81e31c3605ac2cc8f10825f27bc2238449210d029607e8063014a04bc2238449048205540f691d10b0209248ef41ed822e03f4097844708920294120920700c2460407d813f00ae07b43a0415581fa04bc07d813f08860552120c4431c3e03ec097813f01fa110c0aa80fb025e04fc41d80fd088e00dc05280f1022e018402b85710afa091406a8249230607b41788240849303ec097813f111203f2122c06100ae448c87b9125035e128c28882712532441a0f4c4451dad04be07d80fd022e0294097810b01e204f40f4850709ea09147138e16848b16242be8e6f075e144473189e528c6393c2978e6b090637f49f3866883d34b9422186cd0e020922097c0fd088604bc0aac6d50a4d04be052811701fa04bc43f86cd049221ac2be83b8825f029407e80fb0216110c031806110d6506c28885150a0e1af434886951036180491786390841029608b80fb07e6055426686cd014a04f443f8ff9014a035407d8037022e1334366813d10fe20ec1f980f101fa110c02b886b2836107428a86bd103a1fbc03486070e0621dc37485970b5d029608b84cd0d9a03ec07e8155048a04bc1f980a50a1e114a052c0fb01fa045c0aa84cd048a04bc0308037014a09c40f4886b0afa144487f8353221907a607d80fd022e05542668245025e1b340f44245822e13343668155088603f407d8e1f04de091401b813f0ebe07a60f487e720251d7e09f883b006e03c4030858110d61074288919322b24fc4381871904e24762122c443022e133470f86cd02aa0fcc07e84530f76208ca3885811dae144412241e981e207a4439412f80c2015c09f8e611cda121c1388dfd1cc600f49f3812e8cd3018473082c300ea15f4a1481af094614449b444cd82aa110c07d8669099a04fc76c87019c3e39c2266c0fd099a148436ac88913a519a622186690ae2149c33485710aea274a334c0fb027a21cc29080fb027a133643f80fd0886018c030886b2836144428a85fb0c721af440d922f08431b6444141a98e021b620aac0fb02aa04f4422883b01ba068407e8449022e018421081a91c263a542428ed50cd23acc266804304d63a0a334c13d05861efa266c0fd07ba11240308e9501f604f40d080dd108a20ec07881171d6609ac74193f10e8e1d8a210c03d10dd06a607d8155027a045c366887f108a21cc41d80dd01fa125c22480f100ae21ac21285110a2a143435e881b04de06a421084cd059e1d7a266c0610fc510860d0813d017e018401294671c023a4c210857f0da638440fbc2ab051906a60308e7304e2524c73b82c32929055607e84490886045c0aa94711c5a39c20aac1a901fa112408b80fb02aa162c0fb8e131c56077c70d41f784de1b3424b80bd015e018436982710776078c70d838b0712060c7008dff1c0a0dec0fb8dfb008607bc06f82c306a220f49ed4155889239c40aa80430cd105562248dfd090a39ac1ee84431ce21b3424b84bd01e2499c0aa41cf8eae091a0aac07b00c239841388e630586037c2b881550cb6133471887cc82ab018473080570c4e172413781551cbd06a60d481ce86bb0d7436941cf810a12f424641a981f603f408b80d3007a112403081a9039e50c47308e7104e209bc7318e5f05861b5414b92ed0cb64b1a0e7c0d308921b4c1ae8e7104e209bc73180611cc2021402b8e5f057a073a36ac4491ce2018473080d300ae5104097c12f0cd10d761e187c6835303ec07e811701a600f422480f10a4206a47388581288a144440b41a981f603f408b852101a600f422480f1017a02bc0308057035209bc2c585810da6205c1dd82710a22078c7588e931d020e2c0e7c297025e21420d4c0fb01fa045c22480611cc2034c01e8085097a015c0e7858f04e2398c1378e5f025e1b540d4412f83de0b0c9768e550e26) (ReplayFast.packedGroup 6 0xfcc08585069e6342dc19a4f1589ea3c4e0298f11809e141a786c6db1ce53c2e371888a9d2b0b8474a4f07978a2ff40998a829e0b038404d4f01884a3c043604f038fca206a780c8230ff21752766c5930d4248d2765c3130d5e1f7a762c30b07913b0e85683349d6318643404e6b8d6e39aa752c0c303c53a8610a8e599cb248aa741c6db1d050d76185835c9d2f137c2c74e9583760eda747c4df0cf13a1e186938e8c17136c30586789d0b136c93a4e838d6a18844064e81897a18e433f4e79842a39de189832e87db0fb4a004e75896a0322739c6210cf1398e1898e629cdb09643004e6b84b217f2733c6a31ab1398e106832e9cbf182470a4e5b845e0ad272cc3132629395e25484e89cab4b8c1988313193939462a08ae89c030e0c7004e4f89b6149a708ce110d81393608e80309c8f4a0c3614751810600c409487509c8b10548f84e3d86de0a0a71dc38311e138de07f812894a300244ee499f8012267a510c4071c6d27de5288a210aa227da71bc1290a0d38ce0a6909a9c5b00ac0b44e2b89ba0322714c6dd0da5389e98d86c09c430fcc25e94689c27137c3708e129c3f4c2c9714e1d87de0f842e0471788121c5a70dc0e909d127a698a86c28c07180c4f44e198d9a3992469c2fd11a5385e353863b0db1385635985f69c270c0433f4e119f6e2072520ca41076d382e06f935a9c0b030c0f54205a13608149884e03872a34ca700c2fd0579183e30785f89bff181c2e14dfd80a612426fdc4dd1bf3102c2484a1d882e08ec2e249f59fea1b5c7f849ef836603224ddc30506b9244e30c85c291eb18ec0d448e78012244a46fc22f0b85234e11782bc916b184c2fd48af88ca116c2fd48a385fe0af244dc69f0d4a30aa444c0d9257521de353945090e70364a0b486f80ba4fa2428c1af1ee1211e24d9222883f12f420f4845807e4bb2421c0d3011120fe27692ae907b034c7b2482d82864322415c0dd1059206606d882a902f127441442cd859a20621a9c49506a507e60db81f8902706dc3394513807a144a3ffc37527491f9e02d88128fc703343ff47bf870e226a100c2db04011dd68d891ad088e3a823afc04b04791d461f085068e831bac4c447198ba2142a380c62308cd1bae03b807921351b5625d82dd019119de25b90348cd3085414e461f8d521b622e9c6970bf916660a08fd08a6f035c2854515837615ea287d2a300d5142e7d086ea899b07cc9ff44538d5a1a8c3548df288431adc21e441f88923872124c03504910f6e0f782cf048d0eee27a853a877306dc9ab43af8b4e00c20d4c69f03510e661ef932286bb1b8c33f435387ae11ba178c5e12815092606693cb00d10916083853702d107e6259946a83ef0e1c4fa41ed8b5211dc317415587164e7a097c1f904b9045e2c98a1f0c7626ea07ec04d013503ee1fb92a10991033e3508593260a1afa052c0bd015e05fc0f240258ba25032004c0a5022e03f40678009004a03ec1ae8e3481f7110c06080af01f611241ae903681f713a470f931f2075009600480cf014a045c07e80fb0216110c03081bb004a00dc2248143025e066c0aa905521423c4413885131c1641c20aac0c1015e018c03084e90da64c7c3358f1520b242942fd81750ba222e2097c443088e0304057812f09d2121c98f908a825f050c06a8449018202f40308057025e4154850848504e2425c838807b093a0f7416187190e061ea43f5846f034a14a42b5909e804b02940308e39022e03f40678009004a391c72582711c7a0b0c422884701ba125c06080bf02aa288432e8e4d04de196471b81a30b92519a0aac84701ba015c32d81a30df1009622180c1015e13a498f8e4a8013033c052811701fa03ec22180c1017a0184a18815507e6111c02289ef1c7238d4725827111a638f472680db0586129401283db090638cc72280f302da067c004852f0a5215ac724402580c238e41388e3d058638d406d802500ae37e42478175256e07b471985d328c614d47244155822e033ca1880a501fa03ec0aa8e351c8207dc7238487090237e4722803d093a0f74289870f04831ea423641f7814a018471c811701fa03ec24b8e4b108a03741378e37008607bc1388e3d058609046fc83db03ee38cc1c5816d115d090642280fb02ea0a5c473867682ab50c4085803708920554850826f208e40dca0f80d526861c0c382871104821ebc030905503de0b0c9ce841f048a3c441ed902700ee03cc9f8424582ea0e620aac03708860304057806109d2387c32d8155090e0914815903b1e0209c413780cd205a40a414b82c3258e4bb2122c443090e00dc06a8143048a142c78a4245890e09c413788d3048a050c06a803700c201a438187050f5e1c442898f0520363c5a122c143006e0184781903d1c2a40fa0aace1f017e0184818904f2116050c13888d320d6423416187190ba21c0c3d792dd281e417c8379040819f029408b80fd01f605540678a23088e00dc2be8589048a068c04f80bd00c2008c818902b207640e424386cd04e209bc0d58f01205a40a480e816102d61662122c447006e15f42c4806100ae0914818902b207640e4243827109463c048168075019a0b0c99487eb0e221d44381806904de40a40f782970732044410d4245888e15f4030805701aa050c12282492112413c8458f0b094609c41ed906b2042)) (q (ReplayFast.packedGroup 6 0x111c9034a178bfe285c2a8854f13c921ae441855110d502fe2ff8009017e4f9e4e993e58a464f6e4e6855113c102fe05f836f12be4f6652a93d78746264a05fc00913ba27ec2ff80c1017e02f49eb8a4d0ada29549e6907d10fe04cc4af86b71486196431d91faa7af0184185862304f54ec620693b0a79b29542a889faa797252c2a88964a78b27841d18972a78719849dfd3d70d7d4ebe309934ca74b04fc09e8e70a7471a3c1b1538f862a1f7a9b6c77f062a3f143ef4a2b9d12174475b43ad80724fc41d649af88c6141a4c1c0d901ba05222ffc5ff130628aa4a7c497111117fe4a78a2b284a0dbc2ff89aea6b714443ec53578d3614041a649838746260a9a6c06300c21adc2fe869706cd090e12185c4a63307bc98c83da91a70e0c46941178d4e045a95cc099091d3c2e3118f0aa5371b9494d484581a22112769c05b257121ce0d18ed2900b112c01d806a8fb305044398449249e201400980030fb1290652092e286070c04115827c85eb0c0c17a80c8a68704449714927870e249a99ac5c11ea20ffa993c6390cbd4c761c386d2a62b08342db530f862a4c2e0889284a60b0b649f152ff8c62080430050198c3240641c482330b861a5c861526188264dca80cd0190c323d4420992af0b8e170410686950d2e1a3c283811d25da00c49629260a5db01f4041848ea5d301fc041853ea5cb292c9cb8488a5bb1b4434052c586c209841b352bb816e15b44a942fb85f6194433e52b78dc648da95ac6b704b23f3a957c59f25694aa61ca8c2ea033106480c52a384ca0d9a950c69725331a3c1b0528f84a2082a941c73d0e0949ee2f8869aa4eb0e140ef819a95370e5454d45fd8d6e17f2930c8e714a2002472c8946a44713d427c8168a41702cc7025205836605a289ac32702d13e3e7c791351b9d464e8c98d7ea3af01fc0b480bd0061370e2298dc282370e240cd81970236475a8f9c4251b8d477e25e921ea3b7101427b8506a3b3193431851d780fe00c28cbc20123a544f6368819a829f465c0a7913c9c5b38b414651b5810646d28eac6d10cf5474e7a985faa107057484151cf85aa0b6431851c385aa0a328dec0530b81210e0208842a36b0f8401851b381e204da8d6c3050579427e058909ea01b403429f51939a7a0e3c6774eaf9d5e473c22391d4a31b4c9c732518b82b614ea89dc6b722b21a6a87cd0f9227546161ca8c94a3074844a229216a2d718d4328828ca2d3046c018515f86420c8c0185159864a0c9c018504ba2d2144482551578db21a9c69b8d79872a35e28a2c2df04b944ee67f83a3196944d62a88daea25b419c1a683210061285e515943f142d4486276855924fd447e2a481a8a21b0264246510b8d320d7a64bc3950736325a884ca8d0ab22a2a883c38f1579413e8278ae70ab22b72880caf10a962b9287cc39b21ef0e5465150f382b614fa872c10102061a6a355c69f0d55438e05a80c503d54386193835ea1bb0c541898c9aa1a307ac0c950cf930615444bc50879f5a49da841c4fd0a75370e3508dc2a0271afc93b90129e6308547985001a0020cba720d0871c82112484150c984b20d9a7d4c2151f511be632e86f8a18f0f7c21e50b18ab242c2860c9e90d12142285ed071068d42c6276926aa1530fcc06750a58ee20a7a355c6a90d56332284fc0b50add425e27084d3019116963518dc0875f16941d7508f880e4e8a80ec5a72039423627b90788a1314242d84f0b89b63c2a762c6e31d8921b6436881aa1130b9c9128579076d16d63f88781066a0cbc08586890b6a141a842d22920f310042835071844608c4018506d8ed61e82835c7a90e1d14263f9850889cb0c34272867ca0d31acc3048968a0c702540cd5041842a4102830c7bd0fe9417e1bc89e68b6b0fcc2da4dad8a9e15446d65059898620425fac54f17e9413e2a7855115b5411e10a9455053a1dc63b887f6a08715045d348119022199239ac77f0e6938ae21983f089a313447155041862623123d2c6fd0f4940fe2a88e16a07b13b42a5926ca0631a9c6c3502785ce1982812c61b2175408e7e993d72511408641187f90bad407612985fca03707241db50198c32405e11a85c6a0271a846455011895a11c4244500d896615b2805c07d010602b405d93fc90cb002443250098a822bba802c69f0d4a1a8467450038b4208942e24fff8a8231ca7fecffb18ee152c6354ffb8aa2153c6304ff9815a02dc0f593fa9fef06540cc80e103d53fd607284e89fcb0fc40184fe38d6e09642cd86070bf13f16275868b1f893f86189930e8c3f156430f4fdf8ab251ba7ebd3d924ed3f4e31d865e9f9f17f42fc8fcd897210e27e4c541180d3f1e2a881a89f8b49ec28346038826180a7e1c6110d9d279e30889e69f833f047e1844b088a39f27e1d0470a2245527e0d14d0a2241027dfc42510ed3ece26186a70c7615444034faf842a1a7c7d44e479c8e0cd27d4d277246a2074344945a9f4f012404d4ed7a40a48342238ed69f4b15145974fa18a8a2fb27cdc6b70b4e1a6a7cac04901c6026a7c7c5590a9e36e27c5cf8b1b9e150c5c84f8b8a8215145c34f8998ee15046404f85812a3e0e20a84909eff3dfc594854318d93dfe2a08545164d3dc666c8541199d3d9e5f0854117bd3d965dd854117712d7e5af854116c13d462d082250b853d3e18c83309e7b) (q (ReplayFast.packedGroup 6 0x213606f9370909701649b0483b9976150465e47e78bce4d7a3bdc0df05de132c3e9877a8f8f00dc079816d01aa054c941806a8b9712741ee842a84130a34104862e8aeb06bc980450d8a263ccc3f344f18b3a237a214c59d0c610eb606b806c86c71b3481d41c78d464a1a05fc10b2765000e00185ff00c6018405f83ad245a206c9178363126a15440d486390a8a22340e3890106ce1a5c3008907124a0e5470b890d256e24a20e3c3630bfe030405e856d017e0eb449a88550aa248b440d92710852071c345926c86c702fc1d6800306c615d428685ff245a206c91786bb018202f42b685270b96154470b84f1035225741bd86391095172e351806112ca0d9c34c831127ed14362ff86bb018202f42b6850d06de1f1c29385cb275e29222e5c0090d46018c0308551035218e428589b910c221ea286c009279625944a38959035218e428544f1a45a206c938881d0efe1a8c03180610aa206a431c82d30c860d9c188850d0ba2486476e90930a2e11940d684f1241a03642e5813f0661172e41d8ed28aeb000c05f83ad06c60c4c0e385748a1b018c030918920ae172c28687de838f02fc2ff83ad0aa206a431c8351245a206c91780090d76030405e856d00c6149c1bd81c70a1621ec70b887d1097188c9d3450b80c6018445a41c7a45a206c1d48551035220943f486ff0f121a8c09983571c92424c9f884a50a16260c0e3857a8aeb02fc1d6888300122784916881b24e21a8c09993fd09d613d450b851886c717fc00480c1017a15b41b1842913c2220c099907d142e13d49fe43638bfe002435180c1017a15b4030857512ca27841b189990d324ffa2bac00900c601842a881a923d245e431c93f10506256445a8946885301842a880a4875b02fc48b83ad021627f434f928712f10eb600489cd0bfe15044f2837189ea4fca05fc0bf13f6044e4e983ad0bfd02fe2ff80bf27da24b205fc5ff00124f9c9ec8429017e030405e856d000617fc1b893cd12be15d4089884b06de41f2425c13f06de3af2089ca550d52018c03090071faa044c1b34841a85221047dd81411f21210609f8143207115d62ff80bd015e07ac4df942903923eec09f903886e317fc4e993cb06e20dcca21437186e250e4a1888f0885317fc21483ad279910a6085800300c601844e98a55125a1aa49eb895f13264b8c3be922f0db20e5431c8367137e1a5c3008a431c2e5234526411380c6018434b899325c61df491786d90c7217443008a42817f17fc43f886b13a502969f7917880af15142ff400380ae02fc0018113018202f42b689d3014a17fc03184292252072443f4429817e1f1a02bc0bf0006044c06080bd0ada274c05285ff015e018402b887f03d6072487f4057817e000c0898575018202f42b689d314aa0294496884b0bfe02bc02b887f03d607247379039223204fc9f58133025a0dec7dd88330d6e14143bf8a4322460cd4214803b263115d6001811313a627ea089c0030bfe044c4fd83ad80124f92089c0030bfe4f3405f8003014a1ad42ff855112ca02f405781eb10d6072409986c7205d02962ff89bf075a274a001c0bf0006269405f8003014a044c2ff43ad934a044e2a889c4800717fc0528575014a0eb434e86c1103a1e3442080bf000617fc052800927b6018c4fb84db080e1c02001c5ff0ae61a7436088230dfa000c253865e800717fc36088270f4e0edc1758573058a06c440e877f0012018c03080570e3a1c8441c924f0f321ee494e800325c64a14708831306320ec41ed855120461ff421790508007015c0d887eb0e0620e494e871d249e01844268003000a010c01b81131cee3b4c1238e38909b06c4031806100da1f1c71a8e691cc20d540789300875b02942ff92fb122d02962ff80bf0d3a030405e80af00c601840f583ad109a002405289a50ada2182052c0c1075a02f42b6884d017e02bc0f585ff0d3a1a3c34880631232243405281c910da44a248cc5ff0d8220743c681a90c72002406080bd0ada018c03088610a8226ac29d814d12d618c413f909a90c306a416981c921fe44a47378e27094a4fc429b484d875a02fc430839510b50eb64fe80bf015e02f40f585ff0d3a0304031806112321adc52489c50ada24d442688830392002481c90ff225239bc713812d085204fc06b83ad1c8d246605f80af017a07ac35d85ff01820dec4e2856d1106072488c40bf923202fc34890cf13fa48b4004881d21462782867c0bf27f6433c0d4863900c202fc35d86b900c617ec00494010c264f12a00c061017e1aec35c80630bf6002430989469443288429353fb80c238f276ec0631d9e174476e48418dd62102867c9190bfe02fc34e869127f627f400493db219e4ffe18a93f7a7ee4a129fdc5ff0aa202fc48c8691001248b49fd93daa7fb48b49fdc81d21471dfc85193f782164fce2038506a1474b8c4cc4e938a8a224248cc5ff122e030405e80630ada24d42a8891921262154099942706de240248cc5ff122e24d42a880c1017a15b405f869110da02962ff8917126a154403080c1017a15b482b8e9310aa04fc0a08fd521fe02942a0853b123121b634e93f1124a1adc480886d0a1a428c30988e6a7e317440d4486d86aa21b491653ef86aa41f29f6c9d325f7154449a41cb81aa072c97d806aa7d71a7436c83550ba2257c35b8a42a7d3) (ReplayFast.packedGroup 6 0x694807d00f1df1501606f82d108921c62157c001001a0abaa00c5e11df54ffe0d68ee0909b3bb416380df08921c64774884d27ef0984777484d9dda112424b80df1dce00e4036870d0fa621322efc2691ddd176e2ef85da88b31164178430d861a09f29f5cb990a8637628c9d2891e064faa701ce031ae934e69fb93fd16c2033c8c94b6196c233a669c838f19d14ff66728d77071e34d29fbd0f9193e033c657d3f7195e0e8c67c53f787360e5464e4c9f96c20e6c1ca8c9ea20f2a6c8838acea7e304bc13e4a9b95362aa29f7d0f923254fb69158ce4995b32b41d18cf6a7d7164c2ec52f381aa4bca9f3d4891d694f961f48506916319344584013802610aa54dca9b15394f6e1ca839b193546161cd91849a333464665838f1ab140c63549030a7b311242228ec893c718ac246497793c60e544bb53d784b209ea9e6c23311594f2e03e807f142d4f1610688aca77f0e24092893ea75f281c2a188b6a57702ec95d53978da23fe29c3c07d01021b4415d5371806a4e1c59d536181060204a044f2180fa020415c4ecb89da3b2a526cf211499174e34985d29f0304cc7c0534b810601f424553398106020431a509987064262982ca4b272e1232980c02f005a0ca297dc2590602183413b42438826090a1b1c363205d4b0601684fb13a714fc4e98538a4e749cc68d92838a8a2d32939c5430a822d3a936cb890a8a37425afcb5f0a8a150c6ad525f880211d4247524b88e2158429c52498102020c99d52198b4208a49b251d9845e4d928dcc38704560ad2087c319021e0cc28c4c4730911448e99287e2a217152496650a7a14e0272880c535249107d60f781f5065d43fe344832ea19f188c18091b8a147087c5c9505789322222402c0d9100940e654b821515fd401e071819a9fab413c8808afa9f771adc1b34fb58b4618c27d4d17b06aa41fa7cfc53f077214e27c8c21521813cce303859b25193c7625d9304901b1ad44064e6f80b239ba76ec317066139be02d805f1c85398e27a93489c93168c8ec4e3589362132081c0ff020614ea714c36b26d537fe26f8488996319347914b9188ea0fc25b7c69122152d866bd8cfb074632c238cc4a50e312cee066806c94e7068c06e872094cb12ac21f4a4d949a3bca52ad3390cb129367da816f1f3d08769df8664807f00fc14b821d108904de015812881f303e409b4a49a1ca04a2521c657051618c250bc385032d12fe9fa828c83a712fc0e949fd8e9e1f4c26449f78b7e24d222ac455073127b601a806a93cb2ebc9718bd493a706dc0b049c580f201dc78e49bf871638a24dccb8d14da07245b249a5951e2a2c2a88a98932712c41f38440801f003c00a924a930715444bcc9790392070c5324979958207045ae496b92d635bc56781c116d525ae4b58b93037e2bea4b5c1c9038629ca2a9c63f0aa61b624b4c0d7269601b24aec495099524d6029823c9253049452249258cbe27b42d749198b8212048b5490184b21adc458c5a30bf1223611f835e90f71fe441b47f7870221ea10fcb610fee207441187ef0efe1bf410f905f06f21b7c5c6888d171622c44808b8f0c76287c33082e107920e0c49449018616188448c48b18fee20743bf888d1716417c5c687ef041a287a446c3790c3651344b48b3b0d261a3c93985c31cc62ca210fc21f169d165e371830b0c3219ea10fc59717162d843fb881d0efe0e8c59d888d16524c44106890d171e087c31d8b8d115b16746ff421f96c2165c5c587f7103a1dfc1d18b3b111a2ca4988820d121a2e3c18a8b911c3e0e941d3881b245e208c37e88b1115a51bc10f865f10da3f5a10fc78d0cbe3f5c24c82e905224ca41bf873d01e6087a446c381046621ea2cbcb6117221a7c3fb881b245e208c37e881d0fde22c4456888d171e24045898fa916520dd41c089250cbe51bc330849903620b8417182e9078e4ca43888b4f07462cec43d887d041a4acc2d88a1f2466165c5c6924b1086096479d492597221a7c4468b8f16263ea459483750c7218ec5c685a30c622d3c10083a31676245e18f89078d6e0d7a480cb61111a2e3c5c887f7103a1dfc14782fd12022d3c5b088b1115a0e8c1d283a716760dbc483863b171a09641394907903648bc41186fd0cbe51bc436866092030834115891691bf06c41d4886c911b2234589830b11be0dbc48348df87061b8c1e448b586ea0f22446cb910dc61a7c7d4938d16511fde46f8b1312021fdc446837912d21a4c347925f0b862ca45c5821522951fde4928b8f24ee2e4482f83790c3618945c68b8b16de164c31d87f705c21984404880b0fde1fec2d7887707e6106c2238445144e3aec257923e8fef49dc5c8905f171a186c5c585930dbe0de446f8929116a16c41c087f7169e2ca43c3931092532c4c10a8b2907020f22492c9250c422232492c901061649dc5c8891986f209f2486c619213924064808b8f111a3a0c483490192022e34106863b24ee2e441bc86df121a2e2c50f87f70fde1e1c404866105c20f241c08917969e4c44594490d8c365134483cb3b07462d3a480d05f1119237e17e838324ee2e4445ac3790dbe0f22446d2771721220e82f83790c36513475682748427084c988487d86d249f243dc36926d521b606f8499252521ae1c183050dc60f32430c053236914de161853690ab06cc03f80e92581)))) (q (q (ReplayFast.packedGroup 6 0x14d42b742db800e3ba4770805b28b64b6c97e82db1dfa0b748d58eea85b750fc779945b0ba20932003c0251df2001c16d8eeb00f2516c16b8eed286a3b8402d81ad0e421f2423580c7001615ba235c0151dc650fc77985290a6a205c77a4007804a3be400a8ee3020e0414770945b01de00ac1be800708d63bf42f582cd04ba0d440d692f088d711ac6fb943f109a3bca003c46b287e3bcc00385f51df9001e7708007026204cc0128ef906fa50fc779805b28b603bc16684bb0e3a493c3ec40079bee50fc7798ee108d6009477c837d28b603bc01584b9035a001a2a6c4b3220112e6a1f8ef30892009477c80151dc6002c03d80011dea01ac25985350e1a159c3e9936e800f016c7698721267e0d443dc800704ba1724400446b804a3be41be80151dc650fc7798ee100b6516c011802700163bdc7ba84ad1dca06842be85670a5214d42358ef486fb008c013800b01964f2406484ad1ded009601281518bbe3ba2012c37d1dda50fc77984b91dfa17442a68ee1004a05422a6d43f1de63b8407782d51dd60d54397857489730df47768ee1035e50fc779851128b603bc16c927b059a4da2218c5d1001d0df6a1a81519dc206bca1f8ef30a22516c00785d11dfa0544166c07900f6512c77541519dc2516c0d7943f1de614440779368801f1edc0078430802b005477685df1dd23b841aa8150802b005477e85df1dd23b840d38077287e3bcca2d80ef0046009c00582d924f60b3406480e701d637dc7728ef70282125c1aa8ed2859b005477e8ee1034e01dca1f8ef300b6516c24984b5097612bc3908ef51df23bdc3dc83dd0a22503c2154151859a50d400a8efd0bbe3ba477081a700ee50fc779805b28b6008c013800b06fa4ca441081510f8214447758ef9097203243158ef507ba11bc294909e86fb50fc7798ee10046009c0058493092e03249ea8df710063b92166d435002a3bf42ef8ee91dc2069ca1f8ef328b603bc00582dd1dd60d541be882902a2055c25184970a523be477b857d260d00562ef8ee91dc20054776943506aa214200ac015018e50fc77985df1dd23b840d380ef00160b5477581f306fa0d542cc82cd10a23be43ab93c90e7a3bdc3948156802b50fc77985df1dd217447708015004b0d542a64015a87e3bcc25285df1dd2174477081a700ee016ca2d88390e424a743dc8851004a37dc00a8005086204cc9564851a87e3bcc2528ee1034e516c03b85df1dd21744923454da87e3bcc77080ef0046009c00580cb2792032477b84ad09523be44288ef482a350fc7798ee100ee069c077945b25e2144477c805b10724eac994873d02a20df48db816b10e60ecc2a68ee4a87f517ca1f8ee90bce3beaa1fd43f28c70d547705379855e4de29bacee1004e002c075937506aa3ba2a2fc02d28bd50fe016943f28bf4dec21e543fa87e12dc77c8ee1092606bc2558ef72792516c2588ef500f6016c41c929d0b923bec2f3824d1dd150fe016937b08711f9e3f38efaa807500c0365431875a500e00282468e5f1cbc26648298e7e4bf40f9947c8c93192477d4719a81e1c646fb44b9892612e425d84b51de63be477a852f105149ee01180270016032c9e480c9095e3bda2fac84d1bed17b62f685f50d352136a18884c8fb3002c2ba81351df215b42c0943f1dc917ae2f5927a8e3f1c343e988308c931174991459985a214442e894028ad3126c16992da8a1f4a74266400b9bee002c3248ef70e3e3bcc062844b206a3bc2005c6491dee4f2400584991df216646fb400b9bee518c77286491dee4f242ef8ee90fb200040058ee10282143c2b447d98c923bdc9e487d90bbe3ba40ce945ea8c7192477b93c90fb2177c774819d036637dc771807728bf0b3c9bc53c981b237da3eccdf70b921c7c779819d018a516c9e4843b14960f7c77a8ef100f61f62a2dc5df059e3ba29e4c71f1de64dee22f8efa8fb300ec425471f8e3e3b823e2c445269d1c7e3248ef7092e177c774819d0e3e3b9406e87c50a223be40db8ee327920b3c1aa8077287e3b4a3e2c6491dee1c7c772849701ba1f646fb471f8c923bdc24b85df1dd206cc0da8df71dc63be406c8511104119266fb8ee11df6031405887c50c92050477e84650e3e3b923e2c5df1dd20d541678efb28be1f1477280d510064deca2d545f8e624a742ef8ee906aa3bec0ce8fd107b6035ca2dcee704da3bb2a29c66f09d151462d1862b0bf116662ef8ee9033a06d42cc8ee0a89718ac77a45998b323b92a21c45b149550d606b8df68f8b06cc77087c51dc51926a238efb00b2509c77281b3036a3b847718ef90bbe3bbc774944304e250d4324475b84d23ba2324c2d30dae01dc0ce80c50e4220843ce85110c923bcc2e4875aa88f129424d84a11de63bdc77a944588b63d4aa21c0c50162196c1388eed0cba3bdca20c465270950fe0a08df6a86b035c77645df8bbe3beaa18c2651ddd50be06c884aa84700e4a11542d892a0f5c236542b9df6099c776542984e23bba127c1ad00b60d54a1492db25e24bf4008824ea853002c0069434a807093c39794029c171974705542782823b82a11ceef04c23b9a0b0c16b02c1507e0d182c50fd5506e03c82cb25b54f0624b849509363bcc77a8efd2802264a1f1c3e32781505e9ea8df7281e00e4a09c0d900d9503e2248df6a81b3d4c7795409833a) (ReplayFast.packedGroup 6 0x141a771c3010d03137c3404ee18d3e1a8c6d84e29870e08ac7144ed393c60ada73ac02d004204a26fbc08300c20b7c73a4ddd810612cc9f0415182a23d5c79c82911e952fb691893f297d741ec7f7813f1d752b6e2a58dc495a737346d68ddc9537101c293492595b6150456e487d95a215045694873880e1242428c40f00a92136929856c90531b941c292d69043149c35a8360860b0c141e448198b461674313480384ce0f22400cbed0a822faa3f3c59312491f6607592448f930c4c985475d8eba0cba3dbc63908511d6e1c490c28e5f0e243498691024a141c1a6872987e64c5238dcfb5056a18e477f4715903a1dfc9e2832e8ca70264700464988f218d2322c09b01ca49922efd08500611666244848f0b0b039404d454d812a1054247450f9f1e1b62266c697274510c611788ac879b12640d887ea86fb036c2cc42afa03e05bc784424f9536441c1cd83a3155505861c283cc82a305448cf8295228d054614b8293228103b616c866f061d029e06e9152804b0e0443e4015809a46d2006c659096a18d2005c0d526b5001e2398f22800b0544777800505863bb41388efa800b0014003800b27824f52005c007001a001407680151dea002c2184015893e0052006c007014e3b8400280cb1bee03ac0738ef71dca00340a08024801b002c779849909363be477e85f30a1d002e24b84a3002a3bda003cee1000a032c6fb81ad000e3bb40738ee502820094a158007800a032c6fb80591dc206b400392db25fa4afc3f587470e0602d40058ef1001a3ba41aa8fd1248e50c41be85c900ca1c649688ef2801b37dca118ee1035a37dc02c80050196001c3f5870300163bc495694271dca3bbc13082af1dcd002e6fb803b02c1001e7708005015e001c03c807b000200347758ef500163b9c0fd88611de2058438187af28fa4fdc7744161800a032c6fb845900d24f54322400b80f63bd41708ee1035a00140658df7041a002c77293d50bbe3ba41aa83db049e1ebc13b8ef10e06118ca0b940c801737dc03b8ee300023b84003800b0282058438a442f8b021532157c005016a0aba1becee1035a00146fb800700163bdc9ea80eb1dca3bb47ee83b51dc6058497942afa82e1f9c779424f80761164225884b0e0600343d78246801f17242174005a7fe0df477b800f049e177c77482c31bee50d40028ef10076112c22c884b0e0600343d78728800b003c0028ef3049e177c77482c31bee50d402c83df099a4b6c03d8ef50b0a172415784431ea516160028ef300f63bd4258935f1df513360028ef3099a10e426680051de612c477a807b087a172432444cd9bee0df477b92f908b23bc400284571de5116601d844b28250df61be80051de6161422c8ef500f6192412785df1dd20b0ca1a84591dea01ec6fb8059001e1c843e480051de612ac26685c908760f4c2364649801e093c2ef8ee9058650d4a3192468b0b12ac00581b103463be477285850ad91336002845b1de511660028ef32886177c4578005281910c677983e70c91003e7708493000a3bcc031824f1bee002ca238efd08623be424c849f1dee3bd422d92c31496003c32993851dc910c6a238efd000a3bcc33b8ef108623bdc22d940127bd10c66fb803b014e0014779824f0bbe3ba424a844b28263bd438184cd132500160028ef7086250247728ee1035e3be425693b68863001477b843106fa3bf2218c24f0bbe3ba477080051dee0b0ca1a800b094a10c4288900e800b093c2ef8ee9058637dca1a94050892125c77e872f1dd63b840d6845900b21fac96d884b0e361c0c97e800500e204cc123472f8bbe3ba40f98079092e37dc12782c3286a01649ff92db25fa1ca6a318246849f093c77647198892504a120c2410e051916a138ee48beb496440c4599858e4b6a2bac497088a498a287d37b21651336161943500b2172415787eb09363bec2f08efc88d716742e244598c5601ec77a4015802a3be21beceef1df61d6c77d824f1dda37dc16d8ee510063b8216dc0e90cce12bca2042cd87be1162127d4291df500967e88ee8802b15f4249800b0ad9003e16f88031dd1001ea1f8ef3002a3b8c00384a3093a125c77c8ef51dee15f40fc4007802a3b8c770945b01de008c013800b004a3be416d824f000e3bf416684bb0192003c77b93d5272a3b947768df702821912007d43f1de6503c0038efd004a3be46fb8ee128b6016c16d824f06fa0b349ff871a800f093c0128ef900460054771800f1dda4e5477b943f1de6001c774837d28b61c62007d43f1de6001c77485d1004a3be4127837d05b63b84a2d8023004e003c0d08ee51eea37dca028ef6849f0b6c0038ee9287e3bcc770945b099a11ac77e85d1049d133606382db000e3ba4a1f8ef31dc203bc04f93c9286a3bdc776937505b20b5409d8efd1dd61cc42e8850e88d70b6c0038ee91dc2516c07782dd1dd606b41aa938a85b7001c77480251df250fc779800b05b64f24a1a837d1dee3bb4063857d26ea0b6416a85671dfa3bac2e884cd1fb211aa16dcee1035a50fc7798ee1000e3ba402d945b06aa0b6c77e82cd25b64be497e8575084a500c6fb4575a8b6001c9238ee885b70b6c0038ee9287e3bcca2d85d1248e009477c80151dc6008c013800b00f63bd42598535213e032216dc0251df20054771800b018e0b6c03d8ef50973)) (q (ReplayFast.packedGroup 6 0x276207ac5250d421b0441286ff028a05242e7803702161494360881b112e05ac4b28009017a02bc28f944303d60cac81d846508c640dc283941309d61c143ef929f01ea0462292c89712ca216c1b880bd015e149443f851f288604942ff81eb13f60dac0e4895f0266150450884f5135e40ea4ecd09120ae424a292c9650a4a216a44bc9652886216c1b5851f0bfe3a4c4ec8371071e225a4ecc05712cb259442d800906d651c24eac6990a0d26669cf852692cb24ec00489d911ce40844b2810b0012277435086c1103620743bf87ef12e64c4418a820d04861a8400489d50b261f7c9288fc492cb002449d89d92042277435086c1103a1dfc47392e312e514961bb85249277522c1b8934d12ca0e6c1ca893a92cb25941c78998a917184c004948b00120dc41ca89728af707242bd548b8c262782a43c10b0485520e17094758716026415e409f813e01aaa12c22b04e5216ea3a8371284a216642c838f10b551d6a41944328e95216370931ca90751d405e80af2906147c0f55483a8ea0dc4a1c851f024a17fc0e4902f00c242141aa82831d255206092838928fb141c34c8348a8eb50940049471928e0dc4004838f12e551be2c984250b5e263443b50218a42000a292c52500053ea62c99020935701847d4499f881a46b244ec51f0bfd0dc6a37889d0bfe267c00181250a820dc44d5546f8a3e267a44ec89d133e015e28f8056a887147c00153e98d461a944a553d9a47e18c220fc41f1db24fa49074fb98c5e18d416e84be883f107c9ec8ed0801747e48f584a323d6446c8fb907f00163afa79acf3502e205bc7dc4f35800a05b479a49ef80fe27ba7fecffd288631b2068c0d11eba037c7a640d181a2034c8e3546b9ec205d488d4f3785223cda86dd1191ebe05bc86d5467973e2e1c2ac8b7aa60f1a8c9835465a452141aa31d03b076a41ca27dc4fd09f600c2a2fc6d712d5516e2ce9453a7824502406c61b1019512e6a4916f9b4e0b261ca8d0c8503189c13e41f383e60b24140504ba09645baa24c5ab051218c2a23cead0c6122061c388808dab020436a436580ee0d929b6c0b1018a13a2598cb3126da2d62a21cc810ab2318aa20c54f0a9636327d6cfad0d79382e24d8e0aa87f01e416092daa86b03ac2744a4586d62912a18c69909ee13e4838875aa8571a4c34b85f8a853123407e8488a51f0a242d5928ea84f11e479154239eae1802a0bc413045e11aa740c38b07062da45ab8395173d1f9621286ad0da21fb43fa87e50f7a478c740921ea81f16ac105540d8a8631caa04c545151d50160db816497172e2c2a18dc8971b2e342a18dca9da73b4c33f5403a30a3442534c54314d150065a7811115654ffe5a4811115594ff6591854318a94fde2a18c98a7e301f415b53e58a8629c2616cc2d165d4f860138128a7ab34842a18b56a7a7348c2a18b58a7932d1c2a18cf4a78b2da42a18d62a783195c7914b31a6da2cc29c5c221045a00c29b6d36d16d60e8c5994c2d8a8631da60dcc2d0746306a9c2c11110a54dee1ca8b1ea6eb025c02a51938d42464a9b7cfa519014db61ca838f16894dae7de93a520754da60e481bf169d4d7e04b8128a6b703c442453358c5a1a6a98ac2cf0596456a565caf71596070c5374caf995e4ff228bc4ed0ab2145a983c6a50d3e332a3e3c19f0f8d4b0623a92c0a31703ac8c552958dc649523e2c4970f8903b607580ec9487169c52151ad8b3a4a524f6c0cd13d92cee01a8b3a89cb188c2724dc38d76370a77dc17f1df5271603a89c4a2af51bc8ab4f018d463c02858c6a92161370e34f8dc29f370e0c8d64e85864a3e6a6fdc6db1d0902360468dfaa5e70f7c9f24d8f9b0236542a88d8e87333d4c1cc848ca5e34fc413d40f9834e03e2963c0d1258e021a96bd44923cd4b46091811d075d4ad6172863d0cc14ab617084bd0cc9393629f8189091926ee20992af0b821a542d085071c8a3932426c1b5109921ae1c593b88a2b26ec43584bd0a294a762c885ae87ff18741ff527b9ea61222931c61d081104c612c8e3c825b04c409686eea4b30b7c13d524789ee39d483c4e978dc23a5a8f1c5930ba9396e1c182fd1cb50c161c186e3060946de35080cf07e64a2440e936d1035467e10a88c4a23b447484081411d81462e2579452a2a716749d89018a28f164c70b887b10ed450631a862f05ba1962883c6e52719440631d87e6a1ff039c0f550f9a6020faa861c1330e690cce18a83329d873b0c50f50a58c365132842d0f5203f41340a08e8886db0db49b54fa1961a14847d050178d921b4a775c2151dd5403e10a87ef0efe43fc2d850018c921a549a44fe580b601640a445f18f2e18d2101c2590be217ac10183289fbb048c2828fe49fb306840e6479f82821e7a3e3c1430f8d1a362c986ad0d193f4618a90009f1f13d423c8f9f0a0d19162ce864908d642e402582a90c89102620485c69eeb0214149814e9eaf0fac21c4ea581663a927a5c61110193ce61c783a31a993bfe24f93d29dfb013c025819884730e1c11c912c9df703fc0d981628e6b04440a287350e6d3be61b6927c9953325c6544ef7a1f233ba77ac54118ed3bce2b1918a9de300bc14682dd03d93bbe2d586489ddb42942d84eeb8fde1dfc8f185b09dd30dbc1b04ee789ee4ad21ffd3351ea246ec1ff90168c9f19443274ee5882a) (q (ReplayFast.packedGroup 6 0x2dd42a2923d1b391ca61838e95220e32ea183c72f1f7a3a5435286bd103a1fbc1d18fdd277e04941c483071b3a15046ca84f51c8a41e428387290f6d1cbe7de8fdd277e331493b8e95103a1fbc3978f81060e20ec27a8e4513553e067c08e949fbb32fc1d18da09f7b3ef462c91071d293ef674a83070a4d3e060928f809f570bf413941eb8dca07aa7c0c37511013ce62d186489e3b18e4a134f098caa195c0644e959d2a329c74a8f3919e13b9e32a940709623c8a74ad403071e461466245338a663c8a749c54518ad3a1e1c686d29cd3164c8db4e618382430a71cc54516e11466276852b0a3137765ad85451a8532ee59a8545197931665a485451a0d29460848ee50061291659a8543197528465a485431a0927ee17989f385fe03224f7c2df04ed278605a80c503c50186030819893bb08344b249d9a55a51a24e6c827041a042c3d38964937708547e849aba69211e40ae81131f7125ce72285de92cb28c474a947484db0e2c136495f8c4e09e24acc125148925569808f56929f0b6492c494b9d9a31624a3c6951dcd24ee34a8699284524b601a81ca90ab0c2442a48e78a8a2dca001c00328c91b5600186d49183000c4f744fb800613ea45fc003286122e6001938a916b000c96848a1800626ea44ec0031d0d17c600185f0912f000c7ee4239800608e2448c0031bb921fe00190e8875f000c1d7464f8006193a432c00325850056001801487c7000c1f14861800621822efc0030bbd216e001913a90b3000c8dd485580064e4217ac00305e9213e00188549083000c78e43ff80060ffa417c0032369046e001811a8fff000c8af47df8006425a3dbc00322591ebe001915889a3000c26847a5800641c23a8c0030ea11e5e00193e28e73000c82245ff8006439a2e9c003105d173e00193948193000c0644031800600c22b3c003245114de7a58ad48a673d4c30045258aae14f2285c003013228c4a3492b910aa066226ac20d0ca50f461c293b8875b3a0c5db43718b464bfa183c37510510bde3ac87f3244216c413f85910c6109b604c82ba84974824901852f21bd07be024850682c3473c071830e82332024813411380061e5a07ac0032179030671287a5204d02be13f87b680c70e2c5e44061a40a066a02bc003024245a2011c003013251d417b8307146206644f784d508e6443200cc6e124dd00462618bea8007000c29081128013111c8c040038012000c00c80112902510a008c00900220dd4a214019880e00260088003070a48f4293400380ae002400880c10032008c094806300ae0184001400980ae000c00480618a3e2192004c06100220dbc9f4800900ae000c057851f128d02be00481610f92510c47340618032008c02b81290182004417e887f118227ec4968111015e0184138836f14a210244af945d1f01018643f8061287206ec14190c312bd02be060801104d6018e1de943880af0304008838106ea015c012834f04da018c4d5895e80c7030400883750702015c1a7826d00c2018c9b185d3041a1ffc01293e913562554984895880af015c9fd801080af00640088375015e030417e809b00c6002402b887f13f6257c528813320ee38fc784803516761c143d5840720ea02f61ea83f680af4fa400486c11046209437e86ff017a251c02b8890817b02f4427805710c902f6085801106ea0e0405e811901e9058628f88a0823300240dd81450266147c4e640f580221b941e540bd80220dd405780bd00c217fc0f28527210a50742a280c100220c2c17088bf0cc218e42e8850b1171030607a944302320304008838106ea1b942c483d0818307bc00883810232119400880c1015e4a5c274411982c203d408c846303df0044030837504f504660088161015e00641ba81192902026c2484161a88603d62938a5103de0044030800910ca239c4e680f5128e0dbc13989e112e6083484340f58d46002400886e50f9204cc45080f502c107be00886e5070222d20f5c1df02c107164ea834c8293111c89341198022018417e942481eb00440dd81df0e6a2282008c85b06e2004407a836b10b103d6a2189648023259428f801081531ebc38183ac80230dc42ff81c9017a02bc0f58011112e02a407a806328e639a207ac5ff06e207240018897015203d40088389017a3fdc05781eb12ca030428888410ace14cc2838463274a3ef207ac0f50022216c1b58355129503d6008889706e202f405780610e7217fc0f581c91cc204fc7d580a9824a000a051c035111100461b880a30a4a02a435086c1104a1bfc03080111c72018c8288009017a02bc815814503d64b3c01b8571129e4152054c061002238e40319051001202f405780a9049640ac41281eb259e1bfc2b89055028a125c01b888881530dc4051c5cf12c900461b889650b9e071405180a9029203d444b816b0012092c40e88250efe1bfc0a2803700da1c0c38287af253e09349ce801103de39dc08c424b92761f7c29241c5829203d4292885b001202f40578063038a1ce40f590330a6e40b4135902903de2274916922b0495227698d83708e73147c4b241c586e200240e281bd059e4de20a4c0f506e225942e785251276052439c88270fbf48b44f940f592ca0dc407a85cf8392227207ac5250d421b0441286ff001202f40578063028a052401b80f5206607ac96785810ae2) (ReplayFast.packedGroup 6 0x16661ba80f5044e0cfc1b044358316123a07ad1b501e90fbe806853a81eb10d447885230d72047c1c08893044e088c1ba925907fa03d419f822b04621a6c1f78598886b047c1c08893044e088c1ba925911e210d407a83fd04620ebca2142379d7e446c0a0907e844f23c41ba925d0fee0c84113827d04e6184c8dd93be844f23c48dd822706ea1fdc17c943124ba0c8419186970d32224c478838124b246dc21a9442844f0dd492e87f7112623c41c0834f236e0bf47ca8465092104860908227046e4602909d00b0225179e13e85e704e53b7e909941d1dbd510e23b83f0a88341ec1aa9176a863497413c832104b950860db8f08a77f50c412e5155888e455276ac52f1da94daea10936a9d8f10ec20f4e4b9d8e392a8e6c44b089247329d3c4891496107a9d2d3bf024a4e9a9a8d35104f9428604784e8a1174e947254ec7a142112c84548f191e23b1a848c5e304e53b1e883852691e30e044784e439d8e3a22720c13f20ed231e7209091118d245e12c8916918f231c72154319cfa0f1a6d6c7ff1b59509623b8fb8a84750bc42580cd1eb9461e8b48ad6a2ff3d4c75a4f579e12095c791847b01913b1e8b9844922ed0036006863083d33b1c0f48ece9d3f0b741464e8d8c6218cc04181129d17163474f4d8f819a035479740098012363a73fc5e51ead39f605980c303c90fae2f283eb249a3d5a73dce7d1cfe111473d4d8f9d163a42397c72f1b1e51046ce4e8b9d16111474640098012112c224917e801300248c34eab806e00d40024ea99d521114755541f81aa0742848c44b088e4242a0ec44924354b5e8fb8ebf0896478275ad2d71d6a51fc75d54198a0a4e9e20093a6a3db14448f64adb9d7e47dc22491ea95a72b6c5694b3f8a8a2cfa6dbc69707e136b6810834895a736dc6f4855915a52b6e6d68adb15a53ad6a2784451d69504e041848a8473494c70d41f7847207daa08c5010d353f0e35983771f85386670c8e709e073c0c35f53af9e7e4eba960d2c10f5d2a6e54d93b2a81b083414e40bf817e391aa03d3111931500e10690c0a433090c20992190476000a9ffc08100fa0aea9fdc0dd09914fa6a068b2c9d27227433f4b239d262c8a9f1c535036e4b529dac6070b814e9e91e8348a73b06fc202539584864d9442cc123023a21629c8c24326ca048c08e924910b120bea34882f221927664ec947494130fcc0858a08a7170b1443650e7a1ce32029bcc54516114d8e2238ebe856b0c0415a535f9d4a1ce29a8c2d704b942a6854934d8e524d4298dcb5d0a8a354215ac2b51d5a09ca98cce591c1e2e3e106948696cf1864930459f846610669b292490b3e090a202cb6703922e3a11cc4050832141411c523d8d3248f28ddd3bf237513c630c84f080470e2c01145178d52145a204c6170811382e26f8490825b016c09648978a02225a02ec05d26311efe1638e0a83a703540e942398f7e08e23e4c6a50f913dd61708f74a613036ca0f40a7834a029a450d24911412cf61fa85950b5d040e081935e954b2a940888b3ca36b04949df8375236924ee348893aa603095c1798272914702444515209a41248442238edaa5ff1a6427c84f70f4a0d2a833c54516612bb604a805492e72bb42a08af6917f4efc092875b117e419c1908972a5a3334c2a08cdaa587150c66b526da4da15042a18b92a55b15042a28b80a36b22fc8da529f869641e634c907924794a1659e8543199d49be58485431799496681087a5069d46d683c91b4a4832c1c2a28bbaa47b0c848108ee50ffd15d624b857501a64902902d3bf240903d61ba83810d3213e427b80f494d72bcc2a28a6aa45313bc40a5205824a22fc9f952038a8a2bda8f8c1e70371327e2a28afa96c3327c5b051bb86ea46ea84bc4db080e423c4c98466825f0c2c13e827b025e0b7c84b51bb824a0e24a408349236f103c1fe87fe90ff152443f51b5824208c411191809bf302546fc4121871244fc1a781210ffd46061c480570ffe0d228b4c6bb060d40462de9010a2bf02d4187459b8b3650641ef8fcea2b330ec6478395189944ee2af811d07fd44b637292368b4308d411280308b3f167c2d09020a24f0e249cf50e9818a12ec0f1858ea1cf30d41ca8c46838726e40df81c315e9404627f869a8adb40442b64ee38dc23b8a86fd41100051c0626d908f080e1c02861d07128511c064c98700a17b150457550978dc619ea104c2090c6541d618f836906c141c605893b4a0af193433c505589ea1a6a828c56710b5408609390209f9b0f7c7e650458ada06dc29f44e7a0f6050475d44d789ce135c0644e8f8dc23a3a340c6e10d0140ee2b7858ea06f15145ba50338a8a2d72816c0ff02cd25a61628969029540ae1b48928a0531a643d7840f23e1408608f80309fef07841b78309078d3f766438b01261e34d27decb630a8635727c0c25b0bf9365608e800293570b141e6483b88ee16623dbc64d274d1cbe6c7854f0ab2360a394d3bf117d13562a48e96860f0c1c687831b9b520e8c661430789aa0c1c394872f06360e8c3528b7518be4a140888ad88e5f1ca46628c1d166a387c0888a9e8e53325461786a506264ffc94244d5860e3a543948fdd0e5e0e8c62f8f91218213545f9472f998a30747d790c109aa2eda394cd09185e34447d790c109aa2f22183c729060e3ef474a83810746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408219bc0f506820c841a54323870e0af2190c5051c110716190822b038a0e241aa834d0d260d2c49f83231dce51d451881d713f50c8607a81c506961ca41c48355127e0c8c19c85a30642088c1308337079e17ec32b86550bfe066c2428346864307141c4835506720c841a64355824a0712191c1c5071203d413788be86430c8c1908697071224fc1a38479089d0ce69a681c581ea0ddc1a58339060e0d540e284ff004a093c12b92cd09ef160423f4257915e2cc20e2c5a30a0e1a4427b8fcf04a6098412b81c5070e3c647738201000610e4318935500aa120c20f43398a0a0ce21e7cf530bd23c8a19cc0f506720d041bb830706aa0d2c51185a3083e14047a985e90c5d0d561a58355004a03d41bb8269079e13fc59885a3211a105478c87ff0bb651b4457c543115e35949e9838f19ad22be457839b07464f221e7c5e7049e2cc42d183072766141c34884f709f214cc0b38f1905e2195c2a185e5118e04cc1e748afa66e32aa2f2c57d0b1206e43ef435581ea09a4137834b004a0ddc19c8341060e14042d185db26ae1794282946d1446002446383551662150c1e74881973e150c6ef447fa6d6422c717444f871211fc0268060869703d41bb8526867b4f7c5328678861b193c7494303949610ec017888083ef2de42128b9481eb07dc01280f507120c34310852103ce0c0a186c33d03ee0c341a583f3089e009469c434b8466244c34b834a8feb44bc7ea433d86760c36282844f061a03d429081f7024e047c19e86b91e5a044ca08430d81ea0e24093838703ee0d143fa830d0136047c227909704f23ab413e8e8d231612423fac1f70c461884293444f81ea1b441c381f70c1a113c3268e4920ae0804457444f81ea0e1c8cb81f7889e101c0fb444f83ee148c227833b86761fd2227c0f5089e0cf4093811f0a021ae434d85ef8b56245a227cf19089e17bc1118231000517be3fa844f804a03d41c381f7068a184c1c4827d04f20b5c6db42dfa39e0c3a13ac99d204107de16f8521089e07dc183823304e9113e07a85ef068a0cee11182311cad07de16f80f50bde0d142278025070e088c1188e57218e0cec11983890da20cfc29086b9131a245c31381f702120594966857d15b526367dc8227090211cc23c8f568bdf0b7c29085ee8c6f267401845ef8bde09d622782750826189a13ac44f04ea14141a5427581ea0e1c01286970642089c05991cf0c6e511c13a45ef81ea1fd408f8127089e0e1c0128c970c4e09e475685ef1d191fd64ea834a889f4f3416f80f51e32168c012898d089e4bfc28383f30fea083419d8e649eaf030c752903a9de3168c9e093dd0c691fd62278f19253d113e07a8389070e0cf41a28127089e290c12980250a0a17ae6db8272889f168c78c8567089e18c410091c304e5113e2f585db04f10b7e07a82df04463bc41188233068a083401283891cae0fcc22747bd9e8e430a227ce95195e2d8450f87f50bce079c12787bd084a50dc2274ef18da23f0c2d180250466402c19d823104460d1410680030ace0fcc732c69b0d3a32bc91993ee9caf0cfc28342df85be0d2c80590789c2b395c24742df9c2a03d401283870712049c08f900b02260b7c1398505239e36da16fcead24263a3416f800c9c2b03d43688fc30a4d36de7ca830f01d6124248bc113122e0204746495392a613ec29d48719cca21c488846378c6e451413a498d8dba3f0a2eac5930baa26342d84dada1c64eda68cc6991b6d32a63088e14992f08cc23549f38b522676778918081eb03d49d2948101e9253e6968d6f071e337a493c0b3016a196248bc1130c5202e448b48818b5245aa31bc2d9061d17be4a7865922be4bc22f6d0052465179e68c8ca90746325c6794437a12209f200cc60d232e193400c43eb840217ea1a3c6351d3e18ba15ad02d0aca47c207ac0f50a3e0ad219fc6952672159a0fbc0c324ba07da07ac0f5004a02dc05681e31b5a141497641f78c4e4bc207ac33f124e0c8415a9485045614840fb8307236e03d42c5931c81eb08ac98088810a0a249c190902106461a6407a81670da6288c2bf8eb50372179c21b89f2867f0cfca0c947c867f047c1a387a5067e088c15a85210a0a140409381130d361ae4a21869b07ce17bc2f683eb0c6e0a8413d4347a3760d1a438c44722250ad601282b51e7e02ec05b81e70ad621c4a198943130e4fe44ce487190ea15044384dada872093a1a7ca710a8a2be2181c237049d0bfe063915e856b0d3c17f822b056a183418142ff869e249c1918699064222040938dad01ea059c1158025263a1b9c364856504f247c413e832105e60bfc7ab825c88ff1ffc778847e887710eca058a4b018e08228cbc60d1c9232c43269196869f0d3c11882231b5a20ee200883aa2d745ac31740f5805a03d292ec0c301620c3a92cc0b3016a0a3432c86309593070c56445e384fa09cc2f18658869f0d1c1a791bb8642408434b86930d3250927abcf090c223d5ca1551b78c4e1fc69a8827888ff1a5c8c087fe87031fc434485b086eb150466a43498b524602113c28d001903d623f89d2804b441c1ba80f5044e08ac47883810692009404e91b58d3246dc28340f591e23c2c07a49178b523a3492686588b331894a2640f586ea03d448b822704561664347900ca30311dc31a500d8506224e10082550019) (ReplayFast.packedGroup 6 0x3e445e2421f804a087a26ac47909ea101c8979349036e15b210fc4d5192e087c1d192728e371c6c2a0854316251c6e5ff85451621087e64b8b0709aa49dc41186fd103a1e343bf83b319420a3c1c192d11efe43041068951167e1c6c13f927325c6426c0b9821f0a822ce24a8d277103648bc41186fd0ff2164c7e9863b1c2e21dc2b98fd70362017c4a8938a967f2cfc5c64ca1a4823ebc7bf4c97a4ee20743f78b6a984b168c5df4b07804a1b8c92a84d524ee207464b8f9124821dfc6128b06992f49dc40e87ef1efe2dae27a8b950f4a3e3a58ec3a317992c1e64b8b0689ab156c26a9277103a441c3bf8b6b0b462c742a18ca1074632b47c88f9714e932b65df8c32994332847c88bbf1771328660f8bbf89ea2e56a3692cd0c72447a5b5d277103a441c3bf8b950a862efc5b58f91184b3e5c1d18a7496d730945b583a318712dae2d68b6b0a3e45a2612c3a318752efe93b881b245e30947c88bbf1cd22ed2612cc27183e309470b84f522152e568838b1d963a2e547c88c9787462c225cac3a3163d2c765838faf1639135679684df06ba18e40f084d5035107860ec81e09723013c97a81289717168c42d4b6ba4ee208c37e87f90b26033c7e9844510ed2d862c98eca94fb29d47348a7c94df3e4460747b78c1a1eda52dcc151d4233b2528c5931f7d28de6338c2724d62a52285c38b0a1524663338918941742345284897823a225a101c025040527be05a90e893ab0b644f7499d804a4b220e1c3b303852636063945a92bf141c02a90de92b306cc1dd494fa0862ea2494d0ad28a91be616386f8922f3cfc27a885a88fb158423e912e922734046288acf26862daa45fc4ed271d216634a88590a0d22f61b78304911b00740918060910307541e3483b994233b41ca8cb28caf0fcc8ef41e183c2193a2f9c47928da450425d80c50a4914ce891936686ef179c74a836b884a2d8219fc47928da4504493833b895e50a2105c20b0d3509d697681128417082c2b34127a3564b840f9411f8b4614ca04dd2ad1715009604d836b063e09d401285230676009404d86b51d060c7c1bb900b0be6047c093833e8be7009404d86b5063e0ddc93e93830da21b3c131835e8677148401242338a8a15045c242279d5e473475442238fbe123207ac4fb08ea14fc29c90f3030a3d1c2464025804a256404d4025813638a4113836b004a047c093883b0446195a012c22701360c7c1b58e292706088c0128479153645ac11993a2804b009407a833a8bd747cc6d4433ba78a22041ca93d48467097c1318680844f089c04d836b1c52047c09385f30bde20ec11184190bd5089e04d836b2706088c714833b0466101c313831f044e1a3c962475ba3d64d8c8f04729882e17122cfc4250ba90cfe089835f0d36094419f43239c0637c2113c893044e473c13d42318eb600c207ac0f51c52026a07ac59f064608c4394860d01ea1adc12c88b08f4b1644928466b8cd61232394c7290462026c19186bb0e021e94293868104be0a0a41dc5f30c6d1e96394826301360c8c141476f96022ad41ca8ac68eb713ec5c8472981360c7c191913f270608c4093811f0be618dc32bc25104f209cc7ca8675261918de08986368be74a8499c4117911a045a284c47913a508c604d831f064608c413ac6b704b20d7a118c02501360c8c394822304621dbc10689290f4a047c6e186bd103a1fbc13a8fbd10761d6c01842759b861af441186fd103a1fbc13a85f327d509d62848a1f0b22195c13a47a5841a24a472b83f31b861af440e88230fde1bf42db93eb1f7a17ce3d285f3115f0e5469847a5872a34ba3b7c7290446026c191831f08f24a641a3475b8cae4bb41f994588e53026c1919383023e049c35d85ef267217ae9c18929063e00944ce902104a2082c4af828b080e17aa32bc8bd0a86282a305c6a30d4236f22f9c3950c76409c5e845e99e1218c22d4c591068d13962c985d6869b12ec8a0434b8c76409a1a0c54316a90c8e1b5809a856b137ca308e8e84af480c537422b94f6151452d409b8b3e095c04d94850455095e012809b045603d41bb93ef224e32bc00c8b61019e0fcc9cf825706824eca115c02501360ad4115830106460bec04c906685f7253c9ed8cac856b03d4012837727de009465782b505f642a45b042fb81361834724864d232e080426d942b05f64f743ad42b581360ad4380834a856b026c012860d1c9232c43268f19232e182c100847308f2136c27286d128560bec9ee80c9056a0d320a4ca3723a2112c0a4438789b621ca04dc59f01350ce62a2851f19b9026e01280f506ee4fbc012809b16c2009465780cf07e64d347c78256838b50a405989270411026e0e29205013507160e2809b067208ac1c38f19236a0d3219cc1c50136168c3098025080e423428f93b30a0e3c6491e81e70aca1a4427c87a502ce06e422786571e12134404684670912000c2f98338889f168c31882010bf10f3e07582de86ab0b7c13b43398c56082a0e2c0f5004a0d0404d83770a3e1dba04dc0f506ee07140128337269a03d41bb81c5004a026c19b93b304ad0cde1f98d388643189c9d3409b81ea0d041bb81c50c4e0d2c19b82651d5a0c8402491b9060e026c2c28927274e1214319425d818e097219bc0f506860ddc0e2862704ee0cdc03e8f95054a0bcc00685a90b56)) (q (ReplayFast.packedGroup 6 0xe2c147828b0cb6002c0b586bb004a0c04186931f06f63afc8e58f61058a00d4963430d80320a2c10f830128ea08342089469221a0fcc315867d0c1a17b200cc28b0032137c26d81b880330a2c1e0802500161aec2d6837b0a3e006419b916883af075c0ee830c866f0cdc21d44e1880211dc24443c1878206e2038d35900e10f06012828b00161aec48986230d860dec2b2881b23f249c47fe8f9107823d9c5fa839b17750c36368818f091a020c239830c886f02546fe436b851209b2145c21f06d602641c5828b2472288c2c5894e86d70a2c00586bb043e17e42d6916906d6168c78c802506f6138421b8a1709220e640eb81dd1e120b7c2ed44e1843e002c35d828b0bf216b48b4836b1e3227cc2d1802506f612f426984e1264615f416f853d107618e42ed483b91361af440d927110461bf440e877f0016197c41d91591cf22aac52d45db8b460094318837104021a441398e450bb5285e21b848d0922253c23984790a0a1b440c9858f036e15ba21bc5a302c210ec2428ef1086e3c8a21dd17f09110dae2d6802506f6189c4f9843b23d60dac2f349518a0a1d6a4a7c491125b14140cd47d9847a07ec96945f98a3e0a2a2f1c48d0c5e18d404786d48bb707ec11e45d38d2a044c0ae9348869b0d34317428b804a0a2a2b6c47700610a2e10f800b05161aec37392388aa708841168d95117113469928b3a8517002c35d837b043e134479f84f508f239149a492cd0dce13540ae86d30c6e484c7268eef051651b425687d920de178a268c6bb0d86154c293800b0d760dec26886130aca3ff48fc45539f22154c2a08a6f179e0e8c5dd4553980e2c745dc44d19036002c2688f910a06150459f4503988e30841c78c3489a3253c4a88541180239a45e643eb9d7e14cc7b04121a5da4ae423b81208017009400543c197fa2a0c6078bc5207a301a1d4c60108be17e217ac0c708e6082404ec473095e1222005c21f013a4adc2ad821f013a0264361881d0fde002c0ea81db05ea0fcc203900b077a1044a3a8287041a03242d990af08e61644257862e85eb087c00581db03aa027495c946925da12a443282f5050e1042005c21f013a02641c293cb146214c450b811d0752101c2008503006248e40898289289210441368635096a462c91f83c103fa07e42ed843900150ea610f809d146204741c2853127964ae423b803105122e520cad11b1d7e08dc83f8f61034224b204ec21f070a4a5c10f819503be0fac04e40a5a0a6121c2408e1b259a018406384af00563e3204ec09d043e06540ef86bb03b607541c283b309a2141c54d869509f21594030809500061b4c2a98489078611cc064828b14863a3431c8df7014a06a41d48faf1ff902962b68a6f288215cc05244d1813a087c0ca81df0d8620740ed81d502160474091818b0c6e123c85c849110ca30641458e8d0c7213420cac1950dca48dc10f45318246418a0cac19507d7101c0dcc6bb0a4d06560ca81b90d86207435d850727661a4429383eb09a218e41b8845f089d13460d48ffd201e3d945fa83a3179d0fae5378f89201e3f220cac21f070a06e40ca819b0d8620743f792970d761ae41f583f3090a4a747dc9141018a488a1f5c21f070a06e40ca814d20c61b0c40d9271103a1f6c3c692970766395c5fb8507276616ac06180c509d600348a0827f08d20fac268900f12a2426c2a08bcc89a34c1c7fe8a3711ea14c463843a987520e8c7b243eb8f1a3e24807909b075106e628289f3043e4f2c091811d00622d14521811302160e1436188230dfa4a5c35d852709aa159460c84d10372061424884bd08ca116c1f586390352197c56943eb87d618c2268c16909a246242e94b4593e6087c9e58123023a00c4089810b0a021aec35c86c3103620747dc93f508f23a3460c863903523ff48078b44983315b45378e0f1de92fde0ca92230a0d2ed606f80d71d752e5617e8410968b2fd44a843a9979e2f5446a8bb511ae2f641d48bd28a7b11e4a36853d1e12450229ec47902b614f22a9c4830c6a0d1c317828b095e3c2432c44c7a17205a21d4d277103648bc34f855311ea18ec81181b12786131c1d4929294df29bc6404aab94fe2f0460190b117f515b62b68c2a843f009410f4a9d9e8617447b649138a3e135210fc21f168a2a7435286bf103a1dfc5fb8f9712260e3c1cd8abc92271a9435f881d0efe3e5c55583a312252a765a28a9d16d720743614a9d953a2dac5fb93f7072a4b0a5b5c77f153a2fdc5b5839525c604445544b6b8fde2dac6524b338f4a2e5254ec21f196e324c5998e1f02222a725a2c21f16892fde10f8b30971b164c7804b6187362d661c78d22968b2d145ac839b071e30fa5accc2b072a30625a2cc1b18a12cfe63b8c1f07363112026cf2d09be1b8423c86d324ca1234026809105620aac33f90010be2057c327489b8d3e1a942b6889a96271b8474348cb8c1a415a2e6ce771749087e012821f0b9a156c1c1936f0da6232c860820d270e49b42a284f508f24d249668d2d036e39a44518de71e123c8a465c8cb16b22d1472c820d1cd2228c5cd926d0b4613d49a492cd284251b2583c27f06fd274e1c1939e8b9b274c10f8f91178a2c6c35285cd02222a0a4e9c21f11361afc40e8c2d0b531fbc27a84791f1e274c1f9802b0b5216ba4a8cc0b17762fdc5b08bfe8adb) (q (ReplayFast.packedGroup 6 0x1962207cafb15460e6c56243f992f22b7215dc28705750fbe0cd8df703310fb6a3183b502823aca1b0d0e31c350ceea2b8dfd0892293217cca77150e2b1c7d78ace8597193c21e42a59ca6436422490d484bf3d6470384491eb9092602c805f1d6d05e614181791d06149a0bcc1790a4e1ad4128806d04921b3c12f85270d6a0a94091811d0a0a00c4417936d259e0fb2152c0990da244f40cc833b036644d4410425f8a4e092435a86cf0da2097c28282cb054a43ec1b042a5a6da095413e88a32316219470a82a50c650b2e29386b50922012409492a121c9097e12c85270492491c21e806d03ce1ad436786d104a20cec2b2911b12d60b2c56d83f904be08b445c856700061ebc07784870d360ae417c862907dd0fe612c843d15b6079c128833b223609f48c5943507f2159c27f937487f310f456d896b0aca079c2838bf7090e03bc17c83ef93ea050c75f42cb83ce0b2a19dc5270d6a2fd2165c56522361cbc75e8ff1028621f2124c2590a4e1ad4036826704c651d41658e75087a14141fc936d1e8e0ceca3a81e7051e0af415b848f267a18ac91883ef049250cc39781e710e2517c51342499faa3af47af90db04910fe6133826328ea0b2c2828e750a4e1ad4248833b80921ebc1b042cb84c6094419d85f905950cee133826328ea491c20a87af10410be67ea82f8861352240a0844720ed0be67f88f5f10924462154c12314b50656257865882f309644498697104101b6098899f06de04c403681790ab6065417c827a832b0dbc0ca813080db04c4154836f0c3a110c2d6840d213a3afc8f0825f0076472c06b806d0e0a1eac1fc42a986de04c40bc855b05520be61858cb2855304c4154817904aa0dbc2f682f9273e135c96e42f986de05e42ad8cb28597015400142a986de06560bc855b0c3232ca0bcd0a50a4d04c607a851f026103d6098836f01ea1adc12c8aab0c260a2c17e8279081e08f207ace3d06760aa412f826704a20bf4098820102f2048c08e80310616110c1b78195018a06740ea923f01ea159488d8ebf2352452c8fc91fd0596035403c8039094e212a0cac1230a0a047401882f906120dbc42a84332542225c432846682f30c2417e8fa708860dbc1d98441223606540bc8f6088830c2c1b79253247e38221fed03915010cee311813085530dbc141836f02624a84918825506760c141fe93f3092609f422082a900191106062836f11020f1c918828f27e639d42208e6f036a067420391e123963afc8f591f91ec2010406b82c509461d52249c10b06de0f1c44085610b32098c70080491442439434e8f8b1efe4a1c93943fd82620cec1c1836f254248c412a8251078e124c13e822d0c46200c0ed811d01920ff49264803a4a639d474584412641188e1b78bec8927098c4d78e010316494c39c433b86de4a849188251180209f43118892826338a4401833b0262124a414d173094645e2249c36f078e0be418586e52132189c88d849306de20a41414493892610fc32c91eb094a47f2414c20123520b2c03c8ebf04be452c01c80d5034620a4425933f14ca050c4a88ff2867738a42c08589026238a40ec86e506de4264401833b06162154313849323f206c414188299d7e01648fb80d90402097c8d4914b00f20b2ca0d803925f21c64a1791eb218e4b5a19dce290dca0dbc84c882910060ecc19d8627239609ec13e91f923ee3afc16280d7040232840d8849900b246a443c8079252538a629388038a420dbc1418e8304aa417c1b78803289a099c1e392530cb238ec1008e09a54218c2701d133226e197488743ed8716026495c80f5032e44d41f64dfd9e6a42d479a8f251f4507a676b81e90892112c8ff4df7836643fa6dec8b9056d36de35b8e6c9b2f365c2128de0844f49ec1134db58d6a1b7436747d78fae385a69cc99314ca431c244433f8b3a0cfa659c59b0b3a4032656cfd30ae6385a652c6191ea20c2c371859712323ac2650c04b1e0924662ce8918992f042c89e4c938d461a846da4c1b8f5e404220bc9f30062168420b846a8b371adc30382590b364dca60cc59d28d916e62dc8858980308f449a8f10963b1514965489b9136409a4acc3850791193e73a92f286770c2c2f686e51fee193c9894209816a11cc19d820890071b7c1c2944d10060a0a2b0c84d12b111ee1928b1c87fb11ec1fe8e2a8a4b1584238852497ef4234772924c874f0e941d3886c89a702d423984d3285117be2f786d48817102c04a90b883ff0c9412881ff27ea503a2f7d34902ba17ba2cfc2150b3d08c69d98123023a044c1184bf589ea1b5434b8360978b11dc95c440f8c26096435b840f06be09e434c8f1090771adc12c883a97732fcc10a8c5e85eb42e417a90a124c91616025858487333d4c1cc848e972b4b9ca2c4b4588f23ee259fd14d22a2112473d4b1d84424a3a36ad2cd28da19249a49071036e1b52576c5eb1be52aae30993d694df13d41f74a5b882a2bb2521d2cd08f20d3251bc9210a82246a50bcaf10a822bea4a7c47924ca42e41a3801f0b0922c63f78eeb1e7a515244dc63905ed223634f8e669077183445847b3861e490c80345f9812e000a049c093111917b60ec83c68bb7096c1af453d8692100423b82a9091d0f06974924b01910cde11088610f6622e2186c08127e10a2e192825106bd006610f80190132) (ReplayFast.packedGroup 6 0x9434f86bf10461fe484e857b1522215c8c984e5083618e431d8a950cf61b8454780cf0a8a0fcc2a08a5d04622a322bdc0250d3e1afc41187f9104a1fa41ca880309ca18e431d8c3b0cf619f437084bd186a1b5c2bd4803872a427461b47e7804a1f9c62543ed83760fb23f3c025072a30e23f2d09d00323124611838f186d1dc6130826906de1f94005909d0ee104de00f81368fcb00941bc836f192230a41d18c3c8ee30dbc012875f9846321c1d18c368e2b3b042e88ebf04ce3a22311c5290ac90d1e012924900d900a6372836f21320dbc012806d0052020c95083468bdb189c7f945978246159a0f5c1eb1b4d0b262ce936483d70b245b885ed1b4a45bc6a488f103d645bc6a488f118b617b46d29277103a1dfc311820d0b2d188e8b78d4911e2316c2f68da51a1a521c70f4597a6223432164c5970592367c20985ed1b4a150c6c893b30216214c68642c98a8a36642f68da51b4e3e445f7855b059235222f6cd0d0a42366471c8da7072a23ac6a44597804a316a0f5cd9f1b4e316c7d78bef03d608348438d0c83d70264700944a8207188c3af8d3f0e2a361408186e303d60c2c2cb86191d623d4448c41eb8ee2040e3af8d3f020623ac0818d891b1a362c2f68d8724ee206c91788230dfa18ec818875f1a7e4f0c65682e103d6360a081cd891b1a1d7c69f87151b0a0cac2f68d870fce396c17e822f11a61f9444186e51b1623d4121854902061cba3f3cb6d0bda1c546c28543067e36023f2c75f24aa34fa3b8c71509e236123afc75f1b191c566c68d03072a340c2f685ad1b1a40c46c389cf139634fc38a8d8b060e1afc7d7882317d20dbc37e8383074e3b146c443a791ea18ec32f83a71fad1c5668183150bda361c46282151c762fa2355c3790609046680781188bdb17b4355905f1a7d1aae2f689d10d5632e401287148c47009462945ed9b1a1dc46c48623051e17b431c89cf1396362c34f8fd703521afc16281b110461bf432f875f10d91dc632685ec8ebf0e5468146238c4636346c2875f19720e6c69f800b20be362a3afcbe9004a314c3118d851b1a27447d78d8b0e2b18441b98db502f1188e2cd86231b16417c69f8cb90d570e6c6c64623997200944568fe118a517b62f68d8b004a314c3118be90d563e446c246ab9fc600946298cb906261c542f68d8b24ee3632311c4310bda362c8b485f98d6e096408f45ed8b4632a47a98f228b5306341c644e398be4c4468844d58d7e49dc3508da284774aa46204229847608a401844c79d5601aa202cda91a960e5468743c38d1e1a5c95192a086eb017c03d849d25b50ce61619476838726e40e181c11ad10bd620281c1273a35aa150c8b50a0d07ee41d801883bf39145c540a59d723af42978e528097012c26d8437014a01862ce93b08097077c0fd82a1014a0074029804f009610dc85c82f50096013c00e806085eb138c85c8385051a030c0b490d085430bd480c41df8542137c21b81de85430bd40fd8025051a0a84061865123aa454c05289350ebe00742638efc85eb1b6c31081fb051a0a84328867a83bf1864052c1fb004a08f2008c5a9002233ac05286e31ded029691b8ef680230ce45a181df05ea0ce45a18cdd19de17b465a83c31786009461480a5246e0dd40088c9687870bd41f98cef0bf2188c671865b06722d0c23c910d097a1f9c6738f23095e02642f68cb509aa48dc70d850522790bd632d833916860f0c23c92b909aa0bd21e1c3390785188e32d84790b3a104c32285c525721d522d4c339168515865ca8e16867305ac2a285610672337466a8cc308f213d492592cd199215242d48ce7084a1aac675939f09be01346ff9267091a50a45e183f319c6038c31187e50b6d1aae6738cef0cb6451c8a0859d19c516a62a28cdd0ac2335427a92cd0ac611e44b18f2327823c2411185a901223bc22d4c16b0b46258c2b08cd526ca11e427a946d259a338c9e08cef0c72158c35583c1044620cc04885a88eab4cec4c693dc8c47085431146ab8a921aac36c45618a82158466e469d92aa10e2327d19d20b614448cc45f98c7218eca138ce68ac3150c1e1c1df16850dd61f984130bf1029604283f3080e104c2428cc319c6130c880904719ce09fc9a9401183be33741c28bc312c6076c0ea8011010a4acc05283f3080e104c6618ce3098633bc880904719ce09fc2d185e8814b4ecc1ba401183be33740ea8aa70ac206649118507080e330c94b80a50da633ac1e180108ac305fc0ef8cdd0a82398c66a41df8ac2077c77b45618ac20e1477b45f9a02a338a2b0c5610bf212442b0892c8bf32a9c32785890b0e141489692810bf1193e2c3864f24722f0a327c561154e162432781251852328c08584df19d612f44b1869d19c621649b2820d06661e0c37e9225225a32d234ec4df19d62a9c25e85610b12161c32781250a0230a44588809244a48dc65a464fa4ea00942fcc37b287115862fc8561154d188e0128c288ac31584012912d06f5158604c912d196a0094614851f0ac117e6553912d004a0dec2fc8191144517e62c494388ac3330c0428bc308760fcc2098ce3042a15849cf8ceb05ce0a7c3b894548bdb43dc67745618322063ca1c44d78bc24f7a249c4951061119e3d4835280274ac437a85110946004c1df4441807601ac40280d521f910ce87189271c0a)))) (q (q (ReplayFast.packedGroup 6 0x1cea043c0e522ee00548bc80cb011e3cec03a80a721ea039c744916700b200d4314808713561c3a053c01522f2069407291770aee06ec06580a7210a0732053c01522f203948bb85770932219406589fc811f03948bb801522f2038487a8577019641348428fd90e964be42ee401590ca03948bb84d121ea068c00a91711d1219cc220803b0e0a1c44047884303963cec07183b522cd023e84f80a71e76134487a8105217e05b47e580490002040400a91710ce60df443280e51d12110438187a9011e45dc056852906a645d41f387ff0251041600a917110ca039426886731d12110438187a9011e00048bb80b1020a058c4098646814f00548b8886501ca13443398e8908821c0c3d4808f21ea00048bb80b102de029c85f9175020a058c2948352811f05ac00a917101ca45dc7448673107a023c79d4015802a3a22053c17508d9005626890f5209a06843398059000203948bb80cb0cee45cc24b80a701c6459c2aa92f9287e456c103869300f601dc8ba90bf020a0052349c4d121ea19dc8b980a701c6459c0729177092e19cc02c93090e061772339d08509a302c405980b50e723cec74480ad0f2e459c00084d1052f0a3c14b82932272456c0fe828c8c8f14a4323462980021a4c34c80b3051e0a4c314464786a645d2314c4bf22b51776744855590ca4d1a26bce89027e18a2267c49522e911b63398fca8003000479d846d22e63a240729177092e21940658b3b006a1c1438687110fa602242a284c8814f3cec74480e522ee125c43280cb014e1f3c26480e50af245da000c86501c23a2487a9085268e1c0c000846d01c242141be917121ea038c8b380e522ee45cc24b805f10ca45ec23183b526120f1c4d0437d81c243d407191671d1203948bb9173092e017c43280cb007601ac381870d25f21ea43e9837d0cba45f40d1941b094350b48ad862b22e90df6072917701c243d40719167092e017c43280cb12ba133c8ba857103f242fc03b819f06fa50fc250446d816a00048bd845f1cfe42ca000c0b5000211b48b9917b08be135c21f893b0bb911b68bc846d22ea02c405980b501ca45dc2bb90f50e723cec03a8e8900b2039c8b3849910ca2204149915b0c5645f4163865d0f7e211c2aa86470fa1220605880b3016a03948bb857721ea1ce479d8e8909a3219426887e288db03948bb857721ea02c405980b50e723cec744849907ba219423688550f85029e0dd8865014d212e2829170814f4be44254001a2f2029c00044a1894245f242ad2f91675029e07291770932219405387cf25f20b148b380e301ce215479d400181ca45dc8bc849911023cec07080a71d1243d4072917710ca032c8428000814f2194072917701961322000c0590f9e1f2c97c80a7000201aa440c0e522ee45e4051c49910ca028c744487d80b23a2243cc7a92859219643280b510f240d48b8487981ca45dc438c44b1d1121960728e4290934ca43aac1a120991286315915a81cb039479d8e8910ca12849b3467382d605bc85f80ff0ce51286250917d01d243d407581a30eaa116c26b827a8eab45cc384874d10ca3a2402c80e921ea039479d80eb22ce032c3aa849d105245d42be81f9217e0ed495247558e0601d498444a19d12039479d803501d2032c3aa84a1140a2124842806a909312848b984a510e245e40759167058e3a2402c80e51e7601d407490f501961c0c42487eb033e42fa250c87122f203ac8b382c71d1201640728f3b006a03a487a845b10ca3d4c8ba84a11fb642fc424936690e303ac8b382c71d12039479d803500ea03a487a80cb094e069499f886581d2421242ace89109742144f648498e0603ac8b38e8900b2039479d807501d243d498480b1016602b425091750a6a1f7c92b475588aa45cc25280eb22ce0b1c74480e51e7600d403a80e901961d54842933e8eab03a487a81a522f215f483846298a0a3f2a0edc1db118116ae23c875487c71a5c34785ab0c520f8c1364403813242e427e847928da512431986950d2e1a3c143934908060f8c15e4831833209fc719480f862a1b0c42989cd13d10dfe971877d25de0c541c5826d28ea09fc170837f148205340dd880e89fb057427e93488213278475288c102110bd617a8aca8387070c56445cf879a4dda201d10d0b9e14e2114c82f023a100c2ce8a1d249208a41b580308807100c5e2482fa4924862410c11314851f9e69b87e71be520569718b8f2621200e27a85088fcf1f946bc4617a032185c89d47e59a6e1f9467383a31be51f960128a4700d91dc68fd91ed21011d4e9f78019195d1abe35786a719dd19f61eb8eff20d602222bdc6950d2e0422272c1330d9a0fb622183ed218e299472543ed8d9a425218ecc4718fa0b9c5d442318d423ea4944421b804a08c4645823f0ee215ec64391930d42098435f88230ff2139425288270f4e2074628826504d22a641f6867d04361a04647421b804a322c64385930f1a1fbc62889371266287ca2c8e250c7a011c61f83b724d20e4c96d93290ea64b7c10d93bb063a0dfc40a814d09d614b49a48c768cfb18e435086bf104e1e9c6288c810cfa323c7128bb328ea3e9233ec6bb1c9e19f22bdc26104d24272118c69f004a1aec3b8826504c209a411f86bf10461fe43f282510fce42741188c4909ca18e431d8c4d0cf619f43708e4e8463) (ReplayFast.packedGroup 6 0x45cc0808f5280b3413424b80bd001e05bc8b88e89100a1c0c95892f901b2016400083bf22f216040fc8891217e0afc03b81a725b502f601a81d91f9502d650280bc80b705bc02d84431ea6281202dc03502de3f2c02d90bf02e23a248b8804503a1016e03a80351f96003c82680f1085e45e40d7805b109e0afca2291731052144407292bc80b741342179179035e00d47e580f100b601d40b79171008a003c000917701a607f424c917309623d4c4608443057e4a4405a41fd888a125c0e6c3bf0a221ccc3dc934e82df00d47e5800f090a3cec0e69173090245dc0f280d302ea05c487a90bf1d12390c2638703209a004c2179178810f12dc01a8fcb1ea6110c2b78087036e06d43a487470e9e42fc87a87110fa605b40b7935d22ee456c31584c9093645f20f2c0351f9607648bb80d3006a3f2c01e800f279d0766078904c83a3003c05e41cd88ae3d4a0e5c46322f5062e01a8fcb02ea00f4007904d01e21c9c0c5419d8db6183447c418b806a3f2c389851282df00d47e5848302cf144c79d408f8a224132043c0351f96003c0da81b7209a43d485f816d1fb101064029359092500ee25b84b8806b212c0438e8903163cec01a80cd001e023c8bb85890afa43d48bc803b22ea127c1eb816f217e01040ce87c2808303fc8ba804108de14a40b3419da5f24d9a0b7c16f0cf900ee01d819d1ea5023e0ce808e8317000404380411d12003c7d3818b227200e40e591770b1215f42418a2321ea45e48ba82b1055603540d2849f00f6459c8ad82c1267d072e043803b097a147c0d5c50524f5062e043800100823e9c74482b30356288c8bc91770932062c425403b810e3a242b89173007645dc721849701b2132405387ce835715fc981403b9096021c2c490f50afa45e40d28e8901aa20a40ce917300be15c40078447007601ac38492f90e9a507c43392db073a2b620cec51f010d062e0438571001e1c7c4024041801e14148b8819d22ee010479d818b21ea061485f819f010e15c40b580dd039a1d2c97c88051d1106760208f3b0322288c0434163890a133c26440418082212a082d17d058e459a020c04101cb03347444041810e4134020816b0ae2003c744883d22ee162487a93411fb102f64f680cd0ed102d6744800f00dd01c606e800f00e1029e744800f2205021e04391770a0a45c40538e8910e2003c01d88050e0a1eac05e810122e5029e04391770a0a45c4047c871001e3a2401d88050e0a1eac05e83f722e60f5c7a99174810f021c00785051d1245c401d808f014e45cc50280bd0f5a1c344f6806b1e76035c8989166814f116c25586d3031a079c47880a3a48e10e2047d1711d12000487a80d50146023c502917b095613a4293860914c9021e04390f500021414744917101aa023c0518a0522f612ac33884e881470354047803b001e01ac38287ab017a0fdc8b983d32645023e01d800f0886116c035917301461c12043c0e30a0a1b44043947b1c35021e254843524a5003e05a8f3b1d12003c8bb901f21ea0004047872d22f24134053844308b611848b9882922e2144404340a79d12407c87a8001001e45dc2c4808f03ca079c73e80b51e764db418283bd22ce029c3f18845052644e49ee915a814f407c87a8001001e45dc2c4808f03ca079c74483bd22ce0b143969179033a02d479d80cd00b201d438787eb094e45ec16d917c811f05ac80f90f5001e45dc2c480b51e763a2401a80cd014e05fc0c690bf0a0a45c4a3d808f08864f42047c0b51e763a2401a80cd001e45dc000924509d245e4254808e81c711948bd40b59d12407c87a80b50316038a05ac00f22ee407c87a800127323a2402c800f22ee121c8b8901f21ea06740d981b5217e45e48268077027e3f2c89891670906035c162917507ae127c9c08efe801f0004082901f21ea003c07280b503c503960729173203e43d482681b522f2144425e8e430a3e040a05ac0b5203e43d474481632566038a0b1c001203e43d4082800f03b21c1a007c0e522e6407c87a8001020a079482681b522f214440d990bf00ee067492981e71cfa125c02f80b5097a3a2472180d9027e3f2c95983bd060a459c3df82c522fa4b6c32c92d9001d041605a901f21ea062c053cfcb014e3a22072c4bd1d12039493d810188be45ea072c50501c7029c7e540b5816a45c426b904c816b21c479d83f3097a038ca098e890082407c87a80b508b2222438287110a8a210a071ce8922ce3cec42a87130f861f3c3f18e35052612848be40b5893612648be884122f1028e3d580bc811f19f48ba408787aa4dc421540158c5645f2000c08f210a028c79d8e8900b2038c8b3801522f2023c87a81a501ca45dc2bb80870932000443280cb01624d1c38187090e1a1d343e993c703a220ac85f82e506c9028e00a9179011e43d407291770aee028a047c001016a02c4059873901ce3cec8b38297011e1c4c05880b3016a1ce479d8e89006a032c045408f811e3f2c05880b3016a1ce479d8e8910ca4be44f680a7827e4132047c087002a45e477d90bf0356000404781fd016202cc05a87391e7601d4744803501ce459c0729177002a45e424c88651676508c38282c10e22456c146828f0fc5023e05880b3016a1ce479d8e89006a039c8b38865019644e41e28b3a810f005400086990a76021c0b580010162)) (q (ReplayFast.packedGroup 6 0x48bc7e38639207e154409a851f0aca150457593610b4607b42a080190d6e0ea412d905102c611947c281678a8a299a0b1c6b723f217dc1ac841b0d3613ac3ea413592263942082c4f50a764ecc78a8e3680e301c454a8a9902c62a240828135151e130c0b38a930d66184454589a50d52201c31c85a31dce32a40f6843882cf2a643538163151201c454a8135151e130c4d2943a826b1484082c16315122a5c0828a911e66104c54981130269058e2918a97020a267c5484135951601c454a8a99151a4424043c7d7224101c60438071152e04145b38a90810f2974043940880e30f445438071153104863669112810f2d9c5488087020b1aec0828a98822742e427a93b3011e4d22082c5ad152e01c4543800b10ae04c2080c8a10b72171480182350006047420b40fba37a170a072c0250719038e35386ad1b8d036e12f82a502e24baa06cc40509aa207440d877f245e138c7ef8d41072a3412069cbd7182e0e545f340cd83620eaa064c025184d029e347928c813f027c4958c8f014e31f405a8ffe817b03fc8eb40a7813e44b405340b589ea13f45df8e450225029e62683951875028627a939a813f323c93b881b27d248bc27a809f2736320a04fc92b0b5a087c61d839502623132047c04901fe061409440878a422a5a038c395150901be950821b06cd01ae5bd842516e5017e34a85bd0a0d016e2ac8d5c80b34ae423b812106860dac02b404587160264418826c80831a8478185d6806b035c9dd803907c900565da91ae80271a84357400f816e06dc2bd80308003003c0808000801f0004007843907d2005401a8506801f00548b88e890002004c8ba800f095612dc8bb91790896201402081030e06152c2334015800245ec16683df218e001c21c4001a09a45cc0099175006a3f2c0078e89006e016c00080450b95000602d8059006a3f2c744904d01e2004c8ba917307ba127400784431c8645ec0009179077e38c43954001806a3f2c078800121ea004c8ba807b001e414c24380151e7603340d692bc80b70164744904d22e6000487a851122f206d42c0805b1e8e390a02dc0351f9600dc009917522e60f7424e800f00b645dc06c824100d5016e8b9800121ea004c8ba800f247614a424388171e761f0c97c89ec80b300d47e58e89006e4134078801322ea45cc24e800121ea003c8b88a05039a45e402c9177247614a440b87c325f201ba02cc01322ea003c40288790e0501163da87b9249e1c3404f91b2800321f4000805922ee15dc06e801322ea127c0d2807b006a3f2c007804502ee4a9a022d04d00b200048bb857701ba069401a8fcb001e0b4c8be8045257e1d2c3b14045806a3f2c078805b22e20114000800f077e3f348b9405b80b2004c1f98488808b000402c91770aee03740099175093e00d47e5844300b645c402283d701f5016e2218059010e3cec00091770aee037405387cf02c5016600081a5002645d401a8fcb001e01c48b8804500b2016c221845b1d1245cc06a806b25f20dd202dd04d00b60354744405b806a3f2c0788059002645d4000849f034a01ec00792bd0a22016a02cce8901c601c40098059140a45ec255843f0bc23c8a02cc071006a45c4000805900b745cc846932280b3003c05082bf002645d424f8e0d0b920b148b380590cde065202cd17d0c7a45ec0f580158cea199c0824001a2f2005402d8e4322f201640099175002a45cc1ee849d00be01ec00084ad0afa13a43aa917b0cea199c8b3917d01b60b1c718932880b745e401a8fcb001e016c744803701aa01ac3828711011e121c0b3408f801e00d47e591791d1200dc06a806b0e1a1f4c38193a12562004c8ba801522e6127402f807b22ee021c79d904d01e2068409a87eb011e06dc85f83a10f35023e03e801322ea12741ee86f5085a017c03d80010fd60afc06484bb22fa18f42654087806a3f2c0ba81e480e3121c0c58f3a80b701640099175002a45cc1ee849d010e10b402d808f00e2035406d916723161c52038c08f095a004c8ba801522e612741ee805b00e21d2439580351f96017c03d800f00021d5499482bf209a03c409a80b500fa03240db90bf072e4bda05ac013091d023e0099175002a45cc24e83dd00b601c43e68087085a017c03d917701ba2574424865b0b920afc31e93bd22f9021e0099175002a45cc1ee849d0f624b643e780710ae215f49fd917680e31f0400991750c4611ba02cc1cb00b2072c02dd171002645d400785710afa45dc0208e8880b3038c8b8801322ea003c8bb8e89100a1c0c3d4862306a500560808014807741142b24015896e10e41f480350cee141a009c0351f96016487a80131e7605d40f2944500263cec02c90f5006a3f2c0ba816f22e2011400780b51d11004e241917700b243d400991790aee126406e805b099201c47444013802645cc02c90f5090645dc06e80351f963d4c00a8443217e3a243e38529268a021a00ac1b70075004e01a8fcb00b243d400990bf02da067c03b848322ee003c04782d3002a4c52047c49700be03742bc92a68027004c04781b70971023e241917702de45c4222849700b243d406e91790aee13243e792d9011e1f12009c48322ee05bc8b88445092e016487a80dd001e12cc8bc857709921f2c009904c80b705bc8b88443088a3d4c8b9405980b63cec241917700b2) (q (ReplayFast.packedGroup 6 0x16748ec825a848331fc32d90e704b60a5c63d85a3190210c463c824105262ca214bd0e704b61724350829685b3096c71d90e6859b0e8c0cf42bf996219342d18e5f1bf63d4a159c5930c7620cc41a88370fde1fec37e945910ee111432f425ba1ce05de49082bf00da096c63f81770c36315c1598c7b18c6109463c82cd18fa3204a37914707e60a047fe417798420acc63d8c5704b631fc631842502ee2a3a166c25b18fe188412d8c7f05663a0c1668379025d0b3612d8c7f1d06140a159c2b321cd0b061ca819e857f096c2918c7e8567096c82f8c7e855f1afc40e88230ed61bf4057d221015e409a12dc25b18f61a8464082af18fa0acc35f818b10460c7437e81fd1fa631e425e8413124221649b28235044a000c08e84e10b410ace1598c79055e096c19f8f7e8567096c1598c7a855f096c63d82af16ce31e4159c0cf07e60a047bf41fd84b607f400542af9902096c63d86a112421afc40d92710e02315c05a8c6d2242318a152c11d0c6d096e7998c7900323ccc63c86bb1076096a14bc19f07661afc40d922f10461bf463e828f123a247c63d8c811c2e18ec0d883a5278621b47e942418a862efc63641fd98f6404c41186fd0d7609041f981fd1652150c7c78c6c83fb3b3410686bb04820fcc0fe809913b23e6c63e41fd84b61b8c0fe42938d760a4c0fd825a852749dc40d922f0d760e14490883b0b460a4c636809318c63f7c31c81ed28924142149cc7f18fa0a3c0cf83b3123a247c6408293184a31ea149d27710461bf41d3425b98fe16b412d829318f6168c5df8c80852731e412d8241051b0fcc140c4f5276642e47c781852691096e63f8c7d04b631ec6408ffd11e9096e63689210d6e168c640927710363dfc91789f303be1a646318fdf0c7218c410083668483033c63f423f8da21eca0fec36f061625620f2c58906c107668398eb3027e3f9a0eac1e713c21624763419f83b2051c4cf8d2503aa067a0edc10b1d8507660ec81470e0207320ecc83b039b073469581d58a46051a0e6cd29004a30d40a381cd19ee07542038d130d461afc40e88230efe1bf419a820d24c634947c88bcf13b23e3c93941d583aa042c68986a30d7e209c3d381db03b234920edc061028d07660128c351f2243044ee8bce83ab0094a008c34839b00944c3806c835f1b347f74147828e34ac0118025186a06bc98c8c9a835f008c79980231a4e06bc6948619028e34ac35086bd103a1dfc84e820d004a30d419a810b0abd06be68981471a561a8435e88270f4e206c938881d0efe1dac1a88025186a008c68384250b3a0d1c9b28cf7041a08bc1978335179e1a2c1738e250a36143414f40239566009469281471a56341c61a81af19ee3e443618bcf103a208c41387ef0efe1bf43d380231a52430459e820d043208440e681d193b228244b241cd8d86209c3d388250dfe20743bf8745130226145a793690222043c1db81450de206b42a187130e7e072e422815702f9008e696865b1a0e34940128c35028e34ac00c81af19ee1b0c41387a7104a1bfc41187f91f222f3c4c089850d3e0c04011820d28ea4bec5a793691a4e04441db814b073e0e7406b87730c86108c8f140238d8620743f78f91179e261c4f48e470d12042c08885b3211a2d3c1f98553004506be0d780251a4a051c6958c3503962f3c7d78d2c839734940a38d2b038f22f400c41af828e34ac0128d25003230d47c88bcf06de0bf4860820d1f5609641404147804a051c4c381a586e605e20a3c14720be0bea0a3c025186a06943128d071566349c64d8d13028e109427241a59566148c6898d271936341c2128176834351643f788090fda48bc31d91011c2e0e6c46f8660833f00646954147828e2aca0bbc13307da47ac8638a6525ad051e6898c9b0266051c0d282fb02ee2d3c4268111205e0f2c1e3819f07060ee47ca82ae82ef051c2b282fb034a0e141e581d514de05dc0d04147828e069636f82fa828f344c64d813321ba0cac35885231a0e06945a78f9702221cd43be8785033e06ec3c486ff0a0a39d41ab814729120c2411f844b264651020d2cd2d1a26069468d855920f906961dd912f20fa3d4c17d86d70ee20e1425a83c907960b640ed41a18dbe2acc0cf8111169e0e141e483bd0795067e5598c9b1a2604cc7c3418b8c763f5a0bbc38502fe0f2a0baca9d1ef9058e0c0935e826b44ac89284471ce1018630e88a080bf148c28f8407004a017c57c81132011017e02f81350a3e244c4b9405f80c2102410693b1004a01c4723810b00bd0186030851f14d64adc3b7806180c2147c2918177004a01c40ba8a9b0216214c0b1417789b6101c361881d03f651a40b6900f14f905d62a0816682e3150455883951585018628f8add245a207409a8af700c22bcc1c3908f08f205c453d900f02d905c6573809914d105be24c82c501be173a09ac51f026a05bc57a8afb02e22acc8438071072a0e8c5628aa30d6e41d20b8c1350a3e267c5798afb041a2acc0b88395158905c643a800b0fee01b20b7cafb11ea15248a7904e826b00940b781350a3e148c0388abd038e285c0858a9a82df04d4572416d804a01c20b1c54514c104d609a840d0d3e1af440d922f26e618140b1859d1f8e40fc31c946d2179058e28f8ae112263f5447a41358a3e04d44898924826b244c34f86bd1036) (ReplayFast.packedGroup 6 0x3ebc012937b164107a60128f91052507867c88545074104be185812f0052137c85386e30cfe07841e3412f825e3c2c293401b80364f82097d0691d06188409740bb80e24b8c18440b9874e0a4a041c081010602e405d88ce83ab02a462e416381323854a344139a65e0af208fcb3f1cf6112c8aa4103810615b2073c53d0061038606b82c324b60ce206dc3f31fa10366059933081a324a473c40ab832a18ba045c61b1b65012621e843f005e0972023cdc1007334541ca8d52802b0e0c3689239263a278405183b9001b1b4491c838303ce003400a8f2d1bfe137c20a8505091a0aac0b186350af617c200ac00d07061b4491c8ea513c20efc46782ab09190036a0b801507061b4491c81e7001a0dec183858915b500360458039002a020c36892390706278402380ab0019011e1e18046801b0e0c368923908f6020c006931d248e11e413e827706b21a6c31682b702c6121450581d50216040c2298049080902ae3689239001a4c74923822d0f5e4b12006c6d124720e0c75289e103ce1a3c35c80470d0202ac153800c815709f41ad8276811700e400a80830d2a0e0c36892391d4a27840f380470d02003414482ab0ace10542c484908093086c9438a10808f0a8c18093d8807300541c185a300720ab402485fd06f609e201cc0150706168c02485fd06f609ea00ac383002a18ac0458039008e012612c8752808f1b4491c838303ce384c313403987061b4491c81e70c560a8c139837b006a0ad431340358d6e047a00ac3bf0116020c1c186d12472079c2b88ea5263a0a3c06882b702c603842428891077600d41348eb502060c1c95082590c62003431c865b01b2005401c8bb5015646848d3851120b900e68e491c11d4e12640238888802b46948e381f1002900d61c180d1056e058c1dd86d12472079c98e828f04e60dec1a881390a0e39d4024812917160ef4077865b056a18e406d810301b200e401a8127237e46c42889064806b3a448b0803522d900e601c904b01be02ac8ae90490a22458a01cc1270c9e0b0c01c877b1d3a128c75140db851e231c004822703d20b3c07387fd1f820ce43ab92fd25be1ddc06d40e78e561cc496f877901b707cc17780df0ee903461c186d124723a944f081e701ce0ac4138826711820a0c1838eb501b6087c657408b81060e0c368923903ce4c74147919b055a0a9c110822d0ace1d44137858904c60834068808b02060c1c87084cd0d6e18c431c847901b1022e75a825f0a0a4bac01e808b0e261c3c97c876104c600040f991a11d321c648d243c5883e09c475a43bf8da248e41c18426877b0a0c3d78fbb06e6189a06dc5210a0a036c74043b987061b4491c83ab8a42079a1d4c02506a50e9e971819e874300941494397a622067a0b1c16303022782184c16d033e217c2a085451562298427a8e4506110df680787a1101242220b8c61b114105b629080a1955e2af40b68ab10ab202820b6c16d15722af40b8863b1e3a2ada050cabb157a02840b68ab902e218ec55b85a30c722abc27686b70faa106c73640a19576028400c8ab486f700941bd4171957605b455c837d103a1fbc0508ab5157a206c9178aaf1fbe2ac441186fd0cbe12f40b88591177d05c69d685ae814302841be881b245e05b455c8aaf157a1c5c55b903f0a3e067a050c1b315760df440d922f157a05c40508ab082e32abc1be881b24e22af48908f33156d05b65b38abb156a05b494a8ab5155e2aec55e885f072e067c7e385450c7229841d0838b080605c455e43a1957605b60b68a74872f2ad41be881b245e2abc55e8abb02da29d40268ab11fbe18e4709416d9f2205b21becabd24ee2aea1b5c373004a148c0bc41c78c423b8a0d9c1b303d6071c5b382da838f0df40e38a7906d62afc4788071042a06cc0f593b9070a2ab45318fd10a860fcc1408ad086fb071c53c836b157e23c40388ad91f5e2b5a0e3c36b157e06cc0f5837d038e2b5a1bec36b157e06cc35581ea86d72b641ca8aac836705b40d98ad706d60b6c56c927710461bf47d78a79230e219c43190c1041a2ab41ca8abf074e0dbc7d5825915a90dae2ce836b06eb08349b2436b8b5a06cc56b8e59015106ce0d986df06d62a7c40681b30dbe495453c836b153e2ab44788071062a0b6c8cf853686d72b641d18aac83672afc0d9839b15b106ce54f802510d20dcc290817882c706cc0b143658e2e166a049c38b01250d5e2d38f8081c71a840714353813e3232003c655000d0d0e22193a6856b1b8415a433f895e27ba07dc27f244102a616d80fb017d00e601c80a906710c162b3833502164ea207dc3050c361ad4957859d249242749b980fb18350c76988938f041a16449b24305860a49242ce9365041a08d41128e470216104c0014305868e101205fc2db017e05be5b381ea817f0b6c18e8cc5017e330c4508304817f22844a48945166a02fc0b7820d115a330218eccc51292251430c861b0c0e07ac6618cc124ee23d441186fd063a2cd40b7d27710461bf447a818b1fa615140b7431d8a9218ec1148bb7204e3f4c65384bd0ae64a6c65e40bf882602fc52243058a4232ea16dc305197e0b6c6a288f113ae04c2184c5d30da90c166d083a31a110b6e6d083951a110a5e36e8f4a85270b6463f90e7048231f412d84f1038e31e2120c2d921ce31fc120800b18f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac03c8075053a08343c686eb003e002c164898882bb007c005881d0ed601d403c8923281a0b220adc02903c10496025881d024a1fbc0ad85ad00e604c20adc369063e1fdc1068a1f0b6222ec2c886b724621a6a092c81d068e1e3401280938e82248a025c04b003e1afc35189a6809720743c680250095015e20184790cd5012e48786eb12d9007e00f80571192015c02585450a4228b202bc0930a8a015a049c04b03e6024c29089b08127012c1ca8521033d015e00f81f311320e5444f404b94ae07cc4e083951329007e00f899503e6007c4e08025125e012c47b807700f21bac13c82050f1a042c10687a112c9012e00f81f3138201dc03a8079004a24bc4ca86eb040a1e4410682150eb228e414d890d149d007e0f9852100960dcc02b804b003e01dc03d80751eb6435c0c481851df2056a02bc04b0d6a007c02b807b00ea01e404983731eb6468c0c08201222a0d7c1da820723864712049c07700f60dcc86b404b8096024c092899a8127012c0498395009725b40ba89c6803f007c025821b003e012c1ca81248097007c02b802502b6012c1ca88d682b7015c46d896d121e01dc03c8279040a0854085820d048626ca025c2cf003e012c3d08e83072a263c173901b10b9012e03a80790ed60a6c1ca8e83131d007e02b801f00ea01e44e388fd1336056c0ae87a10ed61e3414d86eb054e24dc025838906d905765168e8314a60b9c80d8884803f007c0fc815d138e266c15b809282bb007c0fc807700f207f40ae821b82ea25b20fec01f03f20e5415b8125873624f200fc2cf00f2007c09281fd00ea3d240c09105048a086c4e3424580f2007c09281fd00ea3d240c09105048a25b40e4885c848b049403c801f072a05d41b991a682eb0e8c4a04125803e07f402b8283048a04940c4818502e909162a882ce824b266c4e3807500f20e3c092896684370724442417580ea01e44e388fd13360e3c4b38ef9126e1bac3c8875905364ee4153415b938e266c049c38f12cd007e0fe80570c560804316815b003e024c0ba82ef1176264c8ca4175a3a622ec52591948127062480b401f80ae18ac0ad80931e1a07f403a8f7b1eee0a9c32e8f791eaa470c16a925d003e184412285ef1c59024e0ad862d00ae18ac10081fd00ea12a424180930db60afc45d8175043619ec22e8a4a812701d47bd80570402024c7bc825f06b213a212fc07505de117410d88ba82b709cc16c4093859e056c9b6825f05de22ec31d809285df1acc30742738c5a18aca36827282eb18ac10091c30cea00bc26d930502e90b6631680570c5607f4167830b031206042418f0d0da6058417782d9054d0c2e315830a86b302cca368e2c861701d47be86cd1ec50bbe2bb86c924350b663648e0283fb0b6431582d900ae01dc03a862d03fa3c9c877848321d63c340b090d30cba0a9a0fec1fd05de120c03b80751e510bbe241807700ea1b3478f41fd80ee07f487680770d9a43620fec2d90c5a015c18582cf03fa39cc177430b8db60b3c0fe82ef94a615444fc41fd8aee0bbc0fe89c70a9e51b44d642ef91fa51b42a788e083fb01d403c81fc85b301dc03c89c5219a120c8658573059f26c41608a2c856f01e403b815d86e64312092c3731e89015e03d805700ea0264787815d1ee6123495c828308aa14447b4405788e6026402b89c500e609b420889fb02b211dc45c40938a82286202bc15d024a026403a862b00ae1ad435988bb13263ab4167821a80af0494315805701264f1c122933481270574092809900ee01d479382731e55015e0ae862b01320e2c039807700ea51240f680931e4e3cac0cc86d70216015c15b409383da5124092807302b2024c01842cf850601d41398f6f0a223c5a139c6d7050628b42a58a1882bb02641c5815d036e06d40cb415d824a026498b856a824b21ac04c838b00e6148c92f84f504e639140ae803102720b841f7810b024a0adc167819f12da263c184897503924162167c279072a243a15bc99b04f224da153c9bd14a60e544c74283934e27fc1ca897a84e7065c1dd81b514dd097e2a08a0c84373d047bd85d11ed507f614d906d1c4907ce0fe85210436097c47b807500f2265437587910eb219a451c81f3281a11aa12fc55b03fb097c0fe82730a82284a139c54104e509e63c786ea84e7151447588a884bf07f45128025140627ac03b807b05b2067c37587930fba20fc51641fd83fa38ec27a88eb08f2200c966934902be1ef212ec545113107f612e8a39004a24bc0fe88c3070a01d403c89950dd61e443ac866911ee01cc27a828109fa100c1f186d484bb295c1a389610746265210dc025125d07f62a28a2483e701d403c8669082628e20f8c025188507860f8828f0032078410d902b1f2207f40f980191f220a3c0678c8b0a8231dc27a8e450d8620743f785af0b2227cc48b421b9f2207c4012829300e231440e486c3104e1e9c7128c8f03f6322c06781f387e615040898c7683c307c40f08f91004a2cba0f8c02524ee20743f781f109ea2ccc14041f19f5e3dfc0f981f100163ebc147902b03fa0e1493b881b245e208c37e8541146e27cc94b809f195a31c435b81df09d63fec63081a90faa18e420d837083e74aec05a41f183e207cc7d7802521ce24442a080b5188907ce0128faf03e20a4c2a08395121602d461941f183c2) (ReplayFast.packedGroup 6 0xe545ad40238a8a008c1ca8d42801b075405f800d0a4d00f65f982730079003616d800d036502fe0ea8025017e0c6c0b786c310461bf440e876b06da0b2410680af02e90db62ce802d26c90c6e05f83510b5a02a4012859d23b22e920bac347188102fe5b380250b3a07540f58175017e1a9418d8369a6ca083415740bf8b5a02fa0bac1d503d600942ce92490b5a02fc1a7831b051e0da440e877f02ea4d9410682251cee159c12085411e66290c62a41758b5a02fc2ce836d02ea31021b6c59d225a4d9410685ab1cb24ff21b4c1d50b5a009491580be863707542d68025017e1a9435f85ad004a02fc40e877f0592083411785cc860f4d942098235044a36542d041d5880a343c4788da9060e16b41d181d4860f0c6c5b985431b2613d44788c5d1a1e0c541b48bf105b60c1c8cf87e70d6e168c5a2436986d2156c6cd436991ce0c6e68788f118ba44b41b4836d068e0c6a1b6cbf1062a366c4ef82db060e467c3f385411b2613d47228e8509fa18da1b4d12d11e2277c11480f5060d0d6631c9312869f08d439442f1886e08f2174cbd11a620b9c67c414f9a66085461e40db829e036c79b8f4c85c7151414942cf993a3e5c5a841419d9e424c0a09128853b18549304299872e0a4a05fc0bf18390a161bc812e808318ec2c983510d86010447a818b1d9a208c19c87f90dfa4bf443b8fd3092e037c167417b84b23eea066cde503c2303a01ecbc9004a343c16d8d111f5e30ba016c20d069e1db440580af005a09fc14c829d05c60ba41428347041a223435f881d0efe0cbc19a8689062e05ec01e80cc850b0d1c106834f1016197c31c8fe3069e202c44686bf103a1dfc9888cfb1fa63402066c347111a1afc41187f9010a0d4425e865d01121c4c38792fd048e175c4f18fe31af626dc18581a8805b08341a7876d101602bc1a38f9106a210a499d86390cc2197c17182e9097a00b444686bf103a1dfc1978335062e033414e817b007a022438992fd048e0a142df91a904c24592066c20d069e1db440580af085218e433082e301990a162ce91ad0b8202a41788263001100b69248351005a0f9c70e83e107fe09bc75a80a8819b0d1c1068351111a1afc40e88230efe1fe4988832f0d120c5c14287650ece4bf43cc91ab0bae0d6406681a886b30d946bd434f8f02207a1a2cc5f074630ba0e7c2a7039d007e00f86f8863f007c953412d803e04b2185c01f07990bbe00f856885bb007c539405d803e017216cc01f0ddd0b5600f886c859f007c43742b7803e1bca153c01f0dd90a9600f86e8852b007c3904283803e1c72140c01f265109e600f92da84bf007c41c4017803e005a122c01f0de1018e5ba811125c63442006c25f048a1b84012800d177248e4688938516e900369cf824504be086410a883b09aa209c3d388250dfe206c91780290dc2196c35d80250d3e018c16582791c26003431c93931d2d09e65ed8b0d022206fc4b483b680c748e40318273872a2f6a12fc029004a097662092a918bd0916860802504ba07ec122425d804a317c5d2855b047509167c8894a843710542b3405b80b635da103cfb50fcd08162a78559198d07f6356859e83f3085485b8e7683e715145bb41cb98e6300c7c88dd4834339dca034189808a1e2c4b241858eba48820aec02518ee2bc40ae8ddf030a2e2408886c3103a1dfc9718d22830b06146b2815d1bbe009463b8189041a4e446ec8f910ca6301a0c4c15d1bbe009463b86c3103a1dfc0c44185804a31dc0ae8ddf15e23b84360881d104a1d143bf86ff030a2e247cb81bf0222043c9878e27028a38440d682c507621e5439e8711039506160ae8ddf004a3b84360881d0efe31dc0c28dd9272208340c4d3111a4506160ae8ddf1dc21b0440e802518ee403c603880f1a4505760ae85211ba236c40128af118ee286c0368cd71cc223ac5c4415d943614841b58d6516b2335a06dc14f1eea0a548a14075804a04c2009c01300ea2bfc209864515de004c9f2407580ea004c538802500e2150c577811301b60c2203ac0130b5a01d4566802507fa156c1a74013802601d4566912d15f21504577812588f2244c27e84f50a9a484c36a4093803e0682009c075159a1b8c0099237069d004e03a8acd09be2d9c57f802500e23c2c3db802906ba06cc3f389d3002618e4540859f15c501ee1ca830880eb01d458240798216011203bd0ab0afe023c1dd4075872a0282039c26f24c1012e2c385210096505c2099003009e492451182a5282e49842dd8f33009e492452486b900da0e32025c419068a1b4a00fc01f16d601cc025802512120e5449b40738f1a1dac03a807906561bac03988d70cd2024c2ce812526c901ce195878d02ba083403982c9012501ce00f87ef00e6006423d807707e6105420085671716516445d40778f1a1bac4bd87db00ee01ec140897d107e266a0aec78d003e0cac3bf8335065e042c3448685105e48d4049409d88e60274317404b80961b0c00f412591ae1dac03a80792819012e0258125003e002c0ae8957147e0e8c4c4417586ea39da0aec15d030a156c0ba4185804a240c49b83a3121105d640e878d0dd6067c114825c82bb007c005815d11da23442ce9365103a1dfc106817511c20614372854111d106169c68e77119905d62ce8c190c920b749ee415d82ea00940ae4175903a)) (q (ReplayFast.packedGroup 6 0x57450a805310c2041c1d18cd4820f1adc5c590e5020e066208dc0db007e05741438289101204ec886847708e602641f98d211066285433082e128ea08340298fd118ea36bc08d86a90bfe143a06dc3f301b6083469080251fa231d206dcd211012057401f826d180a043c0a583a3204e19842428cd51ac60b841b780da82973484419880902ba043c31a83a30cbe409c2d18cd51ac61f940148e170ae6373a0a3c02518e904ee1f9815d097a120432f91010c723c8c3f3410f8c7218ec10340a7814e0dfa01fc173028e00fc561816702d900fe0b9803f0311019e667829d19a500fe0d88147007e01966b181671a4100fe0b781b302223b8408781d5037e384471386c10f924c3c98582c5103a206c412831706321d1493886ff1fca052c0a2803f00ca019c0d6817d02ae1cfc3a192ab257e09149d58283027610741d8855d28f1075677081471aba384410682c8821f3b840b781b30222051c3619287103a20943f787450efe403c7db86ff021e3b7410c81d5037e33d20eacfe5029605140ea8b3d04890756389873f0fc605f40d38156836700946198025028e059c622416f82e606cc2b881b1170e3b8401286c1103a1fbc4538b2702de0d945c090c1167a084410c8b4d250e151c08682a4836706c45bb8b87170605bc1a8842502e615c477086c1103a1dfc0128b2703662e045c6919305a207d412386f70ead06ce0b78025164e2d9c5c2859d26ca08bc0168b1082df009459381b302dd06c62908173828e2d7c0b9854502ce2d320b9c147033e356c0b3c39502b9051e0a3816703e61b0c0ae881d10361a7c3bf81d502e606c40f58bff1f5e372411984131f8a0c740e6423383aa07ac0b381f302ba05cc5ff81b11f5e32946e441b183aa051c0128029052505ce2ad8173051e07540b381f30d86208c37e815d076628041198dcd03621b5c0cf83a50cbe0b543304233917a051a0b9c147117a07540b9855b1b9905ce0b381f302ba06a431c88f503aa059c0f986c3103a1e343bf80250ab60a4c5bf819f0172372c18a8173160e3ed20eac241070607542b88233252e2b4a119c24102ce07cc36188250fd205740d486390a2a07541194241848615c40b381f3004a097438d857102ce07cc120815c84bb2e9c0f08c6e84870d1c0a342419f5e026a0eac1d50ae2051c0b381f30d86206c91788230dfa05749418e1f210e042c1068545195a22ac5bb8243211a2e0c7e38b810b4618e47c88fb50e360a24700823b812e41420eac57103a9059e0a38e83028e1664006823b0a421b7c7a5880d02ce090412e88ab06d509760ae8025022215146d580b91b9637243c187f914a10906507836a82cf059c573423b804a14847bf41f39f1607ae01481468313147c00641478312051a0eac0251efd06260b7802503122c9c0d9d319167106260ae869f004a062460f8c99261e2a820c4c16f004a4c640b1c16302b905be10f802518de333c5c08e0f02222ba20a3c14719aa05741d18d20828f14840b7814702b905be0f98daa828f00940a38c1f02c70e8c6194147828e15940b1816f02222ce41d18b4c82df148c2a8800d004a417c1bc8aeb084a0b2c8f4416382ce15443548523001a151459c81330e6e1df4938851d084a058a0a3c523199a0e8c0a34163a0be2e0a05fcde103c2302a054c6c31fd2114201ec287239e0ae2011c09908ea0fec247400d801a148401180bf007a02a46a389db022f009403640bf815200f400680bf289a268c1b540bf8c220032054c03d001a25dc1b540a782160622031c10b0a1500f6006803d20be3a5201ec0231982368c1d18d0a804700f4011800d0dbe48dc0314023807a003405380a902ba150401140a9801a14840068d9d0a8a2dd44358124814f3a5401e8d11007a2fcc0128c5f062a0d448cf80a880c72dd42a28022807b018c01e800d004a2e9471d823a80c7018c1d1803d1792018c01e800d014e148462c40a7814e07ac4b880bf022e08a416d411787160c4c4628093041a0fcc4518162817f26fc00640a7801a1aac1cd8cf080c700f403181eb014e003474186ab1d29029e1d6800c80c700f40068063014e2f6c7d088eb0019029e01e8063072a2f22031c0632472029c290800c814f31640068e3b014d018e00686dd0dbe018c62c80a7872a3772031c00d0dba08a403182db0e5e50f4710856080c7196c092403d814e018c0f5803d001a02a48cf821506220c5464a86b506e6045a053c025007a30746178395188224540364063807a00347418285230a329a01ec03d05b600948208344807b00f41a88e94807b003430d80a72049008e2908d9c801b075405f82db001a07ac012803d00c64304106816f0dce07ac012806305b6078436188270f4e208c37e881d0efe1fbc80586d30366008c05a838b100106ce16d8d4d17e636740e8903682df45a4805807480c7245462f82411646150405a8c54807b075405f91690052009412e81d5017e0b6c0068f9100c600f416d90c1041a1b0c40e878d0efe05bc678817580f24b8a0b7c1eb21820834361881d104e1e9c41186fd0efe1fbc0e8406383aa02fc006916903d6018c0b78b7480c7009412e854300c628440ae83951a81018e16d86c3103a1dfc031804102ea30946a3406380c606ca0bac041072a3094685400d817e0b6c0ea800d0031008e011816f9692) (q (ReplayFast.packedGroup 6 0x13640898095005a11ec2a08025080e02e414c810b041a000c04b8850812b00942038113005a4bb40368157011a136426d84dd133e1b0c40e877f0276042c283845b08ca1a5427c814705be15041498299017e067c1068e6904ee026c12882a90bbd023628f8025080e4bb404a806d28d21224439847702ba02344cf81570d8620743bf881b02be0a4c64980bf033e3f149c785931ace059e1ca80cc82bf101c932804e812b025420392ed24ca00b40ab86c3103a1dfc012851f02be11ec0018163821604ea0afc4070a3e49944cf815f02ad02562038873133e055c04a851f012e49940afc02d0a82026c0f4871a82bb1a640f787ae811b009420392ed0c2601b435b82590912514428f815d03ce20ec2d188730d360d7c27c815f0416023404b835482bf463c23f805e82bb009420392ed0c261adc12c848928a2147c2d19265005a11dc0ab86c3103a1dfc6fc9029041608342a0829882af147c012840725da01b42918407022600b42a08d6d058237aa0a3c6131cd504ee2a080b8818f1aec0388fad0141028e00692d70eb612ac0514065828e04ec063802500ca491c2099249001a16749b9826f046a08bc1128f3300064b9475a85850096496470a414b873212ac7fa414780ca2284063860700b3104c9248859013a016209dc2c900c9031e5b380658032019203dcf131339019665780c702760194005912d00f5031e063813b001649dc0a3802d103649c435d83a31a2a42c405041478dca002c91b92848277002c0638f710016031c0168541059a3792063c00b00ca041c40e877f018e4b8c7078c9c818f002c08380c71039041e93b93ec818f019400581070efe031c95b8124818f1aec0638aa5074601ea083c00b00ca041c40e877f1caa1aec0058065020e20743bf912d018e2a941d18b9902222c02083d3070d79031e16780a08183031c104407b99ca2e643e48b0080cf150c016406591e2002c3af404f8a8200b2022c56302be254a016c15d009e01140168cab074633d201fceb5001900b601f802c80c70acc70b404f805a013c01fc8eb007d013e0228d4f005a0dcc35a92791ac2013c6af813b001a14846ad8fb302b9013e022802d009e0a5c6ad404f805a009401f857100cd0116012804500c60572022cb61008a013c0168603020d0116022807b02ba0e6c1ca806501820df466940c1865600fc01683b3008a15c402780679e960dcc291939702f1013e0ae8395009e0e6c68f8065805a3a0c64c404f808a01ec1be815d073601940278045039201ec0ae802d00ce334431d80c0808b01140ae8147073633341ca81cc828f0574016819f1d060e8c6664107809e333a03dc045076600fc03d838b1ff200b41b581068277148c016410782ba0e541cd8c9880f7051c0ae406580f60572027c045009e281c1b5802c809f013c450803e809f186c01640458a4200b60ae8065020e00b4022804f007e04ec5ef8faf03c2449c622413b820e051c016804f007e01947d781e1224e018a032c065005a454c01f4107807e00b406dc099070e0e2c4cc40798f1a1dfc029d31125c6083403c402d809e00940168053039600940298c73008a3584027803f0d86207468f877f062a0cbc10680a680a700fc022804f01b6041c7c8813b17be057493b881d0f1a014c67a80791c3d04ee02780db020e3e440ae813b028f0e545e6413b81b6013c0ae810724ee209c3d388230dfa20743bf87ef00a6074401f410782ba011401280631889036e0ae802d00cb01146ae83951a39014e1068053009e00b486086c3103a1dfc9888d1c80a70834027802d004a01146378c4512363b3463885a300a61b0c4118065044208b429e905080cb1bf4637889b174d018e1ca8c3280a7013c00c8ccf1cb231ba016c025008a013c01f822900a635846228bdf00c608340168e591955014e01f9391009e014c361881d0efe0094639859d069e4924032405380c60834027805302ba1a7c157804f007e08a48438bcc80c74e4401f4053807e08a40128ba70d862074411876b0dfa018c057404582ba009402980db18de3474083804f007e49dc70f9087103a042c106878d0089041e08389f301b6014c01f8385252e37546e48d1d140e013c0ae92771046206c37e922f195a374c1d18ccf06de046e12c8b6f03bd041e896803e81b7036c027800b00a601d206dc04f004a057401f8f1b123625fc0f0908711c608344524053868e009406d8053183d036e1a3815d009e00fc93b881d0efe018c0d04065841a08941824063841a4e42029c02502c5013e0278ddb007e4adc032404f807e013c6eb80530b3a027450a93b50b3a196c02cd14108ee0c1a029c04f0826375a027cd21009e1dfc3f78053180a00948078c7480a7014c106805880a700fc04c838b142a014c2d885b718ea16441f98333007a018a02cc107007d014e04c838b0b6216dc2c883f3007a0164285404f9012057401f805301b64ae44ec9469097a197c31c810f28920a1c285804f023a040a06dcd21106620240ae803f180a009463a821501b64c443c187f3021e16c432f90270d06358c36c8573225a373a06dc2011a4205741ca8d63074638f466a40539a420fcc0298c051376051a029c0db101204ec690815d007e44343168289023618ec3f38053020f51d40128c7505fa029c6b14053807e443423b80990716) (ReplayFast.packedGroup 6 0x4d249c784f30059025629c802c808302a400b800b01121b0c40d881d0052010406780d70d3e037404a819e81bb0dbc3c6877f0fde0d442d6931125c605f410c80dd181609640008127213603cc02e40dd804a150401692bb01e9035e04a8c0e8083005c044800b008239a45ec40cf802e002c36188230dfa197c31c80890cca0b1c01485ad019e02fc60988f30a8a057c09d40cf802e002c1b780890d86208c3dd835107661adc12c85a3120200043008613049a106c00692fd0eee0bb406b84508153005c005836f004a022436188230dfa0d441d98bb300822eb435b82590002168c067865f0cca18e432089010c020934309841b25fa00343bb82ed01ae02a2067c025005205dc04ac4c30129022600b815b0015005e012812b002e07840ae816b01ee00641a886c31f2220744118827013e1fbc3b587f90dfa1e9c91290271c4a18e424d82d303460374067834b072a241461c82811f6a0bdc388827f042e022414d40cf85a6126c7c881e10ae224cc13c825f052a4bf43f087d30992192c3508593019e287c22283db0bb1051e1dd802c8257051c00c80f7002e07840ae8025013e2444628804118961adc12c89f30255051e7c88017804a005c5e38ba300321b0c40e87ef0efe4b8c085815317c2150473481470059054e00b802517462f1c00c86c3103a1dfc971810b11ba0574734908d17ca1adc12c812b8256077a0a3cbe50d6e049200bc025002e2e841ca8bb2802f1b0c41387a710461bf407b8175182a005c17583b701ba199200bc0f700321b0c40e817517b20e4c0b7877f25c606641a887ef0312430410c821111f630541c881cf002e4ccc12288230dfa0b640d081470cbe08c426084951826003435b82590c264eec22791650c5646420a3c571028e1b0c40e877f17b24b8c0cc88fb2182086410887ef0312005c99982b725561e340b584a7094a4eec84d81530a5a1f545fe41a18cc20bbc3324189967a06220ccc10d150505f62ca83d9271d05d607b80192182084410c86c3104e1e9c40e877f0fde05bc2b8814702d61a7c1ca8bd511aa01045e98175076e3f5c10e839f073a18e431f80dd033105d635d80f700321b0c40e877f103648bc860839504222f5446a804117a61a7c10c87ef05d60b940be86d9073e18e431f89010502184c0068b3d01420b640ba8f4e83332404140831f0c2605d40068331167a0c6416c417d81ee1aec0b785710d8620743bf90c1072a2f5417282eb11aa1a7c108821910461bf43f7839f0dae197c18584990f960a04050817506620c641538b3d099105d646a821104320cb408682a70b2a48a45e541738d4622fa092c4f51e7e4ecc8468ee507e61ebc09285ae82df05bc46c819f17b215142a08b09016a00b20b7c0190d8620743bf87ef004a0e5460788ff176615042a292e31cd200b458d810b182613d484693b31c8a1e9442d40f781ee051c0b9857103c205bc07b8545028d05ce07b81470ae207849bc40f781ee07840b98bd90b5a03dc0f08173019a150401684791962304c01281e11cd22eca0b9c0f703c205cc0cf88d902bd05ce07b81e1072a2f8446e815f816a013a07bc0190d86206c9178b6b0efe05ac2b886e1273e449c02f800d09be057c0b980f70d3e05d498892e304320e540eb883b1d2e0c0c5f285490db218e433c867f04ce0ad48c68a2b0286074a0bac395174503de00c817302be017c00691270d86208c3fc881b06a22dac3bf88fb17664c449718219042220ec60986a10b264e3c07b8bfd171a109427785d905a2073a0b9c15f09be017c00691270dc22dac80781fb060605cc6458c6b019e2e341f98639078a19fa0b9cf2d224e1b0c40d9271016a00b41ca816d98964484030415f80be00345b5815f201e449c7968c3f0d86206c93881fb016a30e40168167a24230c20afcf2d001a1b0c40d927117b207ec05a8bd3005a44845e54147828e0576012838d043e1b0c40e87ef02ba059c10a8171273e11e40af84d307e616bc2c8816c82e300b4937854302df2c2c1ca8b1a82cf00941c6821f0d8620743f781670b5e1644269939f02ae11e40b6c6490be6514c35b84f5097d059e01283f3071a055c0afc94f24ca1a542c192cc82bb0094361881d0efe1fbc2d885b70b221a241f9832f129e055e0168543163e2c841ca8b2e828f16b40f08be102ce067a09dc21f16362c5c0208b188263017c032409b81360cac699813b1aea37c451d83a30262338a09dc3b3064504962c89054820f487c006409b804a3212046c05f0a4d021e5bc8b3720822c3a02dcd77005a016c043406183e2041c6aa808d1aa6018404d802d024a08545ee886b038e4c6a04dc0610a82026a092c08d1aa633cc1468fd0820f041c6a8865b0a8a15045ae81250059041e2908060811b0184046809b8a423542046d03302e201866ab8ac100c2354c35d808c812b017c00640618d8620743bf8061135200946219395041a0cd4209810b10b2476c183408d83e2355c0308f910d862f7440e888d19e63eb40128c43041a1e343bf817480c32d740128d591886044470f8cf280bf148c4cf808d0a3e018400c805f1226026a030c05f0a3e025202fc51f00c2017c0468913005a041c2a0819f19ba0e8c6f541078032041c40d92710a8236cc66c90b11bc902564898f8a811b055c361881d0efe101c9768025011a)))) (q (q (ReplayFast.packedGroup 6 0x48e4282858b1461009e02f806503fe016c200841500b21b0c40d8025000224d4013807f0f5e13f434d802d0b2202040488bab17a205cc5fc409180b2019c00086c31036009404e8091189233e40b98060813b0164361881b004a000404f8d3102e636fa048c0590d86206c03380010112011c0b980a88103017c032805b082a1004012805903fe24d401387af0d36164403f84fd005a017403ec0590d86206c000939f0072022469a81731b81009e02c86c310461bf403380010102009c03e89b511de4dfc74684bd01da48940a88667146901fe0ff863680b7016c02e406d87160264a3a946911460c0470a405b80fe017c032809100b6137c705939f1f0a0644001850704a20c94348836680b701b402d80590002019c04e8be280b7016402f800d000201940338025015a31240308cf910a6042c9d9850700b61a4434c90c91ae102b602c805f001a000436188270f4e206c93888230dfa20743bf8067004a48948138e250982131402382d303461a8c0548395147a321c5808fc52622214c109820f021a04f416c841d0a3502a602f80650d86208c37e90270c7201640008d35069617e469740a189ea00b204ecbd1072a3042036c05900d9024602c86c310461bf40338001269626d44778f2d097a489451a408980b2019c01280011892321c1ca8c3680ff0e2c03aca2328d1016635d92491e66185c02c403980be019441d800d0da21b0c40d927110461eec044803901221094890802d09ea3cfc779847d00fe22741f98075097a113203fc6d109ea3cfc779847d113a01fc03a409180ce00041ca8d708073019c01c408980be019441d800d00021b44361881b24e2208c3dd898b1a2a34bc890802d09ea3bcc23e889d00ea12f490f83f300ff4ecc2be8f9280eb017c032883b0d86206c91780670d7619fc31c865110fe455a037c001004a34c4429809e80db019c0008d73115e37ba033c0250002019c09886c306de20743bf878d00da01d4037838500fe4a5c048829904b607346f18c09019a27cc05a811b005a02fc47a818b0a560222048c13100de0e1494b806700ea1504041802c81130a4484d408389ea27cc27e8e4503be208203fc347026101d60368f3f005a22cc79f802d00da0094361881d0efe0e140b1893e80db04c4012806d1e3601be012813100da000492493ae80cf04c401289c900d9015e370931280a700940008b01156a0e5417c4039800200e201ec09924720e2c02b40338b464ce405980c3050e17a200dc09f102a2d5200cc59d06d1005e9d9802c80170a8434d4001807a500c005803d0656005c033805f0b5a1aec00080ad016e3c6479f801b03c6189c016847f00a60c22000c03d0656005c923800b0032019c02f800d0d86208c37e881d0fde0d442d686bb0066007407784f91716189c00080a1008a00b41a090c1167a150c10c821116962d1c44a8b53256a10940e79192808b044c23c912f0a0a13dc29340018d76017c033803d0656005c92380190066007427c8b8b064e000423d852700a600b4022804104aa0d9a029c03d002e002c2a18e6916ca0e545cd4033807a0cac00b92470032000423d86c3103a1dfc40180310066025c20a8f83091e11a402992e302160152029c4bd005a002c01e801700ce017c00686c3103649c441186fd103a1f6c3f786bb01420d04860865f167a150c3328211058e2d2c5a382eb0d464f4c41f863f025a146200bc00100ce002c02f803d0d86209c3d3881d0f1a1dfc1c5809900a609b49ff83990512005c67e8965023a048c2cb850504ea040c1f8803080cf0004180806700de1a0402e406780020c04186800b00be00f4195801902f20146180830d28ea20ec23d800d09be4e7c0268e1300a20aac9ef809701220d2475a80310f5e1414033406f801600f4000830128ea0c3400c883b08f6196c02f800d0d8620743bf8351051e09a402e84df273e0134709805105564f7c04b8091069200c43d780ef1cde019c08585051f6e3b7411380090432049c16180e11d360fd40e7406789f2282c08494051d2d017602f81b880a30af43688ed28047102c011828909fa00c2021c2891ddd00f600580250032000423d803d008620ec028805d009a019c00e880280cf4b0427d86d50d1e01ba02ec00b004a00b4021805d0dc21504873405d801600940168019008620ec00083010d86206c93890cf001a01746458c6b0b261504780835921cd0176016816d072a059c61c40519272242c1ca8910808700f4012804300fe0204447900100cd010e012809f001600f400c800108f61b0c40e87ef248e010c00e815708f213ec7cf8b8b024a011634785f280871b0c92388230dfa00c404b815708f214242468695097a4c9ca364041803a11e427d8045044602441e0403d8002002c35d801701b60ea200bc001003211ec36188230dfa20743f7865b000248e404c838b0d76020c3738017041a51d44ec82bb05c219843328639097a100c0f690af0bfe066c0cb80510179005e04c838b0b6216dc2c883f3007a51a44ec848f013a17fc3ef822d020605640cb400b803200042d6838305fa3c8403a40018002005c005836f025d000604480170082305434f86bb004a0d4c005836f0d8620743c6877f10362f544f293110002096444986970d1e3ba2000c04306a20004093909b029a03cc02e8b6f0b2a) (ReplayFast.packedGroup 6 0x1cc3ad409b826a0032000c00101350386000810e81bb00040a740138002004a069c00101a501ae000806a81b70004a3340d780021f9a067c00115d900460008010819b00042f540c780023a02061c00127dd02fe0008930817b00044e140bb8002296205bc0011a2d02d60008db8815b000463440ab800233fa054c0011ad9028e0008d7c813f00045ce409d8002313a04bc001187902460008cb4811300045f340818002305a03ec0011afd01de0008df480df000469e40678002371a032c0011bd501760008cee80b700045eb4059800234ea02ac0011945012e0008996808f00044c8402780023242010c00116d100760008b56803700045cf401980022ec2004cb430003017401280090002009c0338b12801f012c75a4001804e019c0048025071a1aec0008413001e1b4c37393b3004a01da007c02d00023ccc02f800d0d86206c938881d0efe009c01285430036370c0078c2d16564484592400f805a150c3bf8009004e019c40a817100322d1a000c02700ce0004007802d1f7a150c5a8839527d5003e0338001004a00740078c49072a321a00ec06700021b0c41186fd00122f4467c8d311a6a409c1a58639284e34ba007c001001e1a7c2d2400f804e019c0008059072a2b1c9878b628013017c0138131001208b40129247001e4dfc3d7801d04c2008421083668043017c0138131001208bc0dc80210afe1b441168025248e003c9bf87af0442159c00e826f04d60984006841f2306015402d8539005a3eec00080670c1601642ac804680b7121431582b880ab09bc13080010bf63b7c30586d700b100860988009045a00940139247001e4dfc3d782210ace017c11781b90da64c0c1cc8491091a141400a858f004e0084a028a0a8043017c0068001004e019c29a833b16c62d441ca8b98801f0024117801d04de017c0138131004a491c1168221001e251c01040538a7600b2007c05f037215f40338027084e00949239323000209bc006820d0d86208c3dd881d0efe182c0078059018e014c00181052412042c01683350ab23192029c26f00a3141423f401d80be009c0988009045e06e41478067004a1aec00e80510b0e109c26f8a232606446c15680a307d63afc9eb8505028617b2028c01d00be00340288d3915b501460988009004a009c923937f11721adc12c90e0803b007402f8009045e06e400086bb0c16189c709939f0c72016a00ec131001208b40128027248e01441178221003a395c19b82630d6e4382028c009045a009c098805f045e098c5b781b9004a491c35d84df0c4e008603e8b8a803b098c02f81310372003401386bb21f614144838d390c4e137c75a4009a82e1b0c41187bb004e017c006806700021aec010860b1a72003c0048415012e149c2488e0b084e15f402c86bb00be189c20a801d0d8620743bf800d004e019c012800100aa04d4904810b0176200c016855916f206fc030400fa5da27c49bf865714650026013813100be014c01286bb248e149c028800900de019436982a30562257c040848d002a163c25989fb08f6003c3184081890218ca032c6bb282e008402f80650c4e014413b406f8d76505c010805f00ca189c013852700a6019c4ea833f0cb1019602f86bb0a4e505c0108e130c72000430580530da6016e02c81a90a92005474b40598002009c01280588013014409886bb00be149c0108d39282e0d44006850500b6189c32d830109be4e7c00a8009044e047c0a485f50671016e02f8051004a009c09480ff0a0a1aec2938021001a09dc1a182f30bc9014609886bb00be149c0128027248e0084a0b800d04a20954018806500a21a0402d850501fe179419040518262505c02f80670d76189c134805080b7009401392470262094401882550d76017c293802100a6505c361881b24e2003400086d3002a010402d406580be009c0108d3900a6505c006806700021aec180826704ca2b6c8f5875b2712109c0fb850528d617b2010d4170262009c012807d00ca008492387ae804304c403283270d2e1a64361941700be4bec03e82590d6e208c37e8021082a025c7728399091e12440858601097a01bc31c862b0cc60b846de407d8002009c9d7406582f604c202ccfdd1731014e098938700a61054200805909fe2e2a02cc05f00a6505c361881b24e2003400086bb0a0a13fc02c86270a4e162c2bf92cd00b700b423f8afd15be4484580405980be1b4435d899880a71b44029939f00b9014ea0b86d100a6017c00686bb00ba288c1904053826211ec9c386d100ce1aec41d85a30dce04c4013802514461244923823a8073420c016402780be1aec293805f00ca016c200802708421adc347841500b2003403380250d7600e4369939f0c4e162c2828a231462066c56d848502c20d6c0404039804e017c032805b0d6e1a3c02c86c3103a1dfc03380010d760e2c01c81dd031a014c2c4808903ae224c31382df04ee08340ec931105d100e61c5869100be019435b868f007201f474b889307161b4420a805900be019c01286bb1d2e163c31383cf090202063ec827680fb1a3c2be85e308f24b5201cc6d1018602042c78505036e1b4406180810b1e1524779802d00b2000402f800d0d86206c9388193090a0d3403e80390d0e370493f8dec8103120426f80aa804f016c27f805b00be1aec013852700ff)) (q (ReplayFast.packedGroup 6 0xe5405b804b0ab200a402f841327222284106800f097a03da007c059016e1aa49128807101203843b580fa80030024000809c800f03c43924001811a003c000801d000e0064040806b26221e0c3f980110026010c03b4019801e0e54003c01d0656017c03780b700b60374354801909be001c2448f53007e0ad431c80ec803301bc007800101ea0162003c001003a016c05b806f0d520cac06e8007010a006474b84ff0a9216d43b68835053e015c36c40198dc2221a003c4df0dc2000400e806f0656016c06e805f016e003c023800707321b4c00c8183037615c427f85810b6a051c3d188350ab20edc30f920d073e007a00cc4df091a3a5c28293e30325003e046801d009a02ac18a807d00c202f400380010112085419787830efa1fcc93883a30a2e02440508e45001e0fcc283811d00223a1431b401180420002007c04d015626ec0444007800e003c02f8011072a019400c80ce8023017c02680610152020c2a08124801f002401880bb0072003c28f80cf006a391484687af02f5003e004800f0062001c026807d00220e3c02e8123023a02ec1c5841b00be026405380cf0066039a01cc009001e00c403380bb009a01f40088007062a0e2c20d800109d600e4085859725c61e1c346838f01ae0264019805c80730024007838b09fe28c42c69468806300e40038009001e0e2c008841b009a017c03c8099072a20cc05e806107461aa404180910db2035c31c80330062086c03a40318012106c007838b013200cc722803d03da00c201ec32702f500e6003804d0012106c2a4805f007a0e5472280bd00c20e8c2ac8083012200e406b83af012d00f602680a10ab20e540304007806a001c05b80d700be020a01ac04d0185001e004800704b2083435b804d001e106c13692fb0b4618043159239257201fc37340338d6e0d5c19285db04e204e2003c001001200440078099009648e40038033006a17fc518810b066a1e0c3f985b707e642aa01ac19f0033150408d400f8022106c0008019001e01bc05b805f0106035c01a8695014200f48078832806b002400780110002006410a806f00aa02dc02f808301ae012c20d8e450b6a00d441a803d012d015602680ab0736015204bc6b710b61a6c20080451a3100f602680ab016e187c1cd86391b6e015201ac00f00be02dc04185a301ad003e02f800f003200d4066804d00fa0044000821526221e0c37e875900ee0b9c1be829f0cca00f47e84035801e465c067400f872a003a010ca1f01ad003e00c805f0022000410a93110f061bf402680610106035c7e8800d0042028c32f8639001e030a010c04d1c92193408782010069006602680d280230044012802100310046012828f024e02b404b805f0022020c00980d6824f02b4149854100be020c092c11b01ad03b602f801301d901ae0408001042a01aa04ec04d004a009c04e8395012d046e003803a81db000408d80d6809b017c076403b8142013401d811e81db03b4293411f809a036a08dc0830ba9044e026848c821f01f41d1809081cb14040bf80e50129043605a8e411fd504267a9814b0911029607280a5016a47a486a852f23c9038e0718ebe820b43b490b852f2429040e8ee8ebb017e479a008c011013a0e540134011801244b400840f784de008a07ac119008618ec06b40e581ca47ba076d12d01d903be76d8ed51cb903b6290800881cb47d429790d881c702d48fb40df836a1c2a06dc0a10129015e31c82e100ad0036222800c818f130400640bf888e003205ac4490019027e225800c8117130c0064083884a0032039c52902c9018e2948168805b14fc016404f88e200b2026c4790059011623a802c8083022c05a401f81be007a01ec4450ae900ae255937c80530a7430b40238876003200fc49b003d008601083530052008c1494029809e00841a980bf007a0022011c155001100860048021017e025c0148639004e196c00d8001013211e485c910d07e612f4257910101ae3ce4011865f10121fbc2db820d072a51d404e855b286900a6004838b004202fc2014021809e0a4c004801d871601fc03a401b84520022008c097052602fc0048541005a009c0418010801f0964480861300690026012800f011a006c01680210011006e9238f190226200c23c94271e72105401593c100823a7a004c543001200741d1801a80430094923800f011a00a4022802d0a8600740108395003501162d18113082a245a021c215023218e47da827f244206141c0876c80271b8426f88ca801f017c006801301ae0234071800f0002010c26f804500e64e7c031808100ce013431c81fd00d7009401340639e5a1b8406b914f0a92158c0318639113a4c4a031c6d910661fbc1469458808b023402184df00be035c007800101c6004c01685430036036c035939f008a18e4026c35d01c901168f1887b0db1010e02f800d01ae003c000804d008a00b42a1804300350116009804501190136009808d013e150c016804589ea4b3423c857d0389004e0468013005a150c0638045273e027a022c02d0a86006c02f800d01ae003c000804381b6018a008c3a30021004e02f8025011a01cc23c804d2282206402280128083010c020803080e70314292400f811a017c2098f331a7201cc23584132006017c0069249046a09bc007800280e7017c00684130b8e) (q (ReplayFast.packedGroup 6 0x10c04380b325161414042807b801e009413d827d04a60bc2037c0eb0099019603d800f010e00bc037800704724db47a3911b23f20194031406f8116012c037911a80e7021c805807f146222d4282810900e501ee017800f00be021c03d8ff30a0a478404b810923d5025e05f8ebe80f700bc007807b154641fc09f8ebe80f700bc03d802f001e017c001907f026602561cd804e81273d4c859809481230164007901c803b00749034005800a0dda000c2bf0001023e002920a811b00141f74089800a0792043c19d00010216002823e810300142d4407f800a0d8203ec005086501ee002840e80f3001417d4077800a179a03ad279000101ce654800080df001417a406b800a2cc2034c005049d019e002894280cb00144c14063800a25aa030c00521c50176002866c80b71b1c00040598d66000202bc6db00010156002896e809f0014030404d800a0c3a025c00503cd011e0028ace808b1b3400040438d9e0002020c005196d00f60028d7a807300146b740378d96000201ac00505fd00b60028dac800f00042918001000a00f401a91e70a4200e47f7802d1d7600dc00390e303ce482c0b5804301062bd402090d901e6045439193a120f6069c58e4043800a079c0b5920b21c63fbc01b802d0082436407981150e464ac407c907a808305ac0168181118241ec7ae80cb01e24f3a003c001000a00f401a91e70a4200b488b800702d60fe404181c2800f00b488b80391d7603547f78037000e41ea01ec00f23ed00e60d58032806b00047a98521005a42cc3fa91f48067141401f402d80be2fac0168f530a0a040a016c0010a420014273911717d6079c871850101ca05fc06f802c8053000404d86cd0242386405f91108007000400280031d060bea001c025052600a40198de5000600141f98d6f006a083410a8c0f014e067a01acfd1033d000e0028de9006637946b7829314522bec0018c0f042a0464173900f0f4220249348e25244a06f416980c705ba0a043ce8711006a3cc42898eec806b164c3254003800200a457d838b00064ae4a3484a91c361b4c36582368007000414980331bca00a451786111bce01b41068221045a076c00140338826007c9b9402997260014000802912d6327c08885451b7628bc01987850dfe051409981a519bd00ce08880b88063000400283aa805f1484000402980021484171402786e60002010ce830001007e30d8000803303fc0478063009e122a009c001033a0cf48f5400580020de4000801f0026148c2908021218e0014243801901fa121405890710aae029406d400580021b7c92a80048043279c00040058002007c01084550492141427f80130a4623c429083b3004e104c11c936d090250e403880290d8a01ec0028e191f620d8c88990f11e5e445475580f126ce14cc1ee8703041e0a92002d439000a388c703935b1c7d00167558d8f00d21c0c38287a90e2200bc7f580051fda253440b80731f3900be41685131e3e3d647ad8073102d00a67f992271d7e446c83f946b0f3d009e142800080430004009852311e2008401380291d0600d453f8baf02222c62014c0010dbe00a453f8621111500a600080130a4623c4290828517822fec6068baf1cc22c62013c0010042007c82f80270826000400985210456000400f85050026148c4788521005230245d58bbd162a39845fc402987e600a44728c0b181e024c5dd40278002008482f801f07e6004c29185210766429401a822b006204448518b1b162a2c5c04591008043000400f83f30026148c478852100421ad4a2690a505163a0c4fb8035004e00bc0388309137629aa013c033004e095a01ac0010a46007c82f90c70a0a3fbc7f580b51c4500ce5cb8b2d13762d52017c001214a5134291801f20be431c28283f3002623c429083b3006200bc019808b214500ce00090a5289a007c2828013035e452408b8111042a22da018c001003e141429188f10a420a4c014c08b17d5008600f841300020084142852311e2007c82f90c707e6004c2908029006200cc0648c8918ce020c0999076806700cc6708b971cc236fa019c0d1202a04445a040318526336c0688de28053000401080290d8a148c478801f20be431c28284ff07e6004c29083b3005e428c04591e700f6452437d8083010e2c92017c2e302223fbc7f590150116365c020402980020a1429188f1003e14141f980130a420ecc7f980290062044401782928063428c017c08b23ed00a60138b9716820344596402782220b8a010c001003e104c009852311e201c482f83f30a4229ac0108a6d2082297a010c54501a22a8a00fc01f0042000429080130a46188411c86cd004e50d41e340278002148c29086210dbe1b34009823912b60302010c001003e184436680130a4623c4165803e803f000400c90bb0d1e1a4482f8379289a004c29188f10a0e170409b8b910fe1006671d8000801b0064764800d1da1007690780bf1db1006e077824b013e041200cc09f016a4802009c8eb0001004607191ea801f184400040098c420006004801b00010026012804d001e02f4000841302020022007c00f0002104c924800910b20c1c00092490826216405093a900be00bc0228f331a72225a007c00f00de002400080bb0102009c014939100ee083498887830eb21bf40578000801f013406980090002) (ReplayFast.packedGroup 5 0x12000c00080130ae2017c002807700c210fc996800f2422152c08f400380be003c00c8069000e000c00981c1001601aa001c003004a0044014400b80d2001c001800f0026003404d800b0392005a006c0250021002e00a80770026000c006854b00d200940078141000a4074005850108fd002e283800b023a0ca200bc06700a900360068147002e061c3694015802615c40038623095a00ea003c003002a006c00780068033141400c401b804a43e49954015801e0054280801988fe01a200ac00f002a001e0348051000d005600180251ea61a7406280db001e01a400a85070032006a00ac00f00a1004e0178078802312ac34e400380b6000a007c0450005003601b8002800300c4017800300be00dc00080890da6063c08985410006009c03c4009804e000a003c003008a003400e4003805e017c00180210006009480581788007017c0018f3300060024117801f16ce00bc007801101b2001a007c003001208bc00f8b67009210fc01a827a8013000c00f88ad1ea21fc2003c06f25e1000e034805f0006003c017801300c210fc00a8033000e017c030843f005a0434004807d00464872004c05f087e00240718eb6802b00bc030802d011e009402f807f01d2015c03a88c10da61a440298015010248742ac80950409004e02f8003001e50e428293e70026001c01f809f21664f7c75e80238dae3b02009c013001208da009c00f00be000c017936d01b206547a3911d0dae50ca001c05f007a008c007802f0006004c0e480390106010c0158009223601048f5402b800633b40458007005601fc88940399b8200bc02f8039007a008c00980470b26000c0e48ccb1b8a0c4c0fc808b118a2ff42a28811041a520c5be4039804600bc02f800300260724023803d00ae00246658dc10b2607e483f911b1e0e48e4025401395ca011c017805f000600f4007808316022aa42c981f906262a0c0098b03011623140038039041a34e403f83f300da018c889401380ae0024009404780be00f4011800f005e00946158071000600940e48c6b0087020c0999077205e0106030843e807b008c0078ce88047013c01180468073041c830945880470104007802f026600f401c854100be0284041809320ed003e02f8059001e010c368802f00ca008c04c8399009a51a48868505282a0234208404d80b2003c0218065005e008c04c8399010e1b4406c807f00e628c47cc84af14aa1404101402380b2003c02186d1010e009401180d9029601fc03780910a6208f413e402380b2003c02186d1010e021403d8023006a013402e82d7206a17ea042c059001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37002 : (runProg 6 (evenMask 217) (s37002,get4 s37002 0) p37002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h68 h75 h76 h84 h93 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7151,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4621,(R Z7801 u52 52),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5287,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2665,(R Z6718 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4044 u76 76),(R (R Z7256 u28 28) u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4782 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u102 Z1951 102),(R Z5402 u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2930 u118 118),(R Z6803 u68 68),(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z4254,Z7427,(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R (R Z4893 u76 76) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5520 u93 93) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3341,(R Z6902 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z680,(R Z4393 u93 93),Z7607,Z680⟩,⟨(R u126 Z1539 126),Z5030,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2487 108),(R Z5672 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,(R Z7039 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7180 u75 75),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z4662,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1770,Z5320,Z1770,Z1770⟩,⟨(R u84 Z2710 84),(R Z6737 u68 68),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z305 7),Z4074,(R (R Z7285 u52 52) u75 75),(R u7 Z305 7)⟩,⟨Z1103,(R Z4805 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5428 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z6824 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,Z4288,Z7463,Z483⟩,⟨(R u121 Z1270 121),Z4939,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5564 u93 93),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4423,(R Z7645 u28 28),(R u7 Z710 7)⟩,⟨(R u31 Z1564 31),(R Z5194 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 Z2542 121),(R Z5697 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3919 u93 93),(R Z7207 u75 75),(R u1 Z42 1)⟩,⟨Z928,Z4699,Z928,Z928⟩,⟨(R Z1817 u107 107),Z5340,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2834,(R (R Z6756 u68 68) u75 75),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),Z4114,Z7325,(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z4829 u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z5449,Z2036,Z2036⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6847 u28 28) u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4319,(R Z7510 u52 52),Z551⟩,⟨Z1326,Z4963,Z1326,Z1326⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5590,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6968,Z3446,Z3446⟩⟩,⟨⟨Z771,Z4463,(R Z7689 u28 28),Z771⟩,⟨Z1650,Z5219,Z1650,Z1650⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5806 u107 107) u127 127),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3663,Z7082,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u76 76),(R Z7231 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4737 u76 76) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1855 108),(R Z5382 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6780 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4223,Z7377,(R u71 Z362 71)⟩,⟨Z1182,(R (R Z4871 u76 76) u107 107),Z1182,Z1182⟩,⟨(R u102 Z2071 102),Z5496,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3304 126),(R Z6884 u75 75),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4363,Z7573,(R Z646 u93 93)⟩,⟨(R (R Z1390 u75 75) u95 95),Z4984,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2429,Z5629,Z2429,Z2429⟩,⟨Z3517,(R (R Z6999 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z804,(R Z4510 u127 127),(R (R Z7746 u28 28) u52 52),Z804⟩,⟨(R u65 Z1692 65),Z5240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z5838,Z2645,Z2645⟩,⟨Z3743,Z7121,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R Z7156 u52 52),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4631,(R Z7815 u52 52),(R u65 Z856 65)⟩,⟨(R u102 Z1750 102),Z5292,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2697,(R Z6723 u68 68),Z2697,Z2697⟩⟩,⟨⟨(R Z269 u38 38),Z4054,(R Z7269 u75 75),(R Z269 u38 38)⟩,⟨(R u117 Z1056 117),(R Z4787 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5409,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4259 u93 93),Z7437,(R Z436 u75 75)⟩,⟨(R u84 Z1225 84),(R Z4923 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2200,(R Z5526 u93 93),Z2200,Z2200⟩,⟨Z3355,(R (R Z6907 u28 28) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z686,(R Z4399 u93 93),Z7615,Z686⟩,⟨(R u126 Z1545 126),(R Z5035 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2498 108),(R Z5677 u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,(R Z7045 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7188 u75 75),(R u65 Z29 65)⟩,⟨Z897,(R Z4669 u127 127),Z897,Z897⟩,⟨Z1779,Z5325,Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R Z6742 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4091,Z7294,(R u7 Z316 7)⟩,⟨Z1108,(R (R Z4812 u76 76) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5434 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),(R Z6831 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4302,Z7471,(R Z487 u76 76)⟩,⟨(R Z1282 u93 93),Z4945,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,(R Z5569 u93 93),Z2295,Z2295⟩,⟨Z3422,(R Z6930 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4436 u107 107),(R (R Z7650 u28 28) u52 52),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1571 31),Z5201,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5707 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7068,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R Z7215 u75 75),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4706 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5346,Z1825,Z1825⟩,⟨Z2850,(R (R Z6761 u68 68) u75 75),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),(R Z4119 u127 127),Z7337,(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z4833 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),(R Z5479 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u108 Z3114 108),(R (R Z6861 u52 52) u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4323,(R Z7526 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1337 u122 122),(R Z4967 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2401,Z5595,Z2401,Z2401⟩,⟨Z3470,Z6979,Z3470,Z3470⟩⟩,⟨⟨Z777,(R Z4468 u127 127),(R Z7694 u28 28),Z777⟩,⟨(R Z1654 u95 95),(R Z5223 u93 93),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2613,Z5817,Z2613,Z2613⟩,⟨Z3670,Z7096,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4004 u76 76),(R (R Z7238 u28 28) u75 75),(R Z162 u20 20)⟩,⟨(R u84 Z1005 84),(R Z4744 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1871,(R Z5388 u107 107),Z1871,Z1871⟩,⟨Z2911,(R Z6786 u68 68),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z369 71),Z4227,(R Z7386 u52 52),(R u71 Z369 71)⟩,⟨Z1198,(R Z4877 u76 76),Z1198,Z1198⟩,⟨Z2081,(R Z5502 u127 127),Z2081,Z2081⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R Z4368 u127 127),Z7581,(R Z651 u93 93)⟩,⟨Z1421,Z4989,Z1421,Z1421⟩,⟨(R (R Z2450 u107 107) u127 127),Z5633,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3524,Z7016,Z3524,Z3524⟩⟩,⟨⟨Z808,(R Z4594 u107 107),(R Z7751 u28 28),Z808⟩,⟨(R u65 Z1700 65),(R Z5249 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R Z5851 u127 127),Z2651,Z2651⟩,⟨Z3762,Z7127,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R Z7161 u52 52),(R u1 Z15 1)⟩,⟨Z873,Z4642,(R Z7830 u52 52),Z873⟩,⟨Z1754,(R Z5302 u127 127),Z1754,Z1754⟩,⟨(R u84 Z2701 84),(R Z6728 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u102 Z289 102),Z4062,(R Z7273 u75 75),(R u102 Z289 102)⟩,⟨Z1077,(R Z4793 u76 76),Z1077,Z1077⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5417 u127 127),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6813 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z452,Z4264,(R Z7445 u28 28),Z452⟩,⟨Z1235,Z4929,Z1235,Z1235⟩,⟨Z2207,(R (R Z5531 u93 93) u127 127),Z2207,Z2207⟩,⟨Z3373,(R Z6912 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z695,(R Z4413 u93 93),(R Z7621 u52 52),Z695⟩,⟨(R u31 Z1555 31),Z5040,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2507,Z5684,Z2507,Z2507⟩,⟨Z3594,(R Z7050 u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7194 u75 75),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4675,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,(R (R Z5331 u93 93) u107 107),Z1791,Z1791⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6747 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,Z7300,(R u71 Z320 71)⟩,⟨Z1116,(R (R Z4818 u76 76) u93 93),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z6836 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z500,Z4308,(R Z7477 u52 52),Z500⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4952 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z5574 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z6939,Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4443,Z7668,(R u31 (R u7 Z725 7) 31)⟩,⟨(R u31 Z1579 31),Z5206,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5795 u107 107) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7072 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u76 76),(R Z7220 u75 75),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z4726 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5351 u127 127),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u117 Z2855 117),(R Z6768 u68 68),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4195,Z7347,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z4841 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2057 102),Z5483,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3203 126),(R (R Z6867 u52 52) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z620,Z4343,Z7541,Z620⟩,⟨Z1341,(R Z4973 u93 93),Z1341,Z1341⟩,⟨Z2407,(R Z5618 u107 107),Z2407,Z2407⟩,⟨Z3489,Z6985,Z3489,Z3489⟩⟩,⟨⟨Z783,(R Z4480 u107 107),Z7709,Z783⟩,⟨Z1658,(R Z5229 u93 93),Z1658,Z1658⟩,⟨Z2632,(R Z5822 u127 127),Z2632,Z2632⟩,⟨Z3694,Z7101,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4020 u76 76),(R Z7243 u75 75),(R Z166 u20 20)⟩,⟨(R u84 Z1014 84),(R Z4749 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1899 102),Z5392,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2921,(R (R Z6791 u52 52) u68 68),Z2921,Z2921⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R Z7401 u28 28),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R (R Z4882 u76 76) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5509 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨Z657,(R Z4373 u93 93),(R Z7589 u28 28),Z657⟩,⟨Z1427,Z4999,Z1427,Z1427⟩,⟨Z2454,Z5638,Z2454,Z2454⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z4600 u107 107),(R Z7756 u28 28),(R u1 Z817 1)⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨Z2657,(R Z5862 u127 127),Z2657,Z2657⟩,⟨Z3778,(R Z7134 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7170 u52 52),(R u65 Z19 65)⟩,⟨Z884,(R Z4647 u127 127),Z7847,Z884⟩,⟨(R u106 Z1758 106),(R Z5313 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2705 84),(R Z6733 u68 68),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4067 u93 93),(R Z7280 u75 75),(R u102 Z293 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4798 u76 76) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5423 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z465 u42 42),Z4282,(R Z7450 u28 28),(R Z465 u42 42)⟩,⟨(R u57 Z1245 57),Z4934,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z5558 u93 93) u107 107) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,Z6917,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4418 u93 93) u127 127),Z7636,(R Z703 u110 110)⟩,⟨(R u31 Z1559 31),(R Z5046 u127 127),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R u57 Z2521 57),Z5690,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7056,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R Z7199 u75 75),(R u1 Z38 1)⟩,⟨Z908,Z4687,Z908,Z908⟩,⟨(R Z1813 u107 107),(R Z5335 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R (R Z6751 u68 68) u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4102,Z7309,(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R (R Z4823 u76 76) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5445 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6842 u28 28) u68 68),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z518,(R Z4312 u127 127),(R Z7491 u28 28),Z518⟩,⟨Z1317,Z4958,Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5580 u93 93) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3439,(R Z6957 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R (R Z754 u75 75) u95 95),Z4450,Z7675,(R (R Z754 u75 75) u95 95)⟩,⟨Z1643,Z5214,Z1643,Z1643⟩,⟨Z2589,(R Z5800 u107 107),Z2589,Z2589⟩,⟨Z3651,Z7077,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3990 u76 76),(R (R Z7225 u52 52) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z4732 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1847,Z5358,Z1847,Z1847⟩,⟨(R Z2876 u127 127),(R Z6773 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4200 u93 93),(R Z7357 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z4848 u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2067 102),Z5488,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6876 u52 52) u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z626,Z4350,Z7558,Z626⟩,⟨Z1369,(R (R Z4978 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2413,(R (R Z5624 u107 107) u127 127),Z2413,Z2413⟩,⟨Z3501,(R Z6994 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z794,Z4494,Z7724,Z794⟩,⟨(R u1 Z1668 1),(R (R Z5234 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),(R Z5827 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3724,Z7106,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4028 u76 76),(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4772 u76 76),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5397,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z2925 u118 118),(R (R Z6796 u28 28) u68 68),(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,Z7416,(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z4887 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5515 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4386 u93 93) u107 107),(R Z7594 u28 28),(R u46 Z667 46)⟩,⟨(R u84 Z1438 84),(R Z5023 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2469 46),Z5645,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3550,(R Z7034 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4611 u107 107),(R (R Z7766 u28 28) u52 52),(R u65 Z840 65)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5279 u107 107),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2661,(R (R Z6714 u68 68) u75 75),Z2661,Z2661⟩,⟨Z3784,Z7146,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7152,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4623,(R Z7806 u52 52),(R u65 Z851 65)⟩,⟨(R u102 Z1744 102),Z5289,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2694,(R Z6719 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4046 u76 76) u127 127),(R Z7265 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z4783 u76 76) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u102 Z1954 102),Z5405,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2939 57),(R (R Z6804 u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4255,Z7428,(R u65 Z422 65)⟩,⟨Z1222,(R (R Z4902 u76 76) u127 127),Z1222,Z1222⟩,⟨(R u106 Z2171 106),(R (R Z5523 u93 93) u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3351,(R Z6903 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z681,(R Z4394 u93 93),Z7609,Z681⟩,⟨(R u126 Z1541 126),Z5031,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,(R Z5673 u107 107),Z2488,Z2488⟩,⟨Z3568,(R Z7040 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7181 u75 75),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z4666,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,Z5321,Z1771,Z1771⟩,⟨(R u84 Z2711 84),(R (R Z6738 u28 28) u68 68),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4086 u107 107),(R (R Z7290 u52 52) u75 75),(R u7 Z306 7)⟩,⟨Z1104,(R Z4806 u76 76),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5429 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z6826 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4291,Z7465,(R u106 Z484 106)⟩,⟨(R u121 Z1271 121),Z4940,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5565 u93 93) u127 127),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3412,Z6926,Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4424,(R Z7646 u28 28),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1566 31),Z5195,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5701 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,Z7063,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R Z7208 u75 75),(R u1 Z43 1)⟩,⟨Z932,Z4702,Z932,Z932⟩,⟨Z1818,(R Z5343 u107 107),Z1818,Z1818⟩,⟨Z2842,(R (R Z6757 u68 68) u75 75),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),Z4115,Z7326,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z4830 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z5452,Z2047,Z2047⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6856 u68 68),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4320,(R Z7512 u28 28),Z557⟩,⟨Z1328,Z4964,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5591,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3447,(R Z6969 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z774,Z4464,(R Z7690 u28 28),Z774⟩,⟨Z1651,Z5220,Z1651,Z1651⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5810 u107 107) u127 127),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3665,Z7084,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4001 u76 76),(R Z7232 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4739 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z1858 108),(R Z5383 u107 107),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6782 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4224,Z7378,(R u71 Z363 71)⟩,⟨Z1186,(R (R Z4874 u76 76) u107 107),Z1186,Z1186⟩,⟨(R u102 Z2072 102),Z5497,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3305 126),Z6885,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z647,Z4364,Z7575,Z647⟩,⟨(R Z1391 u75 75),Z4985,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2431,Z5630,Z2431,Z2431⟩,⟨Z3519,(R Z7000 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z805 u76 76),(R Z4512 u127 127),(R Z7747 u28 28),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),Z5241,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z5840,Z2646,Z2646⟩,⟨Z3756,Z7122,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7157,(R u1 Z12 1)⟩,⟨Z859,Z4632,(R Z7821 u52 52),Z859⟩,⟨(R u102 Z1751 102),Z5293,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2698,(R Z6724 u68 68),Z2698,Z2698⟩⟩,⟨⟨(R Z270 u38 38),Z4056,(R (R Z7270 u52 52) u75 75),(R Z270 u38 38)⟩,⟨(R u117 Z1062 117),(R (R Z4790 u76 76) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5411 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6810 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4260 u93 93),Z7439,Z440⟩,⟨(R u84 Z1226 84),Z4924,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,(R Z5527 u93 93),Z2202,Z2202⟩,⟨Z3357,(R Z6909 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4400 u93 93),(R Z7616 u52 52),Z689⟩,⟨(R u126 Z1546 126),Z5036,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2499 108),(R Z5678 u107 107),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3589,(R Z7046 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7189 u75 75),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z4670 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,(R Z5326 u127 127),Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R Z6743 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4092,Z7295,(R u7 Z317 7)⟩,⟨Z1110,(R (R Z4813 u76 76) u93 93),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z5435,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),(R Z6832 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,Z4304,(R Z7472 u52 52),Z496⟩,⟨Z1288,Z4947,Z1288,Z1288⟩,⟨(R u46 Z2299 46),(R Z5570 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,Z6931,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4438,Z7661,(R u7 Z720 7)⟩,⟨(R u31 Z1574 31),Z5202,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5789 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R Z7216 u75 75),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z4707 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,Z5347,Z1831,Z1831⟩,⟨(R Z2851 u53 53),(R (R (R Z6762 u52 52) u68 68) u75 75),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z334,(R Z4120 u127 127),Z7338,Z334⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4835 u76 76),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2053 u38 38),(R (R Z5480 u107 107) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u108 Z3116 108),(R Z6863 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4334 u107 107),(R (R Z7529 u28 28) u52 52),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),(R (R Z4970 u93 93) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2402,Z5596,Z2402,Z2402⟩,⟨Z3471,(R Z6980 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z779,(R Z4477 u107 107),(R (R Z7695 u28 28) u52 52),Z779⟩,⟨(R Z1655 u95 95),(R (R Z5226 u93 93) u107 107),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2625,Z5818,Z2625,Z2625⟩,⟨Z3689,(R Z7097 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4014 u76 76) u107 107),(R Z7240 u75 75),Z163⟩,⟨(R u84 Z1007 84),(R Z4745 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1893 u38 38),(R (R Z5389 u107 107) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R Z6787 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z370 71),Z4228,Z7389,(R u71 Z370 71)⟩,⟨Z1202,(R Z4878 u76 76),Z1202,Z1202⟩,⟨Z2083,Z5506,Z2083,Z2083⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4370 u93 93),Z7582,Z652⟩,⟨(R u84 Z1422 84),(R Z4990 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2451 u127 127),Z5635,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3528,Z7019,Z3528,Z3528⟩⟩,⟨⟨(R Z809 u76 76),(R Z4595 u107 107),(R (R Z7752 u28 28) u52 52),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5250,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z5852 u127 127),Z2652,Z2652⟩,⟨Z3763,(R Z7130 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7162,(R u1 Z16 1)⟩,⟨Z881,Z4643,(R Z7832 u52 52),Z881⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5306 u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2702 84),(R (R Z6729 u52 52) u68 68),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z290,Z4064,(R Z7275 u75 75),Z290⟩,⟨Z1079,(R Z4794 u76 76),Z1079,Z1079⟩,⟨Z1977,(R Z5418 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6815 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z454,Z4266,(R Z7446 u28 28),Z454⟩,⟨(R u57 Z1239 57),Z4930,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,(R (R Z5552 u93 93) u107 107),Z2208,Z2208⟩,⟨Z3375,(R Z6914 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z700 u110 110),(R Z4414 u93 93),Z7624,(R Z700 u110 110)⟩,⟨(R u31 Z1556 31),(R Z5041 u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u57 Z2509 57),Z5685,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R (R Z7051 u52 52) u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7195 u75 75),Z35⟩,⟨(R u84 Z905 84),Z4676,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1792,(R Z5332 u93 93),Z1792,Z1792⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6748 u68 68) u75 75),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4096,Z7301,(R u71 Z321 71)⟩,⟨Z1119,(R (R Z4819 u76 76) u93 93),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R (R Z6837 u52 52) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R Z4309 u127 127),(R Z7481 u52 52),Z503⟩,⟨(R (R Z1312 u28 28) u58 58),Z4953,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R Z5575 u93 93),Z2334,Z2334⟩,⟨Z3430,Z6940,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),Z4447,(R Z7671 u52 52),(R u71 Z733 71)⟩,⟨Z1606,(R Z5207 u127 127),Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5796 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3645,Z7074,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R Z7221 u75 75),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z4727 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5354 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2858,(R (R Z6769 u28 28) u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),Z4196,Z7350,(R u7 Z338 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4842 u76 76),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u102 Z2058 102),Z5485,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z6871 u68 68),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z621,Z4344,Z7546,Z621⟩,⟨Z1355,(R Z4974 u93 93),Z1355,Z1355⟩,⟨Z2409,(R Z5619 u107 107),Z2409,Z2409⟩,⟨Z3491,Z6986,Z3491,Z3491⟩⟩,⟨⟨Z784,Z4486,Z7712,Z784⟩,⟨Z1659,(R Z5230 u93 93),Z1659,Z1659⟩,⟨Z2633,Z5823,Z2633,Z2633⟩,⟨Z3696,Z7102,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u76 76),(R (R Z7246 u52 52) u75 75),Z194⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z4750 u76 76) u127 127),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5394,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2922,(R Z6793 u68 68),Z2922,Z2922⟩⟩,⟨⟨(R u1 Z392 1),Z4236,Z7406,(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z4883 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),(R (R Z5512 u93 93) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R u46 Z659 46),(R Z4374 u93 93),(R Z7590 u28 28),(R u46 Z659 46)⟩,⟨(R u84 Z1429 84),Z5000,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2456 46),Z5640,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3545,Z7024,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R Z4602 u107 107),(R (R Z7757 u28 28) u52 52),(R u1 Z823 1)⟩,⟨Z1712,(R Z5257 u127 127),Z1712,Z1712⟩,⟨Z2658,(R Z5868 u127 127),Z2658,Z2658⟩,⟨Z3780,(R (R Z7135 u28 28) u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7172 u52 52),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R Z4648 u127 127),(R Z7848 u52 52),(R Z885 u20 20)⟩,⟨Z1765,Z5314,Z1765,Z1765⟩,⟨(R u84 Z2707 84),(R Z6734 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z294,(R Z4068 u93 93),(R (R Z7281 u52 52) u75 75),Z294⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4799 u76 76) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5424 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6821 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z472,Z4284,(R (R Z7451 u28 28) u52 52),Z472⟩,⟨(R u57 Z1248 57),(R Z4936 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),(R Z5559 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3385,Z6918,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4419 u93 93) u127 127),Z7637,(R Z704 u110 110)⟩,⟨(R u31 Z1560 31),(R Z5050 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u121 Z2535 121),Z5691,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7057,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u76 76),(R (R Z7200 u52 52) u75 75),(R u1 Z39 1)⟩,⟨Z909,Z4688,Z909,Z909⟩,⟨Z1814,(R Z5337 u93 93),Z1814,Z1814⟩,⟨Z2830,(R (R Z6752 u68 68) u75 75),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),Z4103,(R Z7310 u28 28),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),(R (R Z4824 u76 76) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z5446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R (R Z6843 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4314 u93 93),Z7494,Z519⟩,⟨Z1319,Z4959,Z1319,Z1319⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5584 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z758,Z4451,(R Z7676 u52 52),Z758⟩,⟨Z1644,Z5215,Z1644,Z1644⟩,⟨Z2590,(R (R Z5801 u107 107) u127 127),Z2590,Z2590⟩,⟨Z3656,Z7079,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3994 u76 76) u93 93),(R Z7227 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4734 u76 76),Z958,Z958⟩,⟨(R u108 Z1849 108),Z5360,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2878,(R Z6776 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),Z4203,(R Z7359 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z4868 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2068 102),Z5491,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3301 126),(R (R Z6881 u52 52) u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z629,Z4351,(R Z7568 u28 28),Z629⟩,⟨Z1376,Z4979,Z1376,Z1376⟩,⟨Z2415,Z5625,Z2415,Z2415⟩,⟨Z3503,(R Z6995 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z798,Z4496,(R Z7741 u28 28),Z798⟩,⟨(R u1 Z1669 1),Z5235,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2640,Z5835,Z2640,Z2640⟩,⟨Z3735,Z7110,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u76 76),(R (R Z7252 u28 28) u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4777 u76 76),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u117 Z1909 117),Z5398,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2926 u118 118),(R Z6798 u68 68),(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4249 u127 127),Z7417,(R u1 Z401 1)⟩,⟨(R u84 Z1215 84),(R (R Z4888 u76 76) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R Z5516 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z6899 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4387 u93 93) u107 107),(R (R Z7595 u28 28) u52 52),(R u46 Z670 46)⟩,⟨(R Z1443 u76 76),(R Z5027 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5646 u127 127),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3551,Z7035,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z4614 u107 107),(R Z7767 u28 28),(R u65 Z843 65)⟩,⟨(R u102 Z1739 102),(R Z5282 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2662,(R Z6715 u68 68),Z2662,Z2662⟩,⟨Z3787,Z7147,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,Z7153,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4624,Z7809,(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),Z5290,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2695,(R Z6720 u68 68),Z2695,Z2695⟩⟩,⟨⟨Z247,(R (R Z4047 u76 76) u127 127),(R Z7266 u75 75),Z247⟩,⟨(R Z1049 u53 53),(R (R Z4785 u76 76) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1957 102),Z5406,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2941 57),(R Z6806 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4257 u93 93),Z7431,(R u65 Z430 65)⟩,⟨Z1223,(R (R Z4903 u76 76) u127 127),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5524 u93 93),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3352,(R Z6904 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4395 u93 93),Z7612,Z683⟩,⟨(R u126 Z1542 126),Z5033,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2489,(R Z5674 u107 107),Z2489,Z2489⟩,⟨Z3569,(R Z7042 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R Z7182 u75 75),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z4667,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,Z5322,Z1773,Z1773⟩,⟨(R u84 Z2712 84),(R Z6740 u68 68),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4088 u107 107),(R (R Z7292 u52 52) u75 75),(R u7 Z314 7)⟩,⟨Z1105,(R Z4807 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6827 u52 52) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z485 106),Z4294,(R Z7466 u52 52),(R u106 Z485 106)⟩,⟨(R u121 Z1276 121),(R Z4943 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2285 108),(R Z5566 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3413,Z6927,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R Z4434 u107 107),(R Z7647 u28 28),(R u7 Z714 7)⟩,⟨(R u31 Z1568 31),Z5196,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u121 Z2547 121),Z5705,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z7065,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),(R Z7209 u75 75),(R u1 Z44 1)⟩,⟨Z935,Z4703,Z935,Z935⟩,⟨Z1819,Z5344,Z1819,Z1819⟩,⟨(R Z2848 u53 53),(R (R Z6758 u68 68) u75 75),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z331 71),Z4116,(R Z7333 u28 28),(R u71 Z331 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4831 u76 76),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2049,(R Z5453 u127 127),Z2049,Z2049⟩,⟨(R u108 Z3105 108),(R Z6858 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4321,Z7515,(R (R Z569 u28 28) u44 44)⟩,⟨Z1331,(R Z4965 u127 127),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5592,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3452,(R Z6972 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z775,(R Z4466 u127 127),(R Z7691 u28 28),Z775⟩,⟨Z1652,(R Z5221 u127 127),Z1652,Z1652⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5815 u107 107) u127 127),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3666,Z7088,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z156,(R Z4002 u76 76),(R Z7233 u75 75),Z156⟩,⟨(R u84 Z1001 84),(R (R Z4742 u76 76) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1861 108),(R Z5384 u107 107),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6783 u28 28) u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4225,(R Z7381 u52 52),(R u71 Z364 71)⟩,⟨Z1191,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1191,Z1191⟩,⟨Z2075,(R Z5498 u127 127),Z2075,Z2075⟩,⟨(R u126 Z3306 126),Z6886,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4366 u127 127),(R Z7576 u52 52),(R Z649 u93 93)⟩,⟨(R (R Z1392 u75 75) u95 95),Z4986,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5631 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3521,Z7010,Z3521,Z3521⟩⟩,⟨⟨(R Z806 u76 76),(R Z4590 u107 107),(R Z7748 u28 28),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),Z5242,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,(R Z5842 u127 127),Z2647,Z2647⟩,⟨Z3757,Z7123,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7158,(R u1 Z13 1)⟩,⟨Z864,Z4639,Z7824,Z864⟩,⟨(R u106 Z1752 106),Z5295,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2699 84),(R Z6725 u68 68),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u102 Z286 102),Z4058,(R Z7271 u75 75),(R u102 Z286 102)⟩,⟨(R Z1070 u93 93),(R Z4791 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5415,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6811 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z443,Z4262,Z7441,Z443⟩,⟨(R u84 Z1227 84),Z4925,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2204,(R Z5529 u93 93),Z2204,Z2204⟩,⟨Z3359,(R Z6910 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4403 u93 93),Z7617,Z690⟩,⟨(R Z1547 u93 93),Z5037,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2500,(R (R Z5679 u107 107) u127 127),Z2500,Z2500⟩,⟨Z3591,(R Z7047 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7191 u75 75),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z4671 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,(R Z5327 u93 93),Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R Z6745 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4093,Z7296,(R u71 Z318 71)⟩,⟨Z1113,(R (R Z4814 u76 76) u93 93),Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z5436,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6833 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z497,Z4306,Z7474,Z497⟩,⟨Z1296,Z4949,Z1296,Z1296⟩,⟨(R u46 Z2302 46),(R (R Z5571 u93 93) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3425,Z6934,Z3425,Z3425⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4439,Z7662,(R u31 (R u7 Z722 7) 31)⟩,⟨(R u31 Z1577 31),Z5203,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨Z2560,(R Z5793 u107 107),Z2560,Z2560⟩,⟨Z3641,Z7070,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3971 u127 127),(R (R Z7217 u28 28) u75 75),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4722,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5349,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2852 117),(R (R Z6763 u68 68) u75 75),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,Z7340,(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z4836 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u38 38),Z5481,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u108 Z3117 108),(R Z6864 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z599,Z4340,Z7539,Z599⟩,⟨(R Z1339 u122 122),(R Z4971 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2403,(R Z5597 u127 127),Z2403,Z2403⟩,⟨Z3472,(R Z6982 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z780,(R Z4478 u107 107),Z7705,Z780⟩,⟨(R Z1656 u95 95),(R Z5227 u93 93),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2626,Z5820,Z2626,Z2626⟩,⟨Z3690,Z7099,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4016 u76 76) u107 107),(R Z7241 u75 75),(R Z164 u20 20)⟩,⟨(R u84 Z1009 84),(R Z4746 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5390,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2913,(R Z6788 u68 68),Z2913,Z2913⟩⟩,⟨⟨(R Z386 u68 68),Z4231,(R Z7390 u52 52),(R Z386 u68 68)⟩,⟨(R Z1203 u20 20),(R Z4880 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5507 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4371 u93 93),Z7583,Z653⟩,⟨Z1424,(R Z4993 u107 107),Z1424,Z1424⟩,⟨(R (R Z2452 u107 107) u127 127),Z5636,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3530,(R Z7020 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z810 u76 76),(R Z4596 u107 107),(R Z7753 u28 28),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),Z5251,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z5856 u127 127),Z2655,Z2655⟩,⟨Z3775,(R Z7131 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z7164,(R u1 Z17 1)⟩,⟨Z882,Z4644,(R Z7835 u52 52),Z882⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5311 u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2703,(R (R Z6731 u68 68) u75 75),Z2703,Z2703⟩⟩,⟨⟨(R u102 Z291 102),(R Z4065 u93 93),(R (R Z7276 u52 52) u75 75),(R u102 Z291 102)⟩,⟨Z1082,(R Z4796 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5419 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R (R Z6816 u52 52) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4268,(R Z7447 u28 28),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),Z4931,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R (R Z5553 u93 93) u107 107),Z2209,Z2209⟩,⟨Z3378,(R (R Z6915 u52 52) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z701 u110 110),(R Z4415 u93 93),(R Z7630 u52 52),(R Z701 u110 110)⟩,⟨(R u31 Z1557 31),Z5042,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u57 Z2515 57),(R Z5686 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z7052 u75 75),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7196 u75 75),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4684,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1794,(R Z5333 u93 93),Z1794,Z1794⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6749 u68 68) u75 75),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4098,Z7302,(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),(R (R Z4820 u76 76) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z5441,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R (R Z6840 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R Z4310 u127 127),(R Z7486 u52 52),Z514⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4954,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z5576 u93 93) u127 127),Z2336,Z2336⟩,⟨Z3433,Z6941,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),Z4448,Z7672,(R u71 Z740 71)⟩,⟨(R u31 Z1614 31),(R Z5208 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5797 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7075,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z3986 u76 76),(R Z7222 u75 75),(R Z87 u68 68)⟩,⟨(R u84 Z948 84),(R Z4730 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1845,Z5355,Z1845,Z1845⟩,⟨(R u117 Z2863 117),(R Z6771 u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4197 u93 93),(R Z7355 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4844 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2059 102),Z5486,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u31 Z3230 31),(R (R Z6872 u52 52) u68 68),(R u31 Z3230 31),(R u31 Z3230 31)⟩⟩,⟨⟨Z623,Z4346,Z7547,Z623⟩,⟨(R u31 Z1358 31),(R Z4976 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2411,(R Z5622 u107 107),Z2411,Z2411⟩,⟨Z3498,Z6989,Z3498,Z3498⟩⟩,⟨⟨Z787,Z4490,Z7713,Z787⟩,⟨(R u1 Z1663 1),(R Z5232 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z5825,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7104,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4024 u76 76),(R (R Z7249 u28 28) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z4770 u76 76) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1902 102),Z5395,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2923,(R Z6794 u68 68),Z2923,Z2923⟩⟩,⟨⟨(R u1 Z395 1),Z4246,(R Z7413 u28 28),(R u1 Z395 1)⟩,⟨Z1210,(R Z4884 u76 76),Z1210,Z1210⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5513 u93 93),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨Z663,(R Z4375 u93 93),(R Z7591 u28 28),Z663⟩,⟨(R u84 Z1431 84),(R Z5001 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2458 46),Z5641,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3546,(R Z7025 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),(R Z4603 u107 107),(R Z7760 u28 28),(R u1 Z825 1)⟩,⟨Z1715,(R Z5277 u107 107),Z1715,Z1715⟩,⟨Z2659,(R Z5872 u127 127),Z2659,Z2659⟩,⟨Z3782,(R Z7136 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7173 u75 75),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4654,(R Z7852 u52 52),(R Z887 u20 20)⟩,⟨Z1767,Z5315,Z1767,Z1767⟩,⟨(R u84 Z2708 84),(R Z6735 u68 68),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z302 7),Z4070,(R Z7282 u75 75),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4800 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5425 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6822 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z473 106),Z4285,(R Z7452 u28 28),(R u106 Z473 106)⟩,⟨(R u57 Z1253 57),Z4937,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2214 u44 44),(R Z5560 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4420 u93 93) u127 127),Z7640,Z705⟩,⟨(R u31 Z1562 31),Z5054,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5692 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,(R Z7058 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3907,(R Z7202 u75 75),(R u1 Z40 1)⟩,⟨Z915,(R Z4689 u127 127),Z915,Z915⟩,⟨(R Z1815 u107 107),(R Z5338 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2832,(R (R Z6753 u68 68) u75 75),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z327 71),Z4104,Z7313,(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6845 u28 28) u68 68),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4315 u93 93),(R Z7502 u28 28),Z547⟩,⟨Z1320,Z4960,Z1320,Z1320⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5586 u93 93) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩,⟨⟨Z764,Z4459,Z7677,Z764⟩,⟨Z1646,Z5216,Z1646,Z1646⟩,⟨Z2596,(R Z5802 u107 107),Z2596,Z2596⟩,⟨Z3658,(R Z7080 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3995 u76 76) u93 93),(R (R Z7228 u28 28) u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4735 u76 76),Z969,Z969⟩,⟨Z1850,Z5361,Z1850,Z1850⟩,⟨Z2888,(R (R Z6777 u52 52) u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4204,Z7370,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z4869 u76 76) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2069 102),Z5492,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3302 126),(R Z6882 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,Z4358,Z7571,Z632⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z4982 u107 107),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2418,Z5626,Z2418,Z2418⟩,⟨Z3505,(R Z6996 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z799,Z4506,(R Z7743 u28 28),Z799⟩,⟨(R u1 Z1672 1),(R Z5238 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R Z5836 u127 127),Z2642,Z2642⟩,⟨Z3739,Z7112,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4038 u76 76),(R (R Z7254 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4779 u76 76),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u117 Z1911 117),Z5400,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2927 u118 118),(R Z6799 u68 68),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4251 u127 127),Z7418,(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),(R Z4889 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R Z5518 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z6900,Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),(R Z4391 u93 93),(R Z7596 u28 28),(R Z673 u30 30)⟩,⟨(R u31 Z1461 31),(R (R Z5028 u107 107) u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u108 Z2485 108),Z5650,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,(R Z7036 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4618 u107 107) u127 127),(R (R Z7768 u28 28) u52 52),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),(R (R Z5284 u107 107) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2663,(R Z6716 u68 68),Z2663,Z2663⟩,⟨Z3789,Z7149,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7155,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4628,(R Z7810 u52 52),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5291 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2696 84),(R (R Z6721 u28 28) u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z268,(R (R Z4048 u76 76) u127 127),(R Z7267 u75 75),Z268⟩,⟨(R u117 Z1053 117),(R Z4786 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1963 102),(R Z5407 u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),(R Z6807 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u93 93),Z7436,(R u65 Z431 65)⟩,⟨Z1224,Z4922,Z1224,Z1224⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5525 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3353,(R Z6906 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z684,(R Z4396 u93 93),Z7613,Z684⟩,⟨(R u126 Z1544 126),Z5034,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2497 108),(R Z5675 u107 107),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3570,(R (R Z7043 u28 28) u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7183 u75 75),(R u65 Z28 65)⟩,⟨Z895,Z4668,Z895,Z895⟩,⟨Z1777,Z5324,Z1777,Z1777⟩,⟨Z2713,(R Z6741 u68 68),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z315 7),Z4089,Z7293,(R u7 Z315 7)⟩,⟨Z1107,(R Z4811 u76 76),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z5431,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4295,Z7469,(R u106 Z486 106)⟩,⟨(R u121 Z1277 121),Z4944,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5567 u93 93),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3415,Z6929,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R Z4435 u107 107),(R Z7649 u28 28),(R u7 Z716 7)⟩,⟨(R u31 Z1569 31),Z5200,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u121 Z2548 121),(R Z5706 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7066 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R Z7210 u75 75),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4704,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,Z5345,Z1822,Z1822⟩,⟨(R Z2849 u53 53),(R (R Z6759 u68 68) u75 75),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4118 u127 127),Z7336,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z4832 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,(R Z5474 u107 107),Z2050,Z2050⟩,⟨(R u108 Z3107 108),(R Z6860 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4322,(R Z7520 u52 52),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1336 u122 122),(R Z4966 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5593,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨Z776,(R Z4467 u127 127),(R Z7692 u28 28),Z776⟩,⟨(R Z1653 u95 95),(R Z5222 u93 93),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5816 u107 107) u127 127),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3668,Z7090,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,(R Z4003 u76 76),(R Z7235 u75 75),Z159⟩,⟨(R u84 Z1003 84),(R Z4743 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1867 u68 68),(R Z5387 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2910,(R Z6785 u68 68),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z368 71),Z4226,Z7383,(R u71 Z368 71)⟩,⟨Z1197,(R Z4876 u76 76),Z1197,Z1197⟩,⟨Z2076,Z5501,Z2076,Z2076⟩,⟨(R Z3315 u127 127),Z6887,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4367 u127 127),(R Z7578 u28 28),(R Z650 u93 93)⟩,⟨(R (R Z1393 u75 75) u95 95),Z4988,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R Z2449 u107 107),Z5632,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z7014 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z807 u76 76),(R Z4592 u107 107),(R Z7749 u28 28),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),Z5245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z5846 u127 127),Z2649,Z2649⟩,⟨Z3760,(R Z7126 u52 52),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7160,(R u1 Z14 1)⟩,⟨Z869,Z4640,(R Z7825 u52 52),Z869⟩,⟨(R u106 Z1753 106),(R Z5297 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,(R Z6726 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z4060,(R Z7272 u75 75),(R u102 Z288 102)⟩,⟨Z1076,(R Z4792 u76 76),Z1076,Z1076⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5416 u127 127),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z6812 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z446,Z4263,(R Z7442 u52 52),Z446⟩,⟨Z1232,(R Z4928 u107 107),Z1232,Z1232⟩,⟨Z2206,(R Z5530 u93 93),Z2206,Z2206⟩,⟨Z3372,(R Z6911 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z692,(R Z4411 u93 93),Z7620,Z692⟩,⟨(R u31 Z1554 31),Z5039,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2504 u110 110),Z5680,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3593,(R Z7048 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z7192 u28 28) u75 75),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z4672 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,(R Z5328 u93 93),Z1790,Z1790⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6746 u52 52) u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4094,(R Z7297 u28 28),(R u71 Z319 71)⟩,⟨Z1114,(R (R (R Z4817 u76 76) u93 93) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5437,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z6834 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,Z4307,Z7476,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4951 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5572 u93 93),Z2310,Z2310⟩,⟨Z3427,(R Z6936 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4442,Z7667,(R u7 Z723 7)⟩,⟨(R u31 Z1578 31),Z5205,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5794 u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u76 76),(R Z7219 u75 75),(R u65 Z69 65)⟩,⟨Z943,Z4723,Z943,Z943⟩,⟨(R (R Z1842 u44 44) u52 52),Z5350,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u117 Z2854 117),(R Z6764 u68 68),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4192,Z7346,(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z4837 u76 76) u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2055,Z5482,Z2055,Z2055⟩,⟨(R Z3119 u122 122),(R Z6866 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z609,Z4342,Z7540,Z609⟩,⟨(R Z1340 u122 122),(R Z4972 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2404,(R Z5617 u107 107),Z2404,Z2404⟩,⟨Z3475,Z6984,Z3475,Z3475⟩⟩,⟨⟨Z782,(R Z4479 u107 107),Z7707,Z782⟩,⟨(R Z1657 u95 95),(R Z5228 u93 93),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2629,Z5821,Z2629,Z2629⟩,⟨Z3691,Z7100,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4018 u76 76),(R Z7242 u75 75),(R Z165 u20 20)⟩,⟨(R u84 Z1011 84),(R Z4748 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1897 u53 53),Z5391,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2914,(R Z6790 u68 68),Z2914,Z2914⟩⟩,⟨⟨Z387,Z4232,Z7396,Z387⟩,⟨(R Z1205 u20 20),(R Z4881 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2097 57),(R Z5508 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3320,(R Z6891 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z654,(R Z4372 u93 93),Z7585,Z654⟩,⟨(R u84 Z1425 84),Z4995,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5637 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3531,Z7021,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4598 u107 107),(R Z7754 u28 28),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5255,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z5861 u127 127),Z2656,Z2656⟩,⟨Z3776,(R Z7132 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R Z7165 u52 52),(R u1 Z18 1)⟩,⟨Z883,(R Z4646 u127 127),(R Z7846 u52 52),Z883⟩,⟨(R u102 Z1757 102),(R Z5312 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2704,(R Z6732 u68 68),Z2704,Z2704⟩⟩,⟨⟨(R u102 Z292 102),(R Z4066 u93 93),(R Z7278 u75 75),(R u102 Z292 102)⟩,⟨Z1088,(R Z4797 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z6818 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4278 u107 107),(R Z7448 u28 28),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),Z4932,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u44 44),(R (R Z5557 u93 93) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,(R Z6916 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R Z702 u110 110),(R Z4416 u93 93),(R Z7633 u28 28),(R Z702 u110 110)⟩,⟨(R u31 Z1558 31),Z5044,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u57 Z2516 57),Z5687,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,Z7054,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7197 u75 75),(R u1 Z37 1)⟩,⟨Z907,Z4686,Z907,Z907⟩,⟨Z1803,(R Z5334 u93 93),Z1803,Z1803⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6750 u68 68) u75 75),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,Z7308,(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R (R Z4821 u76 76) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5442 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),(R (R Z6841 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4311 u127 127),(R Z7488 u52 52),Z515⟩,⟨Z1316,(R Z4957 u107 107),Z1316,Z1316⟩,⟨Z2339,(R Z5579 u93 93),Z2339,Z2339⟩,⟨Z3437,(R Z6949 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),Z4449,Z7673,(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5210,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5799 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7076,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u76 76),(R Z7224 u75 75),Z88⟩,⟨(R u84 Z950 84),(R Z4731 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1846 108),Z5356,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2864 117),(R Z6772 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4199 u93 93),(R Z7356 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z4847 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R Z5487 u127 127),Z2064,Z2064⟩,⟨(R u31 Z3231 31),(R Z6875 u68 68),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z625,Z4347,(R Z7550 u52 52),Z625⟩,⟨(R Z1365 u28 28),(R Z4977 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R Z5623 u107 107),Z2412,Z2412⟩,⟨Z3500,(R Z6990 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z788,Z4492,(R Z7716 u52 52),Z788⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z5826,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3722,(R Z7105 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4026 u76 76),(R (R Z7250 u28 28) u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z4771 u76 76),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5396 u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2924,(R Z6795 u68 68),Z2924,Z2924⟩⟩,⟨⟨(R u1 Z396 1),Z4247,Z7415,(R u1 Z396 1)⟩,⟨Z1212,(R Z4886 u76 76),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5514 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z665 46),(R Z4376 u93 93),(R Z7592 u28 28),(R u46 Z665 46)⟩,⟨(R u84 Z1435 84),(R Z5021 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2463,(R Z5642 u127 127),Z2463,Z2463⟩,⟨Z3547,Z7028,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),(R Z4610 u107 107),(R (R Z7761 u28 28) u52 52),(R u1 Z827 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5278 u107 107),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2660,(R Z6713 u68 68),Z2660,Z2660⟩,⟨Z3783,Z7145,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7178 u28 28) u75 75),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),Z4655,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1768,Z5319,Z1768,Z1768⟩,⟨Z2709,(R Z6736 u68 68),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z304 7),Z4071,(R Z7284 u75 75),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4801 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5426 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z6823 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4287,Z7461,(R u106 Z476 106)⟩,⟨(R u121 Z1265 121),(R Z4938 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5563 u93 93),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4422,(R Z7641 u52 52),(R u7 Z707 7)⟩,⟨(R u31 Z1563 31),(R Z5056 u127 127),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u121 Z2541 121),Z5695,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R Z7204 u75 75),(R u1 Z41 1)⟩,⟨Z917,(R Z4691 u127 127),Z917,Z917⟩,⟨(R Z1816 u107 107),(R (R Z5339 u93 93) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2833,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z328 71),Z4110,(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨Z1129,(R Z4826 u76 76),Z1129,Z1129⟩,⟨Z2035,Z5448,Z2035,Z2035⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4316 u93 93),Z7506,Z548⟩,⟨Z1322,Z4961,Z1322,Z1322⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5589 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3445,Z6965,Z3445,Z3445⟩⟩,⟨⟨Z770,Z4462,Z7679,Z770⟩,⟨Z1649,Z5217,Z1649,Z1649⟩,⟨Z2602,(R Z5804 u107 107),Z2602,Z2602⟩,⟨Z3661,Z7081,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3996 u76 76) u93 93),(R Z7230 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z4736 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1852 108),(R Z5362 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6779 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4218 u107 107),(R Z7375 u52 52),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z4870 u76 76) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2070 102),(R Z5493 u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3303 126),(R (R Z6883 u52 52) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z638,Z4362,Z7572,Z638⟩,⟨(R Z1389 u95 95),Z4983,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2426,Z5627,Z2426,Z2426⟩,⟨Z3506,(R Z6998 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z800,Z4508,(R Z7745 u28 28),Z800⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R Z5837 u127 127),Z2644,Z2644⟩,⟨Z3742,Z7120,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4781 u76 76),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5401,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2928 u118 118),(R Z6801 u68 68),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4252 u127 127),Z7420,(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z4892 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5519 u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3337,(R Z6901 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z679,(R Z4392 u93 93),Z7605,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),Z5029,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),(R Z5652 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,(R Z7038 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4619 u107 107) u127 127),Z7800,(R u65 Z847 65)⟩,⟨Z1741,Z5285,Z1741,Z1741⟩,⟨Z2664,(R Z6717 u68 68),Z2664,Z2664⟩,⟨Z3818,(R Z7150 u52 52),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37002 ok37002)
