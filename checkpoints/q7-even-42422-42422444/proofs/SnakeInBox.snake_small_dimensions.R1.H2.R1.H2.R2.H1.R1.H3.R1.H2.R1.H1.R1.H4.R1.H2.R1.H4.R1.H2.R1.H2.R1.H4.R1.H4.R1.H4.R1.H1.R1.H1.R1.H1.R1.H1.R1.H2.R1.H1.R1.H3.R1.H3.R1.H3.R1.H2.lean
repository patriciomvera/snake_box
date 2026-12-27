import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21203 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85765396955164) (lf 155653) (lf 155653)) (node (lf 11544076450) (lf 1117004865827668044) (lf 11544076450) (lf 11544076450)) (node (lf 182524098199564) (lf 8560289124092278980616) (lf 182524098199564) (lf 182524098199564)) (node (lf 3449251) (lf 1044943977549987910) (lf 3449251) (lf 3449251))) (node (node (lf 352267) (lf 12482936872) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 134704671064076) (lf 7449485359) (lf 7449485359)) (node (lf 121510733373595) (lf 8191264172823892541452) (lf 121510733373595) (lf 121510733373595)) (lf 3162439)) (node (node (lf 12013707411) (lf 119858310840364) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 134703463465030) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1612345848116068390) (lf 8560289131788860375062) (lf 1612345848116068390) (lf 1612345848116068390)) (lf 85770967351324)) (node (node (lf 103914386137229) (lf 1008916280176803912) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042054213) (lf 972859992011096072) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317522337840) (lf 8560081973902582349860) (lf 202317522337840) (lf 202317522337840)) (lf 12483354724))) (node (node (node (lf 1335435) (lf 119857236836380) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 139653412601942) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 7305604284502109274124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3260687) (lf 999917877686157380) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 1117002666804314152) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 134702523662358) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690001999) (lf 7010483405318030360596) (lf 53332690001999) (lf 53332690001999)) (lf 3391829)) (node (node (lf 12416376981) (lf 14631256116) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117051) (lf 134704671522884) (lf 140200686117051) (lf 140200686117051)) (node (lf 8121032807) (lf 828755800259641370) (lf 8121032807) (lf 8121032807)) (lf 5637472267)) (node (node (lf 6375858207) (lf 126456320278614) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 7453205256490795139080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040055) (lf 114361558679590) (lf 2040055) (lf 2040055)) (lf 139650862153739))) (node (node (node (lf 9463472261) (lf 981894680399118364) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 16443326538) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7231871351402665394188) (lf 14966972619) (lf 14966972619)) (lf 3178785)) (node (node (lf 1302667) (lf 136347495727144) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1103509462792863776) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818464) (lf 972885281584218132) (lf 193520556818464) (lf 193520556818464)) (lf 3506533)) (node (node (lf 972878685320429704) (lf 109957874253876) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028272) (lf 1103512766159634536) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907238) (lf 8560199061995336056858) (lf 16644907238) (lf 16644907238)) (lf 94563637493771)) (node (node (lf 123705863954589) (lf 918839883811356736) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477237857281687560) (lf 8560036922513145774088) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9445854496202495295672) (lf 114361558712362) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9060401236))) (node (node (node (lf 1122439) (lf 918828887084204072) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 134704134160392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 8560081960708442816524) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211569)) (node (node (lf 3288604689) (lf 119859251085356) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 134704134406182) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9445746396616225063072) (lf 972867689532129302) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3187075)) (node (node (lf 1286173) (lf 1035951066443415604) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 828743704423596040) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757540335786) (lf 936857584882204704) (lf 129757540335786) (lf 129757540335786)) (lf 136348502523956)) (node (node (lf 2886000675) (lf 109957874352200) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 999900281473581064) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153061708850118878) (lf 118761215885360) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 17047437323)))) (node (node (node (node (lf 286739) (lf 139648446038044) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 14630551636) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 7010429357724455305228) (lf 130306155323595) (lf 130306155323595)) (node (lf 3211529) (lf 122059750834270) (lf 3211529) (lf 3211529))) (node (node (lf 1400971) (lf 136351925076008) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1103473178103300116) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 7231799298206673846292) (lf 120410684874907) (lf 120410684874907)) (lf 3342663)) (node (node (lf 14161240211) (lf 1008926174841929772) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 16443441336) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777063) (lf 828750302701420570) (lf 131407277777063) (lf 131407277777063)) (lf 1116978478555529244)) (node (node (lf 8117414157133615939724) (lf 139651400024136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 918844288368394372) (lf 6272586614173472079880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2007251) (lf 1044936279626416164) (lf 2007251) (lf 2007251)) (lf 136351925075979))) (node (node (node (lf 1597603) (lf 900822190525055004) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 1117019166055792742) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 6125039685380314759180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3211543) (lf 999917877820375110) (lf 3211543) (lf 3211543))) (node (node (lf 6346382602072256233604) (lf 14630420520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1103509462121775126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123710025195679) (lf 936838892378947604) (lf 123710025195679) (lf 123710025195679)) (lf 3539285)) (node (node (lf 14563860617) (lf 17047175220) (lf 14563860617) (lf 14563860617)) (node (lf 140200686117039) (lf 1103509465343000646) (lf 140200686117039) (lf 140200686117039)) (node (lf 8121032805) (lf 7453277323980437848090) (lf 8121032805) (lf 8121032805)) (lf 123151745089547)) (node (node (lf 10671579287) (lf 123157785378912) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 8560009900915381501960) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2039929) (lf 936856485773213734) (lf 2039929) (lf 2039929)) (lf 109960223293512))) (node (node (node (lf 10000375941) (lf 1144026466007744540) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1103463281693196296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 8560036924712169029644) (lf 16040845519) (lf 16040845519)) (lf 3162407)) (node (node (lf 1433735) (lf 102266124533804) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 96768029491236) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025179345) (lf 972886381095862292) (lf 123710025179345) (lf 123710025179345)) (lf 3408241)) (node (node (lf 120407194837147) (lf 1008918473160097844) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691323553) (lf 5903588682303826657288) (lf 106115691323553) (lf 106115691323553)) (node (lf 16644907208) (lf 972868789714862112) (lf 16644907208) (lf 16644907208)) (lf 1035922479140667403)) (node (node (lf 12953329821) (lf 105559827841088) (lf 12953329821) (lf 12953329821)) (node (lf 128107132035271) (lf 828759097586614280) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105533) (lf 891813893100847152) (lf 2105533) (lf 2105533)) (lf 126450682986507))) (node (node (node (lf 1122313) (lf 94564711235624) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 81373255860236) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860928987282) (lf 114361558466572) (lf 119860928987282) (lf 119860928987282)) (lf 3424565)) (node (node (lf 14026940557) (lf 864785692092792876) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287171734) (lf 111062083518506) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859779) (lf 114361558548502) (lf 1859779) (lf 1859779)) (lf 112159246352395)) (node (node (lf 18143888187405) (lf 17046470708) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 972858892499451912) (lf 13356277955) (lf 13356277955)) (node (lf 15906480301) (lf 1044949473497514016) (lf 15906480301) (lf 15906480301)) (lf 17046077451)) (node (node (lf 15235063971) (lf 1008926176720977992) (lf 15235063971) (lf 15235063971)) (node (lf 8560262142083443769480) (lf 7453367386077380771848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1148553160883421374) (lf 891817192172601406) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1117015860944044043)))) (node (node (node (node (lf 1106053) (lf 981879287236100124) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 1117015860944044116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301381) (lf 972859992279531532) (lf 121510062301381) (lf 121510062301381)) (node (lf 3178765) (lf 127557845844072) (lf 3178765) (lf 3178765))) (node (node (lf 80999653353768227677749252) (lf 119859652853800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1103489670777962516) (lf 16040468655) (lf 16040468655)) (node (lf 990912328639266970) (lf 6125012668180596998164) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244363)) (node (node (lf 85771907383428) (lf 1116987273641754668) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 15570763880) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394310) (lf 7453205266386399789082) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 94567060045864)) (node (node (lf 2214846491) (lf 1117004870257147980) (lf 2214846491) (lf 2214846491)) (node (lf 112163609419908) (lf 6051252706886319079432) (lf 112163609419908) (lf 112163609419908)) (node (lf 2023603) (lf 118761215787044) (lf 2023603) (lf 2023603)) (lf 105558753935371))) (node (node (node (lf 1409359877) (lf 1008908581582143516) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 139654620708964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 3326231) (lf 127557846040680) (lf 3326231) (lf 3326231))) (node (node (lf 647185) (lf 17046339624) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 1103490770692259866) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202699612319) (lf 7305703368091958116372) (lf 140202699612319) (lf 140202699612319)) (lf 3440993)) (node (node (lf 14564139157) (lf 105558888153140) (lf 14564139157) (lf 14564139157)) (node (lf 17114325179) (lf 1769680) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 114361558581274) (lf 66527500738601) (lf 66527500738601)) (lf 126450682626059)) (node (node (lf 14966579351) (lf 136351925076068) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 7453223270889304653832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 25233924200) (lf 936857585284857894) (lf 25233924200) (lf 25233924200)) (lf 139651399639112))) (node (node (node (lf 13221666949) (lf 119857237229596) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 1103473177297993736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556937) (lf 8191120057635816423436) (lf 123709085556937) (lf 123709085556937)) (lf 3244331)) (node (node (lf 1695919) (lf 94563637559340) (lf 1695919) (lf 1695919)) (node (lf 12819308695) (lf 1103490771363348516) (lf 12819308695) (lf 12819308695)) (node (lf 123709890961617) (lf 5903651740395191353366) (lf 123709890961617) (lf 123709890961617)) (lf 3539313)) (node (node (lf 120407194820755) (lf 123151745450036) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288670369) (lf 828739306377019400) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906463915) (lf 891813892027105312) (lf 15906463915) (lf 15906463915)) (lf 105557411659787)) (node (node (lf 12953329809) (lf 1035933474257289280) (lf 12953329809) (lf 12953329809)) (node (lf 119311039013061) (lf 7453277314084833198088) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941725) (lf 1044936280431722544) (lf 1941725) (lf 1941725)) (lf 9060515926))) (node (node (node (lf 9740205138888510980100) (lf 105557411659816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 1103478675124649996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 7453340366678639755276) (lf 52232641372183) (lf 52232641372183)) (lf 3244351)) (node (node (lf 11879587985) (lf 9150449846254446313516) (lf 11879587985) (lf 11879587985)) (node (lf 2039993) (lf 12349472816) (lf 2039993) (lf 2039993)) (node (lf 195720049893412) (lf 972885281718435862) (lf 195720049893412) (lf 195720049893412)) (lf 85764591550475)) (node (node (lf 103914654638235) (lf 105565599203392) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023)) (lf 109963646165064)) (node (node (lf 12013887651) (lf 139652608098376) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8560172030501967134728) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249018081) (lf 114362364133444) (lf 17249018081) (lf 17249018081)) (lf 136348502524004)))) (node (node (node (node (lf 1597573) (lf 102265050791964) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 17046470740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 6272586616372495335436) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326221) (lf 118761216000062) (lf 3326221) (lf 3326221))) (node (node (lf 112709673787525) (lf 918844280247222312) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1103469879702585366) (lf 12819226791) (lf 12819226791)) (node (lf 15101305037) (lf 7305604288900155785236) (lf 15101305037) (lf 15101305037)) (lf 3440973)) (node (node (lf 1252047977422446598) (lf 105565599039540) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 174826644299822) (lf 1103509464806129726) (lf 174826644299822) (lf 174826644299822)) (node (lf 1908841) (lf 7305658335394219212826) (lf 1908841) (lf 1908841)) (lf 12482576395)) (node (node (lf 2080595991) (lf 12483067988) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108019663920054450) (lf 972874287675736102) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1035933474257109003))) (node (node (node (lf 2483134469) (lf 864776897073512476) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 16442884116) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 828752500785184780) (lf 14027448519) (lf 14027448519)) (lf 3440925)) (node (node (lf 1187975) (lf 136354072559656) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 96767761055776) (lf 105564995944592) (lf 105564995944592)) (node (lf 9371954918371161129118) (lf 1044936278552674324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539297)) (node (node (lf 828750302433935496) (lf 1116998268757737524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 17114325151) (lf 134705745428584) (lf 17114325151) (lf 17114325151)) (node (lf 7047028777) (lf 936857584479551514) (lf 7047028777) (lf 7047028777)) (lf 94561490010123)) (node (node (lf 10625612834976808796176) (lf 900825484228100160) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259986953) (lf 7010510420318724866056) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835801273) (lf 828759099868315690) (lf 136904835801273) (lf 136904835801273)) (lf 112159246549068))) (node (node (node (lf 73735) (lf 9150620974244193681436) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 1103486371437723656) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322191048) (lf 7231916387398939181068) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3457325)) (node (node (lf 2214731789) (lf 139649519878188) (lf 2214731789) (lf 2214731789)) (node (lf 12819259559) (lf 1103509463061299236) (lf 12819259559) (lf 12819259559)) (node (lf 141302345375905) (lf 972862191973908502) (lf 141302345375905) (lf 141302345375905)) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 14630551604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 5534689829625983565832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15235375275) (lf 7305793446681575456800) (lf 15235375275) (lf 15235375275)) (lf 14630158347)) (node (node (lf 8265006124671624773776) (lf 1116998268758032448) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668971721) (lf 891813890416492552) (lf 128107668971721) (lf 128107668971721)) (node (lf 141304358887647) (lf 8191237171017337569328) (lf 141304358887647) (lf 141304358887647)) (lf 14630551563))) (node (node (node (lf 900799099506311300) (lf 6711312424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1103490769752735756) (lf 1433647) (lf 1433647)) (node (lf 136354476007624) (lf 936857583540027404) (lf 136354476007624) (lf 136354476007624)) (lf 3473729)) (node (node (lf 1543675923) (lf 1144024268058198060) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 13960085552) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 8191246163922941165590) (lf 1892455) (lf 1892455)) (lf 864776894657298443)) (node (node (lf 103914386186381) (lf 1116998273187381312) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 828744803935240200) (lf 15235375299) (lf 15235375299)) (node (lf 1144045712428351662) (lf 828759099465662500) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 12483387476)) (node (node (lf 55528357437477) (lf 139651399319624) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 118761215557640) (lf 14698504387) (lf 14698504387)) (node (lf 3162371) (lf 1071964475802632260) (lf 3162371) (lf 3162371)) (lf 139653412601867))))) (node (node (node (node (node (lf 286725) (lf 102265050693660) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 139651667624012) (lf 11074289796) (lf 11074289796)) (node (lf 1495237412451287052) (lf 6051198665889813790732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3482023) (lf 1071965575314260038) (lf 3482023) (lf 3482023))) (node (node (lf 614411) (lf 14631256104) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1103509461450686476) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 8560199054298754662412) (lf 122610245066955) (lf 122610245066955)) (lf 3227975)) (node (node (lf 14161191059) (lf 1116987273641623596) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 13289062470) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608643271) (lf 6051252716781923729434) (lf 128108608643271) (lf 128108608643271)) (lf 85770967367708)) (node (node (lf 6936696433977169445004) (lf 109963645845576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 8191029983444245594120) (lf 55531042086981) (lf 55531042086981)) (node (lf 24696913968) (lf 882806693040783396) (lf 24696913968) (lf 24696913968)) (lf 12483067915))) (node (node (node (lf 1597579) (lf 85768618278940) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 1117015867520909408) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 7453178237092054122508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3293455) (lf 8560289157077627813956) (lf 3293455) (lf 3293455))) (node (node (lf 112710479093893) (lf 112155823800360) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 1103486372377247766) (lf 3288703017) (lf 3288703017)) (node (lf 12913153249393488019486) (lf 7231844334202947633172) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424597)) (node (node (lf 14563860629) (lf 123157785346100) (lf 14563860629) (lf 14563860629)) (node (lf 12953575599) (lf 1103509465208782916) (lf 12953575599) (lf 12953575599)) (node (lf 7047274569) (lf 7305676349792728727578) (lf 7047274569) (lf 7047274569)) (lf 9060401192)) (node (node (lf 10805829787) (lf 14631256164) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 936836692550352904) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114783975) (lf 118759605190694) (lf 17114783975) (lf 17114783975)) (lf 918844284206678088))) (node (node (node (lf 10000343173) (lf 900805694092541980) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 2007248) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305658327697637818380) (lf 16040714443) (lf 16040714443)) (lf 3211553)) (node (node (lf 1433739) (lf 17046470696) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1103473179177041956) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818464) (lf 8191237155624174780436) (lf 193520556818464) (lf 193520556818464)) (lf 3539301)) (node (node (lf 1269787) (lf 1035937872303685684) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 5460866824533992112136) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638249672) (lf 1044949473094860826) (lf 15638249672) (lf 15638249672)) (lf 119858310512651)) (node (node (lf 12953329823) (lf 1144026468423663680) (lf 12953329823) (lf 12953329823)) (node (lf 114912455614661) (lf 6494019600652427411464) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105589) (lf 1044936280029069354) (lf 2105589) (lf 2105589)) (lf 14630420491))) (node (node (node (lf 1237127) (lf 94563637493800) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 134704671031304) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 882806691430170636) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244337)) (node (node (lf 9731940489) (lf 1008908582655885356) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287270054) (lf 134704671277094) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1892579) (lf 972868789043773462) (lf 1892579) (lf 1892579)) (lf 3219847)) (node (node (lf 18143888236565) (lf 1117015860944044084) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7231790284410349322248) (lf 4765294659) (lf 4765294659)) (node (lf 130857051963562) (lf 972886381901168672) (lf 130857051963562) (lf 130857051963562)) (lf 136347495333899)) (node (node (lf 11208532131) (lf 1035937872303784008) (lf 11208532131) (lf 11208532131)) (node (lf 7969930299079227113608) (lf 1044936277747367944) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1153061708850118846) (lf 999917876343980080) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 123152013983755)))) (node (node (node (node (lf 548883) (lf 774704901304713244) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 136354072559700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082829) (lf 7305577262904345001996) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227913) (lf 127557308973160) (lf 3227913) (lf 3227913))) (node (node (lf 1663115) (lf 17047175208) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1103475377126588436) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867210) (lf 7305586274501646270484) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457353)) (node (node (lf 1220629) (lf 119858310971436) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1769656) (lf 12685107373) (lf 12685107373)) (node (lf 128108608413863) (lf 7010483408616565243930) (lf 128108608413863) (lf 128108608413863)) (lf 1116978477548142603)) (node (node (lf 8117414155484147122316) (lf 112162668970060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 918844288368394372) (lf 828747002958528520) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2007219) (lf 936856485638996004) (lf 2007219) (lf 2007219)) (lf 136351925231736))) (node (node (node (lf 7158066364012550996100) (lf 918836589034569756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 139654621511800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 828750301761896460) (lf 1695823) (lf 1695823)) (node (lf 3227927) (lf 8560289158177139441734) (lf 3227927) (lf 3227927))) (node (node (lf 7526974222789667537028) (lf 123151745450024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1103475377529241626) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862863) (lf 7305658332095684329492) (lf 140202833862863) (lf 140202833862863)) (lf 3318163)) (node (node (lf 14564139159) (lf 900825483422728244) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117023) (lf 134704134701130) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258185) (lf 936845489851465754) (lf 7047258185) (lf 7047258185)) (lf 9060515880)) (node (node (lf 12819095707) (lf 1035951072080609376) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 6125057697579801018376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 25233924200) (lf 972885282792177702) (lf 25233924200) (lf 25233924200)) (lf 1035937874518523976))) (node (node (node (lf 11074117765) (lf 85768618541084) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 1103464381204840456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912858317001) (lf 828755799320117260) (lf 114912858317001) (lf 114912858317001)) (lf 3227943)) (node (node (lf 1695879) (lf 864785690750517292) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 134702523777060) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490641) (lf 8191246162823429537812) (lf 141302345490641) (lf 141302345490641)) (lf 3457393)) (node (node (lf 102814874558611) (lf 1117004865827602484) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744801) (lf 6124949611188743929864) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960227) (lf 828759099197227040) (lf 16040960227) (lf 16040960227)) (lf 1116987273641295883)) (node (node (lf 15100813469) (lf 1116998268757901376) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614601) (lf 7010555456314998652936) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007277) (lf 909828291610361904) (lf 2007277) (lf 2007277)) (lf 136347495596043))) (node (node (node (lf 40134925950981) (lf 1116987273641295912) (lf 40134925950981) (lf 40134925950981)) (node (lf 130303739076749) (lf 1103466580496564236) (lf 130303739076749) (lf 130303739076749)) (node (lf 22817710148) (lf 118759604977676) (lf 22817710148) (lf 22817710148)) (lf 3473717)) (node (node (lf 10805715081) (lf 864785692227010604) (lf 10805715081) (lf 10805715081)) (node (lf 1107989973884518550) (lf 134704134438954) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859747) (lf 118759605059606) (lf 1859747) (lf 1859747)) (lf 9060384779)) (node (node (lf 1279039888305635340) (lf 1117019159478976564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 8191020976244990836744) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 999917875270238240) (lf 1957999) (lf 1957999)) (lf 105565599621184)) (node (node (lf 11476983971) (lf 119860190019656) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 936856483759947784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17249067257) (lf 909831590682116158) (lf 17249067257) (lf 17249067257)) (lf 139653010219104)))) (node (node (node (node (lf 1138821) (lf 774704904525938716) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 139653009899604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 8559964867118130970636) (lf 130306155323589) (lf 130306155323589)) (node (lf 3195149) (lf 1044957171689521246) (lf 3195149) (lf 3195149))) (node (node (lf 81000833945388945089052676) (lf 105559827677224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1103490770289606676) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 828747003763834900) (lf 15101305051) (lf 15101305051)) (lf 3260747)) (node (node (lf 1237015) (lf 139649520271404) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 134706147819630) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266394278) (lf 7305649328194964455450) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94560953106443)) (node (node (lf 2214846487) (lf 139651668459596) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 6125039683181291503624) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 999917875538673700) (lf 1859795) (lf 1859795)) (lf 119859652853771))) (node (node (node (lf 2483101701) (lf 102265051185180) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 1144050660229972070) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 647215) (lf 126450683002920) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 111061009776666) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621479630) (lf 882806691967041556) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473761)) (node (node (lf 14563942537) (lf 119859652853812) (lf 14563942537) (lf 14563942537)) (node (lf 140200551866543) (lf 134705745363048) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139051561) (lf 7453340374375221149722) (lf 57731139051561) (lf 57731139051561)) (lf 136348502523944)) (node (node (lf 14966841503) (lf 17047175268) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8560027915313891016712) (lf 1646665) (lf 1646665)) (node (lf 141303956185305) (lf 972886382303821862) (lf 141303956185305) (lf 141303956185305)) (lf 112159246417996))) (node (node (node (lf 13221798021) (lf 1117012564825276444) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 1103478674856214536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724066449) (lf 8560054939110678544396) (lf 114912724066449) (lf 114912724066449)) (lf 3309867)) (node (node (lf 7600842271574581133446) (lf 119858310578220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577454265) (lf 134704134389796) (lf 16577454265) (lf 16577454265)) (node (lf 123709890896033) (lf 6272586621870053474326) (lf 123709890896033) (lf 123709890896033)) (lf 3252619)) (node (node (lf 120409073901723) (lf 136347495596084) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 7453115184498247565320) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040878283) (lf 909828290536620064) (lf 16040878283) (lf 16040878283)) (lf 109960223064116)) (node (node (lf 15100813457) (lf 1008926176184107072) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035269) (lf 8560081958509419560968) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941693) (lf 7305766433879904206896) (lf 1941693) (lf 1941693)) (lf 136348502523990))) (node (node (node (lf 79791760605864921497911300) (lf 112155286732840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486540) (lf 96766418878476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272265) (lf 7305793435686459179020) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 14027071633) (lf 1144019870011621420) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 1103486374122078256) (lf 16711688377) (lf 16711688377)) (node (lf 1603338648727093284) (lf 8560172038198548529174) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 774704900767711243)) (node (node (lf 121506840682651) (lf 119859653853248) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 6051207670890045292552) (lf 14161600707) (lf 14161600707)) (node (lf 17114718415) (lf 972868789983297572) (lf 17114718415) (lf 17114718415)) (lf 112162668904459)) (node (node (lf 15235113123) (lf 1144037464076976200) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 936857583271591944) (lf 13758980291) (lf 13758980291)) (node (lf 17249018049) (lf 118760410644548) (lf 17249018049) (lf 17249018049)) (lf 136348770959460)))) (node (node (node (node (lf 1204359) (lf 900805692213329948) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1117019159478976596) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 828747003226963980) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162383) (lf 936857587298123844) (lf 3162383) (lf 3162383))) (node (node (lf 95118293082253) (lf 109956800512040) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1103472078725873686) (lf 16040452263) (lf 16040452263)) (node (lf 15101304989) (lf 6051252713483388846100) (lf 15101304989) (lf 15101304989)) (lf 3457357)) (node (node (lf 10256777031044682629126) (lf 109963645616180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575611) (lf 1103490773510832196) (lf 12953575611) (lf 12953575611)) (node (lf 7047274597) (lf 7453232287984164061210) (lf 7047274597) (lf 7047274597)) (lf 105562176487464)) (node (node (lf 4228112411) (lf 136351925076052) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 7010483398720960593928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 8560081975002093977638) (lf 2040053) (lf 2040053)) (lf 1116998269764829248))) (node (node (node (lf 4630618117) (lf 9150449837458353291292) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 16443064362) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 972867688861040652) (lf 14966989007) (lf 14966989007)) (lf 3473693)) (node (node (lf 1302673) (lf 17047437352) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 134702523744288) (lf 1532083) (lf 1532083)) (node (lf 1144037465621381278) (lf 7305766418486741418004) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391845)) (node (node (lf 972865490509791368) (lf 109956800512052) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9371810785588751483038) (lf 15571026024) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500509225) (lf 972886381498515482) (lf 66527500509225) (lf 66527500509225)) (lf 102266124468235)) (node (node (lf 10625756950164884652048) (lf 981894682815037504) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259970569) (lf 7231871349203642138632) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445854497302812360888) (lf 7305703380186586021930) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112156897542155))) (node (node (node (lf 188423) (lf 1144050655263916060) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1103489669972656136) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 7305703363693911605260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3506477)) (node (node (lf 3288473613) (lf 900822191598796844) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 1103478676869480486) (lf 12819259543) (lf 12819259543)) (node (lf 9445746397716005191888) (lf 7010483406417541988374) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473785)) (node (node (lf 8043618172539944263818) (lf 136354072559668) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933595545760) (lf 5682263782215928414216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130857723248842) (lf 936856485370560544) (lf 130857723248842) (lf 130857723248842)) (lf 14630871092)) (node (node (lf 1335331) (lf 9150503904843137646664) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 909828288926007304) (lf 119311039013001) (lf 119311039013001)) (node (lf 140204310388927) (lf 936857585955946544) (lf 140204310388927) (lf 140204310388927)) (lf 126458467762187))) (node (node (node (lf 1138699) (lf 136347495333928) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 108861046964236) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350219) (lf 972886380558991372) (lf 122610379350219) (lf 122610379350219)) (lf 3506497)) (node (node (lf 1812111379) (lf 918828887621337132) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 134704671359024) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616135) (lf 118761215672342) (lf 61029942616135) (lf 61029942616135)) (lf 900805696441352220)) (node (node (lf 121506572230797) (lf 918844287629230152) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 7231799291609604079624) (lf 1613893) (lf 1613893)) (node (lf 7449944113) (lf 7231916400593078714404) (lf 7449944113) (lf 7449944113)) (lf 14631256075)) (node (node (lf 55528894308389) (lf 9150620998433449492552) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 1044949471886901256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3187075) (lf 114362498351174) (lf 3187075) (lf 3187075)) (lf 139654620831864))))) (node (node (node (node (node (lf 548869) (lf 85768618180636) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 1117004865827799116) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (node (lf 3514795) (lf 114362766786634) (lf 3514795) (lf 3514795))) (node (node (lf 1155211) (lf 123157785346088) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1103464382010146836) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 8781559983183671934988) (lf 122610245066907) (lf 122610245066907)) (lf 3260743)) (node (node (lf 10403111059) (lf 139649520140332) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 16443375800) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108608643239) (lf 6125039693076896153626) (lf 128108608643239) (lf 128108608643239)) (lf 119857236639755)) (node (node (lf 8117288054694580748428) (lf 1035937877941076040) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112713432342661) (lf 8559964864919107715080) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023669) (lf 891813892295540772) (lf 2023669) (lf 2023669)) (lf 126456320278539))) (node (node (node (lf 1335443) (lf 1116978477548339228) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 136354072559716) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 936833394283855884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3326223) (lf 118761216065606) (lf 3326223) (lf 3326223))) (node (node (lf 112711552835717) (lf 112156897542184) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 134704134275094) (lf 4362477613) (lf 4362477613)) (node (lf 123710025195727) (lf 7305631310497920057364) (lf 123710025195727) (lf 123710025195727)) (lf 3473749)) (node (node (lf 12416458903) (lf 12483067956) (lf 12416458903) (lf 12416458903)) (node (lf 12953575583) (lf 134704134668358) (lf 12953575583) (lf 12953575583)) (node (lf 7047274537) (lf 7453250302382673575962) (lf 7047274537) (lf 7047274537)) (lf 5771689995)) (node (node (lf 12819112095) (lf 126458468450406) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 972865489569316872) (lf 127007083520195) (lf 127007083520195)) (node (lf 2089207) (lf 1044936279760633894) (lf 2089207) (lf 2089207)) (lf 109960223162440))) (node (node (node (lf 11074084997) (lf 8486403079600620503068) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 2007256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7453232280287582666764) (lf 14966972615) (lf 14966972615)) (lf 3244321)) (node (node (lf 1695883) (lf 1117019159478976552) (lf 1695883) (lf 1695883)) (node (lf 20669964324) (lf 1103475378200330276) (lf 20669964324) (lf 20669964324)) (node (lf 23623114784) (lf 8560172037099036901396) (lf 23623114784) (lf 23623114784)) (lf 3457383)) (node (node (lf 10404098780955983101962) (lf 139651399090228) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926222913568) (lf 5534653800828964536328) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093896) (lf 1071971070859132954) (lf 136355080093896) (lf 136355080093896)) (lf 1008900880973791243)) (node (node (lf 15100813471) (lf 119859653017664) (lf 15100813471) (lf 15100813471)) (node (lf 119310502125765) (lf 828755799051681800) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105581) (lf 936857585553293354) (lf 2105581) (lf 2105581)) (lf 123151745449995))) (node (node (node (lf 1368199) (lf 119858310512680) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 1103503963624030216) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 891813890684928012) (lf 14698569923) (lf 14698569923)) (lf 3309873)) (node (node (lf 10805715085) (lf 102266124927020) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287270038) (lf 1103509463195516966) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15504007363) (lf 972874286601994262) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 18143888236557) (lf 139653009899572) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 7305577260705321746440) (lf 5033730115) (lf 5033730115)) (node (lf 1941709) (lf 8560181050895361425440) (lf 1941709) (lf 1941709)) (lf 136348770959412)) (node (node (lf 11476967587) (lf 1117002666804412488) (lf 11476967587) (lf 11476967587)) (node (lf 8560226109437932765320) (lf 1071957875511640072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153061708849987774) (lf 8781695110963702595632) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 1035951068658057312)))) (node (node (node (node (lf 548899) (lf 7379472334386467536924) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 17047437396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 6272568601973985820684) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260681) (lf 130855843856494) (lf 3260681) (lf 3260681))) (node (node (lf 1155085) (lf 105558753935400) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1103478675661520916) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253867162) (lf 972859992816402452) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162443)) (node (node (lf 46732801187861) (lf 1117012565899018284) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 134705074077790) (lf 12685107357) (lf 12685107357)) (node (lf 127008828350631) (lf 7231844337501482516506) (lf 127008828350631) (lf 127008828350631)) (lf 139648446816284)) (node (node (lf 8117414157133615890572) (lf 119860459159628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 109964384813188) (lf 7453178234893030866952) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023651) (lf 936857585150640164) (lf 2023651) (lf 2023651)) (lf 17047175303))) (node (node (node (lf 1089541) (lf 102265051054108) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 1117015860944076896) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 7010483400919983849484) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 999917878088810570) (lf 3277079) (lf 3277079))) (node (node (lf 7527046280383705464964) (lf 6711574568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 93468823470106) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862815) (lf 936839991890591764) (lf 140202833862815) (lf 140202833862815)) (lf 3342687)) (node (node (lf 12416458901) (lf 918839882200645684) (lf 12416458901) (lf 12416458901)) (node (lf 12819325103) (lf 134704671572042) (lf 12819325103) (lf 12819325103)) (node (lf 7047258153) (lf 972874286870429722) (lf 7047258153) (lf 7047258153)) (lf 9328951336)) (node (node (lf 14966579355) (lf 1117015865373425760) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 6493992579054663139336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 25233924200) (lf 8191237165519779430438) (lf 25233924200) (lf 25233924200)) (lf 1117002667811340360))) (node (node (node (lf 13221601413) (lf 1116978477548601372) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 1103469878763061256) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573325) (lf 7305676342096147333132) (lf 123709085573325) (lf 123709085573325)) (lf 3309863)) (node (node (lf 1433759) (lf 900814488306352172) (lf 1433759) (lf 1433759)) (node (lf 12819308723) (lf 12349374500) (lf 12819308723) (lf 12819308723)) (node (lf 123710025113761) (lf 8560181044298291658772) (lf 123710025113761) (lf 123710025113761)) (lf 3482023)) (node (node (lf 120407060603027) (lf 139651667558452) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 6272523563778688778248) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960203) (lf 972874287273082912) (lf 16040960203) (lf 16040960203)) (lf 139649519812619)) (node (node (lf 123705863938193) (lf 139650862317632) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906183) (lf 7231916385199915925512) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007261) (lf 114361558761520) (lf 2007261) (lf 2007261)) (lf 17046757460))) (node (node (node (lf 40134926016521) (lf 139649519812648) (lf 40134926016521) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 1103472078054785036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 22817710100) (lf 1044936278015803404) (lf 22817710100) (lf 22817710100)) (lf 3506485)) (node (node (lf 11879456905) (lf 981890283426283564) (lf 11879456905) (lf 11879456905)) (node (lf 1581241) (lf 134704671309866) (lf 1581241) (lf 1581241)) (node (lf 57731139018789) (lf 1044936278686892054) (lf 57731139018789) (lf 57731139018789)) (lf 9060401163)) (node (node (lf 1279038238836817932) (lf 139654620708916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 8559955857719852957704) (lf 14161584323) (lf 14161584323)) (node (lf 17114718439) (lf 6494001601647080685604) (lf 17114718439) (lf 17114718439)) (lf 105565599039499)) (node (node (lf 12013854883) (lf 1035947774485250120) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 972885280778911752) (lf 120410416455883) (lf 120410416455883)) (node (lf 17249067233) (lf 891820490707484740) (lf 17249067233) (lf 17249067233)) (lf 139653009899531)))) (node (node (node (node (lf 1204357) (lf 9150359765465805717532) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 126450683117652) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244301) (lf 8191237178713918963774) (lf 3244301) (lf 3244301))) (node (node (lf 81000834017446539126980612) (lf 1116998268757737512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1103509461987557396) (lf 12819226795) (lf 12819226795)) (node (lf 14832853197) (lf 7010456383720266088468) (lf 14832853197) (lf 14832853197)) (lf 3342667)) (node (node (lf 1252017190627065862) (lf 9150620983040286703660) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 864795044787617948) (lf 134704134602814) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076843046387410583718) (lf 7453223280784909303834) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3489988619)) (node (node (lf 4228128799) (lf 14631256148) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 6272613635771236352008) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763)) (lf 1008911878707740736))) (node (node (node (lf 4630585349) (lf 1116994972639232028) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 16442785800) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 936836692818788364) (lf 7449862223) (lf 7449862223)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 123159932829736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 134704671178778) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008928926708908190) (lf 891813891221798932) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490145)) (node (node (lf 14564139169) (lf 1008911876090232884) (lf 14564139169) (lf 14564139169)) (node (lf 140200551866527) (lf 134706148016238) (lf 140200551866527) (lf 140200551866527)) (node (lf 8121032777) (lf 7305793443383040573466) (lf 8121032777) (lf 8121032777)) (lf 136348770959400)) (node (node (lf 1318945) (lf 1117019163908309094) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 6494001586253917896712) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303956185273) (lf 118761215803430) (lf 141303956185273) (lf 141303956185273)) (lf 112155823800331))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548732444) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 134702523547656) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 8781415867995595816972) (lf 123709085556881) (lf 123709085556881)) (lf 3391789)) (node (node (lf 1187857) (lf 1008900880973856812) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 134704671260708) (lf 12416508055) (lf 12416508055)) (node (lf 141302345441489) (lf 7010456384819777716246) (lf 141302345441489) (lf 141302345441489)) (lf 3408249)) (node (node (lf 120409073868947) (lf 17046339636) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197630113) (lf 8190984947447971807240) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040878251) (lf 114361558630432) (lf 16040878251) (lf 16040878251)) (lf 112155286732811)) (node (node (lf 15101075617) (lf 119859653148736) (lf 15101075617) (lf 15101075617)) (node (lf 114912455598217) (lf 855785093397463048) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810621) (lf 936856486444302384) (lf 1810621) (lf 1810621)) (lf 17046757462))) (node (node (node (lf 9740205152083120300038) (lf 14630158376) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8707709974640019669132) (lf 1103486371706159116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711950553) (lf 8560172032700990390284) (lf 16711950553) (lf 16711950553)) (lf 3408193)) (node (node (lf 14027202705) (lf 900814489111822380) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559979) (lf 1103489672657010736) (lf 105016045559979) (lf 105016045559979)) (node (lf 195719848296484) (lf 936857584211116054) (lf 195719848296484) (lf 195719848296484)) (lf 85765396856843)) (node (node (lf 86322065875085) (lf 1008911882130292800) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 6124994647185017716744) (lf 15235342531) (lf 15235342531)) (node (lf 17114718383) (lf 8560036937906308562980) (lf 17114718383) (lf 17114718383)) (lf 12483354708)) (node (node (lf 1351717) (lf 1035937872303915080) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 972886380290555912) (lf 14698520779) (lf 14698520779)) (node (lf 17248821441) (lf 999906881764573252) (lf 17248821441) (lf 17248821441)) (lf 17046470667)))) (node (node (node (node (lf 1335431) (lf 918820090991247388) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 139654620708948) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 7010456379322219577356) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211535) (lf 118761216049220) (lf 3211535) (lf 3211535))) (node (node (lf 112710479126669) (lf 119860189790248) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1103473178237517846) (lf 16040583343) (lf 16040583343)) (node (lf 14832738461) (lf 6125039689778361270292) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 1237139) (lf 112162668904500) (lf 1237139) (lf 1237139)) (node (lf 106115691405487) (lf 134704134651972) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755045) (lf 972868789312208922) (lf 66527500755045) (lf 66527500755045)) (lf 105557411561483)) (node (node (lf 4228112407) (lf 17047175252) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 7231844327605877866504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114800375) (lf 882806693175001126) (lf 17114800375) (lf 17114800375)) (lf 1116998268757737483))) (node (node (node (lf 4630683653) (lf 7527172387765978988572) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 2007224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 8560027917512914272268) (lf 16040730831) (lf 16040730831)) (lf 3490077)) (node (node (lf 1433745) (lf 123152013983784) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 108862389141536) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 7305793440084505690132) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 972878685320429716) (lf 119860189790260) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581121) (lf 134706148081774) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 936859783502839834) (lf 136904835915977) (lf 136904835915977)) (lf 864785690750451723)) (node (node (lf 10625756967207516225552) (lf 1144024269400375360) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1477237857281687620) (lf 7305658325498614562824) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9445854497302812229816) (lf 972874287944171562) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1035940071326973963))) (node (node (node (lf 319495) (lf 102266124468264) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 1103490769484300296) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 7453277316283856453644) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522861)) (node (node (lf 2214731785) (lf 918836590108311596) (lf 2214731785) (lf 2214731785)) (node (lf 12819161239) (lf 12349390886) (lf 12819161239) (lf 12819161239)) (node (lf 9445746397716005191840) (lf 972865490508840982) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506553)) (node (node (lf 8043618171440365453450) (lf 17047437364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595480224) (lf 5903624711100845686792) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130857723248810) (lf 972885282389524512) (lf 130857723248810) (lf 130857723248810)) (lf 6711312395)) (node (node (lf 2617548835) (lf 1144026468960534600) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 114361558433800) (lf 128107132035209) (lf 128107132035209)) (node (lf 140204310257855) (lf 972886382974910512) (lf 140204310257855) (lf 140204310257855)) (lf 136354072559627))) (node (node (node (lf 106507) (lf 17046077480) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 111060070252556) (lf 3288719399) (lf 3288719399)) (node (lf 122610379350171) (lf 8560181039900245147660) (lf 122610379350171) (lf 122610379350171)) (lf 3522881)) (node (node (lf 1812127763) (lf 918828888695078956) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 1103509463866605616) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 1044949472826425366) (lf 57731273252903) (lf 57731273252903)) (lf 900805696709787676)) (node (node (lf 103914654638221) (lf 109963645714504) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 7453160220494521352200) (lf 46734412161093) (lf 46734412161093)) (node (lf 24696963176) (lf 7305703376888051138596) (lf 24696963176) (lf 24696963176)) (lf 123157785665632)) (node (node (lf 55528894341157) (lf 1144040762611908680) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 999917873659625480) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 118760544862278) (lf 3195139) (lf 3195139)) (lf 139654620708875))))) (node (node (node (node (node (lf 286731) (lf 1116978477548240924) (lf 286731) (lf 286731)) (node (lf 11544076420) (lf 1144050658485141580) (lf 11544076420) (lf 11544076420)) (node (lf 121510062301387) (lf 828743704692031500) (lf 121510062301387) (lf 121510062301387)) (node (lf 3178761) (lf 14497218744) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 12483067944) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1103472078591655956) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 999917873928060940) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 12013756563) (lf 1035922479141011500) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 1704120) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407277777095) (lf 6272613645666841002010) (lf 131407277777095) (lf 131407277777095)) (lf 1035913683047514123)) (node (node (lf 8117414157133615939732) (lf 1117002671233892424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112163609419970) (lf 5903651732698609958920) (lf 112163609419970) (lf 112163609419970)) (node (lf 2007267) (lf 114361558663204) (lf 2007267) (lf 2007267)) (lf 136351925198968))) (node (node (node (lf 1597587) (lf 139648446136348) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 17047437412) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 6051252709085342334988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3162391) (lf 1044949476047650886) (lf 3162391) (lf 3162391))) (node (node (lf 112711552966797) (lf 1117004865827602472) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477609) (lf 134704671146006) (lf 4362477609) (lf 4362477609)) (node (lf 140202833862875) (lf 828752501322055700) (lf 140202833862875) (lf 140202833862875)) (lf 3490133)) (node (node (lf 14563942551) (lf 136351925076020) (lf 14563942551) (lf 14563942551)) (node (lf 17114341567) (lf 134704671539270) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 936842191316533274) (lf 66527500754985) (lf 66527500754985)) (lf 123154362794024)) (node (node (lf 14966595743) (lf 136354073100408) (lf 14966595743) (lf 14966595743)) (node (lf 127007486173379) (lf 8191075019440519381000) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023655) (lf 972881984257245222) (lf 2023655) (lf 2023655)) (lf 119860190339144))) (node (node (node (lf 13221568645) (lf 1144024266984456220) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1103458883646619656) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 972868788372684812) (lf 16040714439) (lf 16040714439)) (lf 3277089)) (node (node (lf 1302663) (lf 139654620708904) (lf 1302663) (lf 1302663)) (node (lf 20669964308) (lf 1103478676735262756) (lf 20669964308) (lf 20669964308)) (node (lf 123710025212113) (lf 936857584076898324) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 102815008792731) (lf 119860458258484) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 5682227753418909384712) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093896) (lf 828752502127362080) (lf 136355080093896) (lf 136355080093896)) (lf 94564711235595)) (node (node (lf 10805813393) (lf 1008911876090396736) (lf 10805813393) (lf 10805813393)) (node (lf 119311039013063) (lf 7453250292487068925960) (lf 119311039013063) (lf 119311039013063)) (node (lf 2105565) (lf 882806693846089776) (lf 2105565) (lf 2105565)) (lf 9060515924))) (node (node (node (lf 1630343) (lf 1008900880973791272) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1103509461182251016) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (lf 3391797)) (node (node (lf 11879456909) (lf 1116994973712973868) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675349635222) (lf 1103478677137915946) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15504007331) (lf 882806692101259286) (lf 15504007331) (lf 15504007331)) (lf 9060024331)) (node (node (lf 15944730714125) (lf 136347495727156) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 936830095480487944) (lf 5033746499) (lf 5033746499)) (node (lf 1941677) (lf 118761215754272) (lf 1941677) (lf 1941677)) (lf 17046757428)) (node (node (lf 12013838499) (lf 139651399188552) (lf 12013838499) (lf 12013838499)) (node (lf 8560262138234951729288) (lf 7453340364479616499720) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153061708313116862) (lf 882809992917844030) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 1035951066443415563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527046286976412385308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 123152013983828) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 7453160222693544607756) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293449) (lf 122060287705182) (lf 3293449) (lf 3293449))) (node (node (lf 42334217805837) (lf 105558888153128) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 12349243412) (lf 12819243183) (lf 12819243183)) (node (lf 999920078253801626) (lf 6051225691885624573972) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195211)) (node (node (lf 10537312389) (lf 1008900881242652716) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 134705745166440) (lf 12953559213) (lf 12953559213)) (node (lf 131407143297191) (lf 7305631313796454940698) (lf 131407143297191) (lf 131407143297191)) (lf 139648445939723)) (node (node (lf 1302559) (lf 1008918479200059468) (lf 1302559) (lf 1302559)) (node (lf 112163408068740) (lf 8559982879317617229832) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023635) (lf 972886382169604132) (lf 2023635) (lf 2023635)) (lf 17047175179))) (node (node (node (lf 872488965) (lf 119859250954268) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1117019159478976612) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7231844329804901122060) (lf 7449731147) (lf 7449731147)) (node (lf 3293463) (lf 122060287901790) (lf 3293463) (lf 3293463))) (node (node (lf 7527046286980976582794) (lf 136347495596072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 134702523695130) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202699612367) (lf 828759098391920660) (lf 140202699612367) (lf 140202699612367)) (lf 3408225)) (node (node (lf 14563844233) (lf 105558753935412) (lf 14563844233) (lf 14563844233)) (node (lf 12819325087) (lf 1103509465611436106) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 909828290133966874) (lf 66527500738633) (lf 66527500738633)) (lf 126452897726504)) (node (node (lf 12819095703) (lf 139653010636896) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 828752500516749320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3080313) (lf 8560172046994641551398) (lf 3080313) (lf 3080313)) (lf 139651399606344))) (node (node (node (lf 11074183301) (lf 1008926173768187932) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 1103472077786349576) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085573321) (lf 7453250294686092181516) (lf 123709085573321) (lf 123709085573321)) (lf 3162411)) (node (node (lf 1695903) (lf 918828887084269612) (lf 1695903) (lf 1695903)) (node (lf 12819308711) (lf 1103489671851704356) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490593) (lf 118761215655956) (lf 141302345490593) (lf 141302345490593)) (lf 3506545)) (node (node (lf 120409073885339) (lf 14630420532) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557105825) (lf 6493884492663606050824) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040960171) (lf 882806692772347936) (lf 16040960171) (lf 16040960171)) (lf 12482674699)) (node (node (lf 123708011454621) (lf 105559827857472) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147913) (lf 7305703361494888349704) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007229) (lf 118759605272624) (lf 2007229) (lf 2007229)) (lf 17046339595))) (node (node (node (lf 9740061023700435124228) (lf 12482674728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488486564) (lf 1103475376589717516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 186922681532436) (lf 7305766414088694906892) (lf 186922681532436) (lf 186922681532436)) (lf 3522869)) (node (node (lf 14026940553) (lf 864785693166534700) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 1103509463463952426) (lf 16711688377) (lf 16711688377)) (node (lf 195720049893444) (lf 936856484699471894) (lf 195720049893444) (lf 195720049893444)) (lf 126452897726475)) (node (node (lf 88521223397517) (lf 900825491073204288) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 5682272789415183171592) (lf 15235326147) (lf 15235326147)) (node (lf 16040911055) (lf 828753601907441700) (lf 16040911055) (lf 16040911055)) (lf 109963646132296)) (node (node (lf 15235080355) (lf 1117012567778066504) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 8191237149027105013768) (lf 13893214411) (lf 13893214411)) (node (lf 17249067201) (lf 909834889216999492) (lf 17249067201) (lf 17249067201)) (lf 126450683117579)))) (node (node (node (node (lf 1335429) (lf 1144008873821437980) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 136347495727188) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301325) (lf 6125012663782550487052) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293453) (lf 972886383914434622) (lf 3293453) (lf 3293453))) (node (node (lf 95117487743109) (lf 139650862153768) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1103512760522489876) (lf 16040452267) (lf 16040452267)) (node (lf 14832853149) (lf 7231817312605183361044) (lf 14832853149) (lf 14832853149)) (lf 3391821)) (node (node (lf 10256777031044682629126) (lf 1144050656337657900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 134704671473726) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 6272640667264605274138) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12483354664)) (node (node (lf 6375612447) (lf 123157785346132) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 6493974564656153624584) (lf 56630151028807) (lf 56630151028807)) (node (lf 1728691) (lf 7305703377987562766374) (lf 1728691) (lf 1728691)) (lf 105559827677195))) (node (node (node (lf 1409392645) (lf 139650460254236) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 16442818572) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 972865489837752332) (lf 14027448523) (lf 14027448523)) (lf 3391773)) (node (node (lf 1187979) (lf 14630551592) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 1103472079396962336) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144037465621479582) (lf 114361558532116) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3514795)) (node (node (lf 14564139145) (lf 105559827677236) (lf 14564139145) (lf 14564139145)) (node (lf 17114325167) (lf 134705074339934) (lf 17114325167) (lf 17114325167)) (node (lf 8121032745) (lf 7453376403172240179226) (lf 8121032745) (lf 8121032745)) (lf 17046757416)) (node (node (lf 53330676293661) (lf 139654621249656) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303956054201) (lf 999917875672891430) (lf 141303956054201) (lf 141303956054201)) (lf 119860458258443))) (node (node (node (lf 1105927) (lf 139648446529564) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 12349145096) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 828759097855049740) (lf 123709085524113) (lf 123709085524113)) (lf 3440941)) (node (node (lf 1140957193) (lf 1116987273641361452) (lf 1140957193) (lf 1140957193)) (node (lf 16577405079) (lf 1103503965503078436) (lf 16577405079) (lf 16577405079)) (node (lf 123709622460577) (lf 7305604289999667413014) (lf 123709622460577) (lf 123709622460577)) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 126450683002932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7121298999747529801888) (lf 8559919828922833928200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040681643) (lf 1044936279357980704) (lf 16040681643) (lf 16040681643)) (lf 5637570571)) (node (node (lf 123708011454609) (lf 1117012567241195584) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502109321) (lf 882806691161735176) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153055660864929980) (lf 972885283463266352) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 17046355979))) (node (node (node (lf 9731907717) (lf 123151745187880) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488437388) (lf 107761535320076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885001) (lf 7453376395475658784780) (lf 16711885001) (lf 16711885001)) (lf 3440961)) (node (node (lf 7674638256168252833928) (lf 981894681472860204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105016045559963) (lf 134704134488112) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603338648727093284) (lf 972886381230080022) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 102265050595339)) (node (node (lf 103914386186389) (lf 105565599334464) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 6493929528659879837704) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452495) (lf 828755800930730020) (lf 140203773452495) (lf 140203773452495)) (lf 12482936843)) (node (node (lf 29140078370853) (lf 1117002666804543560) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 8560181037701221892104) (lf 14698537163) (lf 14698537163)) (node (lf 1157564758855778496) (lf 1044942878038360132) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 1117019159478976523)))) (node (node (node (node (lf 1597575) (lf 85767544537116) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 126450683117654) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 7231817308207136849932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3244303) (lf 1044949475913433156) (lf 3244303) (lf 3244303))) (node (node (lf 112711552868493) (lf 109957874253864) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1103478675795738646) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 828750302298767380) (lf 1826911) (lf 1826911)) (lf 3539277)) (node (node (lf 1302679) (lf 12482936884) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 13960249412) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273498665) (lf 6494019610548032061466) (lf 57731273498665) (lf 57731273498665)) (lf 109960223064104)) (node (node (lf 6375596055) (lf 123157785346134) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 7305631303900850290696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712130791) (lf 891813892429758502) (lf 16712130791) (lf 16712130791)) (lf 139650862735424))) (node (node (node (lf 4630814725) (lf 900805693018800156) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 16443277380) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 6272640659568023879692) (lf 13893198023) (lf 13893198023)) (lf 3522845)) (node (node (lf 1695889) (lf 126450683117608) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 134704671227936) (lf 1466515) (lf 1466515)) (node (lf 23623114846) (lf 936856484565254164) (lf 23623114846) (lf 23623114846)) (lf 3457381)) (node (node (lf 972878684649324680) (lf 1008916274136809524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356162593) (lf 1103509466953613406) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093896) (lf 972888580521803802) (lf 136355080093896) (lf 136355080093896)) (lf 918828887084204043)) (node (node (lf 10805829789) (lf 918839882737614912) (lf 10805829789) (lf 10805829789)) (node (lf 12101532526851584983048) (lf 7453232278088559411208) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9187586568371679461560) (lf 909828291207708714) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117004865827602443))) (node (node (node (lf 581639) (lf 864785690750451752) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 1103492968507588616) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 972874285930905612) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178801)) (node (node (lf 3288473609) (lf 102266124795948) (lf 3288473609) (lf 3288473609)) (node (lf 16577454231) (lf 1103490771497566246) (lf 16577454231) (lf 16577454231)) (node (lf 9445746397716005126304) (lf 8560009908611962896406) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 123152013983796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933327044768) (lf 6124985639985762959368) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130857723052202) (lf 8560172043696106668064) (lf 130857723052202) (lf 130857723052202)) (lf 126450682724363)) (node (node (lf 2885984291) (lf 1008916274136907848) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906121) (lf 118759604944904) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773386943) (lf 8560181059691454447664) (lf 140203773386943) (lf 140203773386943)) (lf 17047437447))) (node (node (node (lf 221195) (lf 109963645616168) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 134704134193164) (lf 4228259887) (lf 4228259887)) (node (lf 121510733439131) (lf 972888579582279692) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 10403094675) (lf 1144026467081486380) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 134703329247300) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 999917874599149590) (lf 61029808136231) (lf 61029808136231)) (lf 918820090991050763)) (node (node (lf 121506840682637) (lf 119860190724168) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505183301) (lf 936831194992132104) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317522337840) (lf 972874287541518372) (lf 202317522337840) (lf 202317522337840)) (lf 123157785698400)) (node (node (lf 94569074278532) (lf 1144050658216706120) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1044953869933412360) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)) (lf 774704900767809564))))))
set_option maxRecDepth 524288 in
private def p21203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2372c36907191b8e2b382728c2f024430b823086df1944039436d86de0db42cc46e180de3a7475146d98bd6394a330c6b5097d0ba606d8039048e1982170c2e10b220ba2366c0191cb1198603e86608bf701f42fd420780ba081a002c05f00091b1e0c98ea48d8b01f476441158326045235fc0671dd51af60c98e9e8013064c00446b780fa3b6a039c05900e501be02c806e80e30164038407580b201d2105c05d0415025603e8094828b01fc0a2439d80be0e72048c07d01210e6e02f839a8743017c1d0439f80be0e7a107c05d041d084e02e8212841b0174106421180ba084208bc05b022d046602d811887d7020c1f5409380fa024a34bc6d90d791a3637286968cab1b9432a46378dca18da30dc6e10c3517e637085f88cff1b84346467d8cfe19f2337c67f0cdd197633f865c8c7f19fc31f46b58d6e1ad2353c6b70d4d1a7635b869c8c7b1adc31e46ad8d9a1b1234dc6cd0d351a2e366868a8ce71b3435f46478ce61ab22fec6c70c8d003e37185fd001d17e62fc800e9d97037402c8eca9d4703f402d8ea29cf3022473c4e738b3639ca2e0c59b0b810f2e03383ca9ca303cc72843fb81160fea056c085015908660328218847b022411e4e3b811238ea1d5c067075502ae04280aa8153021405440af810a02ba03cc06100f116ee2cd85ba8b7f166c2df45bd8b3616f271ac0871c690566043815882af021c0ab415d810e05721d6c06707590ebe03383ae9cc70dc47314e4d808a3932781c5ed0bad3ac614e8eb88c930884070827d00ba19247584ecb9d9601ba780c4e900553bfe20a845c9dfb19ac32cc6cd0cb13bee06f8eb0830b161c2b04183830a17540c14ef984fe038419f82a88763019c1d8435f8b8e17541ac435786be17241ab46958ce61a5208ac0f902293bde13a8ef581ce0ada779c087035a3ba2778c1e304053bbe030804500f118862228516816b188405a4eed88e61382775c0f50872034a774c0f51dcf10ec06945fb8bf60252772c291056d3b8e19f81b89dc31a0430346d18da219fc33e8344824b04941754edf87fa1172347c6e30d1d3a56044828b01a5192630386e10c923a5276ec0bf01a20aca76dc02f01293b6605f82b68ca3182c328461f816a187c30580728c4b189405a4e9f80b2045a355c0bb019a0aca30dc61b0169081e103820c8c9b016410e803300dd18be305866280130374110827d0003016400086ab0c9a082c00480031d3d000602c860f0c5e000276bc0d108c13b560f282728d1319cc34445fb8bf602d2769c04b04b63b460f281fe8c3b187405a4ecf8cee0d12766c0e7055d3b2e75b81b88da7013c3694ec980b2035c04880711d8f182c30a4ec5851e0cea75fc0cd1d7d08c604082309d870a841a24ec180b203740c981b9022a18ac3224ebf81760ada329c0f1056d0ea6033843906d20ea230bc6530d56185a75ec28d056d1a1e04280e704c21a1a33bc6d70ced181630286a69d77118c26046d78db21b5a350c6e50d413ae621e80d28da7078c0ff464f8dc2193a325c6d30c953ade322860b8da6182a758c05d04423ac2754c05b0229046e02d80b51d52046a2d6c2c51d1616b2758c03100dd184e37186128d0f012c05445ff80ba3ac22fdc61b0dc21842002c6490c9a17ec2ff86070d0e001275ac61f0169001600280729d6702d41ce861f0d071b4c3414eb183c20832000c06f00020452330c0910552184c37186609d5f022c756c43701a53aae75480b49d4f3a9c05a462b8da618aa754c62b0da6187a753c6210c5a0452332c5ff0cc90016002839c8c4f1b843134ea580b600cc06e8e9380de02d474986068c47188c05a4e9b9d361922751c19902291a4e37086488c671b8c31946818dc21a0231ac6350d8e1a4a74cc6410375188e74c862282b7021c0ad4ea181760aba74fc11500de3a763138e9b8dc2181a74cc20b0bfe193274bc28f01ce0aca103c64d016a17fc31142018402005c103415f810e057a74ac1e10415057e082815e8cbf0aa405a865f1d271b8430d46cb80ca0a640f182188c07180c3654e9180ce0da41d643d5808e0f52747c0ed05653a36043815e83df033c19d41ed83da07bc2cc46058c0a1b72745c6d50ccf1b9433346018dae180433b83409d130a7c1a04e8783660cec742c0d109753a0e2d08e818b3617cc17785bc9cff079c01546b18d621a8c2364e7d8c721a8e36c86a29cf716742f146698db219a273cc295047939de2b2849507ea107a73ac4bf08c71b5c36c86b088b3116405f84629ce717ac2dd4e71802a009c1c44e6f86420c0a722c3711c8939b618583069cd702ec05f84b49cd317bc733c30f0bad399603383a88c5b1b1c31641e9818a032c01541e783ce07a42cc4e6380ce10fc1d44e618b3a12ca72fc44901a5397624c84249cb7069c25a45c18be6170272cc0270221395e24c84289cab15a42eb4e538b3616742de4e51899a10ec2304e4f8a92150c2cf85989c9b018407680789c9703c415a4e4981e20d4415b4e47852215e2722c08b087e0fea721c4d909a6175a720c4cb098e175a25bc43900ce0f0c1b483aa896712dc06784b287ab018407783d500f10f2e21c83cb075138fe24e83130bad38f624e85d69c7707ac11e4e398b5a13c471bc6d50d771b9435d4457820604240c3444f889e115c0694e3582120562719c2a50b05) (ReplayFast.packedGroup 6 0x34a51dca3b0da93f2618485d69f8f168c2f04e678bea399a7cfc5a5064e3e7a7e2c38114753f0e1fa84269f830c4c2b480a704e53efe0fc82a104a53c6e04580891e353ef62cf8fbb8be616ea7dccdc318da090c6e84fb7862e178a7dac24718953ece0fc84f6993f022c0428023002615947d94c93893a1092603cc9f192605946034fab89263eaa7d9c427084a11441c64fb1810a022460e826c9f5f13c47d6c6730cd5300e64d816518051cb629b85290e593eae0458087094e123a7d4c5370b553e9e29684f09f4b11b41638fa38cde1aa239ac52d0e693e86017806e9f3f17bc2f24f4f8c0615f2650c20304e930b62168f4e983b004c0108202981330746048ca102ce30b260ecc1d1a153e7623084249f3707241ad4f99810a021c24d81cb03111816302846c9f2f02140438123024e060a7cac0c3016e0aca7c8c5d506c1325635d84f0983b32540b48c1c9813058c0b28c0883d70a4c0f5821891470a347c8489b915a228c1bf889a9f2707c40f985989f23078c10c4f8f94d60c4c0554f8d89763e2e05d845e9f1303d422f45f980ba07742fc4f8781b603845a44f8583560bf40ab41a5834a034a7c1c0f1034e034a7c0c447075d3dfe14582b29eeb31b401b8cb88f733dd40698087060d1e8e7bf87a307021ee27bfc38306fa1ea27bec57f1ef7180c36d4f79833203f40a24f779d8e02427bac089052a034a328c1071d1908c632882309ee7014c01541df83be09141184f718bda17827b7c4e50b4e16627b6c27b03be09041184f6b81a202fc10c801700f139b621f8e6c9d57064c755811885730bf473c40ad81ce02b2158c2b9017a0ac27b4c31b05760c027b2c49d014e06327afc4dd09be11cc22e487990f221ec296896690f314dc29488789ebb17cc2eb4f5b81fe055a7acc0e908bd39b61b883aa8723159c2eb4387870e00641c84a6b81d202b23fcc04d081a0dac1c446ef8dde1fe251dc6bb09dd1fde1c184028fcf01f4040824e8fb71254053814f03151f2611b8e6c8e931d2423641cf839e0d6a3dec49514d51e6624b814f09191d2635386dd0b5d1cc614a833a8ddf1d242f687e70e621b7435a86ef0f0b127c25f47318e9217ac39887f68ddf1bbc3ed470788da042c0c681b509891bbe3a485eb0bda1f9c2f787990b8e1714377807b010601f43c285930f9228ec3de83f5091e15842ad82970ae63d6431c8f610e0e0524069809d084a31fc22984789eb31d242f58f590fed28ee041807d1eba1a6420047858e9217b43f385ef0f32171c041807d091612341fa87bd08021a7c31f8f610f091d263a487e70fb6124c51d4ab58b1e122a555c30b0bad29062d781cd8cee0d0a0e0c1cd0382034a3c2c785029e1c1a127c2a5049d28ee2538a3b091e122c2c4858f0b2617942f081ab053a1d243f386ef00f6020c03e80810ae6034c520854f189e03a47aa84de948315842eb82f50f0928ee52087bd0f921d243f384a7155617942f0854d0aae28ea557c10d02d91cc62d585370e6128ee03f808114762ab43c282f70bad2aae041807d0b3a1fdc2d786d50d1a3d6c2014a418e921f9c2538a4114d70fd42454a4187ea1d243f384a70dde01ec247858f0bca06ac2f0829d0b1215942b985d701a60bdc22a8f37039a137a3f7c31706851d7e11b855c8e931fbc377807f00fa02047b287db14821e643c287490bae16242cd858b0fee1d7c7b08707029e29ac2468aab06062abc55a84b1095e0a547aa8131030d1d7e7ac86388e9301f40408f5f061618ec3a4875f0cb209440fb873094831e143f78f650fb6169404183090642175c2f2858b1cde121c5204f67846e0c027b2cf651ece1c1a7b2cf690f323d8431d869b1eca1f6a7b4c5a500fe020c3c283210bca1f6c23e847b15653d9e24b87da9ecb3d8c24a87bc8fdf1fbc7b185650f793d8e041807d08011fbe3f7869f0cba01f404085670e9209440fc87308bbb17741814f6180fe01f40b54f5f80fe01f4186870702d706dc0b54f5d8d4611ac7adc3830fdd3d6636b85ae800f3ad4003820c9eaf020c217861a9eab021407280d2878b1254248436986d20f147324f53809e080a7a8c22d1e9f0d9c1dc8f4d873a3b840394ee7834e03cc7734f4b806e016c06c8f49022a189c3084f4982d202427a3c4e30ab53d1624d818c9e8737746ebc3b71bad3d0664284ff18ed3cfe0d4810502ad3cf62b484269e77121471a4f1781223c5c0dd4f39867e06547654ea9833a3aa279bc15702b604242454f358566034422e4f33806601ca780c4eb1e013cc621d84ba86eb0dd41b985989e5f0a3c1a38f269e5b0d541a785d69e5710ec1ed84609e530774764864c9e4f03d415b4f25869a175a791c5650ac13c862b985e09d33189c74c4f1f85220aba09ec3df02790c7e18f80d29dd30a3c0d98ee89cbf06cc72f4f1d8af23c6e27185609d63159c13a41af835e018c7584f198376024c78bc6130c853c561b6838c9dd711247754f1385be0b6c2cc4f11888a0ec272fc29d1cbd3c3e22283ae9d6f3adc0dd4f0d888a3992775c5df1dd5185e12186169e1700a41014f0988723992783c5b90a9109ae13582690bad3c1623881169dd70a742bc4edb803a07fa764c6070d26082a138c56704dd09b613885d304d93b062b285d69d4b0cf47604e9f897a11e272cc6150c563aa2729c0e9082a)) (q (ReplayFast.packedGroup 6 0x64432686070d26400c30d41df96d6332c3e38bed0e363ffc1d980c700ca007c008801d0d8e36646a68f5301ba064c6bf864d0c0e183432785fd037606f419e81df06163d6c696838b02ca105462f41df82c201946cc8bff062a317c0b28d2d05f236f414181de8d8f2dac66587c717da1c6c7ff8065003a037c3638d491ea6064c6b98033044e01bc30685fd037606f419f8da70dc20c2c17b8bff1a3a059462346e1818e01947ad86e11a391c6e266812d1c1d1b1e5f684cf0f8e2dac61d83fd080a1c6c20a823f0d8e407c0418c7e8e372fb41108b6b0e3630da67fc2cb1f5a13da38dccff0e3530ee1d98eb4986f088438846c784fa088400e83fd080a407c61b8c7f1ea610b43638c3aa03f088406f802f012a1854305806ea03b0774105501b87660edc80c84cb202e395280ccfbb1641405e1d980cb0172175c80ac56508b9395680a8e06899f1f1c2678d8f80ce38922ffc2830bfd133e3e3806300ce33dc6658b6b17da133c2668d63032603740328db31ffe032400e8f531b1e193430685fd037a0cf479380091bb9385606580b91c2938be10e8f289c530d3472a82b28e370a9438d4de3803600440884d6b853e08845de4cff803600441888110899f019c71444cb899e17d40648cad09963fb46f04cad9bc638ba267c3b3019602e4032806300ae007406f8cad076e405c11084cf1c4238bc67f8f5309b211746c98d6b07fa10540198193072e321a267c063099e132c6b3800919f5405e6db84cb1b6932b6656901900ce002480b501980ce018c67b50179c52133c6b15015825a1382809c01f002212641c44bed8f8e01845f68bde98630c2c0ab4bed8f8e32fc5f6439784fa0774123839697ff02e40088c30872f17ec04a83970c2a192c1064bed8766019c0308bf517da0ed45ff82f10a9140461a68f26840f086c1034e15882611723e3cccb16d6018470a87c7099204c45f04fe7819202e415947c79c2a01847f38b6a8f67053c15d83028f471e8c3d9837f0f8d3f9e0988bdc9e5f16947f34e1599962dac7978e148813032c05c840908b93cbe1db837b00ce40442648f2ea023019c0988ffc9c2b332c5b583b3003e004470a84c902620e346f84f2f826237fa70ac3b32021376670a8f2f1bb140467dd81311be9403e75b864c9fef37c42648df499973fdc665500b876611e2804c21d1b0d332e030900b19960ecc7dd83b70766032c05c84611c39332e1d980cb0172019c7fb900899870ecc2a44cad80ce01946d94b6b96d6019c6568cc6997f0ecc7dd4cad80ce2dac6658ca909923322654c3b31fc52dae5b58fff076632fc7f18cad1fca32a2656c065195a08743934cbf87662dac1db801f0022330c807838d197d403e2648fbb1981330e7dd8cc29d6b032c05c845c801713fc1438eb50d060e84005811a96d701845b08b6b16ba04d45b44b6b80c22dac03181b502763fdc2648b66a01b169c28b4fff8766032c05c8061097a3ffc806846116cd403625e900c97d70ed45f5500d9ffe0ecc06580b900c240342308bdca01b04c47ff80612017032c05c83b308c22fe2803c01b002212740884bd397a62f02311c27d00ae188a801c39704193ffe801900702623ffa803d0070a32402c73a85b0a017400c1d9847b019602e4032801d08c236d47a98d91043a1cca803d0031ffe0ecc06580b900ce401c098900988c23892803c3b920063ffc1d980cb017204c42308e30a00b199c16550038766032c05c806720061184663500387660edc7f18fbb197d400600f8011071a2a427ffc3b3019602e47fb84611c0d3ff66fd8d0f876e37c2618c181015130866108d0f02ce30c2610c16902c630827fdc3f50ab53aae1428eaa9ff315a405384289fef0ecc7fac47b08f13fce1b383ea9e9b1b545adc66705892d0e5a48b5d168605945ad4b499e9a2d240b38b869e9b05a40b18b46801b00340018f4c9ce716747394fef861a3fba37dc6fb0f493eee00f80110719365e2d082ef1f7535c61538344977b019c0328061177a35c41138d9688f70bc423d4ff189e238267d682c49bc73c9c6f1447b88f6383c06580c71c1217ac25d4e098196031c2de859d097511ee7f885b908f6032c0638477097638227f8c2f108f63fc237dc6fb021a1d4a7f8c0c9018e019403182e10b420b9c7dd82bb06752f4e10d8bd29ecb0c4c7b24fef892e053c0c34fed819202e415b4feb892e175a7f3c06500c60cc415d82ea9b9b088410e8d7888f711dc1788e090196031c25a85eb0b3602e400f80111fce118423d838d00c22f740338dfb1be20edc38f447b80c22f740338dfb00c633a406480b900ae007c0088221043a37346c382b705660954130823f061e098c6e08c690bae0a0c01780d7092a11ec23e83891c0a34c46f8842d07fe06642fd4fe980ce01845ec821d1b093f9e06580b900ca11846d04fe5802200741014e099c123f8e06580b908c13f860328063064e0b82203c0cb003e101c24083fa9943173c6504fdf8aae1564288420784fa081a002c00504193f7624b818c81670e74059820c9fb7111c1d54fd98ade138c2884fd78b4a178a7eac4851d1938f61868e3c81fb066407e811686f30de42cc4fd380a20e3a7e8c0e300f107360e685b09eb705dc7ad4fcf862606247a280ff1d193da61848f689f9b018c03081d502753f2e03282190042) (q (ReplayFast.packedGroup 6 0x3d141cb813b08ea1c04384853b0b561b6c34583bd06fa0d1c53d42f78076002c06e80310c8a182c32186130766032c05c82f707823b7c04946ed9ad62ef43268d7c8c8f004476d44c786a60aba1e0c5d50b9e174c03380c900ca31946218efb0dda316a17bc0c9018e02e40338065003605840b48c211886055c77d830906160f0212ec4bd0076002c06e80c9018e02e4033801b037606f40b08169067a09746108157072e0c2c17b8c6f067e0f061578c5a872f031c0b0801b00ce002c01d825d18420564249816918ca0ecc1cb8e1518e60eec63d8f0718f90e5e0338a790bae135463d425d82c6058406380b9003600440558499082a102c12e839702b202e400880ab0816126403383c10b122c9c264848a878302e400880ab0932042c1d9806300c22d6409d439780ce0ecc5588b591a75097605c8161002202a40b180dd0062031c033806500c6015c00d825d04d20c2c0ab8d371a26348c69a8d1919ae0d9432680f9069a18221a3c169068d0d3604081e1001d0d1e06c809282e3031c00d817105ee055a01dc06100ce00ec5f9418182d23c6201dc03b0302131c23a806700c22fdc29a806700c22fdc29c8732830301840338bf50a3201840338bd9019216e41e0868b0db616c417687331e4e1e6c1538bce807701840338bd905e20184033900b17e9002e1d980cb017200ec230800b00c22f74005818083bf019c0308bf317d62fea0c0c3970fa100ee005834d007606040308a9309ae04c45ae41818076002c1a680611732135c5ee403b868e12f40058cbf069a077c1d9806700c2065c3e08a5516c22f645eb843117ba1344323803b16a22d640c08de28077186406580b900c2015c00d807d01b200ec3128285050611745ea8bc507fa024c0b081651f0a2e2a323c06100ce2f640318b7908e210c4251c64709451f06005834d00ce01843e0813116c92d6626a85d7019602e420c845c8f83077c1a68cbf00160ecc0318061072e2d8c5ac83b508e22db43e08548952704c43e847d380c601845bf47a387661e8a3e8c06116cd1f0603085b917e21f041c087d08e470ecc031806116f60ed47838b848ddb0d4c793434780160d340328061176e04c45af400b869a019c032800b068e367c0988caa868f1bb401a800b069a077c033872316d62fb425e84d109ae13545ff8197068e32d458085d71bc60374008801d02c20c4c3e981ff1fd10d1e268806700c604c4645834715260d4c608434780ce018c645834701ba03247938cb1000308840004c11801232c25ffc067194a04c46a84bed99522dae005834d00ce37ec0988cc68fa73adc03747238dda0eec005834d07661c8c1cb80671e0e3332391ccbf0766032c05c8067202a3ff204ac24701291c6e26b8fe28ddb019c65f800b1bda0d340988cbc80170ee41db81df197e0d341d980cb0172019c38d87231ffa11840328d9d08e2067c218805709ae353c23a80dd0dda1c443e9800b16d33df42d8472387660d3465f83b7077204c47838cc48e37018c673813119111b8626b8d4e8d8f018c0308197033e2dc2311c68f07d50d4e1a98f24899f16e4661434780ca019c655827d050a32c465d83471fd90e5e098834d869a0ecc00f801b00220e5c24c849b071204443114397872e0d341d980cb0172116c20884cf0c47019c0308b6919920edc66044cf869a0ecc1cb80cb0172401c22d44cb836e13121cbc1df00ce333c712806500c600743638db519f63d4c2388d91043a1c8a1a6c1df00c20d341cb8ccf09962fe2105c1dd0436082a265cd8f00ca018c00e84311b6a33ec6f08f53033e11c406f82211b221bb40ee8622872f0d340ef849f0766032c05c806300ae0074265871b19522dac1db901917da1b846468ce519e2133c06f82211c2a3d4c7218ce108ba337401983fd082a065c1cb8c108dc3077c5b583b3069a132c1db8bed08e20ecc7dd86e11bad2fb60328fbb1b552dae03380651b66019c0318cf7069a019c6ee827d0996088406f81df033e00023e3c5ab1d160b1a38dc4cb00ce0d340ef806500c637f46758da31b9e1c4623886e184421c8a265c06117be32a426581df093e0ecc06580b900ce018c03084cf17ea2e04238845d0aca018453185d70bda1f52267c5c9025a13721a6c061069a2da41a68ccf0766032405c84cf076e40046608fe31e4e385473382b2899f019c66444cb80c22da21a6c1df0996133c703834d1fd9133e2e785c90ba6127c1d980cb019202e423084dd1e5a3c9a265c06109962f7c70383b3019602e403384611bfa381c1d9806300c20edc80c8df31c2a390c0a044cb83be132c1a98fec8997127c09684dd1fda0ecc7f183470996133c363c06117f1133e218806500c6015c6b38db519f6386406e84710dda3aaa265c3b31fc6363a263c06700c22fd20efc3b301922dac66587c717da132c26783b7098e077c3638e071c921382363c3b3076e131c80c84cb00c601843278e150bae1c6c0a080c92021193e80c80cb019202e46f98f271c521172263d0131c42131c70e41df97da2dac66587c7099639545b58ccb0f8e2fb426783b700ca018c38d81df1aba33c46d580091bad077e5b58ccb0f8e2fb4267901b0e360194031801d03be33746728ce31ea6088413e8ce10c9e2ffc60882470e21193e031806519c6077406e80c700ae0c2c7ad8cd900fe) (ReplayFast.packedGroup 6 0x96e1d9806500c2015c5d08bbf17a22f9c0c980e104fa0cfc13281bd097a3f8a08bc00102e2001c0ef8397003e00ec09a800b01f201940308057003a0ef45d08bbf17d22f440c98363007a038413e81170c66184c007834d03ba2f1c5d8825b05722e340b18f7884b708fc12d8f4916a50ef601d800102e2001c0ef801f026a002c05c806100ae00442168367077a128c12e8f8f07fa188c31481151d462e1a251c5d50ba60e5c09a80f90766032c05c806500c2109c22d84c909462eec5e68bef04fa11c45ce819301c2046a251c5d30baa128a1dec001007605c400381df072e007c09a800b07660ef47f184d109aa405c03085cb14b6128e21387a2877b10b407c83b300ca018465484c9077a29945268a5114a6101e0cf847101c209f408d4397872e0d4c04183b3019602e403084070816297c1de8460880f0d4c1d980cb0172018422d86e9077a1bac1be8a5a872f0d4c03f808300fa0ecc06580b900c2291c5a38b53080e1024230839589aa175a1a9c07f00fa020406480c700c2006c00e8353168e2d3417c823d0626055a1a9c07f010602e4030801104ba3e3c2058b8c822f18a408b861c83bf001c0b8803b099e077a132c6450c8218ac30d8117872a045a00fc00702e200ec000800b0766007c78381de803f0ecc0308f0704ca0ecc7838135019602e422e84611fce134426484d508ea15a400f426594ce0ed452d401f8192031c05c806100360d4c2eb82b506260994185815716921c2438184710a6a3002003c00700020ee41db8171007604d41d98cbf1e0e357a003c01f02e20ecc06580b9000e13442304007803e00041db800b02e200ec1d980cb0172015c1cb800708c2037407c80c9097a132426a84d31f76064c07c84a30c5619140dd81bd02d20cf47938c5889a712f40c980dd019202e40088263094618ac31686450c1a06ec0de864d02c20cf405482b715ea09ac6bd44a387123aa46ec43978326037400f800107720edc005817101f20ecc0328fe3099211d41cb84a30712098c6d644a3897a037405c8065002218ac32281bb02c202ac20a85491b5d0e5e0b884c9097a064c00580f90002019465f8c411b5a05a474c8388800f064c06e80f91df6088413e86070c16189c34986bd07320e54003401f8016000401d817107660edc1cb82ed1fda007c008838d1ba90e5e1db83b3072e01941108fbb1b510e5e09a8fe501be00c403786070d26189c07c8065197e0edc6d48d5b1b1609f435e81dd073208321a7c4690b3105c6005810b00ca0e5c25181711b6a3f347f68de101be088413e8fe51e5236420b8c00b0216018c0308171027508463038693042105c60b884a3099a134c26c839700020edc1d980651b56388432787111bad05c6005810b09463f3426684bd076600041cb80f902e2098c1a78001001600c406480651b6e321c7168cad00fa0d9c77d86070bf23f946c944a38766032c05c846100020e5c1db8cbf1c390e5e005810b00c6018409d806117f2000400583b3019602e41cb846089430d14262841b8d6a19ea1cbc0f900c212f42668bfd069f067c21884710712128c318403b80c200ec5ee83b3019602e41a7846086ab00dc07c81931cb20d1a1a7c3970076018426b8bde84c7032c05c8efe807700ec06f8001076e0ecc1318fbb1b8d098e01d80dd01ae00041db83b3019602e4131845d08c20d3c20a86e11be50d3e61584d718d5098e0338ffd0076035c63480dd1aaa2c1406480b900220adc15981c906aa0d3c13380ab0836175a01dc0650076098c6d0864d1fca361a131c00b007600041db83b30196032405c8065197e37cc57f8d9d0c9a3bec6c18dc705663c9c131846109a2399a01dccbf00750e260cf8f048077181c3138001076e002c0318df31be2339c07c803b09ae3fdc6a784710d7900ee00083b7195237c2000c38900ce00ec00083b30e3637ea1c4c067007637f20b8c01f002210141c4403b997e00ea048c247012100ee01d8067001600040b881351c4908c6152834482e30ecc06580b9202a08c403383b300ca018c09a8f43164e33dc6d980f91df6181c3138ea91c2e3f8c72181711d4634ea1e0ce1b0776389a118c3511fd905f60be85d683ff0eec58d40018002019c55e400183fe00041e0803b00160ecc033806500c636c467a8ddb1df6088413e8e250dce08c21e0c00103fe00ec005806700c633d407c8ea51fd908c60c980f901ba015c303860d0c4e186c2fe86bd037612f42508ff4800307fc01d800b01ba02e4033806500c600440b0816902c636c467a8c791a72064c054823f00021a1c12b8d8d1b8a19340ee828304610006031806719ea01946d88ddb0782000229dc49508490f06033801b04fa0a141418dd31f0a36ea1cbc00b02160bde03180610271097606380b9003600440bc8c31015107fe0ff819300c6019c0cb8cf9001601840858ca9099204ea0ffc3b3019602e4230803b00160374018810b076602e4033801104ba1914305806f05ee0e5c7c783c103fe02a423a826504d214e42a48d6b1bbd07fe06480b900ce004400e8f65056607fc37643c180c6018409d43978c16019c1d98065072e2b7c1de8db2872f0374030810b0766018c326839702760ef62688b58872f019c008801d04062b4217bc03b0016037401886450c1601bc32186130216019c031806105ee)))) (q (q (ReplayFast.packedGroup 6 0x130423185aa8feb0c3c38147e78bd61af23d6c0010f59106e20d83448fc71c1c2d8445388a6034a3edc59b0be2175a3e9cecf0b5d1f460df80d28e0f127436a86dd0d421ad438347c58bde17823e0c6a70d811eee2d185168f4b0b943d1c1a9020a05623cdc0f308c11b5e36b846c8f2f16e45cc4753865e0b923a6c59f0a210f8623b83e08e47401436a46778cee16aa38dc01904051c460d1835c8e130ab413b47038b363d72380c10d08d91bb61c0846a822f04340db811708d91bae08687488dd3014c2144385870a10a2373c2ed05c11b8600087528daf3e8c16546c780021e92362c3c90a2e150235ec59d0bc91ade21a85fa8d3f146c7f8469d89363f3a34cc42d1ea11a5e06c8f168c2f036c30b451d8a3a001a00fc0e1003d02c606c80b08d0f172c650409588763e3202bc56700ad00e601c80948c9f0ee45f5464d892a3f0a323c0371e91190e18687da8c6b00bc36244d5892e13520b8c1ad02e1003e0d6800e868f00dc1a34633893a3fe2314c499193d045628d84f080b7016c08a462781ae1ada306c3091cdd133e2f784ce83bf06b40ef404180823f422fcc1ad1e7514d62f58e7a8a470a4c71d400589fe001226ac14f091d100e0a7848d0b2e0c1a128c449052e034a126c24d09aa020c03e80810ace148c3a187d90f8607f41c182510c4e100a291c24d0a6a191c2b3852309aa0ff42e985c5010601f404084870c1a2ba453e85f9015e18d407280e705fa0d72313c65d0d3d183626a814f0c6a3d8a2fcc24d1ec61352291c4d50c86189c2b386330c1a020c03e85f90806148c3fa83830f9d148e253864d0a4517e634f865d0c521f9c2fc46339ec61a7c31f865d1ec21f9c37946278ace190c31987e70c8e1d0c0a786268c6718cc26a464d87061f0a323c07f0106020455985511559190e26a85670c8618ce32d869d1ec514d612686330a6918d634f865d0c6914d626a808300fa10042b385c50106020434c869f0dae197432186290fce14d42f0854d0a9e2ba2321c07d01021cf4320c61b0f2d18ce12684d51ec61a7c32e86328c6b159c31346338ba617142b386270c520c842f385e50a9e1644180462980fa02043a6861b0fe9189e03e80810f06186c39d4623853e0d7230dc1fd04a1183626a808300fa02042b387450fc607f4128865b0d3a100c1c187c48bf3129c3a145358b461674377874b0a4216aa291c5230fc5135626a85650f75148e25387d889ab148c2b384d48a47020403e81fd04a2136632b8669058913562b2873e89a70aec17144d183f63e9a126c24d0ace1ce41518714849b1c542b38565049a1ce43ae87550cae07e4296869709a213da126c07d01020932268c3830ead09362b387390eba07e412644cf864e3f5a263c51f03f213c2251c025002a080a204c5831ef616c2203c59705cd0ef674e8070872f03a4057400d84823be2002c00d00090e562f685e486a7013c08842638a56098a1a6c52b0a4614d451742b981da0ada132c26313ee14dc44f42638a7214d4460425d87060e0444c425b8a3614ac29489fa840f27dc29089f483bf04247ea41bd89ce00aa0c0c10909123a320b8c441090e12e20a2c56509d20fcc2ad40fb81f6051440581fb102505160fb81f9104503ee3ff880503fa200202bc23704dd00ee0e483110bde0d6a005c04d0151001e51d85aa8003002c003800100c600ec1db8cbf19e100ee03180611701002e0058063000e00ec00083b300ae0ee47f18f0719f9024624e818c80af01840038063001632a45bf401f82d20242005c007007600040058171003e0ee426484d70766018c02b80fb032e3c1c68040fb80c603ea02bc3b909ae018c1d9805701f73c1c66f405787720edc1d9806300ae03ec7838cf281f7018c1318f071825015e06e8031097a06041fe8c3a803f05c426484d700c60184003803b0002002c1d98a4b16e22e0c36381bd00ae03ec1a9801f168903ee218806300c202e400882631f1e09745bd83fd08162dbc1b18b7d01f6058c1f586350289007e0318061000e05c4000803b037a135c2648b830d8e2dc426884bd00160ecc01b80d902d23c1c5c2801f047e3c5a00fc061000e018c0328b75000213f42188a4b0076032405c864716e6007c2638b76837b0ecc70a872282e30ecc00080071f76018c3e983b719dd045e35086af098902c601b8180803f07741034007997e001a007c48702b1001e00381710076002c000801f03be003c6548135072e045c07c84bd099206f401e8c3b032601841fe840b04b602c4218818116a9096e030825b06aa2d3a12dc19301f2019403080e103022d2c2038b54837b064c032806117762f345f7827d01c211c4218811a822f03e41d980b900ca01840088a4d17262e5c13e81171fc613245d3819f086211c408d8f8708163e3a08bc409019602e4230805789a20e52007c00102e2001c0ef8397003e00ec09a800b01f201940308057022e096c2168367001e2eec5ce8bcd04fa064c0708ea6801f03e4032806100ae00f40de8b93172e2e6c13e819d1d523a9c3148f87001e0d340ee8b951da62e420dec03d01f201940308057032606f45e58bb51d520a143148ea7001e0d3406c81dd17862d3c7698bac837b064c1da80f907660194030805701c20ae45e08bb90b720cfc13f82651d3e06f215cc0e1032603e402b827d1d4d) (q (ReplayFast.packedGroup 6 0xaa2679c43708b933560ca8cd480df089c0374cf186ce10b41ce4071805e01c2677c0bb019e1172675c1ad02ad339e040807f18313396022820297df0c4c2b38bee99c703bc1ee84610082116421b842699c317c42704cdd81da3af266cc43f06e20ec266bc2911db2391a666c3f50789332624984a7091908160298204998f16842dd4cc38a5238e2660c44107f5304e2b287028fbf070c19283568fab0fe424547cd85da07241ab47af88163d620d1c5651c7905fe0d1808701e63ab20bec17f02f91e360ba81588c3f016430f41f3847a07cc2ad476787b603bc2648c128e1b0bb47f043bd88ee1b62063c0df00e500de3b38cc1006e1ebc0638131026a1f34375870d0f1a3fbc3ef405b81ba016c01883bc818f031c2d78cc30da9031e064806500c61f5406347fb89c61d7a3d7c7af0ff51f5615d82e68f5f00dc23b87ae8983018c030813e806f00dc66080c90172019c03180610faa04ec0da8ccd0ff611ec740879f056e1cdc1538ce508e2377201bc7d5021600dc03180610f9a11b435386a10dba1abc6648141036a331c2604cc98b5e0bc43fd4799829e165c18145dd8b22163c0a78799061a1772660c5a1198216943fd4cc780ce018c6fe847119d533066608cc70b4a1e7a663ccc70b4a1f7a663c037199233340db849f0b4a331c3864ccd806e16bc665c6dd0d6a1312664cb71006d331e2c787990f1933160a7830d0605330e3508cc499830bb466085af0daa1a842d28cc3198b018c03087cd08da042c086813903921c32661c5a50ecd33062d285a10ff52d1e1db8e1e8f5f00043d747eb836a2d1a3f2c06500c61c9e2ca858d05cd00de01b87268c0b18142d540cb80ce019403185a7193e16541754037819600dc2b687ea8efb0c2c7b340cb806e032c06485791e5e1df201bc037099e1faa3cac75f046e2d223afc5670ebd00de01b806500ce138c80640378f2a0a9c05c80c9056e1f9429280370a8211ec24f8a650fd500de03380651bca377c27f8d9a803f00dc00f4b738bde2dca5f6c0a717d92f7e24b8bde80af0c2c02b403981b600e2326c5650c99191e06c86468d7b17ac35e4be9892e2fa22dec5a10be20bc42de442381ba403a210c4230ba21082001c06f00060832155c2ad0556034a65dc5ed092632ea35ec59d0bc20a7435e45bd88ea16f265fc0f31d7132f61ac832b85223e0a194c32b0652034a65dc4a709bd2dce1848b72996306dc260470981361c22656cc73056532ae042808b084d32a6043808b0921328608e82e6993f169c28a4c8d80f204ea645c08701120c1a644c5c90319321e6dc8fb51aed317e0458c5e98fb06cc1814c7b9e62123a5f4c14d17d131e625d848e98e70a2c148855c98df03347504c6b83563a3262fc36b0055316e1bb83fa98b30b8c09582ea988f0a6410c4c4382921232620c00117ea1c7a61dc5a7057a16625facbf5175e37346b74c31817a02ec19d42bd857a30c261bc0650192031a5ffc04d1ca52fd65ff8bf498630afc0154c138876116a5fbcb8508e22fda608c29b04312ffe113821b176d2ff60538c9297f3165c1714bf59b2a37345e44bf184fa38ba5f7c49b0fb5040608081030b311f460e387d097db127479e4beb892e122a34ec2f105c5031e03180c706760b820e0c1c101a6026c34e4be988ce12325f3d0050d910c7e11b8f68863b0c7418f4b4583fa2d125efc14f0921276e1c189da97a30c3419a81470605276e1c089da979f1144776444d88aa113406944e586f60f9a0dec4e503792f36176835a9797053c1814bc7829e29325e2c49f0ad617a2361c6c30d7619f43648341172e15fa5e1c5eb0d7a2ee425a4bc181460242559c1fd15652d2e0fd8b4a977f3eb42684ab3956623625dec2f10b752eee33a82308cbb197436146d18da2160a5dcc5eb0a6a112435e4bb1888212d2229c44b08a52e9e3e084f696c70c345b146798c0619e25d0cf8901ea034415a4b9b8b46178a5cbc56b062e14d25cac2a5054622325c9c2a5054622425c8c2a30afd1b3e35a86ce971b0a9c4314865854e2192480c2a51201062e026818a97170bc42df4b87854a15fa5c1c0bf09752dc673a85ae8cdf2dc433782c484970a8c1254b81810a022c05b80c51f392dfe161830096fb11042218a6496f7021c044830485870b04161802a96ef021c042818a96eb0a147174b7386420d6a5b8c6df0b5d2dbe2138b6d81d211825b5c5550b312d9e2f783210bc92ba618d8ae896cb07dc1624b63829e2d7e15d833106052d7615d833106012d662948b5583fa38e25a9c5eb13f529962f58a648e471c8c2d84b4f8c7219a4163486783fa07ec4334b4d83fa07ec4354b4b83fa21925a4c59506012d1e75d85ae871701441c5416b811e05aa45ec1f711792d167d782ca96370aec196830095ff166c15d8af58b421662574c2ed09a5180630085aa94f70a7c53d485f83fa07ec42f45d58baa10a256fc05307192af62c285870a212ace0fd886c9563054c19a848d0b1e1792556c3171d112a4e7d682ca94fb12242cc4a5f861a053c52f4a7b836a0d12532c59d0bc1100e24b830d08050de61bb837894bf123452ac5890bad293618482bb06360c0a525c0e9015519b62338155091911be33686a708dd27ee19885a50bc927d615d8899865e0c02405c30103560562400ce7d08d91ffe2cf851688c7) (ReplayFast.packedGroup 6 0x6e008801b00c204fa07ec0fd0c89347e6d18299080d20de4948837021a267209fc111027d03f631580fc9a2f39c42064d0781ae3e82669c65d11152e262ca8dd88013347c6838d1719a600245c44e2198220baa501ce1f12d1212642486eb1405208e4af8823036e24da70fca190dd6215a0aec15d092106ee0c881ba9c0f03cc7034bb383662eca603c431180d0f161f883c4801f0c2c0074cfd81be33f2384c3110e11369e2168ff29ab703d46f045bf85e216fa673c0f51e3d0fb624983ec80e3035c03840c18182356a617c02f185d1ebe21b87ae8fbf0bb43ef41a980fa339a0afc1a902bd1b1636285488d33037c34c461784f6185a5e7c499179d2ac62588ab094bf125c52f43a99cc60ea42124487890e369a70dc04f1cfd06ee06c81ba880f163c2034e198706001a250c1b70941385e14f858296cf368428d87c11b5d18362cb858f16ce1214306432b8bde0caa70ac53d1f7936f61888dbc9c1f0bbc5dc4e098ad22aaa703c43d034937f63e084ee9be7129c5324ded870e0e340268e5c9bcb07f434f4de1887a11822f4c4b11bc2123c24581ab0b1e17a26f0c5d10b8e31e26efc5610ab6377614b85789bb701441c64a9383f62a4c2684dd985ca0b9c14c8ce486570cac2f24dd786420cac5b346d1836e1b4269dc5ef061234ea6eac1fd1929374e295852913fd22961ec845886b3064c765432b8bde0d6c1ac832b0bc505760ab815d035a122a12ec25d113622926e7c08d0486321a44fc3751cc9226e44d825d06fa227a12ec25d1135039607280ae9b9b0fd46dc8e770a7616540268f149b8b17d47e44dbd85da3e6a1d0c43108e20e826ddc2271e71292e21b83fa830f033c7c54049831201240c3434d8092292a103c34d040d111e25484469b7315947fd4db7805208f414b81449b6b13ac6cd4db385fa077a6d8c567046e0c2c13a45bf88ee16842df4753823e0aec3a94daf870613ba6d6c5c7085136ae2e285d306b136a6184835a9b4f06b45d84da38b1e165c17244d9982215720e7c5f50622073a124c4d9049136861c1846a9b3f06cc25d4d9d8ace08dc2b04d9b87ea3c8a054c0e901512ff62b48bfc991316542c682e2834b0a740d2478d81fe1e32174c16905d1096e2e38c88840f096c1034d998af2110c2b04d9581ce095c7bf4d6f881602ba6b6c3ef0d0b15947a3420f841e00cc3424ce583da08621e7c1e319c90ebe1e7850b1ed60eba5b5c56704ed1a2607a86888bb7176c5b54c798bc216342ad4c438442031a344c2911d7118c61e38c2a80df037c037439f8c621a241cf4c0788e20e7a342ce9b00e518b6342862d02312ed603080ed01a52ece21e85df099212ea5d6c36d1ee50bd617a83131cf12316189809b031920ee4628c068dcb272c41d810d12710c5618a85d6888f125c62143b1809a0ec2206c05102210ec61b5840c8457111c1d84225809a1b9210fc21f1b12369410e8be2843f08ac112821f175d08ae6b7822b176d07160e284dc97570edc6af44b9897231e40694229820e055a111cbb3045235b41118bb3045235b45d6487190e2217c4494229976608a4115821f1769088e1118baa977b16845de4d9385e20b821aac3fd06a9364602380789b1f0e3401482048e6b005c014838c8e5b1cb439a4d8d89363c0a63cc0c50182022c0438c789a0711a457f4c8b8612322a64dc5671e35323e2b48e3e878314641dc83c08e6b363439a4c27856e3ec2601cc03191d059e6138d0302ce326a6c6c5a10a320bc42dd85191ce60314061808b011217146c5cf1d0abd35b6112822d045635b2614c2bb191530860b38c289817308460541bb82ca06ea6bec089010e1fce18483048e6b1cd43f94d2d8b46138c6964ceb856e09b21e2c02708ca0f14675848a9a470c2c12b828f060e06ac069465d8a62348a1f6c3ed094a122a055c2370616015c13a80e7015513d6129865d09e9189e7638626822b38dc08a4d7b824e0b926bbc0df15ed083e0ee821d041d243e43b895f03f2235245ec0531e160e32433c867117a243a6bac59b0a9135ce70484f699e7102c0748cf29ad70774106c27d041902c60cb80b0881b10341c74d6781ce06326aec1d309c1356e2e68589018a32a425a4cbd8b4e0baa5dcc32117721f9c29a83090bde32f45b94d4d89c635262b6855c9a770c841ac4d39868215ac7db42d98b320b6428b4d358ad615f2696c56d0a21348e0fd8e389a3b15b42674d198ad6133a195c449065534362b68a649a130fd426a4c7d889211047a34bd3835a31f25d9cd0917a62eca684cd09044208746c04d099aea089c6cd42e9867e09fc1744c9d83c63d4a317c06f044e18ba648ca651dd214d253ec49309360562464c8e5119207ec42e4a2f94fa0c1a007c567046e0c141808595020e003c2b048c599222314517410381fe040c2464c9981120a5c65f4c9182d228ba60bc16902c6305a5fcc58f17f100162198004985f035c0394c2b88720eba60fcc1f02ce058c6174c1f983e05a46864c0b9922302a602cc2b180932466528165193130ae6488165193928be6158163183523160b38d08917f22fc51788c10a362312689c8c110f607f44354d0183ee07e44b348bf8a6e14a429088be945f14b42928a2e80df00cc0374cfd845a01d267dc1e71ea533e67c9823c99ef06ac17e8f3699eb3e4c73c462f8c5e))) (q (ReplayFast.packedGroup 6 0x125476042f79b5e0b1e3e08da0834f1ac46584037806e018c0d383310a69069e4f781a7039e26ec44e82a70811069e0d3847b13dd069e0e789bb006e069c47b82a5068627a45328535093e0c5c1a086610cf5069e03187fb034e27b201bc063058e27bc1988036858f15b44f6856b0a420bda01bc56d13da00dc0d3c525113900de16385750ad60d0c4f481cf1376018c28e80bb034e06b401b823709ca23dc15a8bd1054a2ae40db8840806f018c182830d006e21040db82308a3b0d0c5e144e58576018a163c56d0ad60b1c3f382f713dd0d0e2d285ed00c613741a184ab1e41137619985750bc508c61188679170d0d0e1a185bd13dd13061988062868717b41a1847b8a5227aa1a1c001039e26ec3d380630b561b7c33e82f70ad617842f181b3062e034c1a0829f054a23dc2b382371cde1d7c2af809f09d2330217bc1cf13762da4153889c839f000403185ef06120c846be81cf0686129c25684ab05ee27bc2d285e30ad615b42ba89ed01a614845b481d70c450d0e1a182f713de27a40e7849f16e10d0e0e78063095e0bb400083211afa2fec69d8b730b223e0c11c8e5485ef000403183211afa383a163c7e713de14844f641cf80c617bc4fd40639312018c4b7897f039e2604111c4a71f3d07562b68fc6839f26240e782c7130e07544c4806312de17bc2f3849f04450b1e4c487e70a6a127c2b5856d130a12fc35986030afa149443f422396e2261a0eac56b0ada308c4c241cf80c625bc193898880770c9c01d406380c6246a033c4a70bda1372032c383163d018e4be8067130e019433382c5058e0434414806303ee21fa031c97f092e26242f5859b00c60e4446d406580ca260433a86af0f0a01944c0898900ce261c2f5859b12fe1f9c18b8343068206dc152882900c6236c24b839080cb019c032898680cf25f44bf86eb0b5e20a436a86a108d60dec4c1838316b225ec46d80a70c990196000897f0926262425387710b3a37cc23a84da80c70c3418988da806f23dc185897e8037138c2b6855d0b8a3f1a008c4e30ace158c29187fe8003000400882ef006e006c00040618bea07541ad400180ce1eb4030806700220754000806505ee378c0e7831b0edd0186033801100c6018423c80010b5e1b1c36a86a108da042c09d81c90df5032e25f857d093e15ac3e240c98436294205cc5670ab9019e033803780221c3401b4067898201961768010803711d400d401d861a1eca008c47b00ce018417886e10196007400887330e561cbc2a084e50a3900763708473006e3cbc38b8011803a004423d820301960bc406480b900ca018415b85410445032e23d80cb05e21dac38f87f10e5614dc15386008e3f1dac38f82a70e3e11ec06582f10ed61cdc3b083410cea1aec268473780ca018406480b9056e007400882030e3e088c28c876b0196180238fccdb0e6d032e0328063062e32f415d87170ed60a9c03285a700ce018c18b8cbd0b2a145c2b580cb0a3211ec178871f16d21d8238fc06500c60c5c65e801d00221b8410180c901720adc15d8cdb006e11cc3c081fb1afd1b86000871f0dc21e1c0fd87a88f0f11ec37082f10f5a000438f87870f3e1eac7a68e248f3f019c03284e3193d1e1e28c847b0dc20bc42d687ac8eeb0c4c053856904ed1b662f68b9a88f711ec36c80371e5e1dd236cc6d9098311cc00d447b8ed6018c030879f021604e40da847b00ca018c1708317148111ee23d86d90f3e1e1c08584730981006e031806100351e7e23d86d90f3e2c2a00dc01b02811e7e3a484730f0f00dc79787868db31b6417b810b08f61eb43a486c68db3018c03282e1062e06d43b5847b14821eb200dc1cb003511ee0328063080e1f9457f8c370db211dc0318065080e1f9457f8c37017216f423d849f14ca3b940328061002200741018c408ed71e7c797876a99b7019c03287bb89c615b43dd4c399b72164c3de4c238a4230562d78f4f0db5301e28d84ee831708ec183405180a2062a601c2bb0f910bfe2cc82ff19f12fee184832116f6375a5a3cbfb168e389a5cbc55b0ac20a5c67c490f83d6134a433cb97068118b66bc85b91afd143623782c6877f14cc1df416790ce243a0b1cc0302ce05a40b18c148797099458743af8a1a143c1d78e6307962ef42e2855a87970f2c1d7862d04ca382a450cc6d02d2355a316c13705e20ebc13283cb1c610996316852904c918b613182650a5a22821cfc241187104661cf8118833f067c238862d180d229e03e808318451106241844118b52256453852d14091ab61b1805f08663aca345c5990ce7119c232802a8a0321ac1528894873f10cc1cf44f39e4e034471b44db8bda0e5426e8e0709b50efe339868b0d5a13cc1df821d0a0133566ce84430ebd3346025820297ef027c6d8419b97ee30020ccc56709d608d42ae4191832206640c9819d1a15064666881910336336a668ccd519a139c60398c2f006229a2737c30b046e1b8a128c08904a108a60d582fb0451399e05d80cf08c139663c287bc9cab0c84184830099bf065c0cf8cde9ca72acc721c87d03f207ec46c4915922a146c4884e3f83063f740af4e3b80a63bc271bc0f508c13136040807d1899002e212800b083d38be2d284a7072938b644f85169c5315b47a34ce387aa338a712c5270b55376622183fa827f08640f5828d04d9) (q (ReplayFast.packedGroup 6 0x1614380048cb32dec32c42518b1e0942406ce231c560edc60042298b2e08a46644055814601522a8c46108410cd636f867d0db6180c1528d39170d0cce19a83330aa109862e285c904dd02b613080ac900b3b84678449182a61244247859717a512460a984908c9f301460b8c211a0908a6253822907290f061e0864f17e51ffe5ee83b91bf51fd61158f110bc1075e15581d7061e0d722fbc04b009e063226dc5f7031907160e284ab09b506960d282ea8fe302f4068845e89b307ac26c47eb817e033c0ec47e58dc204ea256c5a5067212b42f247df9b4633920f9c1f30abd1f562c9848a8fa72d2c43a47d181762e0a3e2c05304e91f0624585cd0b311ee6424894c866f0cdc06947b3865a0cbc06947b1897606b4248453b892a14ec24580990ce51eb61378cd104e51eae0d980d2803b14a400e47a99f3e112426747a585760c6c3d28a4c80770bb401d476183a606920e2c4730bda071422787608f4f0c6c6d4479f857e328226dc5ed09b51e6610a8c9e8f030a943e9476b864e1daa00ec01d0a6e221a00ec7810a6e230c198801d116d1e5608e802a8f0f0c940694785821a1b5a3c0c7810a6e22b23c0c5a90a6e21e437588048ee30c2c3ca44e1893213823b7c3f90ab515c62b7857101a510fe2b78fd9087e3d1a0e2c4ad03891dae2d282ed06551d866ae80d289b7136c2f0475f828e0aaa39bcc691c0a0ffc6f8473383ea1c7a397c52d1b01069e1fa81a68e570af4173471f9eca29ec3ba408d8626023238bcef704dd09462c985971c5902be07380ae80030004128468b80021a2a339c0010ce51c360008bfa89b7000426d46fd8002386a37dc00117711b860008e068657000419541bd800206f2363c0011d5d1ace0008bac8d13000434441a580020692357c0011a4519e60008c3a8973000425c466d80023242335c001193119660008b7e85570004155432980020ca2321c001197d05fe000817e8bef00043e845f18002317a18ec00106391136000844c857b000415e41c180020702229c00108a50b0e00082c28ac7000474a455180021ee228dc0011ea913d60008ee689bb000472f448580023bca069c00101a5113e000844e80570004015446f836e35c2231c30b046e2d721a1c4a70f790bfe55a847a85f33cdc24742f78ad21fd2164c311093a304a118c0cd01760acc3ef41cf8aca35220d3c5651c5102362b480a704e9019660386c10d4e11aa031c30f06c10136271856d0ac500de11b8b491b39003e01b808d13e6279c11889f100c627e403283f5009a127c1648847001e165c2428303061225140d389bc801f00dc4f3808d13e627e4032804d00c608c44f883f50592003c47c8847093e073c17b84e313fa146c4a2810d16890bde666859b07ea3c8c6dc823905fe11242cf857885930c343cc8bde839f00dc4f989e713e2018c4ff8dd308c618144a281b5021604347f78846809b00dc2b289f107ea12543d880630cda1ef4684848f0b26211c0a98f231b72367411d823905f223e40e78601182626f40db82a501ca39dc026853a81cb000465f8ce71571023601b89f10926279c03189f901ca15940e7859b0be237147048e3d137a23e44238945054a04340fe82c90cd611bc32c837b04a6023432641cf806e27c403189ff1ba6330c3028945021604340fe88470c8623e2072c03713f227c41a189e70462018c4ee8387070628fc17b85f101ca0c340a781cf17960c142a8859717bd039601b89dd13e2124c031800f108e23e40478a7701ca0e5c23a8ce085ef00dc6e982f6880731cc7664343800200dc4f884930f62018c4fc834307ea15943de848f0b2611940a98f23047211346f68e76868700dc4f389f100c627741c184dd0be20d0c20183090616211c4de88f9128a0a9404781fd09e9137601b89dd13fe374c70c434b89be0bf4666423189ba06cc1a582310b3600dc4f8806300ca12541fa856509be0bf424884bb18f6163c2248dcc89bf15941fa8d9b0abe138c77544dd8696018c01b89f100ca13563de8d090b261ac2032c03713f2279c4ee8459070e01921a5c5bd04610d0e01b89e700c627c42f88403108e124c2cd87db0686159c4ee89f9070e23e41c1808f14ee03941cb84de846300dc4ff823113e625141a5849f13ce00dc4f880630e92042c08688470fd63fba1a5c03713ce00dc4a2823113fe27c403187490216043442384031fde0d2c2fb44c1889212ea118c03713fe25144f3803713e2018c3a4810b021a211c0e58fee839f0c347f540378cf200dc253849f09aa073c03186b3098214d4007856d046226e449d883f13c2277c47a89e31962146c0fe8c950d5d08c626a84c10a6a15b42b5867900c61acc0078037096212bc253859d0bd613740e782308a431b245c34231846219842908844846324ac49f8941103623344a181b70a3608c20d3c10d034d1ace01b8b6300c51ac624a83f51b3633dc247467989aa2d4c03145218002018c37e881b10861484069869f16ce20340fa8bf7107919860868fa48a43206c42185210d3d188e4f289db13ed135626a8479006e188c271856d1b7211645984623840e14fc59d4601800219cc3ea802a8bcf124c25385930b1a122c2a9847a89ab00dc2f684a713f6018a201c4d514be15442014521903607f4421451d80023c02272c56d0ff511ee2538f708687) (ReplayFast.packedGroup 6 0xea673183a9084d20ae007852b8dda14ac6fe481f940e0e0c50e481d8c463872407c7bd1b72366c66687d1035a00023f9c4af01a51f562b287bd07ea1aba054c3f51cee19344a1801701511ee61f781f28b47168c49542b5856a392c6b34795846a0e9215ec5a7057a316417282150f291e0625183528e370e041bf89be8047004c011838d19550fb624c8ca907da034a269c31b09a5126e24d81cb1dd91ba6023838c8da30e346ed8bc08d63127405186e8870b12740518384813b159472e855b1e46027400046af8d62156a1f9c3f3005513567638c2e8983135418685e10b26130226ac565093a0c3426a8a550bc117665f1862718d913560a785d8874b125c5f484d487470e941d1465983ca3d4a2f4c10f178117861fa8bde898312741fa8db91a12124426045ab893a0fd40a4848e8a6300a438d44a584020b1a08ac1150b550d2e301833387ea12542b28e770c9a32ac074857d0ad630e42f4855f095e261a161c565061608dc6d880a5013e180404282c30cb22264199857507de157a19bc1f50e110cd664a892103fa238201bc3f51b3a00dc2c9834a863b247c5aa88de81570b1c055831d003a0cd425286770b561b6c30185310dd60cdc5074531906612ac7198812894b00744af88230fe50cd600e88390a6224da18ec0ab0bc2007433b86af0b5612942f685a5063a268c255833512150c7600e80ab113a0c72357c85710a2227441945e181560b1c49b801d058e02ac41c853193b6272218ec31d124912ae15d8708894b28644ed896882b317b40ac4337836e1fca0acc4ad0b4a15d42f08fd709560cda055c0ab0da2007416387b9094a0aec198877d02b214c44968949119e06dc3c044a58da2207a055c6d1003a207c15d80ab02b21294298cb550f8e043447d44a58a6221ca0acc80f103902ae6d880ab0f921df402b86af002a06ac0ac8a7d19aa12941fb87d4903f0074415891d0f8e04344c547098efa2ab402b46d18da200745aa865d0e1223fc19882bb000e0e0c3be88628da31c2447f801d058e001c1c1892f103e007446886d112a222744a748d1853e0a9402b88d091ff00744f088fe8e131c2432e801d000e0e0c440467989c619e24f0c65d003a001c1c188b08e1300740038383123d14c62988709119d24ae7218e38901f2d5440745a3956638e200dc5a30035073e27181ce8c0313a449544db96ee136a29dc0b70a7513560438600802300447a3434b86961352357c0e70d5d0b1e00e82c693bf159c64d8c7d05550b1e163875f899e15ac60a470983f238e236cc56d0db10c7641989db13310b1e18e89df19a60c7c163431d93be0b1c4d98e1f0ace015c6d88709010a02843af831d19aa165428e814b0f91277e4b4887d0a62253447fce1912a91fce66585b08ee30bb43d3475f846e00dc3f9877108861d7a163c9df058e00745aa88fe91b3043467f42c7803a21f44aa88d9129a0e0c1638fb293bf25a4461891303ee19bc4b449058a5214dc43448ff91fe386448249dd95b22b9410e8a66810f021c045848e921f0c447f548f59cd600023d1c5a506160cc44878b5c83df03440f7464f8b262e222facf69149a07ac2fa416382c630245a18b750c9d17d63d182e083af17d419384cf0f5212b40eb857486570c9c2d2832a86bf23d41af49db821a18124decf3f0271033e1fa8db9092a36746ef8449019e0be2313c6271a0d25fe0d680d28a970fd46dc8ddf0a96002e21e800a8c1715c4305450192fe140200dc4e3039e006a4ddc0b70186309a00dc4e300361662220c089010a02dc0618cea8037006c220804c93730ce419b497f854e25fa4c4ccd90456157a4c3c23901a5261629689108aeb15d42b980d2930722bc2968a16815b012c056497f854623c24bec8890a5a26c22ecc3f5092a333424785930bb236e24bdcedd176925be1518b68928b114452546cf897e1b3c2c0493b889a3972311c93b0c45071623981c4908b15742af84e907f5056e0ad81ab035a17921a7c36d069d1dbe22182f88c17182c044851d0ede00aa358c4491bbd0d0e25385e706861ac442247eb814a00aa0f4c4eb03d11e6e3f5879a83d314740f480890c151236339848c928313a46db892a8a9702f405f857883d314742aa854b018607a21d1c3710746377a49dc93b1282285a4a1c5651e4608f42ad494186fa0e04502493b86fe0e0450043ab87563f6c73680d103e507a6274860b03d215e2495c3f31e451546042808b016e03142a8491b9dba38da129c08f04a505966058b43076e307c534891b02ca325a48dcca3076e329247cc027071923de6cc855c91eb03c4656423d852e08f2331c60b1c8e366427481e88c1715742af808b0a39000e06f827d0552198c305864b00050f061e08b4691d703d479a47ff8ffe382a46dcdfb1a1e2f72466cf0f1f022992465c0f308bd229e1c08ba70dd91e5e5d48797174922761988e2e9137169423d487f85760f1415e41bd9ede06f433c40678926019a42fc089010a09d2420c1f510811f8e18980a70fc5212615188ea908f0f642a448458b1e0e522f8c6330be22ff2421c85f10e207e446548419c2e1dd2114c591045100de1858036878b12541e244ad8bda12b241fc07f114d20f602c8e928d5f02143574829806636ea40dc3fd113518be14f8dce841f087410740ab8ace02aa143c0df0c5d))))) (q (q (q (ReplayFast.packedGroup 6 0x23142ca4177894e124c21b843d05fd040e0e58cbb113610f40e5806708ea111c44d8177039632ec1a1834d0926129c111810300ce17b42398f5f1a2e0d4c67780f501560be42ab853f040e188c2a6826d16460c52223c89b02ee072c65d8343069a124c11180671f5617b455886891cde11d42ca438b844616520bbc38b0b1e16142ce8cc902ee088c2f68493072216521c5c1cb00ce32ec0978493094e3eac1ca847b0d3a122c664844702ee113c2268e6d07f215346c687db040e14fc1c5800f0d5f299c355cb29076e2c8a34ec1cb197611ec25385ed0bca088c7d585890d5605dc0d581751fd61a242a786e30d391aae2c4847b094e124c111848f0a9a3634189869d8b7a16520e5ce2f1136129c2f689fb095a3eac24981cb0ede1d8206bc0d71eee39c2338cbab1ac9192e017803518e9189e6b28d5f076e2ea2286c10d0a19185e72988c3122607dc4b4454b843e2b2a07dc0fb02ce06dc2a543018bae162c18045f98ae21fea2fac4891c69106e20d8cb08bd300742d8436f81be3db4019836e8ba3254450785d10bd222ac4e38a130be314b415386c309a117a65088951141e197445545d180c2265a2d1c1fb0d3d165620485d10b2a38e427744098a9610242e8859509de1f4c2d786db0c061b5435082a5054e168c4308da11719168e003837b0b460ccc42e45d19086102627784090b2b0074277453b930a21aa280c8df10a913be15882010a02087c56443bd85e20ef21cac4a708f60a741ca44d3994e32bc1138b60890b32e47ba8c6d1b863744450861689030074460447f8f6212ca20ec0e11dc50e2607c8388837710741c340fd81fa06ea1f9c2470c4d0f8e54a85d686bf029c32683e307ea15a46dc81990abe164c2ca85870b1a08cc666835f0d662daa1f1c14d08ce33321e5c5a10d39023627884ef03ea02321c2cbbf05890dde2b3831304ee09c40508794836306c4798437584020ac46c0435f893a2ff4242848a820f041c57a431f863e286c4b588591f490c7e4da8a29029e0c3418f434f829e300a18fc9b516be28ca18dc56908a60e142f843199e3615c216bc54907950ace21d87aa851724d415288d484b735a46b083b9174508c65bc82dd176d082e14588d683a31abc245406183a20074030831f0f4e1504100820b05da3622105c06106123da411d82bb12560c6c373830906be074418f8201058e1e9c030854104163b042f785651ed208ec15d8c8b149a0c6c08282310b1e163416b87d50bea096c2f483f2846301841848f6904760aec4958ae88417074400e83091ed208ec15d8061125608e4645831f149a0c6c2e18b1915ca1aac14282310ce2192c80e820b13ba25ec57e4231803a0c6c58c833d0631087e2408d1283a33da411c82bb19160c7c18d82ed04620acc12d821f0f9a0d5c2fa81d107ee034a10fcf6904720c7c15d8c8b1dba08c45da83090476018449582ed0ed61e9c10f81f5119e25b210fc8c70a82087a159c2ed063614ea12dc31b06123da411d82bb00c224ac1768c8917f2322c3b5835f063e1abc6ef848b1dba1f342fa406186be3da411c82bb19160c7c526831b06121e9c2d384e308fe0bb43a984d30f4a01841728dbd02961f340e485c50b8636541598edd176a03d42cc825b08d20d3c09186d306ee0dd421383e3058e2072240c8691a022d3446b447f89c6169c7b482390576322c526815309020fdc24480d30b32170c23f44819ed208e418f831b05da120429dc5c51b5611fc15944819a3a1e9c18d82ed0576322c7b4823b090229340a98bc70bf20c7c7a3857103a208041ab86890a7602ac48b88c71a022b32240ca4d02a6169c15d84e3191616642e585c31e8e15c423fc1d10ee10d7e52682bb0e2211f423f848106be169c27187c086bf0c7c18485c7063617447b4823b057624ac176877119120d7a388c5c7063636f418d82ed0be91aae355871090d3230468089108f4f16842f982ef0f4e3a0a334c5431b2d14866ea85208caf14dc4b7424b83f6092c32b866916c9210e4348893054623ba105c27d041517862e28dac8a97210c438893703ee23ba248c9e1076a0eec5cf40cf892a1594067854a813b0c3424b856507ea178468484910b12164c720809c93d3398c6158e91083d095612a820093cf141c7c049e581de038c21042fb85f619423fac3750fe9278e119827490930a9c42449e19ab20ee45ce49db81a23b6247cc01511f126fe1bc83fa9317016402f8bd8930f10d42198dfe8cdb356c3364579887a15e24a4c5c71f21188622486208e631cc4762827290d30a9c15288689287311c6088534925707ac623830091ff0074515413d827a04e247dc43d1bbd23462cd85eb191d0eb67878cd9075a0dcc24548cf91a2233a395c4830969057624a83f502b90cae188832a808b0114094872a90af215c4b4810d1431198e639866291c3159c1fc86af0749237e29688068a3f231c28f8a3290b3286c08688588beb17d42d387a491a326dc5e38a2a919f28743c2885a8c670434457428b9206043440a408d811a1dd41bd828b1e4e18ca44ec1fb114d03de04f80f691330c3c19547d38fa62d2c0fc88d28fbf141439343ef8b42166c3ef82e0801702fc1f7800b03e521ce2e285d306c1218e1c0882a8f4f0aec18d8d7b0f4d17a618881c90bd1207622c838708f220723bec2bb0ef9) (q (ReplayFast.packedGroup 6 0x9d2083c3130002125c03d808300fa02042448c4f046a19cc08784da81730c4c00081490ace1cc403d8107002e02e42c985970912156c18c84d9079502e603d8001092e041c00c856702920c4c0878175030e02e42ad823307ee136a0c3c567062601f404084e30dde061c13a82731312313462a88a309fe30fa0c3c4e30dde166c24b83910626020c03e82330ab2136c2458c85088a31dc27d8c830b6a319a0bac567010601f4040831902ea313c2aa81d082eb159c1fb85571c8e09ca083c567029a052418981e9020e00ac2488235033231cc18c88f6820f159c0a681e9029200a430588e080af167c37e40018626166c02b85eb096200043bd405780ae1f82000c0011805015e00080a7092e015c189859b00fe020c0408d3d1a4e097c12b85571fd634ac6a2857b1a6216d46a140578f5e061c63d400189ce17142f58057020e05240a6809b014207a42ad8561046a00041d2417183d2367202bc05709ce17ac0b880a10b36041c24483a50b42079a083c4e70bd61f8202bc4e70bd6171403d810701360284053834f028e052c11b80570bf212140f48662820f01ec27385eb02e217140b781750142029c13081070bd61ebc2e282f907f20dac0af83e10b6a04f2130c4e70f5e05bc0ba809b01421fe422b802709d20fe41b88e8d02be09842ab847f0082150c1e0800e88ff1d342d98c8c84c33afc130445780f6139c2f581710b8a02840538107820e098422b83a513b60fea22bc09b014e11fc0cc814907ee0c64723410782de05ec05083130b3608d42ac802b08ae041a273c17b0b360e42263c24d0bad12fe23a8e8286432abc3b1430583ee09220b6c07b02da0c143c483090ed605b43fe830580f60bcc3f086fb0ef505b60b683050f4e1e3a182c7fd02db05b43c485ef06120c8430684bf0e16053c5ef85dd060a155c2f144bf8ec601fc03e87cb021a2004557416d82da1674179870d0e9d05b625f816c89831424608416d82da1e9c37b416d80fe01f42608b4f02d913062ce810d05e61c343bb44bf8b3617bc18884b1849a3faa1bbc5a90b290d2e1bb8233013612c43f9433381a21ee2003cb59000e0ccc41389550b5e1b54350895d12523684260894c800f2d642948006815315f45e284be800f16c436d8603094e001c7198932800f16c400386db0c06129c054834b125a3864497434b8b621b6c3018e32815302747198918800f0d2c2d886dd0d6a1b6c3018333047e20840038cc306f607d405480aa894f00743af434b96b20752199c01d16aa330c0fc800706f60d2a054ce590b260ccc054434b803a07d40b080ab047e185c2d886db10ea0d2c437432386461e1a061c0890116030c0628d8a89233b5413b4485805211fe2b384eb046a15746ec856088f7016c554447383c63342236ce631e121082227c0bd1dad11360fd81f711f9104e2098458888f2f9c5c844378b4a0c2c5af833116ba27ec0d688f50bc510762838f0d14c90efe1138d84875b3afc34443a3a0122f721ccc2a70b050dd6100862d06e90e561fa847f0f790e4618983908717124431342518b1209421b7c22706dd0dfe0ca841c869b159c4f142ff8b1a0bfa1a1c0e91add0cae2738798813b027426042fb83560bea18ac56f1ad90bfe2c3864e85f313a41d141e989c607a2001c22100050ad60298d8e851715a42ca422985de22620eac96502ce072e231803a82cf25940e58935051623540b3896103aa258c43b85250d86131c4af41cb839624fc0ea8963044711dc74141cb8766059c0ea866912c5059e0e5828b03aa258c1588167040218b4145895f10ee0ac40b382010e5d072e0ea896305de07544b185f30b3e16ec70a895f02ce14640e5893e83ab16a42ca80610075072e45385d0833717242e382b482cb0a8c15288968207276c75f80f51e4e158c58d403b9352040c4d68923007616fc29e88850b4626aa081c19b12ea059400e810b020617440e5898f1c3226a20e5c9a90cee248c5aa8e390e66238a081c1031245066e491877f0ba20bb40b2810d10620cac4d74165803a18142e840fd996e16e4667403b935203f44d689810a5e16c436a803b13520594491403b9352248c0cd80fd135a2604297803b020705dc418403b8206042c01d897516aa16c447186df0cfa1c7c0fa85ac807700ec4d7416582ca4012081c1650e4503f60e5859b020603f4179858f0b22163472785c0839726a44918975135e17c4442419b930226a44c7837f1246221429981fb09ee1b04353846b0ba105de08685d082cb07ec44241039d0203f64cf82f308ee26042e880fd020626ac3528399110a26a41c083be82071744236810b020503f649189810ba203f4442410382060c9c4d74103933e3a0c23b8981110a0bcc2e8892301fa26ac1cc85f31b7a20c40868cb5119a26ba07ecfbd1352146444e406780ce129c2f681d480cf03f40e5847500cd03f60e58cbb00ce129c23980fd19de16ac1a140fd8b4a072c65d8fab02ee0e5406980e901de113425385ed0bca179c111822911361a24249806708e60eb408184bd13f60be42ab838b047e1b8c13685cf0b32122400782070a7e0e1c36580fd025612146e181e11b4903f6406816519be0bfc5c78b5703362e1407e8ba885ff192c338869714d2314c624864918c1088e717889b1f56040c0e58cbb092605dc111829d01a6) (ReplayFast.packedGroup 6 0x3844094876706aa33b204ec1331c21023e3158e1102520e2467640838872382a040c63310f501fe2d08b8a80fb253c4548995141207ec296807d1c72282a03eca090f4e27142f88a0c80f710ec4bf40578d920e62004c94b104a023c46b40018002002436a85e880130024041809d00ae1ed43bb80370f86015e041809d0dbe19f4333863700fe01f4040805703ea01ec05187590ef62abc165823706161c140858b1b014e3f047b28e491895028e0fa803716b61d3a03dc07f0c6e01f43db8755155e1dcc1a786fe80af000402b80ab0f6e0d3c3b9405780f6015c255877a80f7015c19e83f5006e1d3c03d80a70eea0c4c5fe834d1e4d027632a805700fa028c04e87411f7e1c8204ec0a30caa015c03e8081013a186c7df8714813b1cfc39c807f0e8618dc03e8aaf0e76027437940a38caa015c03e80810171020e32a805700fa020404180a30173093c3a340a387fa02e40fa80a28173000405587d9069e1e0a051cb5b0eb9020e3468083000200743ab87cf16aa1ddc23187408107020c03e87f680f718dc03f807d155e1bda02bc05700f601843a780010cba1c6203dc0610f05015e3a880570e7a01f404080090daa195432040578eda118c3d040098bd2000600480a302da002400086390d461d4438087908013015c00487130002015c004807b0e8a3d8431e867b08dd00260008057001201f4040824f0cb618f47b0810f028e041c05c414780ae00240fb80b8821f16f43944107854a01f40408248817316f40b3400180ae000403e80810de61bd405c83050de102e6000816d0df2015c37982a10de1015e03d80090172015c3bd80e38bd610da051c00102da01fc03e86f901461d4205cc7e100af015c3b48057001200040b680670dea1d440ea8f61036e18f433d87ef0171015e071816d0f42041c02b87ed1ec218e43e786a30e01015e3c7830b00ae0022071c0670396041c0b680e30eda1ddc7b0810d1001038e12680090bd6166c18580e2820f00242cd80010e1e1bdc2f5830b049a038e5558b5f08fa27ea05ccf610c7e1ae43f3849f1961028e557879080f716f40044057892609343ed40098fba05b43ce80010e1601f404080570e96093c32d863d1ec200243f440578fba020c03e80570c761a6c3c4803708021efa02bc0010e1601fc03e83210f95002603387fc800300043ee80010f1200045b187fc800305b42de807b0012166c2d082bb0146041c0008379028d0006051800900ae0bf412680b900020c342cd808300fa038c6338c71021e30cc0b985d70b6e31fa087c08300fa043a071c0a30012015c17e824d01c608e405c8001061a166c041817b02de175c0cd82f11bd6354c19f8dca80af01fc0418057020e166c00482bb0b420de403d80a3028f156468141078012000403f808300fa00540a582f11a5e306c0138d3081c7002403d80e305e2041a087c33f05623172083c07f010601f46978c67028e1e32071c00901460aec2d0807b0b360de42ac8aff020211a2051c009000201ec17882bb0b42166c041807d010236fc625837901c6028c5258dc081c702040418dbf00fa312c0138dc080f700242cd85a105e201ea05cc0090b361684178879300f70aec186807b00fe020c03e8497198a053c197832d1a5e306c18383f70a3608ec2ac80490d15015e1788d2e801300243c74027881629aa004c02716fa015c05c87e714ca1af42ab833900f6034c03f80810352348428d80e301ce0b4416780088173015c013800100fe020405c82f11a4102e65be859d0b36155c29a81b30e5633d202bc0270b3a00042cd80570aae299429a8db319e9015e01380b9090e16742cd807d01021f9c53281ab0302312c16685530b31009e2f580010b36009c02b8107000201fc04180811a4a0a54087824d03e5043e041807f0102349400081071cf207c42918d1b0ada34bc69f86ef0bd616742cd807f01061fd42dc8d3709fa3502083c001004e17ac2cd807f0106020429a81071a4a34cc291823d0a9e155468d81e502fa100c68a8d111a52086c19f871c820f000401380b98bd6166c02bc17902f6131a013c59d0b36020c03e8081189e20fc01387e70a6a077c2a78555172d009e2f5859d00fa020c0408c4f107e166c73c8cf503e236cc6408d0d18ce1fd41688c770562303c2388c5d10921c92000c59b010601f4040800100ae041c05c8027189e20fc08787e714ca31ac17d81090bb5009e01384430299009e05c810700ae00042cd818703520534013859d11a21f9c17d89be804f0c4c0d4818902be3f0475f802682bf020403e81a902be30346288e4502ea3132013ce8d004e03fc3298f6507f5062614886e2830f155c0a6417588e21f5a0a6c0b914ca043e02b87e08173015c000807f00fa020405c81ad036620fc60c85570a6a12ca05cc057020e00045d88e610b3620fc746865103be00942cc84b500fa020c0688449088a138c05c86ee820f08dc000807d01020bc462540b99e8208646224057869e015c00080b9029205342b4831300f6020c03e808107ea19341af8c93189e0a5c3358689046a0c6c13b85310da102e61fa883e80af0c4c2cd80570bd612c202bc49700020c4c02b8189107e01fc03e83f71196309202bc0b90fa202fc05e814d000201ec0838beb07f2159c24b83130b36136c08783a5092208d40cc8e4700ae))) (q (ReplayFast.packedGroup 6 0xd241a885850b1635ec58440478766052c06e815b01da03c407a80e707d20f9405d80f70b36080410f80cb149e2adc098812b008d03de2cd85850b9e172c11f80f9017e22fc1958fdf0f8a1a1a05fc5cd0b9e170c2e58a6715822a0c5878635026205a41f140bb81ea02fc05d859b055a03dc10f8ad282b705940b180dd029617342cd8589117e2af40ad8577088611242458a2a82b705940b780dd876617342e785c30b96007458780dd026e04d40ad41658b0e172c63982b68297161c2e58c7302ca3afc35f814b003a2cca0a5c5870b9631cc0b28ebf13b6034c5da86bf0766039c2e580f902ea33640fa82551a9a166c277823f01ce28d451b814b0c6905d62cd84ef1b6225f4599416582ca172c2c2859b02c622fc21f816f8b9e170c17680cb055a0aac19181c306b5059600e816385da2c3a0adc13102562b04533847b07c5052e2cd896d0f0a287209fc59b0a0103e62e685cb084a166c277823f166621e44c180f914c22cac53f83ff0a1a18d207cc59b1129037600e8b3881372afc5718b1715aa0374142809a81ef307415582008197166c100854a814f03c40ec40a18b3622fa04dc1dd043a3b2479940479536016c543401f813602843be82bb0f661f2466a814b0a39005e06d82470551001e00f8007002e129c05380470ba205b4456884b142a149c0654047814e03dc02340a7827e029c2f486d50cce011c07c8880814f129c2d480a6827f011c37580070bd21b5435d80470b52129c2ca846309a2200a023c5a9094e165400b81d5000e17a423186dd0d6a24642658818803f011c00785e90daa1a8409f86ed094e005c0b685d10bd21b7435a86db0c061b5400e8007003e131419881b7105904fe2f486dd0d6a005c00384a7027e03dc0ea8823098904fe2538017000e17440b684cb109503de0038749021a03dc4098463106503de00384a7107203662f486db0c0600747194047800e03640558201000e036405581f508c6330c02340d98766069c05140bd8582062a003c4a70b52001c053c4630b29001e00385e90db6180c00e80a7017a05bc4cc40bd803a0592053c007002e129c2d4803b0b2a00743f14007800e07d4053866f1239029e053800703ea007470c8047803a16b44924007814e005c25380070626159c42f80d9008e0a7c05e40d9803a263470c89a2817b17a436d8603003a160a003c5e90db6180c00e8007017a160a003c5e90daa1aec00e80071b5e237205ec8e5054a25da053c5e90db6180c36a8667003a26543bc891f058a160c0fa829f02ca011e189827106962daa00fc5a51f8a02a42e84017802e007c1898f9908c612b403380d902b1007e2538376802f019c00b80a712b1005e00b801d0bd21b542f68067003e15ac7eb83310669007e25386db0c0628ec05183810afe24040b6401780ce00742318017015607d40ba40178c52159c2568159017a027c49d84551cae0dac06a8499094e118c2f680670b4a056c2f486df0cfa1b54350801d047e12f42d480f7062e178c36c822b02fa13840e28547001e0e3456f8ddb003e005c0168047027e04ac0b1825b03221a5c61e8c4908462d5a0bec62903a6056207bc37b01ee06d40e6817c81ef0dec22a84e102fa0d0414f80f707ae1ba20bec46b02d905d62d6892082e724344eb8853054a1282021cc8700860e7c62b401f803e1ffa043c0870919011609b80448173287c05c831f12ae197445940b981720bc451087a3134102e64ab8a21143e241c0b989d116b20c7c15280b9143e14b4459417380c226820b7c8411c7105b60b7816d139905be0b789c911d222341588b9503f208041788d7882df272447489cb16b224ba0b6c46312e102d60ca827f06fe17f405a41679d36084a0b2c31d1331000600086ac82bf000441e414d8002187a0a3c0010c4902d600080b48237000430e41158002197a087c4490bbe367a083c16511e60a9c43640f983f60b1200dcd4d0b96006a075c5410446150a03ec07d01460e0429540b99baa148433a8866814f282437588508147023c05c80a70145036605e80bf0381029e05384631345029e06c80a70a52118c4b98e390cee1f1c0fa810b132a3864375898d0e3e20ba06cc0a700c2268c294888303f6045468e89a48147023c05180b9014e22e451285a3063e13944d340b9811e02e405185948173023c05380a3011e02e448688b9144a092c1178f69134d02e605c87d3198502e645b890b003a34644b740a7814624f44ad88750a6e029c4a3895b129e38644ac40a78172256c43a80d9104203ac2d7894f0b2a029c189870681d702e40ea85ed12b621d406c882108a2126a06cc933054e03640ea85ed1f521b7c33e8345036a2f3a06cc537019706dc33b8d70817321d44ad85370b621b7435a86db0c061d6c2d284cf019615ac0ea865703ae234a051c3bd001d02765c9886511d9023e513895d1176020e0fd838480ef01dc122824715cd01de5628243158d010e643862f048a35e200fce11003e01dc0758d5701da01046368129025e33b465c8f4b1ba231b411f82471f723b446c4401f8002010463680791dde010c6c48cb9013a384c0418e010862023c30a86451c2204a40998ced19be355c45080f908e2036400f86470372046c6e8823f067a09e4157408380f200640418e64813b01046368079008632e4705809d1aae) (q (ReplayFast.packedGroup 6 0x170c018807114ce2b640198b1900262bf42e7804709ae0d74560833f00f600d6594803500f101ee0b684b7078e2c8c007837d0e362702023c071167100c62e18585008e1794001803108b21fc41d9857900e202c2018c5c30b0a011c2f280030026173c2e5807b04ee1ebc018407b87fa170c2c280470bca000c2e685cf0b36172c03d80810602377404483b30a8202c60098a6715fa2b6458c8b3f1682037c113803304fe068421a814c8113011c00180130b36118429f80d501d2299c57e8ad916322cfc5418b4100b200cc13f81a1048e1ada040c07b0b86161402385e50b0e166c2e58ddf12821014040800f0a7e0eac35740818b0e170c2c280470bca01ec2e58ddf0f5e0ff40018013076601c45338afd15b22a0c11384d5007101ee1fe80470006004c2cd842b0872112c007853f0196299c57e8ad916322cfc01780db048e016413f81a10bf5011e2c385cb008e02240458560808f10ec0018013008e00fc0388a6715fa2b6406f822700f603cc72884cd08be0ecc1fe80730c0e182433f861300722a0c3d78b2f16720f1c6d38b2880f7004c0388afd14ce000c56c822701be2c64023803f0b9e170c2cd8ac106ba01e403d860f0cca3be411f859480f701cc1d98f0e801b004c57e8b19067e09fc2c585cf001a3be400b8aef047e2a0c149852301d201ec1814079832a004c57e827f044e037c594809b00e605343078433085a19945a08b2f001a155c57740718b36150201fc0dd14b600fc52740478b3612dc02383d30a7d011e001801314ce2bf456c8b191652037c1138033006a394427a84cd07661fc403983fd082a18245418613007100d6533803300262bf4113827f0b9a173c2e185cb1582065401a842d165e0ec41b5840515063f4c17483e2806b299c0098afd01be057a001c047000500c62c385cb11f6156a001c08100f20c5c01a80030a3201c41d98a3d0b0e16142cd88bf0a2a0f1c2cd88bf09f216142c582eb0062298a040c0350216000c28c8071147a004c2e685cf0b36172c0f18ef1040211cc43c87ad052600744c1810d027e17dc26d813508720f9a03cc0350216000c03883b3147a004c2cd8079059e3bc4100847315e62964016823f14ea08b406b801d010101e601a800300e228f42cd8079016222fc09583b309f200c2058c2d114b101e62c2858b05d600d408580030e5a146403885870b0a01e428a8513078e1f9201ac0030b3622fc0018071147a004c05883c715f628f4038800301620f1c5318a3d00e20ecc00180b1078e02ec01a84f9045a33f4303869301ce196457640e78bfe2b8a01ac4f9002629245468a91151200d400d40bb8026143c64e8a970af62a32058c51907ce04c451c40798142000a02dc5150141000e038800307920f1c59c400380e20ecc51e85cd0b9e170c2e5807900060f9c09883e300b604ac554405b80b604d4560400380e20ecc2cd83d90a82000c08984f90402307451e80130b9e172c058813b0176078c3d6829309ea2c9c0cf8b368177044c09d80f30b0e16142c58517087a0692058c4a30402307400985cd0b0e16142c585cf0b86172c64e8f5306a604b428b849103ca3f0421e80e908be3d7c26e82ea8007166c51e854109f2080411f84a3183a004c2e685870b0a173c2e185cb016232747a98353024204b428b8a9d092207947e08a9f153210f400180e908be3d7c19f84dd154502c62cd8a3d0a8213e403883b301622a44542803500262a3416a801b151102c62cd8a3d0a8213e403883d907662a9c018c03100260b54571801b15f501e60388a6707b2298a038c00f1aea02ec21c85311cc901a61b58405071d011e02980130b9e172c100853104060e3c20a84908037088413e82111885004e023801b0b361524034801302c60eb4599406980d2006c2cd80710a8a081c5338b39026e2c3a038c07100d2006c2c385850b36144c55e807904ca299a03cc0ed00f200641d7406980d2006c05880f508721174034801b1cc617342e583a91b2a0612058c0710036166c1328b3280d301a459280690036003c2cd83b9010b1524599406980d2006c00785cd0b9e170c2cd85cb1aea026c1c3841507fa02140238b0f167211e426484d7097a04c459f8ac101620f8a04dc06901361aaa06ec03500662b3a065c08517fe02ee357809b813607fc52e409b876a0ee452d4085950629e41dc8a4680e3006c6ba4047803600862cd82648037006c009c0130112008404286871f29006e00d82ed0136011c05d85cf0b860d6c16e813d193a0c9403880cb058e114c58240cb8176006c1768abb0136173c2e1835b05ba2a840c98047064a0ecc06580eb09f214242858b131602046423889df1619026e023809b01ba039c04d8b0481cf02ec2e7801b0b86026c1ad80470b0e16142cd80f507b21b140d7814081370bb400d4071803602ec2e785c3051e2f3200dc01b051a3c9c521401b8766011c07380710036166c15c8541056e13e406a809b01e22b5204dc071008e166c2a083cd0f75006e2cd858b04aa006c2a04071808e039c79383b30b360ae42a08ef509f2026c12a8a6115c22bac53f81e10506059c038409b81ce0ac415b8ef5057202ec1d98db1013503c6531820f15c5026e2c2858b1862316404d8a6281cf161c2e58c72817702ec329828f051a16142c5812505c503761ef8b088177) (ReplayFast.packedGroup 6 0x40f6405180023dba023c00104d500fe000836c8077000473440358002175a019c0010b3100c61d4843916d9009e24a801680170344005401b89520544043401991b6003a00bc0170032006a00bc01700fa275200bc07d12b201f400b4021803e36c200bc0270036005c0108bef1215009e010801b1216023c2f584371345008645b82a5014608fc19e81f70a720ac41ba801b8042006a012c6130235006e50580a30766218c51240178042005c2de801a80470e040074021800e023a00dc021003625cc0108023105e12841538882804700ec010c08f01460cc401080231446075442785350ad622d429c802508c62422012c1f702ee111a011c02100460cc400d8025036e009c3be8172804f0cc400d87e7093e130c35c867d068a118c04e402580fa2142011c0a30662006c4eb85350ad6224429c80230d921604071809c8047006c49986670efa2d944764021811e118c04783310bd21b7435a801b004223b448484cb102100862d285e90dba1ad436d8603003a036405489d28037006400b84a7011d00662de87a7007616f46cb851905de023c3d48f9f099e0c9c72d849f0ad60d5c14f86ce802f2894429895b1416043454988b880271694386400d89d6009411d82c1017a366c405400381de132479540018006000409b8a44800b03bc6f04003960a000400183db1611000e2cd82d68003000400180130b36003427c8019003600145298ae715b635dc2ff86930c0e01d41d982630a922bf2002c59b0036006400684f90002000c00985cf0b96005c10087ad03b600146bb8ae1041a1a4c30380750766098c042401b8002000c00d80208033000c0098af700320004001801b800a0884570401980463b4c00181e50406014c016800d0002006453085cb0b9a10a427c8ae1163a09741d9801a8047000c0098af7002f000c530800100062b84006859b0002005c011803309f235ac34986071886098c013402380062b4a00bc0170046293c1108ac28047089c06440178026294c563821d15b50036001859b00190006001859b000200362a088bf166500060018a61001a00d401380230042000c00b8000804f000c2cd83b30109005e013859b0b2a0cf410084f9166a2c945698281044e00cc01886070c1e1a043328cf1002e2cac1d88a7e8003166c01a8021001a13e40018b330a1215241d98001164900d600680030a162cca011c00314c2000c592800d0006008c013c5091665008e01084f90006161c2c2859b0a2215241d980230003004c6bb8b35163a0a040008b05059e0b5458a819d1549008e00985cf0b9638ec13b83b115a62cac019880500610086001801980262bda006c013001a000c57b400d8a3213e400180050af62cd42878b250772003c1f28e3b045a004c6bb85cf0b36172c5698033185a2cac1d88a7f04ee091c482821e800b2984001c01914c600640098afb0006006456a8005001a2c84276822d0b361202006c021076600640028003078600340138a63006a008c596403580262bec56a85cf0b960dac1d88405006a3f4c13b8a81015600fa011c0210032298c0098afb00062b5401983c3164e001434c84f9004500fe28c85850b360dbc123820b122a3f7c54540358b9a173c1b580691fa601440bf818c804f14642c38585053600fa010c02100090066002859b04ca001428c80030026161c2c2858b0b9e172c2c483c7006a011c011801904de34b42ab87c1004d00661e3800d0032148c2cd804980c21652013c59b11fd00661e3800d008e0a6c21e80050e5a000c2e685cf0b9601bc78e807100b603a41a187af004e034c26b8019009205244a24071800a00742cd853b000901be023843d006a0f1c002872d0006004c2c285c30b36001c2f286e10b2a087c19e8329158e293c5688ab7158a2b5c06a80e904f6016411681970862045402dc01300ee29c4536824114dd011e1e380050a32161c2c2803f8b36144445f403589920f1c0028519004634b421d85cd0b1202541ca84b280470284002400d800a14642c3858500b5001601183b3006a0f64533800307a200fc0098afd15b200c43038681044e037c1e38b29001a011c2648bb301822d040028ae5053213d415980e9017e091c5414047878e0f6459483d116460d8c1d98b3f08620e6c2388aa902562c3a01ac0230006166c59c8ad5079201cc2a04031844e031a011c59b008e003c0068003002617342cd85cb006201642a48afd15b2089c06f803501362c8c12e881b0c62008c03784f90872004c57e86070c121a4c3098d6b00722b9454182990a1e03a46798b4101a62cbc140818f1ead00d60098afd044e0e1c20a83fd07e62a0a018c59b0a92299a006c035001a299c1ec8d74801b00d401884f90026161c2c2807100f20ecc1e383d107b214545948abd16462bf414d8363044e037c79986070c1e1a04332839d19e210c45978b3f011613d40068ac080f301c401a8d75161e004c57e8b1904fe173c2e1859b026a0d745608409067e08fc1434071806a000c2cd884715b100d60018ad500e200d40188073876613e40098b3914c62bec59383d30066089c06f8b2100e60d8c30386810d260e742198b3d0a122b8c0ee80b280e3166c023c549167100d659c859b07921522018c03100e22c640238b3908a217342e584d713d22b04533800315b200cc01a40478006)))) (q (q (ReplayFast.packedGroup 6 0xec024803b01660324058808d03ee000406f8d73070602aa01dc56708c60004064808d01be015c01d80f501b62a4a02bc0c903f6036464a805680a7014c1ea804a80a70e1c20285bd1cce10442098ce3056a246c2de8b8105e21a14284857115ba035452b8af117e22b32025c2f10b7a365c0298be300be3804007804b1bee11641fe841509e6374403b88bd1b1101de6368be3044e091c2ec405f977a171c2e282f10b7a00c4705405385e2014c0258bdd177a171c2e282f1025637c46fd8e63070e08942124053977a171c2e285bd05e2014c581803180621162029c5bd08b20ff41788e731cce3cc4396807f025a04c45eb8be1082a10145a88bdb00a6017c05c84711b4e2de434a8123024e18645b083471731017e27d84fd17ca2b7414d857880a711642028bdb17c2168427184f906ce10c402f839308b20ff473385150a22082410b843d0d12190c2308bc9173203541f581970d221a3c08d868304fe0e841188bd48097382c0988bdc806f029c659401588c6003601b82bb0f9200346d8801501fe013c0254015801a39bc11b830b163636c40fa877d05761f244fa8567000200dc00a82d313b6362c2fa800709c6049403c4015801a39bc11b830b16360ae400a8653027100560068db11cde0aec3e4830b0efa159c01b810505be012c0298103023201dc2718541117e2c42006c2370efa159c061800d002a025c3d981210abe10f45834015806e003415d87c9046e0c2c58d85670186012c0848105002a0bfc47b404b85761f2411b830b163627d42b380c30a3a05c447b85f50029003615d87c90ace030c0808237006e0c2c025800d0c021faa025c2bb046e1df4169856700ee147402580948233009c092841e81cb379c0078de881b7023c08680aa81a700dc02440c79bf2003c70140a796c2003c65a40999dfa094a019c0c7018207dc0104009801200ae033809e801307540228009015e06dc0648033067a014406d809f004e04d409285650202046405482a50b2603dc791855b052e08ec2ba80e5005602642124033808a07540db80af00a2034c0b5863d0cf600ca004c1d5067a02bc0288143054a04d400480a715f20e5c5394135804e049400b41138ae604840898c78815f02bc064400f876e003a035c06b001d01b6036800e82630ee4007412d876a003a095c3bb001d005e2478016824b0fd400b412187ee005a08cc153002d045e2418016822b0fc400b4113895e005a080c155002d03e60a7801681ef119400b40f5892e005a078c53d0839002e2b2800a81cf1594199400587ba0012057c463013d00ce7618032814f31bc0228009019606dc05780a7174230d2071cd510b72358a04dc38b001d01e604f80e700f2038c46c80b48003000404d400980020022076c001063d039e000851e81c7000440f40df800225f206ec0010dc9036e000876481b300044bc40d780022802069c001129503460008806819f000440a40cb800224e2064c001124d031e00089528183000448140bf800223c205dc001136d02d60008a1c816700044c840b18002239a055c00113350286000878a813f00044b6408f800220d2046c001111101e6000885a80a3000446b404580022092019c00110f5008600088ae803f0004426401d879e0112003c2bb006500060038079000e0144186800100c230a400e8567069e08dc010801f1636128c73788f719ae276c79381e90d62211200ec06106ed006e07080b48003000415d808c8003023c00085a9094a1652000c0070002023c2f486db0c060074271801b002e36e42b58b91122501de0198cd51b3a01dc62d408f89c6169c00b808d00ef0c2c6ce823700ed02360038079800226ca028c001000e280a00dc001000e230a00ac051011d000600e80151c32001c03c85e90dbe19f400e80011326006c15d80a1066e38e203cc015003a001c00080611c32264a00dc007002a00740008e191385005600a801b014200de1a780168037001c4ce4015800202ac0fa8cc28003001c0008cc303ea07ec44580a10ad208dc03080948003028405f808d003626ec01b8017000202c427181a708ce203a000c0a1018200dc0588015000e125443f8673199a1ef440783951e7e3a1c2c680d100020baa00dc4990bd21b5435d801d014215a403c830b003607d460e826909ee0dec494842908aa056200dc0bf014201e4185808d0882006c06080168037027c24c80a10ad202c400a82bf0166119c00d83f5199a1ef404782331e7e137c05d8e210abd01e624c80a10ad201e401b8928818308d46da408d817e17a436a86bb003a023405040bf894e02f60308928817716342d280ce816700dc49040b18bd21b6c301801d124205742c98d351b71027e1e28920803700542b483f50ce6006c49d809f07d900de0508037002d022e04580168153122c00b40a1803a17a436a86bb09e20ddc2538e52813728c40338a2d0142259c4ec8a170136045c42a409b813626c2051c5ef093a0c4404440a180c226c204ecfef002d026e5b18016812b0c2c58d8716810724c44e78083111d019e033801680030004672408f800219e2045c001121d02260008ec0810f00040de408580023c4a040c001034501f60008e0880f7000444f407980023c0a03bc001145d01d600082d880e7000467d4071800233d2037c001191d01a6000810080b7) (q (ReplayFast.packedGroup 6 0x12c0b0802b00fe368c28580731316009c0118019014200bc733808d1e6200cc00d88291b91009e585800d0012048c02f80830096001403f85091bb605141c3400d800a2c2c02f80830096010c09381bf038e003403f8da30a16085c013838700de026a013c0191ca21164363849d0151003602481bf1616017c041804b00860204013804480132c2c02f8083005604e400482db001a00d422c801900f6027404c4035801a020c09c800905ba2c2c16d8f97023a047c002805f0096010c7b280810402011404c8055053a0944043400d9616001402f80aa8013020c09c800903062c2c02f8b0708b21ebc0d8849d002d00260418139023e0014585805f0096010c015809102f605e401a81bb001a116400c8e630a16140c5fc80a900121f4431084b8801b2c2c02f80050106012c048817b008605e401a81bb02723e5c08f8bc10832103c15e8019074e03dc006409181060014585805f012202ae1c38f6501370004583409180922c2c09c8f97093a3d9404882010ba6015421381150579020e585805f000a2c1c0778459062a118203cc07901060a3c03f401d80562c2c298801c80cb0194017408b98c6003c632407187fa003c6318cf31b4e37ba003c02b0e4e101c170800700e101ae00782271b9101965eb82271b8d0016585805f000a012c585805f0a850016585805f005604a40998041025e0bfc00282bb0ea6019417382e51a3e3dac0f58c471f9600a404e80490dd203bc4f280310bea0c1a024cb0b00be014a002cb0b0252017c002808b004f113c58340059616017c0358099000a1184585805f008236442f0854301350016585805f00d6026422d8b068007000c0028066802b116401380490aca049400a40a79b92003c6e340a38a86018a050c0e517a9006e0078dc71bea10c400d403396f22f845e48bd9067e11c4019406980d2044204fc3bf1b91014e22c8b068003014c000404b80960002005c00b01f5026e66380008133002c0f7409781e2000204ac00b0f35024e00589da811f250c000408d801613ca045c3ef00010226466800080230044000408380160ae203fcd93000101e60058cdc80ef3434000406b801630c2033ca650001019657f800080c739cc00040618a6a000202fc4770001014623a8000809317ac000404580160cea021c5b3000100ee17880008067002c04140318ba61752015c5a10001008e000809b0a3216e40718797001e353a010c8b1001621f4010810d112e1c0436b86a9111607d433e82bb0e12185a010c809111603e4601800b0402185c08382b11591004e2de800080170004177800b01d60082005c00b00260184445400b80160184009802b106d002e00080231c2a018400580011f7a00ac6c3878101f9008e0008e1500c2002c0fa802300023ef470a802b1d0603f4366812f1bb60e8c00c850b15b9008e01181fb002600ac42b400b80023a0c005803109ae03cc2308459087a039a018c0011d06002c26b8459004e0bda005c001097e000422c80310822105473382f7001638dc1ab802b11f21cd40ab8e790065002e000802b08b200c420882f7001500ce009802b11f21cd420682051076010c40b4031800200c46cb80ef08c2116418a85428063000422c803112360c3c2b480330e0500c600080130be6018c10080310c2e00ba018c873129200c2019c02708b100be6c28d83001e2eba009c02f0402004c0118acd119207dc0fe8886805f2c1c0008e730b7a3a0c1ec88a505ee10442a88228802b044c00a402b839200ec015803308b200ba019c4bf000100be00083110be60d8401d8033015a00ac72681611d060cf40248bdd1aaa31a40178359008a33a2024c00100560c442f98361006639345ee806b00da00ec0568c6902c2012400c8df11cc6008439b8e0513ce024c1b28e0d0c2210bc33f83ea809300ec0158386808b048c3d38e3e8067000402283110be60d840248267006501260248001062217cc1b0804504b200ca024c04506223ac2022c0010be60c441ad8361051e3a3c000802b00760e1c18885f306c223ac1ad8e97004600646f88e6304ba1cdc2268d8680770b240004033800217cc0454023804602f400082f300262492011c0010446008a015c2230001008e00082f300462554009891e8047008c41540219b2e000200fc66d000100565b78458801b12ec0544009819a3a12000c009013e0024000803b0bde0324184802a80130004004801501620c3c050876b017500260048001047e003400f80ab0066008418482a3009202d406b85ef0057009c044401580c20002006c23f0012000403080db00ed0026000805f0119000600680150012019406e816d017e00040fe86d6802b003400a80d8801b165403f803b0aca0194004800d024a38a4076802b0d3e0002015c03b011e07d41618079019d00360048661015600ac0fa800d00760b0c019400d805602ac0068032805702ac0048065003e02d423180c100ce0b142e88667036e2eea004c065008a032c03280af0012014424f82a5013e0254015841b03a902560db806703a90196032803b011b034c05d407f801a02ea032c0d30176034c145807f0002034c03280aa80ff032405881251c5203b46f2800080cb04947148bed01da0dec032407983ee034203bc6d7016207dc046405f814600ea02bcf37002d012604c82c48077) (ReplayFast.packedGroup 4 0x22f45838d47011a089c6a540019616017c041804b00860024015800100162b743cf805d160e023422c8e671e622fd45e483fd17c214c410088bd06a6038413e81971e1208fc5eb8b6117b200f421885fb16a2105c023400b960e020c585805f009600142848be50a162f64219898b0a0a0854004808d08b2399c7988bc907fa2f840708281032e046c309800b175e11cc100820316a208fc01685fa80170ff4585805f0096010c015800b00722d443d780a5082e01a400b807d137900060028b0b00be020c025800900560034282850b00021b346ed80690032013c046802f00d60192000cb0b00be020c0258005001a142c09c8001006e2c1c45e808d09a50036585805f160e003456e8221011a11642308bf501d214c445e846d014d003656e822101262fd445e8dc7001e2c1c21c8dc880032c2c02f806d001a10ac0498b07000a2c2c02f80830096142c28482dd00da0164021800908b206c41fe8001018e02840ca8289028e046c34a8613068e022c0388473013d00360028b0b00be020c025850b0a120b7408f80590086002425d8b0708b211841fe80e90002031c050808b130e06541448025068d000608f84110002101403e80568013020c585805f0096010c0048b0708b2113c733808100890026585800d0012048c002805f0106))) (q (ReplayFast.packedGroup 3 0x279c0338e63002604e4728842100a500360748b06800f0004001808900c6025c005850b06e6140c0428e63001a001c026400d8002000c0448063012e002c2988013001a007c583400d80522a3c1368b6b05ea1b32001c0030002003400c40038002002c1988b0b00c6004c0018129008201e4007801d002a00c43dd81cf16d6148a00ac01300a5003e051800080172c2c0008063005601844f3800b001e0064094807f1b46016c047400f80020036009801480170004004c56d00c1001600080630fbe0bfa000c00100a22c2a000c0211616017c0048001012a2c1a000c0051616017c041804b00022e64006850b0046) (q (ReplayFast.packedGroup 2 0x1403084c105c1001600080a300ee000c0038b0b06d200040098331000a028c015810f00ea045c008400780060e1c00083150145000e0098003016e03142308b068007002c00080030112018c04b83a71372398c009800713ca014a003c0010016018c0018089012e0e9c1b98503010a26e400680070216) (ReplayFast.packedGroup 1 0x762c2c02f80010146002400080030146001c0158735000a002c16d803f1cca1eea005c00100c6130416e8060800b000c39a800100c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21203 : (runProg 6 (evenMask 217) (s21203,get4 s21203 0) p21203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h61 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s21203 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4905 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5715 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6881,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3333,(R Z7752 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5105 u29 29) u84 84) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6086 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2330,Z7024,Z2330,Z2330⟩,Z3642⟩,⟨⟨(R u65 Z421 65),(R (R Z5269 u45 45) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),(R Z6542 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2637 u49 49) u59 59),Z7290,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,(R Z4082 u106 106)⟩,⟨⟨Z695,(R Z5525 u29 29),Z695,Z695⟩,⟨Z1726,(R Z6760 u44 44),Z1726,Z1726⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7520,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R (R Z4398 u29 29) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4944 u45 45) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R Z5810 u63 63) u107 107),Z976,Z976⟩,⟨Z1972,Z6925,Z1972,Z1972⟩,⟨Z3386,(R Z7812 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z290,(R Z5136 u84 84),Z290,Z290⟩,⟨Z1193,(R Z6194 u28 28),Z1193,Z1193⟩,⟨Z2406,Z7073,Z2406,Z2406⟩,Z3708⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5332 u29 29) u45 45) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1583,(R Z6614 u44 44),Z1583,Z1583⟩,⟨(R u56 Z2671 56),(R Z7333 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R Z5554 u29 29) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z6787,Z1791,Z1791⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7592 u28 28) u40 40),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4467 u63 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4994 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R u61 Z5931 61),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6963,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3469⟩,⟨⟨(R u71 Z324 71),(R (R Z5181 u84 84) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z6342,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7148 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z597 76),(R (R Z5357 u90 90) u114 114),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6710,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7386,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,(R Z4215 u106 106)⟩,⟨⟨Z788,(R Z5602 u114 114),Z788,Z788⟩,⟨(R (R Z1843 u40 40) u44 44),Z6816,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3123,(R (R Z7647 u28 28) u40 40),Z3123,Z3123⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5062 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z6010 u40 40),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z6990,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3546⟩,⟨⟨(R u7 Z342 7),(R (R Z5227 u29 29) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1388 91),(R Z6430 u40 40),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2506,(R Z7211 u44 44),Z2506,Z2506⟩,Z3866⟩,⟨⟨Z652,(R Z5398 u90 90),Z652,Z652⟩,⟨Z1658,(R Z6738 u28 28),Z1658,Z1658⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7469 u40 40),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5666 u106 106) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,(R Z6845 u28 28),Z1865,Z1865⟩,⟨(R Z3258 u125 125),(R (R Z7723 u40 40) u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R (R Z4647 u45 45) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4920 u63 63) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5762 u45 45) u106 106) u114 114),Z917,Z917⟩,⟨Z1953,Z6892,Z1953,Z1953⟩,⟨Z3352,(R (R Z7760 u28 28) u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5113 u29 29) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6118,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,Z7045,Z2339,Z2339⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R Z5285 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1530 126),(R (R Z6554 u28 28) u44 44),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2646,(R Z7297 u28 28),Z2646,Z2646⟩,Z4114⟩,⟨⟨Z702,(R (R Z5531 u29 29) u63 63),Z702,Z702⟩,⟨(R Z1760 u106 106),Z6767,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2952 121),(R Z7529 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4967 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R Z5830 u45 45),Z983,Z983⟩,⟨Z1976,Z6933,Z1976,Z1976⟩,⟨Z3424,(R Z7827 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z294,(R (R (R Z5149 u45 45) u84 84) u106 106),Z294,Z294⟩,⟨Z1203,Z6226,Z1203,Z1203⟩,⟨Z2431,(R Z7090 u40 40),Z2431,Z2431⟩,Z3715⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5339 u29 29) u63 63) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1588,Z6646,Z1588,Z1588⟩,⟨(R u56 Z2677 56),Z7347,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5566 u29 29) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),Z6791,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3071,(R Z7607 u40 40),Z3071,Z3071⟩,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5011 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),Z5958,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z6969,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498⟩,⟨⟨(R u71 Z328 71),(R (R Z5194 u29 29) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 Z6359 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2485,(R Z7154 u44 44),Z2485,Z2485⟩,Z3827⟩,⟨⟨Z629,(R Z5366 u90 90),Z629,Z629⟩,⟨Z1640,Z6716,Z1640,Z1640⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7419 u44 44),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z4235⟩,⟨⟨(R u76 Z796 76),(R (R Z5611 u106 106) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1850,(R Z6829 u28 28),Z1850,Z1850⟩,⟨(R u126 Z3203 126),(R Z7690 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5067 u84 84) u114 114),Z141,Z141⟩,⟨Z1119,(R u61 Z6031 61),Z1119,Z1119⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6996 u28 28) u40 40),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R Z5237 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1392 91),(R u61 Z6471 61),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7252 u28 28) u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3931⟩,⟨⟨Z663,(R (R (R Z5407 u63 63) u90 90) u114 114),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z6744 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2818 126),(R Z7481 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4311 u63 63) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5680 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1869,Z6857,Z1869,Z1869⟩,⟨(R Z3263 u125 125),(R Z7734 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4929 u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u27 27),(R Z5772 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1961,(R Z6913 u44 44),Z1961,Z1961⟩,⟨Z3372,(R (R Z7764 u28 28) u44 44),Z3372,Z3372⟩⟩,⟨⟨Z268,(R (R Z5119 u45 45) u84 84),Z268,Z268⟩,⟨(R u71 Z1165 71),Z6138,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2346 u125 125),Z7055,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3665⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5301 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R u61 (R Z6563 u28 28) 61),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2660,Z7301,Z2660,Z2660⟩,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5540 u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6779,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 Z2957 121),(R (R Z7557 u40 40) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4972 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R (R Z5862 u63 63) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3430,(R (R Z7844 u40 40) u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5156 u63 63) u84 84) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6266,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2443,Z7121,Z2443,Z2443⟩,Z3760⟩,⟨⟨(R u76 Z588 76),(R (R Z5343 u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1592 91),(R u61 (R (R Z6675 u40 40) u44 44) 61),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,(R (R Z7357 u28 28) u40 40),Z2681,Z2681⟩,(R Z4171 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5575 u29 29) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),Z6800,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7613 u40 40),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4512 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5030 u45 45) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5978,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2067,Z6979,Z2067,Z2067⟩,Z3521⟩,⟨⟨(R u71 Z332 71),(R (R Z5198 u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),Z6374,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2491,Z7173,Z2491,Z2491⟩,Z3832⟩,⟨⟨Z638,(R (R Z5375 u90 90) u106 106),Z638,Z638⟩,⟨Z1649,(R Z6721 u28 28),Z1649,Z1649⟩,⟨(R u117 Z2755 117),(R Z7446 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u76 Z801 76),(R Z5620 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1855,Z6833,Z1855,Z1855⟩,⟨(R u126 Z3207 126),(R Z7695 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4598 u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5075 u84 84) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1125,Z6058,Z1125,Z1125⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,Z3609⟩,⟨⟨(R u71 Z368 71),Z5245,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R u61 (R Z6495 u28 28) 61),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z7268 u44 44),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R Z4051 u84 84)⟩,⟨⟨Z681,(R (R Z5511 u29 29) u106 106),Z681,Z681⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2864 117),Z7494,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4376 u29 29)⟩,⟨⟨(R u65 Z854 65),(R (R Z5686 u45 45) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6861,Z1902,Z1902⟩,⟨(R u126 Z3302 126),(R (R Z7743 u28 28) u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4686 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4938 u29 29) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5778 u63 63) u106 106) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z6920,Z1966,Z1966⟩,⟨Z3380,(R (R Z7787 u40 40) u44 44),Z3380,Z3380⟩⟩,⟨⟨Z286,(R Z5127 u84 84),Z286,Z286⟩,⟨(R u71 Z1172 71),Z6174,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2388 126),Z7061,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3674⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5327 u29 29) u90 90),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R (R Z1575 u27 27) u29 29) u63 63),Z6594,(R (R (R Z1575 u27 27) u29 29) u63 63),(R (R (R Z1575 u27 27) u29 29) u63 63)⟩,⟨Z2666,Z7325,Z2666,Z2666⟩,(R (R Z4135 u29 29) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5545 u29 29) u106 106) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7584 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4985 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R u61 Z5883 61),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),(R Z6949 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3454⟩,⟨⟨(R u71 Z319 71),(R (R Z5170 u45 45) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u61 Z6307 61),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2451,(R Z7135 u28 28),Z2451,Z2451⟩,Z3764⟩,⟨⟨(R u76 Z593 76),(R Z5350 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1598 91),(R Z6694 u44 44),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2685 56),(R Z7378 u40 40),(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z5588 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,⟨Z3117,(R Z7633 u28 28),Z3117,Z3117⟩,(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,Z5994,Z1106,Z1106⟩,⟨(R Z2077 u120 120),Z6984,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3531⟩,⟨⟨(R u7 Z336 7),(R (R Z5207 u63 63) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1378 91),Z6394,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2500,(R Z7184 u44 44),Z2500,Z2500⟩,Z3861⟩,⟨⟨Z647,(R (R (R Z5391 u45 45) u90 90) u114 114),Z647,Z647⟩,⟨Z1654,Z6731,Z1654,Z1654⟩,⟨(R u117 Z2764 117),Z7461,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨Z808,(R Z5641 u114 114),Z808,Z808⟩,⟨Z1861,(R Z6841 u28 28),Z1861,Z1861⟩,⟨Z3245,Z7709,Z3245,Z3245⟩,(R (R Z4627 u45 45) u114 114)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z6074,Z1129,Z1129⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7017 u40 40),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3617⟩,⟨⟨(R u1 Z389 1),(R Z5257 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R u61 (R Z6515 u40 40) 61),Z1481,Z1481⟩,⟨Z2613,Z7275,Z2613,Z2613⟩,Z4071⟩,⟨⟨Z686,(R Z5519 u29 29),Z686,Z686⟩,⟨(R u65 Z1704 65),(R Z6754 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2876 u120 120),(R Z7512 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4384 u29 29) u106 106)⟩,⟨⟨Z877,(R (R Z5697 u63 63) u114 114),Z877,Z877⟩,⟨(R u117 Z1914 117),(R (R Z6874 u40 40) u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3317,(R Z7747 u28 28),Z3317,Z3317⟩,(R Z4707 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4907 u29 29) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5716 u63 63) u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6887,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3335,(R Z7753 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5107 u29 29) u45 45) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6094,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,Z7025,Z2332,Z2332⟩,Z3645⟩,⟨⟨(R u65 Z422 65),(R Z5275 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),(R u61 (R Z6543 u28 28) 61),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2642,Z7293,Z2642,Z2642⟩,(R Z4086 u107 107)⟩,⟨⟨Z699,(R (R Z5526 u29 29) u114 114),Z699,Z699⟩,⟨Z1729,Z6761,Z1729,Z1729⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z7523 u28 28),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4399 u29 29) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4946 u90 90) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,(R Z5821 u45 45),Z977,Z977⟩,⟨Z1973,Z6926,Z1973,Z1973⟩,⟨Z3388,Z7815,Z3388,Z3388⟩⟩,⟨⟨Z291,(R (R Z5138 u84 84) u106 106),Z291,Z291⟩,⟨(R u56 Z1195 56),Z6198,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2426 u63 63),Z7074,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3710⟩,⟨⟨(R u76 Z576 76),(R (R Z5333 u29 29) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1584 91),Z6622,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2672 56),Z7336,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5560 u29 29) u45 45) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,(R Z6788 u40 40),Z1792,Z1792⟩,⟨(R u121 Z3055 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4996 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R u61 (R Z5935 u40 40) 61),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3470⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5182 u63 63) u84 84) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z6350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7149,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3783⟩,⟨⟨Z599,(R Z5358 u90 90),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6713,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7390 u40 40),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,(R Z4223 u45 45)⟩,⟨⟨(R u76 Z790 76),(R Z5607 u63 63),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1845,Z6818,Z1845,Z1845⟩,⟨(R u126 Z3200 126),(R Z7650 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4559 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5063 u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R Z6014 u44 44),Z1115,Z1115⟩,⟨(R Z2082 u120 120),(R Z6993 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3547⟩,⟨⟨(R u71 Z361 71),(R Z5228 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1389 91),(R Z6434 u44 44),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7223 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3868⟩,⟨⟨Z653,(R Z5401 u90 90),Z653,Z653⟩,⟨(R u1 Z1663 1),Z6740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7470 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5667 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1866,(R Z6846 u28 28),Z1866,Z1866⟩,⟨(R Z3259 u125 125),(R Z7727 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R Z4651 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4921 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R Z5766 u45 45) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1954,Z6894,Z1954,Z1954⟩,⟨Z3353,(R (R Z7761 u28 28) u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5114 u29 29) u63 63) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6122,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2342 u125 125),Z7046,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3656⟩,⟨⟨Z440,(R (R Z5286 u45 45) u114 114),Z440,Z440⟩,⟨(R u126 Z1535 126),(R u61 (R (R Z6555 u28 28) u44 44) 61),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2649,Z7298,Z2649,Z2649⟩,Z4115⟩,⟨⟨Z703,(R (R Z5532 u29 29) u106 106),Z703,Z703⟩,⟨(R Z1761 u114 114),(R Z6769 u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2953 121),(R Z7541 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4968 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z5837 u45 45) u63 63),Z986,Z986⟩,⟨Z1977,(R Z6936 u28 28),Z1977,Z1977⟩,⟨Z3425,Z7830,Z3425,Z3425⟩⟩,⟨⟨Z295,(R (R Z5150 u84 84) u106 106),Z295,Z295⟩,⟨Z1210,Z6246,Z1210,Z1210⟩,⟨Z2435,Z7100,Z2435,Z2435⟩,Z3756⟩,⟨⟨(R u76 Z582 76),(R Z5340 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1589,(R Z6654 u40 40),Z1589,Z1589⟩,⟨(R u56 Z2678 56),(R Z7348 u40 40),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5567 u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,Z6793,Z1814,Z1814⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R Z7608 u44 44),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5015 u106 106) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5962,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2057,(R Z6972 u28 28),Z2057,Z2057⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R Z5195 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6362 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2488,Z7155,Z2488,Z2488⟩,Z3829⟩,⟨⟨Z631,(R Z5371 u90 90),Z631,Z631⟩,⟨Z1642,Z6718,Z1642,Z1642⟩,⟨(R u117 Z2746 117),(R Z7434 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4247⟩,⟨⟨(R u76 Z797 76),(R Z5615 u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1851,Z6830,Z1851,Z1851⟩,⟨(R u126 Z3204 126),(R Z7691 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨Z157,(R Z5071 u84 84),Z157,Z157⟩,⟨Z1121,Z6038,Z1121,Z1121⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R Z6997 u28 28) u44 44),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3568⟩,⟨⟨(R u71 Z365 71),(R Z5238 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1393 91),(R Z6474 u40 40),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7253 u28 28) u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3935 u106 106)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5410 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6745,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7483 u44 44),Z2825,Z2825⟩,(R Z4370 u29 29)⟩,⟨⟨(R u65 Z849 65),(R (R Z5681 u45 45) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u45 45),(R Z6858 u40 40),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z3291 126),(R Z7735 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4670 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4931 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R Z5773 u63 63) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1962,Z6915,Z1962,Z1962⟩,⟨Z3373,(R Z7766 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z269,(R (R Z5121 u84 84) u114 114),Z269,Z269⟩,⟨(R u71 Z1167 71),Z6142,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2377 126),(R Z7058 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3666⟩,⟨⟨Z493,(R (R Z5302 u63 63) u114 114),Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z6566 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2661,Z7313,Z2661,Z2661⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5541 u29 29) u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z7561 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4439 u45 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4973 u29 29) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1053 117),(R Z5868 u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨(R u7 Z316 7),(R (R Z5160 u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u61 Z6271 61),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2448 u107 107),(R Z7129 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3761⟩,⟨⟨(R u76 Z590 76),(R (R Z5344 u45 45) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1594,(R Z6682 u40 40),Z1594,Z1594⟩,⟨Z2682,Z7364,Z2682,Z2682⟩,(R Z4182 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5576 u29 29) u63 63) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6804,Z1818,Z1818⟩,⟨Z3114,(R Z7614 u44 44),Z3114,Z3114⟩,(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5034 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5986,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2069,Z6980,Z2069,Z2069⟩,Z3524⟩,⟨⟨(R u71 Z333 71),(R (R Z5200 u45 45) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1374 91),(R Z6382 u40 40),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2495,Z7176,Z2495,Z2495⟩,Z3854⟩,⟨⟨Z641,(R (R Z5380 u90 90) u106 106),Z641,Z641⟩,⟨Z1650,Z6725,Z1650,Z1650⟩,⟨(R u117 Z2757 117),(R Z7447 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u76 Z802 76),(R Z5625 u45 45),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1856,Z6837,Z1856,Z1856⟩,⟨(R u126 Z3208 126),Z7698,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z5077 u84 84) u90 90),Z164,Z164⟩,⟨Z1126,(R u61 Z6059 61),Z1126,Z1126⟩,⟨(R u76 Z2286 76),Z7009,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3613⟩,⟨⟨(R u71 Z369 71),(R Z5246 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1439 76),Z6498,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2584 u49 49) u58 58),Z7270,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,Z4055⟩,⟨⟨Z682,(R (R Z5513 u29 29) u45 45),Z682,Z682⟩,⟨(R u65 Z1700 65),Z6750,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2865 117),(R Z7497 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4379 u29 29)⟩,⟨⟨(R u65 Z856 65),(R Z5692 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z6864 u40 40),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z3303 126),(R (R Z7744 u28 28) u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4688 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4940 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5781 u106 106),Z971,Z971⟩,⟨Z1968,(R Z6922 u28 28),Z1968,Z1968⟩,⟨Z3382,(R Z7798 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z287,(R (R Z5128 u84 84) u106 106),Z287,Z287⟩,⟨(R u71 Z1174 71),Z6178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2390 126),Z7068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3675⟩,⟨⟨(R Z519 u27 27),(R (R Z5328 u29 29) u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1580 91),Z6602,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 Z2667 56),Z7326,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5549 u29 29) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z6784,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7586,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4989,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R u61 Z5907 61),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R Z6955 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3455⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5171 u45 45) u63 63) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6310 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2452 u107 107),Z7138,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3776⟩,⟨⟨(R u76 Z594 76),(R (R Z5353 u90 90) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1603,(R u61 (R Z6695 u44 44) 61),Z1603,Z1603⟩,⟨Z2686,(R Z7379 u44 44),Z2686,Z2686⟩,(R Z4199 u29 29)⟩,⟨⟨(R Z780 u12 12),(R Z5590 u45 45),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1834,Z6810,Z1834,Z1834⟩,⟨Z3119,Z7636,Z3119,Z3119⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5056 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5998,Z1108,Z1108⟩,⟨Z2078,Z6985,Z2078,Z2078⟩,Z3533⟩,⟨⟨(R u7 Z337 7),(R Z5223 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),Z6406,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2501,Z7193,Z2501,Z2501⟩,Z3862⟩,⟨⟨Z649,(R (R Z5395 u45 45) u90 90),Z649,Z649⟩,⟨Z1655,Z6732,Z1655,Z1655⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7463 u40 40),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z4284 u45 45) u90 90)⟩,⟨⟨Z811,Z5661,Z811,Z811⟩,⟨Z1862,(R Z6842 u28 28),Z1862,Z1862⟩,⟨Z3255,(R Z7713 u40 40),Z3255,Z3255⟩,(R Z4631 u45 45)⟩⟩,⟨⟨⟨Z194,(R (R Z5086 u84 84) u90 90),Z194,Z194⟩,⟨(R u7 Z1132 7),(R u61 Z6075 61),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2323,(R Z7018 u44 44),Z2323,Z2323⟩,Z3618⟩,⟨⟨(R u1 Z392 1),(R Z5258 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z6518 u44 44),Z1485,Z1485⟩,⟨Z2619,(R (R Z7283 u40 40) u44 44),Z2619,Z2619⟩,Z4074⟩,⟨⟨Z687,(R Z5521 u29 29),Z687,Z687⟩,⟨Z1712,Z6756,Z1712,Z1712⟩,⟨(R u56 Z2885 56),Z7514,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z879,Z5700,Z879,Z879⟩,⟨Z1919,(R Z6876 u40 40),Z1919,Z1919⟩,⟨Z3318,(R (R Z7749 u28 28) u40 40),Z3318,Z3318⟩,(R Z4730 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4915 u84 84) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5741 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,⟨Z3337,(R (R Z7754 u28 28) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5108 u29 29) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6102,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z7026,Z2334,Z2334⟩,Z3647⟩,⟨⟨(R u65 Z424 65),(R (R Z5276 u63 63) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),(R (R Z6550 u28 28) u40 40),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2643,Z7294,Z2643,Z2643⟩,(R Z4091 u45 45)⟩,⟨⟨Z700,(R Z5527 u29 29),Z700,Z700⟩,⟨Z1751,Z6762,Z1751,Z1751⟩,⟨(R u121 Z2949 121),(R Z7524 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4950 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5826 u45 45) u114 114),Z980,Z980⟩,⟨Z1974,(R Z6927 u40 40),Z1974,Z1974⟩,⟨Z3390,(R (R Z7823 u40 40) u44 44),Z3390,Z3390⟩⟩,⟨⟨Z292,(R (R Z5142 u84 84) u114 114),Z292,Z292⟩,⟨(R u56 Z1197 56),(R Z6214 u40 40),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2429,Z7075,Z2429,Z2429⟩,Z3712⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5334 u29 29) u90 90) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1585 91),(R Z6634 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2673 56),Z7337,(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5561 u29 29) u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,(R Z6789 u44 44),Z1794,Z1794⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7595 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4997,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R u61 (R Z5939 u44 44) 61),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6965,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3471⟩,⟨⟨(R u71 Z326 71),(R Z5185 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6354,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7150,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R Z621 u45 45),(R (R Z5362 u63 63) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6714,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7391 u40 40),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z4227⟩,⟨⟨(R u76 Z791 76),(R (R Z5609 u45 45) u106 106),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1846,(R Z6819 u28 28),Z1846,Z1846⟩,⟨(R u126 Z3201 126),(R Z7668 u40 40),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5065 u45 45) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z6018,Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z6994 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3550⟩,⟨⟨(R u71 Z362 71),(R (R Z5229 u29 29) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1390 91),Z6442,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2547 121),(R Z7244 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨Z654,(R (R Z5402 u63 63) u90 90),Z654,Z654⟩,⟨(R u1 Z1666 1),Z6741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7472,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5670 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1867,(R Z6847 u28 28),Z1867,Z1867⟩,⟨(R Z3260 u125 125),Z7732,(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4925,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R (R Z5767 u45 45) u63 63) u106 106),Z940,Z940⟩,⟨Z1957,Z6905,Z1957,Z1957⟩,⟨Z3355,(R (R Z7762 u28 28) u40 40),Z3355,Z3355⟩⟩,⟨⟨Z247,(R (R Z5117 u84 84) u106 106),Z247,Z247⟩,⟨(R u71 Z1161 71),Z6126,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2344 u125 125),(R Z7049 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3661⟩,⟨⟨Z459,(R Z5290 u45 45),Z459,Z459⟩,⟨(R u126 Z1536 126),(R Z6558 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2655,Z7299,Z2655,Z2655⟩,(R Z4118 u63 63)⟩,⟨⟨Z704,(R (R Z5534 u29 29) u45 45),Z704,Z704⟩,⟨(R (R Z1762 u106 106) u114 114),Z6773,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 Z2955 121),(R Z7547 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4418 u29 29) u63 63)⟩⟩,⟨⟨⟨Z35,(R (R Z4969 u29 29) u106 106),Z35,Z35⟩,⟨Z989,(R Z5841 u114 114),Z989,Z989⟩,⟨(R u7 Z1990 7),Z6937,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,(R Z7837 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z296,(R (R (R Z5151 u84 84) u106 106) u114 114),Z296,Z296⟩,⟨Z1222,(R u61 Z6247 61),Z1222,Z1222⟩,⟨Z2437,(R Z7102 u40 40),Z2437,Z2437⟩,Z3757⟩,⟨⟨(R u76 Z584 76),(R Z5341 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1590 91),(R Z6658 u44 44),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2679 56),(R Z7349 u44 44),(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R u71 Z746 71),(R Z5570 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),Z6795,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7609,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5019 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1099 u54 54),Z5970,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2058,Z6975,Z2058,Z2058⟩,Z3505⟩,⟨⟨(R u71 Z330 71),(R Z5196 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1368 91),(R u61 (R Z6363 u28 28) 61),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2489,Z7156,Z2489,Z2489⟩,Z3830⟩,⟨⟨Z632,(R (R Z5372 u63 63) u90 90),Z632,Z632⟩,⟨Z1643,Z6719,Z1643,Z1643⟩,⟨(R u117 Z2748 117),(R Z7440 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4251 u63 63)⟩,⟨⟨Z799,(R (R Z5616 u63 63) u106 106),Z799,Z799⟩,⟨Z1852,Z6831,Z1852,Z1852⟩,⟨(R u126 Z3205 126),(R (R Z7692 u28 28) u40 40),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4586 u63 63) u106 106)⟩⟩,⟨⟨⟨Z160,(R (R Z5072 u63 63) u84 84),Z160,Z160⟩,⟨Z1123,Z6046,Z1123,Z1123⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R Z6999 u28 28),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z5239 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z6478 u44 44),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2576,(R Z7255 u28 28),Z2576,Z2576⟩,(R Z3939 u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5417 u63 63) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6746,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2862 117),Z7490,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4371 u29 29)⟩,⟨⟨(R u65 Z851 65),(R Z5682 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R Z6859 u44 44),Z1899,Z1899⟩,⟨(R u126 Z3293 126),(R Z7741 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4671 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z5774 u106 106) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,⟨Z3375,Z7773,Z3375,Z3375⟩⟩,⟨⟨Z270,(R Z5125 u84 84),Z270,Z270⟩,⟨(R u71 Z1169 71),Z6162,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2382 126),Z7059,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5305,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1547 u90 90),(R Z6582 u40 40),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2663,Z7314,Z2663,Z2663⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z6781,Z1770,Z1770⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4977 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),(R u61 Z5875 61),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z6941 u40 40),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R (R Z5165 u45 45) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),(R Z6278 u44 44),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2449 u107 107),(R Z7130 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3762⟩,⟨⟨(R u76 Z591 76),(R Z5345 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1595,(R Z6686 u40 40),Z1595,Z1595⟩,⟨(R u56 Z2683 56),Z7370,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4184 u84 84)⟩,⟨⟨Z758,(R Z5579 u29 29),Z758,Z758⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,⟨Z3115,(R (R Z7623 u40 40) u44 44),Z3115,Z3115⟩,(R Z4515 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z5045 u114 114),Z87,Z87⟩,⟨Z1103,(R Z5990 u28 28),Z1103,Z1103⟩,⟨Z2071,Z6981,Z2071,Z2071⟩,Z3528⟩,⟨⟨Z334,(R Z5201 u90 90),Z334,Z334⟩,⟨(R u91 Z1375 91),(R Z6386 u44 44),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2497,Z7179,Z2497,Z2497⟩,Z3859⟩,⟨⟨Z644,(R (R (R Z5381 u63 63) u90 90) u106 106),Z644,Z644⟩,⟨Z1652,Z6728,Z1652,Z1652⟩,⟨(R u117 Z2758 117),(R (R Z7448 u28 28) u40 40),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u76 Z803 76),(R (R Z5626 u45 45) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1857,(R Z6839 u28 28),Z1857,Z1857⟩,⟨(R u126 Z3209 126),(R Z7707 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4618 u63 63) u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5080 u45 45) u84 84) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1127,Z6066,Z1127,Z1127⟩,⟨(R u76 Z2287 76),Z7014,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3615⟩,⟨⟨(R u71 Z370 71),(R Z5248 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1475,Z6502,Z1475,Z1475⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7273 u40 40),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4059 u90 90)⟩,⟨⟨Z683,(R Z5514 u29 29),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6751,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2866 117),Z7499,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4382 u29 29) u106 106)⟩,⟨⟨Z864,(R Z5693 u114 114),Z864,Z864⟩,⟨(R u117 Z1905 117),(R Z6865 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z3306 126),(R Z7745 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4691 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4941 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R Z5788 u63 63) u106 106),Z973,Z973⟩,⟨Z1969,Z6923,Z1969,Z1969⟩,⟨Z3384,(R (R Z7808 u40 40) u44 44),Z3384,Z3384⟩⟩,⟨⟨Z288,(R (R Z5130 u45 45) u84 84),Z288,Z288⟩,⟨(R u71 Z1175 71),Z6182,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2394 126),Z7069,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5329 u29 29) u90 90),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1581,(R Z6610 u40 40),Z1581,Z1581⟩,⟨Z2668,(R Z7328 u44 44),Z2668,Z2668⟩,(R Z4139 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6785,Z1788,Z1788⟩,⟨(R u121 Z3045 121),(R Z7589 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4991,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R u61 (R Z5915 u28 28) 61),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6957,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3456⟩,⟨⟨(R u71 Z321 71),(R (R Z5172 u84 84) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u61 Z6323 61),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2454,Z7145,Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u76 Z595 76),(R (R Z5355 u45 45) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,(R Z6698 u44 44),Z1606,Z1606⟩,⟨Z2700,(R Z7383 u40 40),Z2700,Z2700⟩,Z4203⟩,⟨⟨(R Z783 u12 12),(R Z5597 u63 63),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6811,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3120,(R Z7639 u44 44),Z3120,Z3120⟩,Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5059 u29 29) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,Z6002,Z1110,Z1110⟩,⟨(R Z2079 u120 120),Z6986,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3534⟩,⟨⟨(R u7 Z339 7),(R Z5224 u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1384 91),(R u61 (R Z6411 u28 28) 61),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2503,(R Z7198 u44 44),Z2503,Z2503⟩,Z3863⟩,⟨⟨Z650,(R (R (R Z5396 u45 45) u63 63) u90 90),Z650,Z650⟩,⟨Z1656,Z6733,Z1656,Z1656⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7464 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z5662 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R (R Z6843 u28 28) u40 40),Z1863,Z1863⟩,⟨Z3256,(R Z7714 u44 44),Z3256,Z3256⟩,(R Z4643 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5087 u63 63) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R u61 Z6079 61),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2325,Z7020,Z2325,Z2325⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R Z5262 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z6526,Z1487,Z1487⟩,⟨Z2623,(R Z7285 u40 40),Z2623,Z2623⟩,Z4076⟩,⟨⟨Z692,(R (R Z5522 u29 29) u106 106),Z692,Z692⟩,⟨Z1723,Z6758,Z1723,Z1723⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7515,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,(R Z4394 u29 29)⟩,⟨⟨Z882,(R Z5701 u63 63),Z882,Z882⟩,⟨Z1924,(R Z6878 u44 44),Z1924,Z1924⟩,⟨Z3319,(R (R Z7750 u28 28) u44 44),Z3319,Z3319⟩,(R Z4731 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4919 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5752 u63 63),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1952,(R Z6891 u28 28),Z1952,Z1952⟩,⟨Z3351,(R (R (R Z7759 u28 28) u40 40) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5109 u29 29) u84 84) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6114,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z7031 u44 44),Z2336,Z2336⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R Z5280 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),(R u61 (R (R Z6551 u28 28) u40 40) 61),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2645,Z7295,Z2645,Z2645⟩,Z4103⟩,⟨⟨Z701,(R Z5530 u29 29),Z701,Z701⟩,⟨(R (R Z1759 u106 106) u114 114),Z6764,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u121 Z2951 121),(R (R Z7526 u28 28) u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4951 u63 63) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R (R Z5827 u45 45) u63 63) u114 114),Z982,Z982⟩,⟨Z1975,Z6932,Z1975,Z1975⟩,⟨Z3422,(R Z7825 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z293,(R Z5146 u84 84),Z293,Z293⟩,⟨(R u56 Z1200 56),(R Z6218 u44 44),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2430,(R Z7085 u28 28),Z2430,Z2430⟩,Z3713⟩,⟨⟨(R u76 Z579 76),(R (R Z5338 u29 29) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1586 91),(R Z6638 u44 44),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2675,(R Z7338 u40 40),Z2675,Z2675⟩,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5564 u29 29) u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1803,Z6790,Z1803,Z1803⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7601 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4484 u45 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5001 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5954,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6967 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3472⟩,⟨⟨(R u71 Z327 71),(R (R Z5192 u63 63) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6358,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2482,(R Z7153 u40 40),Z2482,Z2482⟩,Z3823⟩,⟨⟨Z628,(R (R Z5365 u45 45) u90 90),Z628,Z628⟩,⟨Z1637,Z6715,Z1637,Z1637⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7401 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4231 u114 114)⟩,⟨⟨(R u76 Z795 76),(R Z5610 u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1849,Z6823,Z1849,Z1849⟩,⟨(R u126 Z3202 126),(R Z7689 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z6022,Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R Z5233 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1391 91),Z6450,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2548 121),(R Z7249 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3903 u84 84)⟩,⟨⟨Z657,(R (R Z5406 u90 90) u114 114),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z6743 u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7479 u40 40) u44 44),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4310 u63 63) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5671 u63 63) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1868,Z6850,Z1868,Z1868⟩,⟨(R Z3261 u125 125),(R Z7733 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4926,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R (R Z5768 u106 106) u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1960,Z6911,Z1960,Z1960⟩,⟨Z3357,(R (R Z7763 u28 28) u44 44),Z3357,Z3357⟩⟩,⟨⟨Z267,(R (R Z5118 u84 84) u107 107),Z267,Z267⟩,⟨(R u71 Z1163 71),(R u61 (R Z6131 u28 28) 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2345 u125 125),Z7054,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3663⟩,⟨⟨(R u76 Z477 76),(R Z5292 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1541 126),(R Z6562 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2658,Z7300,Z2658,Z2658⟩,(R Z4119 u63 63)⟩,⟨⟨Z705,(R Z5535 u29 29),Z705,Z705⟩,⟨(R (R Z1763 u106 106) u114 114),Z6777,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2956 121),(R Z7548 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4419 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4971 u29 29) u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5855 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6938,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3428,(R (R Z7843 u40 40) u44 44),Z3428,Z3428⟩⟩,⟨⟨Z297,(R (R Z5155 u84 84) u106 106),Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z6254 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2441,(R Z7118 u28 28),Z2441,Z2441⟩,Z3759⟩,⟨⟨(R u76 Z587 76),(R (R Z5342 u90 90) u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1591 91),Z6666,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2680,(R Z7356 u28 28),Z2680,Z2680⟩,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5571 u29 29) u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),(R Z6796 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7610,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,(R Z4510 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5029 u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5974,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2061,Z6976,Z2061,Z2061⟩,Z3517⟩,⟨⟨(R u71 Z331 71),(R Z5197 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),Z6370,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2490,(R (R Z7163 u40 40) u44 44),Z2490,Z2490⟩,Z3831⟩,⟨⟨Z635,(R (R (R Z5374 u45 45) u90 90) u106 106),Z635,Z635⟩,⟨Z1646,Z6720,Z1646,Z1646⟩,⟨(R u117 Z2749 117),(R Z7445 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4259 u29 29) u90 90)⟩,⟨⟨Z800,(R (R Z5619 u107 107) u114 114),Z800,Z800⟩,⟨Z1854,Z6832,Z1854,Z1854⟩,⟨(R u126 Z3206 126),(R (R Z7693 u28 28) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4587 u63 63) u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5074 u29 29) u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1124,Z6054,Z1124,Z1124⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7002,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R Z5241 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1427 91),Z6486,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7267 u40 40),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z3955⟩,⟨⟨Z680,(R Z5509 u29 29),Z680,Z680⟩,⟨(R u65 Z1695 65),Z6748,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2863 117),(R Z7491 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4374 u29 29)⟩,⟨⟨(R u65 Z853 65),(R Z5685 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1900 117),Z6860,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z3294 126),(R Z7742 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4675 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4936 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z5777 u106 106) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1965,Z6919,Z1965,Z1965⟩,⟨Z3378,(R Z7778 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z285,(R (R Z5126 u63 63) u84 84),Z285,Z285⟩,⟨(R u71 Z1171 71),Z6166,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2384 126),Z7060,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3672⟩,⟨⟨(R Z515 u12 12),(R Z5312 u63 63),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z6586 u44 44),Z1553,Z1553⟩,⟨Z2665,Z7320,Z2665,Z2665⟩,(R (R Z4134 u29 29) u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5544 u29 29) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z6782,Z1771,Z1771⟩,⟨(R u121 Z2963 121),Z7581,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4978 u29 29) u63 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),(R u61 Z5879 61),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R Z6942 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3452⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5166 u45 45) u84 84) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6294,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2450 u107 107),(R (R Z7132 u28 28) u40 40),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3763⟩,⟨⟨(R u76 Z592 76),(R (R Z5346 u90 90) u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u91 Z1597 91),(R Z6690 u44 44),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2684 56),Z7377,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4186 u63 63) u84 84)⟩,⟨⟨Z774,(R (R Z5586 u29 29) u63 63),Z774,Z774⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,⟨Z3116,(R Z7627 u44 44),Z3116,Z3116⟩,(R Z4523 u45 45)⟩⟩,⟨⟨⟨Z88,(R (R Z5046 u63 63) u114 114),Z88,Z88⟩,⟨Z1105,(R u61 (R Z5991 u28 28) 61),Z1105,Z1105⟩,⟨Z2074,(R Z6982 u28 28),Z2074,Z2074⟩,Z3530⟩,⟨⟨(R u7 Z335 7),(R Z5206 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1377 91),Z6390,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2498,Z7181,Z2498,Z2498⟩,Z3860⟩,⟨⟨Z646,(R (R Z5385 u90 90) u107 107),Z646,Z646⟩,⟨Z1653,Z6729,Z1653,Z1653⟩,⟨(R u117 Z2761 117),(R Z7451 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z804,(R Z5630 u45 45),Z804,Z804⟩,⟨Z1859,(R Z6840 u28 28),Z1859,Z1859⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7708 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R (R Z4619 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5081 u84 84) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1128,(R u61 Z6071 61),Z1128,Z1128⟩,⟨(R u76 Z2288 76),Z7016,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3616⟩,⟨⟨Z386,(R Z5250 u45 45),Z386,Z386⟩,⟨Z1476,(R Z6514 u40 40),Z1476,Z1476⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7274 u44 44),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4067 u29 29)⟩,⟨⟨Z684,(R (R Z5515 u29 29) u114 114),Z684,Z684⟩,⟨(R u65 Z1703 65),Z6753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2868,(R Z7502 u28 28),Z2868,Z2868⟩,(R (R Z4383 u29 29) u106 106)⟩,⟨⟨Z875,(R Z5696 u114 114),Z875,Z875⟩,⟨(R u117 Z1911 117),Z6867,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z3315 u120 120),(R Z7746 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4942 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5802 u107 107) u114 114),Z974,Z974⟩,⟨Z1971,Z6924,Z1971,Z1971⟩,⟨Z3385,(R Z7810 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z289,(R (R Z5132 u84 84) u114 114),Z289,Z289⟩,⟨Z1182,Z6190,Z1182,Z1182⟩,⟨Z2401,(R Z7072 u28 28),Z2401,Z2401⟩,Z3679⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z5330 u29 29) u90 90) u106 106),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1582,(R u61 (R Z6611 u40 40) 61),Z1582,Z1582⟩,⟨Z2670,Z7332,Z2670,Z2670⟩,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5552 u29 29) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z6786,Z1790,Z1790⟩,⟨(R u121 Z3046 121),(R Z7590 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4466 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4992 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R u61 Z5923 61),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6959,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3458⟩,⟨⟨(R u71 Z322 71),(R (R Z5178 u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6334 u44 44),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z7147 u40 40),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u76 Z596 76),(R Z5356 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1614,Z6702,Z1614,Z1614⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7384 u44 44),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z4211⟩,⟨⟨(R u76 Z785 76),(R Z5598 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1842 u44 44),Z6812,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3121,(R Z7646 u28 28),Z3121,Z3121⟩,Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,Z6006,Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z6988 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R (R Z5225 u29 29) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1386 91),Z6422,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2504,Z7200,Z2504,Z2504⟩,Z3864⟩,⟨⟨Z651,(R (R Z5397 u90 90) u114 114),Z651,Z651⟩,⟨Z1657,Z6735,Z1657,Z1657⟩,⟨(R (R u117 Z2769 117) u125 125),Z7466,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5665 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1864,(R (R Z6844 u28 28) u44 44),Z1864,Z1864⟩,⟨Z3257,Z7716,Z3257,Z3257⟩,(R (R Z4646 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5103 u29 29) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6082 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2328,(R Z7023 u44 44),Z2328,Z2328⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R Z5267 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z6538 u28 28),Z1490,Z1490⟩,⟨Z2632,(R Z7287 u44 44),Z2632,Z2632⟩,Z4079⟩,⟨⟨Z693,(R (R Z5524 u29 29) u45 45),Z693,Z693⟩,⟨Z1724,(R Z6759 u40 40),Z1724,Z1724⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7518 u44 44),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R Z4396 u29 29)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5707 u63 63),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R Z6879 u44 44),Z1931,Z1931⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩,(R Z4904 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21203 ok21203)
