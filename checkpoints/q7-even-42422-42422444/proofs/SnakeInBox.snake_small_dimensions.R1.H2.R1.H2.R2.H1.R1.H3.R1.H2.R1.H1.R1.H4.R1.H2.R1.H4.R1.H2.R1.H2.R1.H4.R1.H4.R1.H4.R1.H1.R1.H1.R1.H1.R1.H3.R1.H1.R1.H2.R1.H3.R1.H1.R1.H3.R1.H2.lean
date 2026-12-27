import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s24799 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7896161312436369653788) (lf 286725) (lf 286725)) (node (lf 130303739125901) (lf 1035927976699035702) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748119) (lf 101166075904008) (lf 119311441748119) (lf 119311441748119)) (lf 3522841)) (node (node (lf 112710479093893) (lf 136347495383080) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503480342) (lf 1080989262411497530) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364418639) (lf 6493929530858903093260) (lf 69825364418639) (lf 69825364418639)) (lf 3318163)) (node (node (lf 2214780949) (lf 1035922479140782124) (lf 2214780949) (lf 2214780949)) (node (lf 5033730115) (lf 1035944469642133588) (lf 5033730115) (lf 5033730115)) (node (lf 16108011748) (lf 6125057705276382412822) (lf 16108011748) (lf 16108011748)) (lf 112155286634507)) (node (node (lf 11208532131) (lf 125351037042740) (lf 11208532131) (lf 11208532131)) (node (lf 15906480331) (lf 134703329247300) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 828755801064947750) (lf 2040053) (lf 2040053)) (lf 85770363011100))) (node (node (node (lf 1597575) (lf 1080949679992946716) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 1071950177184858120) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 1433759) (lf 112157300195368) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 8486511185782886891584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (lf 3539303)) (node (node (lf 10404224882845128286218) (lf 8412679162496524402732) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 117111747289283) (lf 8855473106447699329120) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1071957876451164182) (lf 1957999) (lf 1957999)) (lf 4832264203)) (node (node (lf 88253503491431971867082756) (lf 1026937269984591924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 76967961526280) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 828759099868315690) (lf 16712130743) (lf 16712130743)) (lf 864776894657495068))) (node (node (node (lf 11074117765) (lf 94566456066088) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 116553870278714) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 891817184522125320) (lf 6510288969) (lf 6510288969)) (lf 3522871)) (node (node (lf 14161191059) (lf 126450951569448) (lf 14161191059) (lf 14161191059)) (node (lf 532509) (lf 1035944469373550664) (lf 532509) (lf 532509)) (node (lf 15369789637) (lf 882786895388737556) (lf 15369789637) (lf 15369789637)) (lf 3359091)) (node (node (lf 86321998758028) (lf 1026920777309929524) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 134704670638088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 972867685371379744) (lf 131957436235950) (lf 131957436235950)) (lf 126450682773515)) (node (node (lf 127005338427555) (lf 1117015860944044084) (lf 127005338427555) (lf 127005338427555)) (node (lf 1761491) (lf 855765297221763080) (lf 1761491) (lf 1761491)) (node (lf 16376496348) (lf 1071961177267748926) (lf 16376496348) (lf 16376496348)) (lf 7896026204447548293148))) (node (node (node (lf 4899282953) (lf 864791188308672552) (lf 4899282953) (lf 4899282953)) (node (lf 1080969475564863632) (lf 1080980466318344250) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122060556288154) (lf 5682263784414951669772) (lf 122060556288154) (lf 122060556288154)) (lf 3162443)) (node (node (lf 116558702747794) (lf 1116987273641361452) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144030826654) (lf 8855392030659290234956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007335) (lf 7305703368091958116372) (lf 15504007335) (lf 15504007335)) (lf 3408255)) (node (node (lf 14966579355) (lf 8456192052) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061188648968) (lf 16443179040) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899)) (lf 1117015861950873696)) (node (node (lf 90067113590792198824411146) (lf 864791188308705334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 999881586956746760) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 8781541999571487998020) (lf 3227913) (lf 3227913)) (lf 85770363158556)))) (node (node (node (node (lf 548875) (lf 8855392004271011168284) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 918834387998048310) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 765703198936973320) (lf 135804250415255) (lf 135804250415255)) (lf 3277089)) (node (node (lf 7526974222789667537028) (lf 963875879145439272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 126452293746746) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162911) (lf 828747003226963980) (lf 123710025162911) (lf 123710025162911)) (lf 3440993)) (node (node (lf 5972959255) (lf 94566456180780) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 116556689129556) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 7969732112650693017622) (lf 61030076604459) (lf 61030076604459)) (lf 9329000488)) (node (node (lf 11476983971) (lf 136347495497780) (lf 11476983971) (lf 11476983971)) (node (lf 15906480325) (lf 1103500668712976446) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 7969786164642314584102) (lf 8523817079) (lf 8523817079)) (lf 7084324429206577840156))) (node (node (node (lf 1335443) (lf 94561490010152) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 105557948629050) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 891809487940616200) (lf 53332287348809) (lf 53332287348809)) (lf 3391789)) (node (node (lf 3288473613) (lf 1026937269984591912) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 1026926275271098432) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 675621310113693716) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 711654513434574986) (lf 9150593961442522431532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 1035953267077333092) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929839) (lf 8191237156723686408214) (lf 62129856929839) (lf 62129856929839)) (lf 125351036878859)) (node (node (lf 125905692565637) (lf 1117009263874179124) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079569) (lf 101164465094664) (lf 16175079569) (lf 16175079569)) (node (lf 2039929) (lf 855785096081817648) (lf 2039929) (lf 2039929)) (lf 963856087936040988))) (node (node (node (lf 13221798021) (lf 4832264232) (lf 13221798021) (lf 13221798021)) (node (lf 62125695639569) (lf 126450682888250) (lf 62125695639569) (lf 62125695639569)) (node (lf 136903762043093) (lf 909834881834975240) (lf 136903762043093) (lf 136903762043093)) (lf 3277119)) (node (node (lf 12013756563) (lf 819749693805723692) (lf 12013756563) (lf 12013756563)) (node (lf 11658630516849915559964) (lf 116556688949320) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (lf 3375481)) (node (node (lf 1302559) (lf 100064014286900) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 1103500665357533196) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713584) (lf 104465953177632) (lf 202317723713584) (lf 202317723713584)) (lf 8456192011)) (node (node (lf 1035923583015338118) (lf 1117018059967332404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 999880487445102600) (lf 1728659) (lf 1728659)) (node (lf 1720444884563509310) (lf 909835988728627270) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 819740902544556060))) (node (node (node (lf 352267) (lf 100062672109608) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1035945568885194810) (lf 3959873587) (lf 3959873587)) (node (lf 1810637) (lf 6272559594774731063308) (lf 1810637) (lf 1810637)) (lf 3375437)) (node (node (lf 1237015) (lf 7896026213243641315372) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 9150611993433217990732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781959) (lf 891813891221798932) (lf 16577781959) (lf 16577781959)) (lf 85765396856843)) (node (node (lf 53328528793629) (lf 963875879145439284) (lf 53328528793629) (lf 53328528793629)) (node (lf 12175328513094859710474) (lf 1103478676735262756) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1666396739890462770) (lf 7969759141945038684196) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85765396955164)) (node (node (lf 94569476931722) (lf 1008906378532044854) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 90162369658888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 8191327255104513048646) (lf 3326221) (lf 3326221)) (lf 7896071240443822080028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679153700431380508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 8855392018564662329398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653068439) (lf 891803990382395400) (lf 135804653068439) (lf 135804653068439)) (lf 3211559)) (node (node (lf 81605370723245044590002182) (lf 105561572507688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 1117024657037197370) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 101164465258508) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391845)) (node (node (lf 5972860937) (lf 8486367059599694495788) (lf 5972860937) (lf 5972860937)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 6494019608349008805910) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918828887084204043)) (node (node (lf 15235113123) (lf 1026932871938015284) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 1103512763743715396) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679)) (lf 7895981168451274506268))) (node (node (node (lf 872488965) (lf 954857684640038952) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 1008911876090232890) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 104465953177608) (lf 8120901719) (lf 8120901719)) (lf 3244337)) (node (node (lf 11879456909) (lf 1008923970718318632) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1035933475868033088) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 7969669061156398088212) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309935)) (node (node (lf 2214830107) (lf 8855473077860397006892) (lf 2214830107) (lf 2214830107)) (node (lf 954875284410613892) (lf 134700240912392) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 738675003700281370) (lf 69826438324327) (lf 69826438324327)) (lf 9329000500)) (node (node (lf 125355399856260) (lf 1035945568885194804) (lf 125355399856260) (lf 125355399856260)) (node (lf 131956429389968) (lf 999876089398525960) (lf 131956429389968) (lf 131956429389968)) (node (lf 25233924184) (lf 1071957878195994672) (lf 25233924184) (lf 25233924184)) (lf 85769020932124))) (node (node (node (lf 319495) (lf 123151745187880) (lf 319495) (lf 319495)) (node (lf 106114751783085) (lf 8456306746) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159866687700) (lf 972886377069330440) (lf 123159866687700) (lf 123159866687700)) (lf 3211591)) (node (node (lf 3557007381) (lf 918828887084269612) (lf 3557007381) (lf 3557007381)) (node (lf 69823350956087) (lf 117656200593480) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 7969732111551181389844) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 6375612447) (lf 116553870164020) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575395639430) (lf 1103490770289606676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974511) (lf 122058139484192) (lf 1974511) (lf 1974511)) (lf 1026932871938015243)) (node (node (lf 26940786663461) (lf 1117019159478976564) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 765694402843820040) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3350935) (lf 999917876880851032) (lf 3350935) (lf 3350935)) (lf 954848888547131420))) (node (node (node (lf 1400971) (lf 112155286781992) (lf 1400971) (lf 1400971)) (node (lf 3557072917) (lf 117656200593466) (lf 3557072917) (lf 3557072917)) (node (lf 15101304989) (lf 7231790286609372577804) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 84023517546408279781031942) (lf 819749698637578284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 8855401042256591503444) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941383) (lf 7969885233938512265236) (lf 135805726941383) (lf 135805726941383)) (lf 864776894657298443)) (node (node (lf 53328528777233) (lf 105560230330420) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1103489671985922086) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219)) (lf 85766739132444)) (node (node (lf 3288703019) (lf 864791188845625398) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 104457765650440) (lf 52232775721031) (lf 52232775721031)) (lf 3260687) (lf 864776897476165660)))) (node (node (node (node (lf 1335429) (lf 9150593952646429409308) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8855401025763917086774) (lf 4228259887) (lf 4228259887)) (node (lf 9076770979996205891734) (lf 792726996127137800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326247)) (node (node (lf 1433745) (lf 7114129448) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 8855392024062220468288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321433) (lf 828753600296828940) (lf 15101321433) (lf 15101321433)) (lf 3539301)) (node (node (lf 1261056276323024904) (lf 1116987273641525292) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 46734412161093) (lf 1035945569153761366) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676941) (lf 882806692101259286) (lf 15906676941) (lf 15906676941)) (lf 9328607284)) (node (node (lf 29140078370853) (lf 1117004865827602484) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 1103503968992739416) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647)) (lf 8855211860285916020764))) (node (node (node (lf 2483134469) (lf 1035922479140667432) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 1080969471201902650) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 118759604551688) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 1543675923) (lf 1035953265466703912) (lf 1543675923) (lf 1543675923)) (node (lf 483373) (lf 1080976068271767624) (lf 483373) (lf 483373)) (node (lf 1603336999258325028) (lf 7969687075554907602964) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441009)) (node (node (lf 2214830093) (lf 918834384642424884) (lf 2214830093) (lf 2214830093)) (node (lf 1026937276964839556) (lf 134701985955848) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16108085478) (lf 828753601236353050) (lf 16108085478) (lf 16108085478)) (lf 8456142859)) (node (node (lf 88858040197222780681601030) (lf 1026943867054456884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430150867) (lf 738671705165299720) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 8781623053369664536624) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 819740897981153308))) (node (node (node (lf 1630343) (lf 131948911951912) (lf 1630343) (lf 1630343)) (node (lf 132503030833297) (lf 1117004865827602490) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967087259) (lf 999910174259494920) (lf 14967087259) (lf 14967087259)) (lf 3408201)) (node (node (lf 117108525670547) (lf 1026915279751774252) (lf 117108525670547) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 1117018059967332424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238163494748198) (lf 7969741118750436147220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847)) (node (node (lf 6375596055) (lf 126450682773556) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 134702523662358) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177905) (lf 972885277557686304) (lf 16175177905) (lf 16175177905)) (lf 1008923973335646294)) (node (node (lf 1333088032240467976) (lf 8456585268) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307530389) (lf 882787994900283400) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567)) (lf 1035913683047759900))) (node (node (node (lf 81000833945388945089052676) (lf 125351036928040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437260579116744491030) (lf 1080987063388209210) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 963857191810515078) (lf 954857684640153644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953567408) (lf 1008922871877861460) (lf 12953567408) (lf 12953567408)) (node (lf 16711999717) (lf 855766396733489174) (lf 16711999717) (lf 16711999717)) (lf 3489988615)) (node (node (lf 2885984291) (lf 112155286896692) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 134702523875376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 972878685588357156) (lf 1859795) (lf 1859795)) (lf 1008892084880736284)) (node (node (lf 26941055082509) (lf 864791191127326774) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470487) (lf 122052099178504) (lf 52232641470487) (lf 52232641470487)) (lf 3227927) (lf 1008892084880998428))))) (node (node (node (node (node (lf 548869) (lf 8412670146501176623132) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 100064014434358) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 882795691481792520) (lf 122610110881991) (lf 122610110881991)) (lf 3195163)) (node (node (lf 112711552835717) (lf 8456192040) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 1117018059967332410) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424395685918) (lf 7969669056758351577100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342687)) (node (node (lf 1543675913) (lf 94565114003500) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 8855473099850629562452) (lf 5033746499) (lf 5033746499)) (node (lf 16644882660) (lf 6272631657866327261206) (lf 16644882660) (lf 16644882660)) (lf 116557292929064)) (node (node (lf 11476967587) (lf 126450682888244) (lf 11476967587) (lf 11476967587)) (node (lf 13758980237) (lf 134703463465030) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 8781415882289246978086) (lf 2007269) (lf 2007269)) (lf 774704901304713244))) (node (node (node (lf 1204363) (lf 9150666010240467468316) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 1035927978309894198) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 101166881308680) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 783713206245867654) (lf 1080976068271767592) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 136902151184567) (lf 9150593972437638709312) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939)) (lf 3359083)) (node (node (lf 10404224882845061103626) (lf 8855401020266358947884) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 1035951068054077536) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 7969849206241004863510) (lf 62129856929895) (lf 62129856929895)) (lf 112155286732807)) (node (node (lf 88255274378863047984037892) (lf 1035944469373550644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16175079629) (lf 738667307118723080) (lf 16175079629) (lf 16175079629)) (node (lf 16577781975) (lf 7969786166841337839658) (lf 16577781975) (lf 16577781975)) (lf 85766739230748))) (node (node (node (lf 13221601413) (lf 100059182432296) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 117653516124218) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967257) (lf 972881979022753800) (lf 8120967257) (lf 8120967257)) (lf 3391803)) (node (node (lf 10403111059) (lf 1080990361923141672) (lf 10403111059) (lf 10403111059)) (node (lf 434221) (lf 116555346772040) (lf 434221) (lf 434221)) (node (lf 15369789605) (lf 891794094777696276) (lf 15369789605) (lf 15369789605)) (lf 3473779)) (node (node (lf 120956816408724) (lf 1035927976698888244) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217785703672605851654) (lf 134705073340424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902830) (lf 792724797103849504) (lf 16040902830) (lf 16040902830)) (lf 7114014731)) (node (node (lf 127005875298467) (lf 123153758814260) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 882786895388639240) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 891820490707484740) (lf 69826438225983) (lf 69826438225983)) (lf 8264961085922410414108))) (node (node (node (lf 79791760605864921497911300) (lf 918834384642424872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1117009263874179130) (lf 1466419) (lf 1466419)) (node (lf 120960373571738) (lf 666609712812425228) (lf 120960373571738) (lf 120960373571738)) (lf 3195211)) (node (node (lf 116558232961156) (lf 94566456131628) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565935550638) (lf 9150539935839179931724) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577847527) (lf 7969786154746709934100) (lf 16577847527) (lf 16577847527)) (lf 3441023)) (node (node (lf 12819095703) (lf 105557948629044) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 134703328296992) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091)) (lf 123154363039840)) (node (node (lf 90068884478223274941366282) (lf 100060390441014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1071939182068416520) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7969903274725300846660) (lf 3178765) (lf 3178765)) (lf 864776895194464284)))) (node (node (node (node (lf 286739) (lf 9150539909450900865052) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 7896161326730020814902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631495) (lf 101166210138120) (lf 122609976631495) (lf 122609976631495)) (lf 3195173)) (node (node (lf 7527046280383705464964) (lf 1008911876090232872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 131948912394298) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269340830) (lf 7969687071156861091852) (lf 123160269340830) (lf 123160269340830)) (lf 3490145)) (node (node (lf 5972877321) (lf 7822284272944942678060) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 1080980467258097748) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 6494001593950499291158) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523944)) (node (node (lf 12013854883) (lf 8456306740) (lf 12013854883) (lf 12013854883)) (node (lf 13758931085) (lf 1103490773510832196) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495)) (lf 774704902646890524))) (node (node (node (lf 1597587) (lf 94561892663336) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 972874282441244680) (lf 66526963769431) (lf 66526963769431)) (lf 3522861)) (node (node (lf 2214731785) (lf 1035944469373550632) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 8855464081656258527296) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 828744804740546580) (lf 15369789603) (lf 15369789603)) (lf 3506539)) (node (node (lf 1286173) (lf 8855464070661142249516) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1080990362862747750) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574823) (lf 7969885235038023893014) (lf 69826572574823) (lf 69826572574823)) (lf 126450682724363)) (node (node (lf 94569074278532) (lf 116556688949300) (lf 94569074278532) (lf 94569074278532)) (node (lf 16107962572) (lf 882782497342062600) (lf 16107962572) (lf 16107962572)) (node (lf 206716307161176) (lf 882806693846089776) (lf 206716307161176) (lf 206716307161176)) (lf 1008892084880834588))) (node (node (node (lf 1105927) (lf 112155286732840) (lf 1105927) (lf 1105927)) (node (lf 91880723694654925561987088) (lf 7114129466) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930391) (lf 972885277557686280) (lf 136904298930391) (lf 136904298930391)) (lf 3350935)) (node (node (lf 14161240211) (lf 94561892728876) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1008923970718318664) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845)) (lf 3408249)) (node (node (lf 2214846491) (lf 105557411708980) (lf 2214846491) (lf 2214846491)) (node (lf 117661100425350) (lf 134702523645972) (lf 117661100425350) (lf 117661100425350)) (node (lf 202317723713584) (lf 107764488110112) (lf 202317723713584) (lf 202317723713584)) (lf 117656804573256)) (node (node (lf 1035927981061849222) (lf 125352782102580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 82465519747080) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 972886383511928902) (lf 3187075) (lf 3187075)) (lf 864776894657544220))) (node (node (node (lf 614411) (lf 100064014286888) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 117654858416186) (lf 12282388643) (lf 12282388643)) (node (lf 1810589) (lf 6493920523659648335884) (lf 1810589) (lf 1810589)) (lf 3391821)) (node (node (lf 3691241495) (lf 8264961094718503436332) (lf 3691241495) (lf 3691241495)) (node (lf 105015575691422) (lf 8265105231896812109908) (lf 105015575691422) (lf 105015575691422)) (node (lf 16577781927) (lf 972878684514615316) (lf 16577781927) (lf 16577781927)) (lf 85771235524636)) (node (node (lf 6509830175) (lf 1008911876090232884) (lf 6509830175) (lf 6509830175)) (node (lf 12175328513094792527882) (lf 1103489671851704356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023669) (lf 8781415881189735350308) (lf 2023669) (lf 2023669)) (lf 819740897712603164)) (node (node (lf 95668988559498) (lf 1026920777309962294) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 91262015504392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162383) (lf 8265006121918684200988)))) (node (node (node (node (lf 1106053) (lf 8486466129995403804700) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 954863185017077814) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 972868784883023880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227943)) (node (node (lf 1187979) (lf 112155286896680) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 131949851967546) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315872) (lf 972854491231813644) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 5972959241) (lf 864785694911365164) (lf 5972959241) (lf 5972959241)) (node (lf 15235342531) (lf 8486529212276024311894) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 7969759134248457289750) (lf 16175177957) (lf 16175177957)) (lf 1026915279751708683)) (node (node (lf 8338730055520019054755) (lf 1035940071326974004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 1103500669249847366) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 972878685722574886) (lf 8523800663) (lf 8523800663)) (lf 8264916049926136627228))) (node (node (node (lf 2483101701) (lf 963864884028997672) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 1026926274868150330) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 107764488110088) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 1187981) (lf 1026938369496236072) (lf 1187981) (lf 1187981)) (node (lf 11584834533905444192282) (lf 1080969472141819968) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 8191029990041315360788) (lf 1876069) (lf 1876069)) (lf 3342703)) (node (node (lf 15944730714125) (lf 100059450884148) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 16441933832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110620845065368920025317422) (lf 747682203089240090) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131948911951883)) (node (node (lf 1026915284114751620) (lf 117654858416180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16107962512) (lf 675621309442588680) (lf 16107962512) (lf 16107962512)) (node (lf 16712130777) (lf 7305793455477668479024) (lf 16712130777) (lf 16712130777)) (lf 1080949679992504348))) (node (node (node (lf 581639) (lf 125351036878888) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 954875276826345530) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354006221012) (lf 999907975236206600) (lf 136354006221012) (lf 136354006221012)) (lf 3227975)) (node (node (lf 5704491029) (lf 954857684640104492) (lf 5704491029) (lf 5704491029)) (node (lf 69823216705591) (lf 1035951066443415624) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427854647335) (lf 6494001592850987663380) (lf 65427854647335) (lf 65427854647335)) (lf 3506553)) (node (node (lf 4228112411) (lf 117653516009524) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1103500665894404116) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194289) (lf 130854232637472) (lf 16175194289) (lf 16175194289)) (lf 112157300195339)) (node (node (lf 22542605918217) (lf 126452293746740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 792716001010696200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251)) (lf 963856087936090140))) (node (node (node (lf 1663115) (lf 116553870164008) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 1026943867054456890) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 7305577262904345001996) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 118208171532435) (lf 864785690750566444) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115691389105) (lf 9150548947436481200212) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 8191246162823429537812) (lf 135805726941351) (lf 135805726941351)) (lf 954848892238331932)) (node (node (lf 6510092321) (lf 1080969471201902644) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 1103490771497566246) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 855785095276511268) (lf 2023651) (lf 2023651)) (lf 918820090991149084)) (node (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 107756703186952) (lf 52232775720983) (lf 52232775720983)) (lf 3293455) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 1008892086894460956) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 963870384271835190) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 101166478606344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375401)) (node (node (lf 1302667) (lf 954875276826345512) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305049) (lf 828755799320117260) (lf 15101305049) (lf 15101305049)) (lf 3359079)) (node (node (lf 1261056276323008520) (lf 7896161321232462676012) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55530505183301) (lf 8486529217773582450784) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 891813891356016662) (lf 15906676909) (lf 15906676909)) (lf 105557411659783)) (node (node (lf 55528357437477) (lf 112158642372660) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 1103512765085892696) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7969876236634862157862) (lf 7986667575) (lf 7986667575)) (lf 9150359765465805717532))) (node (node (node (lf 4630618117) (lf 94565113888808) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 1116998268757737530) (lf 16040583343) (lf 16040583343)) (node (lf 5973385289) (lf 122058139484168) (lf 5973385289) (lf 5973385289)) (lf 3522869)) (node (node (lf 10134659219) (lf 1080989262411497512) (lf 10134659219) (lf 10134659219)) (node (lf 483357) (lf 1117004865827602504) (lf 483357) (lf 483357)) (node (lf 1603336999258325028) (lf 738671705165398036) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457393)) (node (node (lf 1946329101) (lf 954863182198259764) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 16443179016) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 747687700647411744) (lf 131957436235950) (lf 131957436235950)) (lf 9060286522)) (node (node (lf 88859811084653856798556166) (lf 1035951066443415604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1745107) (lf 747678904554258440) (lf 1745107) (lf 1745107)) (node (lf 2007277) (lf 882809992917844030) (lf 2007277) (lf 2007277)) (lf 819740898920677404))) (node (node (node (lf 2751537157) (lf 136347495333928) (lf 2751537157) (lf 2751537157)) (node (lf 1080969475564880044) (lf 112158642372666) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967005339) (lf 999917870841004040) (lf 14967005339) (lf 14967005339)) (lf 3424585)) (node (node (lf 117108525670533) (lf 1035922479140732972) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251522628260181950494) (lf 126452293746760) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012120989734) (lf 6494019607249497178132) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3416479)) (node (node (lf 6375858207) (lf 7114014772) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188665412) (lf 1103489670912180246) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1974449) (lf 999906875724562464) (lf 1974449) (lf 1974449)) (lf 1117010364392734806)) (node (node (lf 1333091880732508168) (lf 1117024657037197364) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 117112149942421) (lf 891795194289242120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7969885257028256448574) (lf 3383707) (lf 3383707)) (lf 85769020981276))) (node (node (node (lf 81000834017446539126980612) (lf 126450682773544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 1117015860944044090) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 8781316788803793485836) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 963870385950048390) (lf 963864884029112364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953518256) (lf 9150593983432754987092) (lf 12953518256) (lf 12953518256)) (node (lf 16712081639) (lf 882787994900365334) (lf 16712081639) (lf 16712081639)) (lf 3489988619)) (node (node (lf 6644080675) (lf 116553870278708) (lf 6644080675) (lf 6644080675)) (node (lf 182524098150412) (lf 1103489672657010736) (lf 182524098150412) (lf 182524098150412)) (node (lf 1859763) (lf 7969885242734605287460) (lf 1859763) (lf 1859763)) (lf 1026906483658653724)) (node (node (lf 11068262641749675245580) (lf 8855301946572114755638) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 747687700647411720) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 85769021095964))))) (node (node (node (node (node (lf 155659) (lf 8486457122796149047324) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 7822338321638029361206) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 891802890870751240) (lf 122610110881943) (lf 122610110881943)) (lf 3277083)) (node (node (lf 112711552966797) (lf 105557948629032) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 125352782102586) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321431) (lf 6051225687487578062860) (lf 15101321431) (lf 15101321431)) (lf 3375457)) (node (node (lf 5972877333) (lf 1080958476085575724) (lf 5972877333) (lf 5972877333)) (node (lf 5570617411) (lf 1035944470984310868) (lf 5570617411) (lf 5570617411)) (node (lf 16644964582) (lf 6493992586751244533782) (lf 16644964582) (lf 16644964582)) (lf 117656804573224)) (node (node (lf 12013838499) (lf 7114129460) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871749) (lf 134704671424600) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253)) (lf 6715389547731715719196))) (node (node (node (lf 1335435) (lf 1080949680932519964) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 100064014712886) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 855780690384781320) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 1187857) (lf 963886874261880872) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 1008911878103760960) (lf 12886417590) (lf 12886417590)) (node (lf 7181492323) (lf 891813890684928012) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 10671595675) (lf 963864886713696300) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182403) (lf 1080987063388291168) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574827) (lf 7305793441184017317910) (lf 69826572574827) (lf 69826572574827)) (lf 112155286732811)) (node (node (lf 88255274414894044026257412) (lf 116555346772020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15101173905) (lf 765688905285599240) (lf 15101173905) (lf 15101173905)) (node (lf 16577781943) (lf 891813892698193962) (lf 16577781943) (lf 16577781943)) (lf 918820090991247388))) (node (node (node (lf 11074183301) (lf 3892740136) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446957) (lf 123151745351738) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901705) (lf 1071961172301299720) (lf 8120901705) (lf 8120901705)) (lf 3309885)) (node (node (lf 12013723795) (lf 131948912394280) (lf 12013723795) (lf 12013723795)) (node (lf 434205) (lf 1080980466318344264) (lf 434205) (lf 434205)) (node (lf 125909316706469) (lf 972858889278324756) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 120956816408716) (lf 100062672109620) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768226848774) (lf 134706147213320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 101166210138144) (lf 1974385) (lf 1974385)) (lf 131948912001035)) (node (node (lf 127005875364007) (lf 125351439925300) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 891794094777597960) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 972885284000301124) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8412535038512355262492))) (node (node (node (lf 106507) (lf 954863182198259752) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 116556688949306) (lf 3691421747) (lf 3691421747)) (node (lf 1843421) (lf 6051198665889813790732) (lf 1843421) (lf 1843421)) (lf 3244363)) (node (node (lf 954848892909928580) (lf 819749694074175532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550622) (lf 954875279644983372) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911047) (lf 855785094202769428) (lf 16040911047) (lf 16040911047)) (lf 3473791)) (node (node (lf 14966579351) (lf 918839882200645684) (lf 14966579351) (lf 14966579351)) (node (lf 12175202411205714526218) (lf 134704670638112) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059)) (lf 1117019160485757030)) (node (node (lf 90068884532267569981440010) (lf 954863182198292534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406084) (lf 84664543035400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 8191327254005001420868) (lf 3195149) (lf 3195149)) (lf 7527136358968959959068)))) (node (node (node (node (lf 548883) (lf 954848891365916700) (lf 548883) (lf 548883)) (node (lf 1062946280693907596) (lf 8412670160794827784246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 118211661586583) (lf 855775192826560520) (lf 118211661586583) (lf 118211661586583)) (lf 3227941)) (node (node (lf 7527046286980976582794) (lf 1026926274868150312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 136347495776314) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 738667307118886924) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 2214764553) (lf 7896071249239915102252) (lf 2214764553) (lf 2214764553)) (node (lf 15235326147) (lf 8412724221582542372950) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 828753600967917590) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94561490010123)) (node (node (lf 15235080355) (lf 954875276826345524) (lf 15235080355) (lf 15235080355)) (node (lf 14832738445) (lf 1103500669115629636) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 882806693175001126) (lf 8121147479) (lf 8121147479)) (lf 7527046286976412385308))) (node (node (node (lf 1597603) (lf 864785690750451752) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 954868679756480570) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 999895880608120840) (lf 6510288983) (lf 6510288983)) (lf 3178801)) (node (node (lf 3288473609) (lf 1117009263874179112) (lf 3288473609) (lf 3288473609)) (node (lf 4228341803) (lf 1026926276613275712) (lf 4228341803) (lf 4228341803)) (node (lf 15504007363) (lf 7231799298206673846292) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 18143888236565) (lf 9150611975841031946284) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 134699569741832) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574799) (lf 8191246163922941165590) (lf 69826572574799) (lf 69826572574799)) (lf 9060565044)) (node (node (lf 125355869642914) (lf 1008923970718318644) (lf 125355869642914) (lf 125355869642914)) (node (lf 15034056848) (lf 891789696731021320) (lf 15034056848) (lf 15034056848)) (node (lf 25233924214) (lf 891813893100847152) (lf 25233924214) (lf 25233924214)) (lf 1026906483658752028))) (node (node (node (lf 73735) (lf 116553870114856) (lf 73735) (lf 73735)) (node (lf 91882494582086001678942224) (lf 131948912115770) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930389) (lf 999906875724562440) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 864785690750517292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 117654858416200) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 6493992585651732906004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 2214846487) (lf 4832313396) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 1103486372243030036) (lf 126457193447558) (lf 126457193447558)) (node (lf 24696987696) (lf 108863999754272) (lf 24696987696) (lf 24696987696)) (lf 123154362794056)) (node (node (lf 1035927981531652230) (lf 126450951569460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522516036) (lf 738672804676943880) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 999907981276201030) (lf 3195139) (lf 3195139)) (lf 85766739279900))) (node (node (node (lf 1155211) (lf 105557411708968) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1080981565829988410) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 828743704692031500) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 5838725143) (lf 8412535047308448284716) (lf 5838725143) (lf 5838725143)) (node (lf 1581121) (lf 8486466160781729382484) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 7305793440084505690132) (lf 15503777959) (lf 15503777959)) (lf 85765799510027)) (node (node (lf 4362346525) (lf 1026926274868150324) (lf 4362346525) (lf 4362346525)) (node (lf 13758980291) (lf 1103500666968145956) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 828759099465662500) (lf 2007267) (lf 2007267)) (lf 85765799608348)) (node (node (lf 1417261) (lf 1035927976698921014) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 96760244731912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211535) (lf 8412580074508629049372)))) (node (node (node (node (lf 1138821) (lf 8486511165991677591580) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 8265105215404137693238) (lf 3288719403) (lf 3288719403)) (node (lf 8191327264458147414166) (lf 999890383049900040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260711)) (node (node (lf 1187975) (lf 116553870278696) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 136347898544186) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556769312) (lf 828752500785184780) (lf 193520556769312) (lf 193520556769312)) (lf 3457381)) (node (node (lf 1261056276323024916) (lf 954857684640268332) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 8338874188302428700867) (lf 9150611998930776129622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 7969786155846221561878) (lf 16175177933) (lf 16175177933)) (lf 94565113888779)) (node (node (lf 1351717) (lf 112157300195380) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1103503967784779846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 999900283486847014) (lf 8523800631) (lf 8523800631)) (lf 8412490002516081475612))) (node (node (node (lf 4630585349) (lf 1008900880973791272) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 1035933474257109050) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 108863999754248) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 1450129) (lf 1080981565829988392) (lf 1450129) (lf 1450129)) (node (lf 532539) (lf 1035940071326974024) (lf 532539) (lf 532539)) (node (lf 195719848542276) (lf 6051225691885624573972) (lf 195719848542276) (lf 195719848542276)) (lf 3375473)) (node (node (lf 18143888187405) (lf 864791188308672564) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 134701180551176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332299202606) (lf 101165404782618) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 131950724382772)) (node (node (lf 125355869642884) (lf 1080981565829988404) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 693635708220506120) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 7969876242132420296752) (lf 16712130745) (lf 16712130745)) (lf 1116978477548339228))) (node (node (node (lf 1237127) (lf 126450682724392) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 1008918473160097850) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007638) (lf 1071965570347876360) (lf 136354476007638) (lf 136354476007638)) (lf 3293511)) (node (node (lf 5704687637) (lf 963864884029063212) (lf 5704687637) (lf 5704687637)) (node (lf 69823216672815) (lf 123152416637000) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219142) (lf 828753600833699860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 6375596059) (lf 123151745237044) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1103503964429336596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974509) (lf 972881979022753824) (lf 1974509) (lf 1974509)) (lf 1008922873824018516)) (node (node (lf 26940786663433) (lf 131948912394292) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522401300) (lf 101165136265224) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3482023) (lf 1071978769453793374) (lf 3482023) (lf 3482023)) (lf 1008892084880883740))) (node (node (node (lf 1155085) (lf 117653516009512) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1035951066443415610) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 7453151215494289850380) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 118209782145171) (lf 94562832302124) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115624272048) (lf 963886876946251860) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 738672804677025814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567060045864)) (node (node (lf 87046201075363972919820304) (lf 1116998268757737524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 182524098199620) (lf 1103500667102363686) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023635) (lf 882806693040783396) (lf 2023635) (lf 2023635)) (lf 954848888546983964)) (node (node (lf 24741897609229) (lf 7896071254737473241142) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 108856349032456) (lf 48934106488855) (lf 48934106488855)) (lf 3326223) (lf 864776898818342940)))) (node (node (node (node (lf 1204359) (lf 1026906485403975708) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 1008906380545622070) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 972870983906312200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408169)) (node (node (lf 1433739) (lf 1026932871938015272) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 963875881829974080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095064) (lf 7969759128750899150860) (lf 123709958095064) (lf 123709958095064)) (lf 3424615)) (node (node (lf 1269787) (lf 8855392013067104190508) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 9150612004428334268512) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 972878684648833046) (lf 15906480301) (lf 15906480301)) (lf 105557411659787)) (node (node (lf 55528894308389) (lf 963886874261880884) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 666609712007053320) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7969885243834116915238) (lf 16712130791) (lf 16712130791)) (lf 819740897712701468))) (node (node (node (lf 4630814725) (lf 1080958476085461032) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 105561572507706) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 130854232637448) (lf 8120901717) (lf 8120901717)) (lf 3359031)) (node (node (lf 10403094675) (lf 1117018059967332392) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 963886874261880904) (lf 532533) (lf 532533)) (node (lf 195719848296484) (lf 747678904554356756) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 86322065875085) (lf 963870381587218484) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 134703328296968) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436235950) (lf 792723697592205344) (lf 131957436235950) (lf 131957436235950)) (lf 112155286781963)) (node (node (lf 88859811120685952419553286) (lf 123152416636980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295916739) (lf 792714901499052040) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 891817192172601406) (lf 2007261) (lf 2007261)) (lf 7527091322972686172188))) (node (node (node (lf 4899020805) (lf 8456142888) (lf 4899020805) (lf 4899020805)) (node (lf 1080961229026328720) (lf 1008922871206674490) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060556353738) (lf 1071975465952673800) (lf 122060556353738) (lf 122060556353738)) (lf 3457353)) (node (node (lf 85771907383428) (lf 94565113954348) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691372719) (lf 8456585288) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911075) (lf 7969759133148945661972) (lf 16040911075) (lf 16040911075)) (lf 3359103)) (node (node (lf 10671579287) (lf 131948912001076) (lf 10671579287) (lf 10671579287)) (node (lf 12101460469257547055112) (lf 1103500666028621846) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974947) (lf 972886377069330464) (lf 974947) (lf 974947)) (lf 1026943869403299936)) (node (node (lf 1333091880732491784) (lf 131949851967540) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510599237829) (lf 909809593067159560) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761)) (lf 1080949679992553500))) (node (node (node (lf 95118293082253) (lf 7114014760) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 123153758814266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 6051207673089068548108) (lf 69825498701903) (lf 69825498701903)) (lf 3359063)) (node (node (lf 963870386419851398) (lf 1008900880973905964) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 8486529211176512684116) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 891795194289324054) (lf 16712081637) (lf 16712081637)) (lf 3892641799)) (node (node (lf 2886000675) (lf 117653516124212) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 1103490772168654896) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 7969903257133114802212) (lf 1728691) (lf 1728691)) (lf 85769020833820)) (node (node (lf 97318390292645) (lf 864791192469504054) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 765702099425329160) (lf 65426780905495) (lf 65426780905495)) (lf 3408153) (lf 1080949679992668188))))) (node (node (node (node (node (lf 286731) (lf 954848890023739420) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 7896125297933001785398) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 972867685371379720) (lf 119311441649815) (lf 119311441649815)) (lf 3293467)) (node (node (lf 6346382602072256233604) (lf 918839882200645672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957911) (lf 1117019159478976570) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (lf 3408225)) (node (node (lf 2214780937) (lf 1116987273641410604) (lf 2214780937) (lf 2214780937)) (node (lf 13356277955) (lf 1080980466318524500) (lf 13356277955) (lf 13356277955)) (node (lf 16644964580) (lf 828752501456273430) (lf 16644964580) (lf 16644964580)) (lf 123154362794024)) (node (node (lf 15235063971) (lf 131948912115764) (lf 15235063971) (lf 15235063971)) (node (lf 14832738501) (lf 1103489673596534846) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543)) (lf 774704901707366428))) (node (node (node (lf 1597579) (lf 1116978477951549468) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 1080963974583681078) (lf 7449600047) (lf 7449600047)) (node (lf 5973401685) (lf 882802288551657480) (lf 5973401685) (lf 5973401685)) (lf 3309867)) (node (node (lf 2214731789) (lf 1008922871206674472) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 8486529200181396406336) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 7969876222341210996748) (lf 15504023779) (lf 15504023779)) (lf 3441003)) (node (node (lf 10537361555) (lf 8412724198492798189612) (lf 10537361555) (lf 10537361555)) (node (lf 125908377247941) (lf 1080987064327864416) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929871) (lf 7969876227838769135638) (lf 62129856929871) (lf 62129856929871)) (lf 116557561364532)) (node (node (lf 125905692565667) (lf 1080980466318344244) (lf 125905692565667) (lf 125905692565667)) (node (lf 16174915729) (lf 792710503452475400) (lf 16174915729) (lf 16174915729)) (node (lf 16577650871) (lf 7969876238833885413418) (lf 16577650871) (lf 16577650871)) (lf 954848888547082268))) (node (node (node (lf 13221666949) (lf 105557411659816) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 125351037042746) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622509781) (lf 891820483057057800) (lf 123709622509781) (lf 123709622509781)) (lf 3211583)) (node (node (lf 14161207443) (lf 131949851967528) (lf 14161207443) (lf 14161207443)) (node (lf 368669) (lf 1117009263874179144) (lf 368669) (lf 368669)) (node (lf 15906676933) (lf 999880487445200916) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 120956816359564) (lf 1080963973643681844) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 1103463281961631756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987758) (lf 1071947978161569824) (lf 24696987758) (lf 24696987758)) (lf 136347495383051)) (node (node (lf 819750800901554310) (lf 1080989262411497524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 972858889278226440) (lf 1728707) (lf 1728707)) (node (lf 1720444884563640382) (lf 1071964475802632260) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8855256896282189807644))) (node (node (node (lf 221195) (lf 1035927976698888232) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1008923970718318650) (lf 3959857203) (lf 3959857203)) (node (lf 1810645) (lf 6124985642184786214924) (lf 1810645) (lf 1810645)) (lf 3293515)) (node (node (lf 116558702747780) (lf 7084369473998944649260) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565935485086) (lf 8486529206778466173004) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040911015) (lf 882806691967041556) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 14966841503) (lf 954868679756480564) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 134705073340448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 828755800930730020) (lf 679987) (lf 679987)) (lf 774704900767809564)) (node (node (lf 783720904639398026) (lf 963870381587251254) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406036) (lf 101165404733448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 8781623064364780814404) (lf 3244301) (lf 3244301)) (lf 7822284264148849655836)))) (node (node (node (node (lf 548899) (lf 8265105201110486532124) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 8486457137089800208438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976533143) (lf 882796790993436680) (lf 122609976533143) (lf 122609976533143)) (lf 3162407)) (node (node (lf 647199) (lf 1035933474257109032) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 8456585274) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818520) (lf 747674506507845644) (lf 193520556818520) (lf 193520556818520)) (lf 3375461)) (node (node (lf 5972959253) (lf 8412580083304722071596) (lf 5972959253) (lf 5972959253)) (node (lf 13624729795) (lf 1008923971389489238) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 7969741119849947774998) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94561892663307)) (node (node (lf 12013887651) (lf 1008918473160097844) (lf 12013887651) (lf 12013887651)) (node (lf 15906480269) (lf 1103503967650562116) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 891813892429758502) (lf 8121147447) (lf 8121147447)) (lf 7822194192156302082076))) (node (node (node (lf 7158066364012550996100) (lf 94562832187432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 963875879145439290) (lf 16040468655) (lf 16040468655)) (node (lf 5973401673) (lf 1071953475719790600) (lf 5973401673) (lf 5973401673)) (lf 3211569)) (node (node (lf 3288604689) (lf 116556688949288) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115755) (lf 8855473088855513284672) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 18143888236557) (lf 1026915281496997932) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839618) (lf 134700106678280) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574767) (lf 8191327228716233981974) (lf 69826572574767) (lf 69826572574767)) (lf 7113965579)) (node (node (lf 1026915284114751620) (lf 1026938369496236084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16107798672) (lf 972854491231649800) (lf 16107798672) (lf 16107798672)) (node (lf 206716307161176) (lf 972878686393663536) (lf 206716307161176) (lf 206716307161176)) (lf 1035913683047710748))) (node (node (node (lf 188423) (lf 117653515960360) (lf 188423) (lf 188423)) (node (lf 91882494649641645491191824) (lf 136347495497786) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1117015867454570708) (lf 1071964470836232200) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 1220629) (lf 94562832252972) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 1117010363385823304) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 828752501322055700) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 4228128799) (lf 112155286782004) (lf 4228128799) (lf 4228128799)) (node (lf 126458200121478) (lf 1103489670777962516) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192107185) (lf 118759604551712) (lf 132507192107185) (lf 132507192107185)) (lf 1008918475777507404)) (node (node (lf 8486322024707295297670) (lf 1080990361923141684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522515988) (lf 747680004065902600) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163)) (lf 918820090991296540))) (node (node (node (lf 1269899) (lf 4832313384) (lf 1269899) (lf 1269899)) (node (lf 100067571941522) (lf 1117010363385823290) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 5838921751) (lf 8855256905078282829868) (lf 5838921751) (lf 5838921751)) (node (lf 4362592289) (lf 963886875604074580) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526599) (lf 7969876226739257507860) (lf 131407143526599) (lf 131407143526599)) (lf 85771235573788)) (node (node (lf 6509830173) (lf 1035933474257109044) (lf 6509830173) (lf 6509830173)) (node (lf 112163810721930) (lf 134702523793446) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007251) (lf 7305703376888051138596) (lf 2007251) (lf 2007251)) (lf 864776894657396764)) (node (node (lf 26941055131685) (lf 1080963973643714614) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 12348293128) (lf 1761367) (lf 1761367)) (lf 3244303) (lf 8486367050803601473564)))) (node (node (node (node (lf 1204357) (lf 8855446047466539712540) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 8412679167994082541622) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 1071947978161569800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309863)) (node (node (lf 1302673) (lf 125351037042728) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 105561572573248) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321437) (lf 7969732107153134878732) (lf 15101321437) (lf 15101321437)) (lf 3506533)) (node (node (lf 1261056275651919880) (lf 94565114118188) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1613893) (lf 1026938371241181270) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 855785094336987158) (lf 16175177901) (lf 16175177901)) (lf 3892740107)) (node (node (lf 55528088969251) (lf 1080976068271767604) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302214727) (lf 1103500669518282826) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 1071957877524906022) (lf 7986798679) (lf 7986798679)) (lf 8486276978811053899804))) (node (node (node (lf 1409392645) (lf 1026915279751708712) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 105560230330426) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 111063023042568) (lf 6510288981) (lf 6510288981)) (lf 3473717)) (node (node (lf 1204243) (lf 1026943867054456872) (lf 1204243) (lf 1204243)) (node (lf 483381) (lf 112157300195400) (lf 483381) (lf 483381)) (node (lf 195719848542244) (lf 6125012668180596998164) (lf 195719848542244) (lf 195719848542244)) (lf 3408241)) (node (node (lf 2214830101) (lf 100060390408244) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172895966150788) (lf 134701314785288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361574202983892762670) (lf 972862187813208090) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136347495333899)) (node (node (lf 56628540153895) (lf 117656200593460) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 81366008102920) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 7969885249331675054128) (lf 16711884985) (lf 16711884985)) (lf 85770363109404))) (node (node (node (lf 1368199) (lf 7113965608) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 112157300195386) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 972888576092618760) (lf 136354476007636) (lf 136354476007636)) (lf 3342663)) (node (node (lf 46732801187861) (lf 1008900880973856812) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216672799) (lf 1117015860944044104) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219110) (lf 7305658332095684329492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 4228112407) (lf 125351036928052) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 1103512760522489876) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177905) (lf 891820483057057824) (lf 16175177905) (lf 16175177905)) (lf 1117009264881107028)) (node (node (lf 26940786647049) (lf 136347495776308) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530437) (lf 855766396733407240) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795)) (lf 1026906483658801180))) (node (node (node (lf 80999653353768227677749252) (lf 123151745237032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 123152416636986) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7969660049559096819724) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 819742003734659206) (lf 918828887084318764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567416) (lf 8412724220483030745172) (lf 12953567416) (lf 12953567416)) (node (lf 16175128805) (lf 101165136347158) (lf 16175128805) (lf 16175128805)) (lf 94560953106443)) (node (node (lf 2617548835) (lf 105561572507700) (lf 2617548835) (lf 2617548835)) (node (lf 182524098199564) (lf 1103500667370799146) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603)) (lf 963856087935942684)) (node (node (lf 3288703013) (lf 8486367065097252634678) (lf 3288703013) (lf 3288703013)) (node (lf 52232641470535) (lf 118753161641992) (lf 52232641470535) (lf 52232641470535)) (lf 3211543) (lf 954848888547246108)))) (node (node (node (node (lf 1335431) (lf 8855473069064303984668) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 8855464076158700388406) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 999892582073188360) (lf 1777753) (lf 1777753)) (lf 3457321)) (node (node (lf 1433735) (lf 1035940071326973992) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 8412724209487914467392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 828759097855049740) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 85231410240267290920763402) (lf 9150539918246993887276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 1035951066711900256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994217999302828) (lf 999900282413105174) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 9060286516)) (node (node (lf 55528894341157) (lf 1008922871206674484) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 693631310173929480) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 8781623047872106397734) (lf 16712130775) (lf 16712130775)) (lf 85765799706652))) (node (node (node (lf 10000375941) (lf 1116987273641295912) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688745) (lf 112155286896698) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769417) (lf 882809985133166600) (lf 66526963769417) (lf 66526963769417)) (lf 3424567)) (node (node (lf 12013707411) (lf 125352782102568) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 1008922871206674504) (lf 532525) (lf 532525)) (node (lf 15906676963) (lf 101165002129428) (lf 15906676963) (lf 15906676963)) (lf 3506545)) (node (node (lf 121506572181645) (lf 1008906378532012084) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 134703462531080) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108085422) (lf 101166075904032) (lf 16108085422) (lf 16108085422)) (lf 125351036928011)) (node (node (lf 88859811120685952352403462) (lf 1080987063388209204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 101165002031112) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 972881985465417790) (lf 1941725) (lf 1941725)) (lf 7822239228152575868956))) (node (node (node (lf 2751602697) (lf 100059450884136) (lf 2751602697) (lf 2751602697)) (node (lf 1080969475564880016) (lf 116555346772026) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122060556353690) (lf 5534689831825006821388) (lf 122060556353690) (lf 122060556353690)) (lf 3490121)) (node (node (lf 954848892909928580) (lf 1080958476085526572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 8486457149184428113996) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007367) (lf 828759098391920660) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 12819095707) (lf 136347495383092) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188665352) (lf 1103503964563554326) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 974931) (lf 999907975236206624) (lf 974931) (lf 974931)) (lf 1035951068658057312)) (node (node (lf 1400875) (lf 136347898544180) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 972859988789870600) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 8191246189211708604484) (lf 3211529) (lf 3211529)) (lf 1116978477548388380))) (node (node (node (lf 95118293049477) (lf 131948912001064) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 125351439925306) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 6272568601973985820684) (lf 69825498701855) (lf 69825498701855)) (lf 3490135)) (node (node (lf 7896026205551422750854) (lf 1026915279751823404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 136355549855972) (lf 972859988789952534) (lf 136355549855972) (lf 136355549855972)) (lf 3892641803)) (node (node (lf 3422904355) (lf 123151745351732) (lf 3422904355) (lf 3422904355)) (node (lf 14832738507) (lf 1103500667773452336) (lf 14832738507) (lf 14832738507)) (node (lf 1108019663920054450) (lf 8781623046772594769956) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1080949679992406044)) (node (node (lf 97318390292621) (lf 954863182198407222) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 792723697592205320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073) (lf 1116978477548503068))))))
set_option maxRecDepth 524288 in
private def p24799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa602c8eae8d3b01140d54063809a018a0dcc051037101ee032807a8247019c091434380a60d0a03bc06500ed0d9e03583668683014c1a0434780a60d1a1a2c053068904860338120837f01440df41bb80a206ea0dec051037903c602780f086cb01ac1b2436980d60da203cc06500f1079603481e486d701ac1b546938d9e1a7232dc6cf0cb518fe367863e8d1b1b3c349466b8db619aa314c6db0c511836363860c8cc31b5c754464d8dae198231dc64d0c7518ae326862a8c031934300468b8d1a1a2a33cc68d0cf119be346866e8cbf1a3432f46a38d7a1aa234fc6bd0d3d19b635e866c8cbb1af432e46958d7a1a5234dc6df0d451a0e36f869a8c97192c35946818c961a0a164c6810591191634086b08c131abc30440118db20042305c6d90c1515a636285688b9b1b0c2b442c98c8a0b22008c5cd002139460288e509d0b015c7424e458b3e391270dc0451c35022e036808a838f015c0e3436f80e60dba0e5c0570395072602b81c8839b015c0e641eb80e207aa0f3c07103cd07a603881e887cf16141f340f780aa03da07ec05501f903fe02a80fe811301b4044408780da021a046c06d011903ee02a80fa81f3015407c44cd8b0613321f6c58507d90fa62c283e887cb16141f243eb8b0a0faa2dcc5810b7104a60378128869f01641a74e8b80e23a2a310c30f0695073e02b81ce83c718840f1461580aa1852736c51d0415188e7368622869b0074015834c86a301641a84ec389160f042314ec180ca02a40fc803900ed3afe01583368be306746fe40918be2024275ec5cf00f53aee32785dc9d57015c755460f8c1e0242728c21d1ca13ae605a8eb49d4f02d47534eb78ca2198e36c86629d6b01c411480a28bd7013404885eb0dae1774031800103693ace12c80a2918f02d475948c581623aca461c8c3118a14c44634eb380ae08ac0514eb183420af41254eaf816a028a756c27505d517be04885ef0bc2018a755c4ed069d17d62fa80909d5317ac0484ea78ab60eca0dac1b503753a960c182109d470b3c42f4ea1808a0372307c60f0379192635786488c4f1a043134e9f83623a760c1820c9d3702ec72946578c96195a74cc55304bd396615b87cc8b9f173c04845ed8bda024208fc2b10122396408f4e8980e23a22732c1811cc93a5e05d805502c603da0f0c2b103c13a564c582b714a13a4e03481e09d230af415a895a9517275415b8a8a951f0adc5474e679cce256a747c2b912b53a3615b89029d1708a40f54e67856a25c251bc2b7057a28da321c6db0c851f6e15b87da840701b405882031ccd3a260c4823103d53a1e74389a501a61ec2743c0d101aa201a742c22b038d187e35e861e892338842484e838b1216b2740c23d05f11b3636786cc8be717cc048467f8cfe1a3437346738db619ca73fc87d056e215a709c2b710f918863108e13049539f62c9847b0b9138fe0af82ea8dbb1b7c36e8e3e9cf70adc3c34e5380aa058c7294e7992060adc46e4e5783c6024472b86229ce70adc47146138d8e184a2f0c6c70bc139a602780911cd203c22f2c6d90bc91b062b486c10d1d399e02080868c2f1b64311460f9cce184a2e8c0511ce5173e2f586d70bc5172e32b80910ba217d2001c60f0c2e172c2e785dd0caa000a73bc5ef0121000e00180628ca71b1c3294e758c2e1a0432a4e7382fa06ea738c30307f60d1a319c633012139be03b824b0bca39b636c862e9cd701cc05145f98d8e17e2734c5f91ccf1b1c2f746338be6093c2e786328007000c1a14e65846e015c14481c68c0b1abc3024e63833a2c32730c237053d397e36b860e8c071b643014e5d841a08440388233030607aa327c6d70c9d396e0488e598c06395e36c85ec8c2b02ec07b45fb8bf61abc30a46c18dbe1b0272ac5cf0c2d1a9636d86a49ca70a2c07b41b58c2e02442e785f2835b06b400c81b49ca305f40dc4e4f8496024431686d70bd5393604b8e4b81320baa724c057046e06040e34e4787c2038a35dc057046e06040e445d58baa1aea2edc5890bb6171a6fbc01b005a06aa172c5891bed0b8e17280a105c5150e11d85428c8310fc71245d98bb21902722c585089216e20c6c18b031a15fa2ebc6790b5e175c3694e439c66176e2ed86dc9c8305bc248458b8b1616aa71fc5890b9138f636586358db618d22edc5db0d9216ba71dc167091538e62d08581054616e271bc5890b5d38d6707802e9257091c4954e338b2a172231ec6df0c7938c624786730db61a1a717c4690b8138b6077827c8ceb1b3c33a45ff8bae17fa715c061085e2f7a2e9c5d30c7e09f233ec6710dbe19f2714c59b085a03bc1ff4e278b8a151c36e86df0d6938962d58e23891e388636686cf0d11387e2118e1d876e0f32205c01700560cc2066c40f0816033270dc0bf01b9386605d80dc9c2f137c2bf4e1581ba00a40d8424d849a183c709c6d70c59384602c834d09d3137c274857e9c1f06140c3857e9c1b01641a6434b80b20d2a705c5b708ad382628e85c09c0f141c280859d0b71106e1178540882b106c2ba84149c0b125c2e04e0380b20c1c1a64e018ade37fe23b85c09bfb16b425b8dfb8d961a4636d86909bf311bc2e040cb8182032c0a14df78b5a171c6fac6c91be71b7c36e4df1887e16c26f7c58f0b5d37b61de83bf005d073e0c48231039d37ae214833f06b5) (q (ReplayFast.packedGroup 6 0x40c67b45fb837e17ec0785017803a004c07150158b02404e04a83ad201638ba808d00b0b81403e1ef85c0a01b041c6a8500b812a0ecc28a83ac998f040c0838cc68d9f1b3c37350098026007c28c851d0365401e1c385c089271a2c249500588d61702801c06117dd40060838d4c9fff02541d94ffd97aa2fbc0808bbe9ff707540e98d6c9fef07546d64fcd8026007c0d84f199f9a3c627dac0951f6938a61db8ff70cfb19f47144ff98a3a38ba7fbc0d51e913fd610b81b48007000c0dd41938af215f40c940c9819202fc0a14ff388d6051a7f8c22503753fbe07180dd1fdb11d41f24feb843602a473b4fe9831a071a7f3c3670a6619143334fe5843a06fa7f1c04706653f8609e80e69fbf0af44ae43a5874a028a536ca6d056e26d27eecfdd01a203544014fdd8f5a034c4d0402580ae072401280a29fb70ee47ecc5a70afd3f5e18e83d50cee19ec34a863b09763f562b282729fa70c747e8c4a309693f3e18d84b49c7b3f3c34a84b70aba15942d68e3d04e53f3e31b86d104e615842d6453b847614ea7e6c4331f970c747974fc98cde1a5a7e3c5a708253f1629184a50a153f0e28e808504193afe00b8ebe9f83371c61e83551b9d3efe6058d8d06aa363a7dec68d0d71326e0fc8c9a9f77066c25e4fb980e601bc23584609f6f03bc68f4fb58aa20eca7d9c44b1f253ec66f985c69f5f19e41e64fad8a2617027d5c06d00e20834104851b1f2d3ea634a86369f3301b403882571f311bbe036806f0ddd3e9e23684471e3914d629a86450be53e9665d812f18c93e860cd8f95894612da377c4710289005600a86ee8e4f146c0d84719889216041dc859f1c221062379c07300de119c7d046eb8dd6034c06887268dd71bac06a86f28ddf1c647ca86ee8e330aec38c4e2d8b3638b27d1c3b7084e0f3a362c59b01de109c06983ff0cfa0f3a00ac06d0046005403786c502813e861dd84629f3f16fc0a24f9d802a00940d54f9b89ba15fa7ccc51704193e5e00a80250361174e2e986e28dab09f42ec86d49f2b0adc3754f938b3e16e238cc2c50e31324e0998c929f23172c1a04f8f846206240e44f8d84563e1a454c04301152256454889b063622527c5c18f032215fa7c4c069042a17ca7c3c18103913e16245809707610dae1cb8303068e3adc1b54f83816a0ec27c0c39b060613441a34f7f89a20d127bec36f08d23cfa7bdc0a9015e2e827bcc15f02513dde2c885c69eeb156c1d746dd8dba1b227b9c4bd1ee337ec2d6428180aa0a027b7c5491edb17543684f6b98ee042c62f428180b2105213cc2790ac20a027b4c04501c53d9e038823301452f8e11b81c697bb2f8c2848bdc9ecb012426581b09ec712b47b0c5a50afd188e10a824b0c463a4a7afc15d018603fa7aec403069d098624786870d1219cc36683cf0abe16aa12dc2610132096a721c2d31c853d6e23b8085028d3d6611682ea9d5f3abc17d46719e9211ec3388f579be617127aac961058624227a9c2c311f93d463e882c114593d3e33a8f4d85960bda7a5c4a1096d3d261db8421079d3d1e341868e8ceb0edc33a4f458d161b9a33ac4211cfa0f3c33a86e29e8711b42e04f4188da0f9279fc3c108bd039e05e812881c3039c00b80e09e7b14942e34f3b87760f9279cc30f1c193cde28b85008cd31a3435343398cd20de2197c32f00360ce279ac5d50a993cce059808a9e63119c1dd83e69e5f19cc34884b50ac60f32796c3b70ce60f32795c5830b813ca61dd83ea9e4f0c9c1f54f258cd61a1a791c5a708393c862d3829c9e3f0ee41f44f1d87720f9a34dc3270999143e292850e8cd31a6c3344f1b8ce611ec78cc687091d3c5e36585ae9e2b05cc24a4f1381b60faa788c4ab095200ba787c3bb08b93ace1298eb28e83095c17c472b8e560adc3a04f0d80d601941bb4f0780d601a47834f0b8d9a1a9a784c6cd0b5d3c1e25185109c7f08cc71f465580a219543298e551cee001c0dd4f05802e06aa781c30706953c06021808885b70ac416d4ebb808a06c2622c5e50ca130be1a18ebb00c530966228c25044e30ba77fc13500ed3bf62c181b0988b086c10c8c449df711c40a34db39b6a36dc1ac8db29b6b0d541ab8db49df3057406181289def14741ca4ef5813214fa779c15d01ed3bc61e08465090a1172777c3071ddb103c1a54eeb8a3a3a6624d85c089e308bc74c44ef89de13c42bf4ec9880e3b22774c4b10afd3b9e2398ee58b0a1702771c4750b813b8618983110afd047e034821f023d3b7e18583309dbb184c0dc4edb82ca03da170c163045a0bcc14582e09db308bc2a9825c9daf15642e04ed58a2a1702769c517041d3abe11681671d5d3b4617f83409d9f0fbc07c4ecd817603fa765c4cf1c193b2607c802b06950a5e14b82910afd3b1e261857e9d8b11cc1f34ebd9c1e06c2754c5550b8104fe059813f071a0222738c02d066539be2c085c09c2b101407e46df840e170236dc4730b811b66059838b01151b5e183833483c701a40f7817903c50c2e186830b0afd1b3e345848e8d8f085c0e886c28d8b038c23a81448d8702a401c81f90d791926203834e8c4b16dc28242a18b4e0a6a14cc2990aee0a8216cc6250c920b620f1c21503c51af60328e6e8d67019475e41b580a206d2307c0510c1d000e029800283c301a40f046b1873239c2357c0451c29) (ReplayFast.packedGroup 6 0x31245c58ea89893307c7544c158dea0d6402c8c15184f309c6ab4c479c120972613c05900aa041c6924bc980622f2260ac095075e098436d83fd0dea311c385c09500b237a45ca83591bbe30543854c098dba3a0a601c02100260f8c5fcc46f06611bd613086db07fa2fe437a8c03184e3022616c60b0c5d309e60f8095075e40d47024c0980aa30245ec810917e5302602c805506a62f6c0848bf4980702541d7849716823aa25d6c0131e662eae28b85c08deb098436d83fd17f231345d586f4867b085c0bb81f90d6601ec19e85e70c2606ea5d5c05916822cfc1a98b3c8deb314c1d18371092e027c04a805900aa012c00f86f518a22f7c5fb8c071896053401e85c10e9e14741c78c5704ba079c5d78397185630240538c2d0d651bd662983a3092e2eac7028059180a015c608809f012a007c28e838f04ba079c5d68c29185a074437a4bab813e025402b805506a6303c5ec8bf3180605dc0a685c10e9e146428e838f1892140412e8bab00d60e5c2678c27014e07447fa4c538026007c8048efd1c09313613086db07fa2fe4623c389183e3812604c057042e08546044c2d83e607e45fe4c1f8042004c2c2858306692fe602c8c5b18a60d4c6268bf9182b0084009838707c60cc25fcc05918a6316c1a98c4d16862ec604a870b9d5217041c483ae87fb098436d83fd0932126c61d8bf9168616dc385904f18591c2e02a8be1029a2d0c04a80af1d520ebc3858c4d0b820dc402b8c15042e0164629809f0096007c3a7851d071e31640f38bb1072e307c01d8bc983e61aca3afc5170a0d1d6600e80130eb11d7600e80131dca038a3acc58501c50ff613083fd06aa016402a84991a5a041c6af474f812a15541c083ae87fb09841fe86da8e170f8480b4707875e134e28c850687fb00740098e4700aa126469481071ab5098613090430db5098638582610db60ff41ab874f00ae007c3838ffe87fb1d743858261202a1d8402b805519c22f7c6098bc909a61d7c812875907fa16ac18b90568ec719741b044d3a02a1d8426984d10b561b247ab87628ecb11cc1d6475d84c240543b0809500ae1d5421c8765182632cc625831d188e1d72659c261202a1d843aa84390eca0084009833500ae304c04a8c4787663ed427b90290ebd1d9613090150ec21d5421c870b0042004c3a783350662160c28c90068e9f0d5404a80571b360ecc2ad8cb31b691c2e13090150ec2025402c80570e161d5421c903718a236741d9855b196636da385c70b0db633cc1ef85850eca098480a8059188e40443ae831b0e9e3b542835011812a0ecc1ef85851f5933ce3b28bc9812a0eb42398f3a8ecb098480a87610db61d943aa843908ae02541d9805918a2015c00f8707a0a64134383476597920e1c3b24ce184c240548084bc9812a0eb2385c26117911b6e02c86db178a33cc02a8caf0e161264663c10b19e11c2e13086db00b22f1402b8cd7012a0ecc2ad8cb319c11b6e36d83550e164112659c1d50e0d2f2603087068e171b6c1ab80550e16331c659470b80aa1264658810719891b6e5e486db0e16121480a470b8db62f24130870b090a404622287608e172f1c24c90108db72f2436d90150e9611545e346db80aa2ecc5db810909322f1a130c48d0e16405436d826120232f1c04a83ad20162cbc8234261891a098236dc48d202a107c21f84330eae3cc4130c44104c1187e31b861f03b10986130870b202a404404a801d1682301c1d6900b0db63da282ec653068d416e00e801308e611dc07250598af215cc20c4261812a0ecc80a826108ae1614828c3df1d51098604a870b0766156c80a905104c210fc219875684c3015c6098c2b03a2098282bc36120ab197c3695051812a0eb42398764a09f1d6c2e050498a0e141425384cc8eb7027c04a85570a0e146c12e470b8eb61c2c821d0152023115c1ef87658b0a4042385d04306ae410404a83b320860d5c1aa875b202a015c00f904f0eca4124828870b20a7132c75d50519f6a379a827c057003e13dc75d870b8e16413682681d303ae156c6c4504d9aca07542ad8d70a0930d5c1aa809500ae13445ba90491b35410e2209015012a016402b8d9d0766156c8218db6a04b168c8125049875a402c80350478db6115a3add015012a411c1d983ad2092107c21f843308521d5c3ad904b88e63c72824c05700b2335c2ad8ce120870754821504786aa411681f9012a0871c2c820ce230b6140fe01080130b0a160c19a8b4ea07b318c0a68c5e8e0734640838d4a84c31c2c1308702a077132c7e64cfd80b2015467e810319853c9e2398f26a07316242e245cb8b960d1a81bd01508ad40d601080130a2a144c199503387ae113a5f2c30306c92ed623385c0973f2e7c5db8b9d025e2ed25cfcb9f174204cc5f24b9f826a04b45cf4225844a085c61e8553184500060078001185d40c625084b4a05f095c17d502d867e33a280dc05520351cee15b873a988b311403c4d8781aa0f523a6c2650e9934061fa8d009ac7358c0eb8d86a05707440e98c2aa053016462e84d118a1409e6848c07020e35023a6c4a11e961664360474b8e9a1d64220874a8e9b10b4217874ca04b016402a83b90831408e0808bf6a043043467f501f987204245ea501ba032406c5df8055203b04045ea501b80aa2fbc80cd019020e04346555019997e))) (q (ReplayFast.packedGroup 6 0x1c9418d83391e0d1ab638682430df50de603580650a2a144c39787250e523c1c355866f17920de2315c06500d21cac39985170a261c3439787291e0e1ab431581fb03361bea395c72f175a1ab43158be117521caa5f0cbad0d4a1adc291854897532eb4353868d17521c3428d851d0e521c9425184b517930c6c3904ba997921cdc37d806500d207ec0cd8ba8975b2f245d6873697932f2403580690e72143c3974bc98d4e1b347418738975b01ac7e28f070e562ea627c87289743066c7a54b73845607325a8c19b03b23d2c59bc6910c392a0e01480170361224e14281ca8ef706040e547658a9a3db42d847618afa0a7a001c0b30119000600080028ebb05f47f2475b9ea20ad415d87e68eab0b1416388e084c309846498d368e9711b41f34707863e0c74449470588ca18fe1dd845e81cf058407345e9895e00ba269c9c9056e2a0a20ec4e51c190fc66b181d50bd10a060618e5281cb03941408783033a1e52140c19903361eb2072c7670ef6067c3b4409588e22eaa02ac0bb050e03da010c52b0b8e1b8c31f869304f6159426b401f89a23fc2009c0950042039400f805500260d5c810401380aa033c02b8bdf179e0d4c5ec8c150e0e2f4c009841d05022f841f8903b179a0744382441d80aa2cc47024095883a0084072809506aa134c8094095883a02541d68021083a402c234805516621702359c477028d107601080e5003e10741aa84d3093601542e08c15021a33ea269c055183e2d6a20ec02109a61d5219ec58501d7160422b4021803e040c010404b88e60faa010c04b0042007c3aa81010b6e03ac24d8b330d6508962b7856b083903ae2db8455019e02542db845707721d941f5404b803e0404010875501ca007c2db8c1f012a015c025810317d63054112874b17422fb401b8f7b1d32115c1d68371064e03ac19e4759876a107219ecfcd17d103ae0bb821703a2309c19e85e701d63b723abce930c4e3e223a5c0950b6e156c3ad83b30a0e126c7954225983e0892130c135025a322a010c01f02061d5a009c74b0042004c1308f3106611d5e00f81050ead0986825901504c210cc21c87608eaf408c00f4755803e033c80d4225982a02541c583ad044a1702383cc15183e02542ad9007075d039600f80e50e0e033c67e470781ca043400f46f5871a3aa22f4c1d31add0f7e09a80a700f109863aa843f0ead0896010801308da2fe209fc46f1da9039600f805900aa2f6c0808bf4807715e41f5401f81ca1bd401d801f012a0eb42db8c0308ae115404fc47307720faa00fc03b012a0ecc00f86f504c2016402b80550096004c59d8bbf186a302c5ea8c33073a05641fd82ff1f6a156c7e08c2309a20d1c32b809f175204fc754403b803e039401d85b709361d64359409f80ca085c05485f4807700ec00f8bee80770f7c00f86f501ca098402c81510eba2cec61a8c33073a0bfc24d809f00762cdc5d4403b8bd20254025801d00ca029c01d85f5044a088c1d78c3106e201e4095812f1ef22f9a04fc059186a01545ea83fb073a027c32b8347099e13443838c3c966f170404a838f175a0eba3aec0e50936312400f85c10eb30074009858501c62cba3a7cf6d0a8d1c1e2a8854089a70154598849b0b6e1aca1efc01f01ca015c605849b0b6e015c59b86b2803f039402c805709a6007c6c78cd716e616dc1ef86b38e0e170200fc4d301ca007c359849b00b21d745a885c08d67134c07286b30e9e01646018cc28e9f134c02c8d4c8d67007c26980e500b201543598107195d1ace3ac86b287bf007400983df01be11c422b46b3803a004c80780e2803f314c5e4803509a6098404f809500b20154025801f1a3615543a78159075e37246a683710a3a0e3c1cc80ab03ce32946d2821d0d6607cc12e8dac98a70394624c5b70e0f02542aa8706984f07e403d4bc98dea134c02c8c268e171b442d844d38dea01541aa870306aa1bd402a8bc901ca312438583a308de16dc269875c98930d5437a80e518924114601c09507661d642db905108ad1c2e07286f506aa300c3858c530b6e114c1ef8759012a3aa41d74c5386aa1bd4624c0550e051c2e1aa86f50e16300e02a8bc9995a041c660470b81ca02541d68447202d1bd6072801300421bd419984c706620f7438541b982ee06e25e1c52b09a92ec682a835a8deb0e1c37a470b983e17021fec3fd186a0d646e143fd86ae0d4c61940e587fa008400e80130e1611bc238846d06622f0c0728bb09787007400980e500b22f0c5e2835919d92f0e1ab835317851c2e1fe826108f20a0404a83ad070e1c2c3a58bb180b22f1c678835519dd1c2e1fe809520b60eb237acc1f17611b6e7b68e8287fb01641fe86db178a2cbc5e3835317622f0a36dc3fd0db60d541ab903f176233ba36dc05900aa331c65743fd84c21d6423c85c1093a402a130c6db04c20ff437a870b06aa0d5c6018bc906aa0d5c6018c49013e02542ad8c47075d300e60184971bc92f2637a870b07fa2f22626c17d03692f261aa83571792312660f8b8c97930d5c1aa809f012a015c02a804b003e170460a8d271b3636d4754874f015a085c6ac83af1bc605341b8851d071e0e5c0f38ca71792369a2e8c21d0ba11c2e37a83fd00aa01643858d2b020e357260ac095071240d41d7470b8dea0d6413086db07fa1c2c24b8c1500b2) (q (ReplayFast.packedGroup 6 0x33c85a50bd80c2301a653c523194d42ee28f85c09faf03547eb4d2d8d2234b285cc59307fe171255dc31d157542de23a83e6a16b01d40a350398a4a389a2f4c5a30afe12b625685e88cff0c841f543ff8cfe0ffa366c6cd207142ce0cd8fb0a053128c81446dd8b121b72385c70b096d3c2673e8f090dc5408e0308c0083e314940f8464d8c9a178a385c6950e1537ee6fd85b08eaf08543ab4fb18b5637ee6fd8f9495730c7c18e8ab8964f3ec435a4b2381aa408a040c0810d652c865908b23164d42c67dd8856a15f197c34b4f19886e3c644c241f183363e547de81f0a09f112478e484190820b0c82748419082238a856c47720b519a623a906683ef091c2a441f1894615240f881f70cd242a2855c1031a292ab655682bd139542a6251850ca14f33ec29189d2a14b0af455550a3894a166429184d7836e135a850c3d31b6a3f427ffcfff12d9427e797865906c142760a18145213700fc0715099888210b455e4acb8876109c565509788822b1a84ac43b12fd424e1238764a123031c07d508f84861522846c3172091422e1e1857ea113090c3b24f1b8a4a41a270fc4331e36387a843c0190052038a35fc68b0d7d421634186b49647148c59150838632387a840d0651eda162a83fc5250a8d41f600c802d06613d862c184a71ec141ee23c90368b8f16542e34ad7886e10ec56b5079848641a2010c595004109ee132858f04f541de83a8989138210cc4d45075a0ea10dc21f897aa0eb25fc21c899e9c5311ec7145073888210b44be5071845202c412e506f81660eca7d6c5831f5941b6184836ea073149481c506b8e9e38da834cf6f1d05419e1dc844907c941962958546a0c7383c0d550618a3237fa6dbc3b91b6d417e2c4858f1449416e28a8e6e906b067c0ce88349b6f11246db50578b4a12bc2bf5051833e067441f5015a02a236a08dc0610235413e0cd885ca09b37ec2d5504786123f8a822c5a30afd410e0cc88b6a07f119c1dd8ff1809201141f54e239c4638da7b8cf711fa13f367e88faf9f5e1a5a3c4c7891f9920b60cf819d10593f367e68ff08f130af416287888f2b0b143ca503b80920cd281bc5310b22171281ac31f1e5d40a60cd8dfca04b167c2bf47a791a60b1c3d3502388763f5a7c4c0d51f121a5a420c19d1081406e163879ca02f11ec2e25015858e1eba809c2c70f59136e26d81b710ad404634186c8a01712942988ca6a013169414f5007857a1eb27ffc2c3121d1e2616187889fe31e0c15f87a09fd71294298850a9fcf0b1c4684fcd85823f327f2c2c30f1d1e5616187949fb70b1c46e4fcd858e23327e0c33109993ed602080889f47159c1e94f898cf20f5262ccf2f18b13dfe3d282c112c93d2e0ce8f4a90070b144014f7b833a1dba70ec31f1c393dd6187836e8e2f1c5c16282b70dd91c5e37482bb0e2d396639582c51cb1357e15d87a29ab7357c6ad472f9eea1cba789c47306523c4a784c5891e113de605e80dc9eeb0af415b8a289eaf0adc5254a39856e28e27a8c2331e47057c1734f0b856a256277fc955056a25aa779c2b714c528ee15b8a3a9dbb0adc51e4ed581aa391e13282729c87165416885c69bd3163c2d64de58056006c0714de388de39ba6efc5a3082537262258db78b3e104a6dac6790d2d1b3636686e29b4f19044c24d638ace0f3a6afc2c5057a1fca6adc7b5058225d26acc2c51011355e36585b09a6f1a94696c6b70a8d34a62db8bee960f164429585c48c57128c3154b0196022c1a624c0b504bd1fc63f88c48960314ac5804b218a4a14c45904d2581de38aa581c5250a622c0a67ec2c5101933ee2928531139d33ce1e2857e99db0f1407a8f2299c30b143f64cd7894617c2663c01b0361175e2eb83d499870ad44ab4a8d856e2a32660c255042132ce65982b7057a28b2659c951056a259a657c2b512c132b62918b048dbb1b742d74ca7867e1352649ce370b5616344db4bc3863a387a3a8cbc30ea1322e33c86d31c6d176e29285da96af10cc2108acc96ab06a426646cd8d9a3a0a5a6cb55169a170c5ab4c5b8a563dda62cc6cb1c6d1c7e009871e900f0b1440346698cd212da629c433086a2b62449cbad1125143e785850e98931ec41608970984f10a45774c1f92ba0aec3d94c039806305616282b70fa9300e4aa8bf985761eaa5fac2b7058a1f425f0c7a7057625425e4c9cf0a6227725e1c2c50fb52eb615e82c5056e1f2a3f8c2bd058a1fc25d4c95705761eb2449c7330ea70b0415a879e8ea3256c15d87b08e671e8415d894a8e5f258c15a894c8e571e8c15d894c8e4b0e6c7f347218b2a390a08fc153023d1af605486bc8e2b16445e1471380ca3faa338c5930ce10b6e10f82da8e230554091470d8b0a3f6a380c39f1efd1bde05a8f748d8b0edc3624037806e3bfa0f0c21f03c11ac602986b08317062c44943df806e0f7a355c2d11c651a360618ef28cdf1344000437786720ddc15b874286ef0adc16183770a361c3a1bbc2b70d1a01ac03280690dee1444355866f06ed1bde251873e8d4f06040e3468d8d1a146c28c86a68d1b1a343a8851d05861c4a353c2c30e211a3616186f70a3a1d4c78384a30d4e1a3431587008def1c5478384a30d4e1a3431586f68d5b03547d1462b833a12da1bcc44d0b710ce61bc87330c561ab4390806b00ca146c28e87290e5e) (ReplayFast.packedGroup 6 0x11d41f551a98a56164471350f5826a3222643c135025a321a65ec57521e927de5588a3505a627da337c39f0cdd32e611a81ea992332446334cb798ee32e40978cc4992332dc0978cbc991332440968c889a6b04cc69a483f917a216c0cf883e939306640cd89c89edb3db42a648eda35225040cc88eca35306740cd88c8a34f08ec29f501fa03e044c0838d1ca34b469408981071a2946968d38bd2a2d74694089916aa34f042461551a5980e04245e651a3805203728d0c0bf01b9467e7078eba9dcb11b4772519d9f16079a8cdcfa708da12640b283e7077e03e28ccc4e10afd465e2e083891daf3b5c8cac0b5075d464e04b83aea323031c07f50ef802e43ba8c7c8df231b0adc482518b82ca03f2311c17903de188a0f1cc6b18ca078c63450ef80560cca40ac02d005643ba3f7c81502e61fba0c4c1890462071a8c4d171039a031c05080f6a30f16742cf9185839a028407e51478186451a552c30f06a106d632a83430013002400781b4903705cc0b787e88feb206c552816f0fe9206e0b9816d1035460e1d0848e84ff013c028827ea303145c105452d8a5a11f42e2517f817603ea8bec239039945ee0b180fc9e1301240d9442b88563c228bcc0d307a9322e1db842519160f3a8bbc46b1cdd45d62928d2d1f2945ce18d90e58a8e3ef425a506985ca439483451659e7a439616590e4a29337b41f24481890202425d8c69f0dc90b665d885aa855f0f1420c417f855e05fc16c8e928d47128c34a86a322ca12da69bc52522920be411e90688a1734dc2854f2d884a3cb2717c6910ce612f413883d28bdf01342f7454f8a9e15bc2de845e8a9f153c11a81eb005a38bc1b75171831a072a8b7c0710462028a8b6c39706060d0231fc4670c7d45ae0838d08a2d3364c13b8dbe8e7702b403145d38b26174c73e471f9b8213446de40138e3e004c39d4491887e12442c54f6d9eda16b28b3cc0b09a230d28b2d0a9032a077c1054f2d9c6e3cb436550e5847a0bd27ecc16705d53e067c581ea85b7054c16d4753810a439234dc5190d35029e15e8752806f029c01b4f3b88d63f6273ac4671e7506f62688f811cea06f28b1c25504a2028a8b0c0470816037a8afc691097945765c285c0a2b733ac61c81031a394566108820f04a207aa660c07d1981455e0368073072944be07a912ea2ab03d414f515380de01b40a05151856e217a8a7c147028a02f47b44ca18956328218ac3c30629445688a9076a117169c8454253841e084412981eaa22b0adc52e4ffd856a232a7e0c849087e21426d1d0191ff93686030835c9ad3213442483191095296e15b8a5a9acf01841b04cf38b4633ca650c5131f81326e6d08c9b1acd32760399114992f325c6d18ca103ea35c264bcc9703de07e464e4c97992e07cc6b4514d85a20b3c47250d5856e28ba7ecc12721a93b0e1e08fd888c33b0c230514b88ae3f1a8a4c2cb05c9451e0ae80f8a28b09040ee514381320eb28a0c09707593c160148f04a22b0c240174a5da22a291421c8a5ca22b10d488a51078586441a739c2b91ce53f0600c802d1f8144fe8108cc5178e041c658513d84ae0842810d13b20422f7a89dc10102062fda89cc2a7205d44de12b820b226b0be4899c23303d544c62ad82f8a1fb41dc16190fca25f383420c4edd853e0a6c0b180f8995f3b7415e8caea25b0ee422a512b86320dea894cc391b5e07546c951278b062bd2892c2370391448e28991218b06401288ec46b2239447e6df8dd10b86374a88ec3c9024e446e1b78462a233049422f46d58b121b5471b51178b4a44142bf50f1859e278a811ca7b08f629ba751c199204521b64358883059a2242430c86d1d4621827fdd0f118023fec6b05115887e2902889c99f056e2972888c29f221f031c2bf510d8132025c173510584d6441236cc0430db124a6143857e923324644948433123d442e2049109880215fa883c2b711f9438e1e090e2a1fb245456b50f1a1fa43c2882c26d005d440e15e89b690db0b44169886ca12f08e40e4500d887a110c55f4d1f9876403468f4afb9b2635e40e98c3895af2b5c84b8afa93f327e429889f6a20311d475450ff94fa0adc4e150fd83ae074460550fb88ea37b401780d907cd433686690f9856a0af442250f7856e220a866d0cd108d28ee51d8890949f293c15b89889de73bcc4d450eda1da299287ac57d0535279e16782d113cd43ce6df8daf05e2353a84cc437213143c66c28ffb184543be137830a94770ad44414a2d808e038a4bac975057a0ad44af4975947625d24f9ca2d05a627ca876c2b713553b7676e8976a1d7168487350e988e239ba05fc0bf018215fa873c26d0535439623b8ef6a1c711ac22e50e184ce09944f450df817a051286ec4770755436e0628418a1b30b3c62d50d780fa051286ac3c908bd2a4615b8a90a1a7257415a897291030adc44050cd856e21b257ac4710b812bce03e825504192b46579843b15a12bce57a842f15912b462138ad095df43345774acf95e610ec2138ace922b10f42228914a1a310f42228ac2a19f0e042e050cd8876109c5664aef95de10bc5614af395e610bc56350cb88323b6c20950c992c635fe2518fce8a23077c1b185109afb35a46be85091afd431e1838350a18b128c28550c385862132860c0ef1a3942fe2928f6f1c6d2aee18f8abaa16b)))) (q (q (ReplayFast.packedGroup 6 0x3184063821d005613441cf8c63029606d49044543989a2a920aac1311cd231bc0aa80f505d505562a18c7309de31ec1cd836305c2008c00e8131014602947348c6f0e02319c0618c61018e08740158351099e05545ee8c788a8713bc63d870118ce13447b544ef8046007409880a31cd231bc06380c500562d1c2a1853f099e13bc6398f6b23d631d27b5c2e10046007409880a3014a39a4637870118ce030c630821d072e055463c81b51d5b052c63141b580ce183c0da82752019055603381551d5a183a170ce6918de1c0463391e918da0b846354e699cd2031c0628b4715ae00ac7348f6b01863184033821d02a61c0463380510046007409880a3240217cc31380b7005207ac634817d023e0b1c0f0520986de11a422f5201a40231e41ce839918e631d47becf7d06a148068cc8c7324020e5c63a52018a7a47ae1d3836ea333103c1a84f6b803a008c0988f6a9cd3007401181311cd23dae05280a2954b07ac63440cd818a030c1d0839f073631e46398c75019a2a92734cc7b018631840a9870118ce0144033821d016e00a40f58c6905623bac73480909dd70314061802b07420e7c63c8c73019a0d2a734c60502451c068f687008e772d1c09880fd0b464662380c029038d087610e82130052071c10e870118f6089c8f54701843a084c0148e68843b007463381310439182609880f889e703e462f441d83aa1cea0bad1e518e905261ce814918e504c65ce8131241231ba0a4c3a1073231ec63a830f083904c67b58c5f18c602ac0ae8c6100ce059463c84f318ce088c0288149012e2d1c3808b1d18f631b42a883b30b6e12349008c73073a02443048eeb18d60bc409881749dd715448c9809707663bac76c520982c648169028c62a36b02bc63145fb98e2380c63944f3973a481c0508b470e022c7463d8c6d051a07342fd84f3236947ae8f58c6ea40f318c5ce9205820e317a901cc6918ca31ac10481ef10553dae0838c629cd3139c0e447018e022c7663b87058226318a380cc6301422d1c0838c5f18da1c04633828d039a17ec0e384eb08020632380ce69020e317c63685b7240231cc0558149009a058c637822702ba31840338e770c26194c0b28f6b0e020fbc38247018e020d1c0308b1c8e0b11543828452a403101c781834b08aa114c18891e388da0faa7b5c4cf09a219246394e69874239a463c81651ed539a61cf83a1073631cc63c91bf18e917ee0e3802901f506fe706830718e1001e8f183ae800b055c0278277000a39dc7348613001606fa002c005000e17ea7fac06902fa47a47fa51ff841207bc0eb882ea21f031488751fd820e47ee07b8c5ea3f30d5c24c8c76a3ef04ac09451f5829e08643304eb980d2087c73b421d842e08746358eb918d147ce770834aa3e331b41468c5ea3df059407c51ed851a31b28f5c28918d931360348c4ca3d307545ce51e789a20e7c32986130686003c00f51e586fa41b28f1c37d18e145365a385c0a01b058c07e840518ee0d5c5ce4f9b89a20bfc1cf83469d270adc7494ad789c63e6a544c51b209127de56b894b888a403215fd1df05720afc4a5491393ee2a241668a2291e727dc16882cf13d9239e8a688e711e60b4c489514da29a23c416689089953353c5f7810b19ed32060858111022632a247bc2b711ed31f663e81f503de320263ecc7d03e634128f0d1051e411e3e8f0878f01aa1e0a8f0c0d101a6234a88cc46b2231477e15e82c3056e23ca8eec2bd10a5476e19783a308ad201640280d50f5d476606a80d30f6d475e059838d075943c6878817302de1dba878c88b02da1de27d2c2d121e12a765388a1b059a2a72784c847105a2232769c2c1056a1f32698c335005a3c2268bc3b9208932de28c8d1684c3098465b4d1788e60c9c8ab4cb580da01c47694461813601cc0378460991f1a9c1044c8d83ea07cc6664bff9a92041c68b46bd80621af25d3cfa5196904ce6468d31026632ea5d2c133191d2e8e5d28bff174607bc5d34bff83e607d45ff4bdd891611942314bd197ba2f4260cc3b9088e10625fec3e106692e965d28bfd03f2306230fc61f04e541e62929078a3ab00b4015826ea3a7145c737403b88e60c9c01d869aa09b41347e84ea58a3a37fa093c0850a3a049c092802f22c63a947e151d18a363caa5aac51b065a2d528e7c20f208702c40444e638b0616042834b698ab62da240ec81d033a1e02493c8511372066c46b4835906a410c49348b19cc622c27e4c37b1f9212f28e6c55b0a0d472e0878111166547260cd88d295ef160c2c28af7114e06744cf51c7809206c40168334a38b458c17c4c53870602cc1d746c18d8212d20ddc21703752c7600781ba92330e2c780480b8b02161483b85831232067c57f8c531639166640580d50f69135e2cc84d6a387148c2a351c180fa0842351c23d0d453b8e2c28ee2a37f100c31051bd8b0a0a6c14f816322221c3407c51bb9e5e3c5a738c0191ce146e628d8210a36f11cc19383e498b30c6462c4c2d88f236da0d0c0ad042a05e401981ef03ae092c61681a0a36b10047f44bb58b0a2ed21ffc59307fe17228a4c475229146ce47f88cb033a20aa70cc3b91e3a0f940238e18a3633f4c21c904ca35f3e9c236844721eb011c1f24d358a4a1432644d0f51a6a3222758c6110c26182c3188eb0a35b02f4060845ea357) (q (ReplayFast.packedGroup 6 0x31e42028b1c8013085c5ce81d5073a087400080a500be0022003c00f026247b407b4001819a00046398007099e0d3c00e801f043a31e200fc40f2079001e01a8c7518f60004639813100b200740288f6718d2142402b8c67003e001c10b8b9d03aa174430886190cc6192c2998545075e0dc41b4401d806a31d4035800118e6007c02c800700ae319c10b8b9d03aa46d4098808f189a009400e408f800e015c6338217236a00d463a806b173a007c0008c7303aa06fc267834f02aa31dc2039204804b007c003805718ce085c5ce81d5236a003c098860f04ea0092028cc6f029e318a01ac00118e63ce4267803518de00046398621003e001c8da805718ce085c1f7800518be10341878b471c22003c09880f7050e31b201ac00118e60c3c00f8059173a001c02b8c6703aa46d40988f6718d20d2c79c84cf23ca17447fa8c711cbe00d42ee841d06b231dc20391bf18be056463c401fa40e0004639800f026203e4207814918f1000600781310002023c00f4001801e04c4000827523f60144091400182462e7400391b500ae319c10b81d500be033463d800106aa31c407681bd02e903b6007813107de03b42794123801e04c400fc1231d9e007a02fc4d102ad007e00f8397073a31d402f8c78803f001c02b8c67042e46d400f815680bf2e740be835523f2017a0bec00700ae319c10b8b9d03aa46d433781568247048c0abc0cd18f5048e5ce800700ae319c62f821703aa46d4098866f073e007c1ab83ef07f631dc63c84990915017e638837d0759015e02b823118d208e463d8007168e017c63984ed1d56383479c831318ea1424091877b2116062c636412398d208f45ce8c650412075c091405f80be05d402b823118d208e463d850900be08dc6378007236a08f40be815703c60bc4631417d973a075c632815783023d9202fcb9d18e20d5402f8057046231a4003823d02ae1dec8ff8c6482af2e740da8c6280bf015c11c8c7b073e08c46348069046e31bc1098007236a2e7426784e10382055c63a91e518e200d417f835500be30ba0abcc7b18d201a411e8b9d0a120c0c02f889906aa31c47b28c650412048e0f7883a80bf133c1cf91b5173a01340078131168e075c6328c6d1eca31c41aa8705068631dc32981231cee055c62f405780ae001c8da8b9d009a04c45a38e6b18ea01ac0be8c7300be0e5c18181d7019a31946368c7b1f0e3994353828d050a0a3c10d84cf09c231bc62f857f02ae39dc3298343068e1ac41ab835507de31e463b8c7123f216dc819417d80ae04c4051802709da383202fc057026245bc0518c69019a31ec2848708804b09dc8fd400798d604c4003802500be319a012c22b09da009202fc55b000e2d1c17080cd18f604c402c8eb518d2088402f86f706e208ec0be825d045a45346378381071231d4638839b0a120c041b386650cce184c31386450eba07941698536800f08ec5a38c73019a156c63d83af00be001c0488371073e2e741148c69229a0e041c48c7518e214241aa83671d6e0d0a003c30305fe001c63a42e1875e017c704423b8476319c26782e109e231ec2688c731e72156c37b8e0304b6017c77b42e18ab608ec63384cf05c23b6463d84d118e6380c2808f390dee017c28c839485c308ec6338251099e04c40668c7b09a231cc35480271c1908ee267822b1f1a3e3c2ad825d041e146c280418d831a072211ac21b1ced08be0078608843b054463141b5820e47c20aac35706b217ea091c0f901ee10042048928819b2e746368c63001e04c45a380cd09ba138c05b8c77020e47f462f8287221203e2066cb9d0aa231b46318625022631da05bc7051739024605a8c4680bf0ebc23783b280a30534631401f89a247a4004c65500120d1a00ecc6f1ece31a2007cb9d240a087405b802b01863184033801d02aa003c63d822f047608d411c8c6b18de31a463391b50562014400f805f18e6466463c8f7d18ea1c441cc8e5a80bf00740078c7b0472319c02f823518d208bc63591e91ca209d409880fd003a003c63d823918ce08d4634817d043a005c1178c6b23d201440618c61047631bc15891b5018a055403380c7016e00a45a392030246181c3028627012207841ce81ed18f206bc2088ec680bf00740078c7b0186318411d8c6f046a31a41588155016e06d4308401f801e31ec06380c5168e2b5a007c155003a030c6308067018e031410e8b47001e31ac11582e1003e2e7402f84e918e5017e6338051073e17b40558c62803f0b84308801d001e31ac1158c6700a2030c630822918d205f40aa8067043a03342f6834d18e6007c02f8b9c85c3030c630801d001e31ac1168c6f045231a41588155016e06d63018122801f003c6338c6d018a031c014828d0e76072a007d1e9236a06d463c83a102aa01440618c6100ce087473b86530be6395409882e118e6134400f860f001e09d41a383ef01f90b8606380c500562d1c70841bf8bd617bc2678035037d06d601581b5073e3bb463941b5a36a2e740aa805101863184033821d1cee00ac0988eed18e613448f3860f06ae09d470a8c7682ab030c7568c60803b318c2778c7b1dd6030c630814b02aa0b84011801d0262028c052870118ce0874014854282ab0554639802b1d9505560aa8c7509de31ec1708023003a04c405180a51cd231bc3808c670186) (ReplayFast.packedGroup 6 0x1aae28a8bb48d4f0bac061854507de196e24585d3812e0eca26dc2d304d2174a248c6970da6324c4eb84fd09f627144e6885709422e847e788dd132a145c2348e6e85d70bac4ec84db0922275c32d82cb0d4e27d415180ed0ccd1a9e4ec86e51289196e4ec82eb09b6273424889d709fa27142508857130a16042e486e10dce1a443458ba11f9e23744ca85170cb51a2622d84188cb7261406189bd088239046ff87b0892326144e680c3137a124406189bd0b52140c891816f0f61136e06189bd09f626144eb843f1c450bae17589c509b6275c0618da71379136e4ea89d909f246a44e642eb9366215c17589a5130a030c4de83b90c82275c224844100c2123c344865b06c20c5c18d861113290bae0618f191379030e4c282eb09b625143f8875d13ae0bac1518e391f661134061866f81c2368a26dc2eb0eba275c2c0866f13aa1a9c4d989d90b2a1aac29589cd09f2136c237874e89b727143ae89d708963ecc26d82eb0f62265418d86e3134a038419786f68dc711b402a46a787de030c42b82eb0f621d744eb86a708f21b1407789a5089a38aa355c6a708f219bc71389d489b71d744eb86a708f219bc4ea85870b42167c2ce894513b226cc4e68b070a561b8c3498985067e136a175c8570d4e11e433789d513b22a444a286ab12e2256c11e82431d0223740b382eb013208cc7e183ae92b719bc4ea86a708f2276454889450a9a1ad46f98e330dcb0b4c4ad46ab8d56091c79a86e495231d744eb86a7093238e473349f592e20b3c4ad49ad84d238b2494c44d07cd030e35381650ea211c407c80c30176050a44ed1911d9a0f9a44cceaf05ed1d763ae89d890f33dbc2d6475d8d4e11e4396873118120b2c4ad82cf12e20be415c88dd090e458a383c4a70d351a9e42b8879138a19bc4ea89d90e0e107c35389d71c6e1b442ea854d047a197484488dd113a2654237851d1bf2161444c875c913b107c4c287638636359a3aec7b10d4e275c43c89c50cde27544ec8707083e38dc36885d50a8e1484365875d12e21cb43988585134a038481a80d3132a2d2c5a68763054d21e644e88790f61227644e89078a36449a44ec66f13aa1a9c4eb8707083e237484488568ebb19bc4ea86a713ae1c1c20f875c9133021444ad14f04211a9e3838985089626cc22689a5083e225435386b90cb60d841af831d067e271427c89cc912b19bc4ea8707130a112c4d9844d134a107c4ec88950a9a19643399083132a215c237824311ba225e28e8e6e912b151c29589cd10ae01841b0831d09f2271243fc175066521e62c182c711ba208e28d880988ca1702402c47109391d8e16f82dd07491d7684988568e9f1ec416385c10a3a237239dc4a109ad1c463a785aa8e0f1c1c24e47098862430237bc0d3087633ba36ac55b05f519be33784650f621bdc4eb858117563f6a337c6f713ae0e8c4ca89850cde11c424e8857083e112c22680611366269418c86d521051bde37b870788e21d4237bc75113b219bc24e841f0dee261489189c50746265462c8ee513491bde4c285130a2a145c4e2899511ba0c6c37b86cb0d2242c2382c31f1c3a1c066da84b48def27642c484450b551a9e03088568cdf0e8c4ca866f134a261418c86a713ae12144ec8f2d136519be2c2866f1e851a9e24286a68dab1d8c33b46a7930a1a9c358c4fd13891a9e4d986a707462652353c4fb139a0cfc250831b1f9e1a5c32f8857085e3682338c43918b119be28b86679d1e23720c3c18709863aea332cbff1861198e0e8817703f202a401c8eb08c9706640cd89c68c8b14946968fd08c4b2c9c2a340b78a5602da30cc445086210f455e4613a1322b2c55f842f15d5184623983e486d30f841b4460f80d2395a304c04717f90d9e1b38c7d18fd181e25390448bf7475477045ef883202ec86545eb919e0adc47a45d1853a0a7c11b818c8a8735146868107181514de2638500861b11b4737405587723c741f28047066600ac1868307082610640b280f700aa1c32299c2b7120d13ce31d827289df0c5c8d544e788ea051a271c1ad0362145c74e44b7880a451a249cab9158a0c6c570441d856e21fa208c2b710f1103654889da879f293415b8986872b10148c5430389ce45f2094c12902c21172147c28f060622721b4c0471bca0cd21b3c07518fa340c0fc8d1083e701d40f98c9a86cb26041a1c979063e25ea181c895051e0c6444b428f8e0e2252146c80501a603444d142878a4a42a211dc2cd05a62a5a11cc39906c908d60a2803f028508c628b8bb4845f00fc044421d93ce27d20f2c56b1c11078e0f181e517da074c6a141e583ae07445f541e39a7a2fa40ea8d3a8383164c80b90b90ce21b9c0808492837f1a4431a8fd5096d06f618f84b480970ca402541b58abe0f3a0bec51d042105d6015801b01b9055e0ab80d301aa1eca0abc80901a2269a0aac82301a2276a0a4d15b029232ac0888bd48293042c0828bbe826315d42be829c8247448c28240ed84ae0bd2066c5170a3a0eba05bc4a121c9023e05a83b280bf407c65440598a36133202bca67056e26b2028c31706c61d4a01ac2d304d203bc21886d4804b15ac2e0401f8572255200ec0b3010d003e2bd8573053500260578234800f27dc6754001a40e000405a822f000e31cc20380b718ed001e5ce8c6b000e319c11783ef0012))) (q (q (ReplayFast.packedGroup 6 0x109463e82b71316261c49b82d3140628a62ed80c29407107c1669076884b324c5238a41149a278c4a68a510b2a0b1474187cd0d96280c20f842514ba290c242880494071a9464a8f2f147e0c5c3a983631496149486246a38a4a1a8a44cc6ef113220124f8c41f14ba2944166cc67181108ee16689f1059a08ec51442cd95c20b347d28a029a47348c62181071aa938d61068e0f17b938ce7c581e89c5724dc712c2b713c5388e63e87cc9c2b0ee42f44e098b7e0842396d1ad0e5933d68b58df51a82042c67a4dff8332066c4c04df5a2d62fa26f7c44d011e16dc17d4da19b4221226f6c3eb225a20d26f5c2b70ccd369e15382fa902b20541994da1833e20ba646cc8d10dd357e058825e9aaf1a340a14d43a3aa47ca593c5790afa2c9a0afc15f23260e3c7cf47bb84ca0b143dd47f9858a1fe269ec099075d0f6e1ed82c5058e233a1edc7a305861e2a046c0b10119004e00983da878f004c1e3473180261cc254bc013152d1b9600986e49133004c44c41b3802606ca256c013095917a600985e89a77004c7354d2f80264712696c013222d345e0098f109a23004c8b14c9d80263272685c01321f50e9600983a49a07004c8824cd380263d9a666c0131d65028e00980a2805f004c0174989802637b23ffc7ff058a2622655c2b712fd32a6145917a994f067443741bd8ac606f2333c2c311e9157618f86670aba157c7d784b4992b40d478b4ad9887a2b623a6c19d0e99324e6428c7e991b0adc4244c8585720adc4674c7f91ea0b0c4a64c7d856e357a63dc7cd058a253263cc51d010a083a351c5d50d46152263bc2b701852b6681a8d56958f291c15b898095772b1c55d8ad898eb119424e4c7386421842638c0bb01f131be88780f898db12946534c6b9b96364c2688dd298d311947d64c6788f22012632c1b70041318e6698bbd03a63332630c23d1ed9317e5ef8277188531662338f28989b42ac6714c4783c64694089810922d607445e74c2f83a6342a60fcba3192e042c1b3408b811605025ffc08502f92ff628d90e897db45a468e4ba787c228b22ecc59d0b7109e62ec8278924f075c60947958f2a404c46c47998f320b1446f48f9846615c225cc4a1097121e62938546906b11d41f643db8b0a02fc1ed873084f706dc13d4135906a249a099cba7026604d40968c848c8f0adc47c460383de32521e4c2b712f90b6e23683ec82a7054c16d82b10c8e180c09043c787920f1a26cc47102850f1e1e3802e89731a5432e869f09720d740e984d8836b19cc0da450d8b5a1b2c352887903de14325f2c3911e012f7602081b08fcb3dfc15e87e4964b0aec15b87b495cf0f840704adf96422c9255acab515be0c745734bb38942067425c4ba19bde37d47214b9d858a0b0c73d4b4d858a1e423aac7550fbe0ae43cd4b4b991a000222cc069042a39da073c45b01ce11641f34b4789423f3a593d1f309e92c768db85790d35267e58e9095133d2c76220843712f52bae10d91831c9d046e220811a95c33e945284acf894a135a565c1d5051d2afe0848bb2901b476440680d113552af67069058957304c411b86e6952f02748828a9681af24cc3dc80d713c92a9602484cb0dad2a5e2d38e6123c12a4606880d312a126a61dc8f408b33166406980d1135127d612f820893b315ec2e847e5858a1f924ebc223043e36022b8c5770ae215f47c049d5983e273615b82c50fb904a60948462938b0b4c73e49bd85a638ca4d9c9b312a60aec3d449b3858a0adc3e949ad8b26405a4d2c5851a2d26562d09186872f0e5c5f2492988da24a20f2c46f03c926160ff9070892f125c8eb42bf83da0afa33fc4730cfd231603688c492e3095c8c0495b8a2e44f24a2c4671e1d24661dc91ae91bb02cc48c48578a2e44da3d8c26d2221094e28b8252820b041489d46198c322b3a3b0c26b20ad1d76183831107d51cc60228e348e5b037407080471ce906ce022802f01ba3da40d9832522911b9e2ba87608a6b056c2e185348dcb036c06c84ac8d4f08dc0e64667863e10d48dd40c38186399a2c5d0af1bd50ffe22480551c890bae28b8ee2824f0b344d640c3818626f409389b3085a26144ec82eb13ae030c4de8127136611ec2c9864085d7030c2c583ab024e26cc4ec80c3137a11ec333894505461a9c1758f4d07fd0bae3338945054603a409389b313b2164c06189bd08f60bac68f46a788d2049c4d989d90b26030c4de847b05d60ed422f91471a3d199e2348127136627642c980c3137a11ec175827501de199c1da845f1ebe34bc2db8fb68ccf049c4d980ef018626f44ec847b0dca0ffa093c6670dce275c353875d0f62162c42b83c12232438c1b6847708be1cb4398851d010a458c09382110352141a164c2c90be51b9e3ae87b110ae160423b86e690af030c2c583aa8ebb04ac3a846f781de136a2c5c667130a162c11889a48d63145c12b84e32279162e37b858b13ae215c35880610e9f0c7484f458b8dee162c4e28fcb1aad162e37b874f0d96162c27b89cc8e9f1bdc3ae874f13291d76339866b06320dec1ea813b22461ec23a7c6f70eba26947e589c50b06448c234874e8ebb199c2c284731d4a1d3a37bc0c3088226f2373ce090ccd1b8e2c684351c491a9e23c89d90b120baa248c09709150bae17589850d4e275406189bd085a0fbc247868b0921) (ReplayFast.packedGroup 6 0x1fac3f183ef10f201842a38bef0a9a0d841af816b00120bfc82e471b8482248a2ebc58f0b5203542eb8e47062e065482442d7810a453c5ff42d584862432164c2c9110e424c87c42c9814e28e4095858f0b561b442ea889112d60afc38d871d03da25dc43c85db217e0b5416b82d304920b224b5c2b7014e28e42c785ab0da2175483f8a3c912341fc4484887814e28e2399c0a706cb16a428340a786ca1ccc0534885888e30e2399cc690e651d6e06a875a901f1e844b5896302de400a399c58f0b561b4c3458733057a0b0478a87aa8e1316a422a8709101e353a399cbad0e651f9606d80d91a2d15c68a181cc807700ec34d80db01b232dc68b4365a246029a12cc1d51b51049e28b809904b215c4105411b858a0392053c0a7110a330c15e8884814f2214053811b0b1e16ac3658691057a0b043ad8fd30f45046e2c785ab0d961aac3f240a7857e221405382bd0b1e0d92053c0a70b1e16ac36586911fa20c5c44286a507720b3415e91ab057e033c72182b5024e221c36985ff02e6046c4a6488792fe35fc4c74127909635fc42440a7910a029c442858f0b561b2431e8887057a396c09383658b561b2c3488fd10d4a390c6ab8364824f049c46590b31089221e17582be910b22142c785ab0d961a446708f950e660b147bd48859c82163c2d586cb0d223b4c35284a31f2a3f440ca83170a22163c25188850be243244b24885910e35fc4424ed39ffe3e54416c82d1e12066c46647e58d223b4c6bf87e499c333844b64f1781a603543d14f1181f603f401480a103d5390e7d884a3209a25a60ca83170a21022e07e8f5f22fe025c04547098e1245fc721481b92d20b143f4480f9036203a188c31107c912a625384a88abb10d42ae4e8b8056447233fc3bd0cfd2a261088e8b041d198e10b86628123156c04843ff8b3e0ffa111c4f7151107ce11e81f2843f02bc8fa4005844600120bfc21f02fd31b62cb8c6c9aaf128c7e88f951afe46c418b81950a2226325d0d17f1aad144663c85110ea51ece3d087b317421eda593c575164d388e1b78e22866f011c19b4f0f9d061a8c3684f0b863a0c6c5294eeb832a3ec21a4c02b06923baa530c9a7056e29824a8c2b905862572469c47121be3bea323c64711a60ae44a846478586191a77bc2d312a528e677b8a3912e53bde15a8fde9c83390451982b712d93b3629289ac974314945d0474b81f645fc1df874a9d8f436c2bf4d339d9a1e0c15c879e99230b147f2486f858a3b1c3c247c7858a1f1a3f6c86f200e1fb2643c435134128d6785896e92270adc15e8a3491e723cc4894ba59922321c5d28d328ecf0b141618766995732ac3b382c30ed139ce7398f5491cb239415c82b71191239647282c312653bb60158eeb8786432a76cceb31d9f255c15c88d8857f477c15f8ffd119914d61d085349d9b0b1c765c2bb11953b1e161901a856712141594ebb92023a0275bc51d1dcd3ad66b18e8e93df0adc4f74e8f91be0ae44ae448989120aca70ac5851c291e663cc8e8f058e1eca3b7c847058a1dba092c5a902493ace15b82c311fd3ac605d91ee9d5f0c9468540df817e037a756c0c705393a760208045028d31ee1928c7a9d1f0b0c3cc4e8191b60ae44ac490185860adc4804d63858646322d7c5af0d9619cc31a8d6304e539ee15b88729cd70be472fc0a1012e09722e8c5730af615e42c185d1017603e405081631cbd107620e88589cd302647804e67816a097263dc4a7065a31ea732cef50765398672a80dc8e43451c3904e5f895607240074e5b92d20ad44a94e57a1aa25a272ac5a7225d39460b687ee9c8730e4675810d1a9d12a62548abc9c830ad415e8956835f00b400d81ae9c5704c40c64e238776119c09480bd08c520ae6aa82b7058620aa6aac845057220a2655c2bb058e20aa653c2c510b932562c2857e98ff16141dd857e98fb29740174c7b8b0a26246964c67946e030a0b0c48b02c2118a372c4750af21b941f34af384162f7410649a9923226a2570c0f501b9297687a83e6949b246422389a9866626a2525c16701451b8e23d86e2948f272c514c2b71509271615b89c690df0b04162896c8e4302ec13046dd85be028a321c3c30bd110ae03f8332884b033c8d543c9824a293a159c46d05650b3622389a88567111c24e4125824a388c15d812518f5077e8c58d1c824b10940928231192504961669115084a1cbc1668e2b1d2a04942358e370d9237cc169872108f209a4365864307923cfc08e82b9056e0acc46781df0a2e095c7e18af307590f2665589c507910496212872f059a3a545238a41148a28a416586dd085611e4521846b1e7e049471f8f590aba28fc7e18c7e859b1cbc21282cd1c563a544378a4d083e0a9c44c486f8b1e0b2c1698741148e21bc5254a4d9c6e1b2431e86dd08f220142238a4d006a0f22526ca431c5a27c6132894c859b1cbc2128e2b1d2a27c41698a4d083e0b32526c72108f220141d184531c6e1b2c33582b706ca25e41ba83631de127c652389f1059628a63a08c7e93e329044f884711c6e1b2c3358673074628fc18f837b216a0f52437c8f5205221ba501c08508ee0512212ca4f1cb238ac21282b71316261c1698a03083e0b34221897e94070b4c51444259c561094523894d0b1e280c1dd91ab062e329c7b94a03819e329c71e4425949e)) (q (ReplayFast.packedGroup 6 0x41d42d586cb0cd634cc4ad80750df2212c89588488df3095c27b86bf839616a43c1469f91ba256a1edc27b0a4e163c0b484f71942072c449869f0b561b2c33982c507b61dcc3b883191b0d0f6e35f82c3058a1e2c3c6831907b51afe12b8ffb1c16249a34fc439086a1fe2293cc6902d305a43e3827b02d2149c6ac89a68a4f05a4293858310461e62293c58f0a4e0b140b48799137e265c3f489868a4f163c0b48821102e1dfc2d684350da21e6434f8527103e1e244124527894e01643fe831715d505a60b485270df20b1435f8c608df31e7443786bf8b06208a293c16904f6149c648893a8a4f149c0b482c5127e313449c84350b621b2c33586be8a4f05a42d487bd0f8610d42d88c4d0eca1b2c28d823d0cd61e5a0b4c169058a0eac2c185270586208c3c645298b52149415390688a4f05a42c782b705860b14293878687b72bac1ed45278b5a1b2c335879282e30adc3ec41698b1e16b436885d50186332c061889305da163c2d68cad196a05a455d85ad04f60b1c2d4907711b6129c0b8831700b2233c18c8fe682e31b4c34586cb0ce619ac1ea813702760dec24a898e82d3030c369868b0da2175437c86fb0ed21c4416384350a8e153424a85270a5205c40b48e4e996b030c2c785ad0da2175465a8ccba0fe1eda65ac2c70b0632d441188d0996b16b416386cb057619ac3c988ca91b716b4365866b13261e4c46d4cad84f6163c2d686cb0cd626343d387938a361e4a3e3c7c7128d324616287be98c30b1c4644a53856e294a3dcc2c5056e1ee262bc76905762112182c39d060931364378c29a0362322388c71110a12bae2d886d10cba359a3c9cc610b521e5a35fc51b0b52251c3b2823d0f2d09ee35f889304f616a43c98c4c8fd316a428d9049062e16b4365866b02721fa23cbc21100ea42341bd479392e2095c0c48783854e3fea35fc6bf0f061e1615b876c8f070b1435f4711858a1de235fcc2904f607b444982ed1f82214437c86fb0ed2210c2d8858f0da61a2c24a816902e21afc11888588d7f16c4369868b0eca2bac388427b84f630a435f427b98521e4c6268c57112632ac3c185b10d9218f427b82c505f21e143cb82cb04f51e0e765878298af0b0c6994c4d98520eaa620cd791872075c6d74c3f888a0f6a614c583173a146c7a14b9d973a34ca3d5c43d0f4f32443d3479387b610fc614879305861eaa614c2c7058a235a11dc21d04760cfc479422f95c608bc04c81ea984f456473481ea958b111421e8ac49593111421e8ac89843119422f4c119b0635ac0e98c2093eb137c82c409d80e201b4049809d13e92fc61f88c1103a230a20fdc24303f52f667078ee897af29ec531842114dd2e8e0c48d0e96172dcc17c40a38a2e028a55dcde92022428a551d17b0e811afe05a83ac8a971afc2a549f393e62aea080c10117b120665a58cca8fe72a8c3f9817310311fce55187f296072c0c089810917ad2c0e5f8810b19f10d9e1b3810317452c065818b01184d2c2619f842f1b952c0e6eb8c3f06ae37620a4c0fb02912c061ac835318812bfe7dc83c708bd2ba65f78c4d1a952a761e19024945f2ba45818b0093cf02642a0421d953a087416989e7145d2ba65858cad16112b8e8e7820a93e72b8c5748afe93cb27cc16782d113c92ba618c831d15d12b8e18d831d15c52a8e0b7816d154531361aa8d4c984f310c1aa8dda981f3e041044b9f9dc210624d4c447059a0c1c4d4413382662e7a5fbc5a31c2e17ba5f1ccf30c8600ba48fcbb903a22eea48ac9150876247a5d6c02b06692e961f285bf0999174625385d096af11d423b832e8d5345043544b0f8a2612ac26641338266074c5d24af98206346a4c4c22d04b9206e3088cb713110ff61fe881a95ab30441a98c0e959b3a145f182f8924f249c8158c0703aa35c2493cd89124e359251ec047066928ae51581d5189928ae66c81031a1d27861c3832e92d7132c698496792ce304a4b4cdb303aa259e6cd83551b39258e2e98e4b0765248e60e8c5d0a12315a312c5250c49243619383aa91231464773488787f6373a40dc81b1b89219643280ef11492216030828e8387070c8de413982720dea43cc879159a2b0c2108ad490f321e45ab8423161d21e66138af8903730e41aa8dca901f34a45fb47eb9a2e340c386427f877609fc18484628b973d8c2568d2c87ef2ffc63c82291f010c16029830507ee172a3f4c43f092a38846f847e78d2219cc25a85638ac60f4a3f1c435092906f60de8e2e8f9701c4036820e8f67128c7b889691f291e26252853109ad1dbe28d8bb48e670adc515471d8a364482051ccb5199a4704051470989461b022ebc3170bad1bc61938c588bb709c47ca45d78a324122164c2d30bb509fe1dd911a814f029c222872e82d70b0c06140a798ce029c0b582bd056a24ca0b5c0a7126a0adc4f040a7814e0b240b582c1057a1eca0b5c2c90f12221c1648733014e163c2d586d30bfe1b2431e85a902d609fc28d858f0b561b2c31a85a905521dbc07085d7058a259c4b180d300c22efa2ebc7e70bae1e8213fc2a90ede09fc162896300c2221440d80ef022e04645ea812d0d1a2f9a13fc7a10fc6099403088850fd203bc7168bd50d1a3c445f38c1b05621f2a0b5c58f0b561b2431e86d10baa1a7c32e85a905521dbc851880f04ca0b1413f86f10e12) (ReplayFast.packedGroup 6 0x4962d686cb0d2212f418d8124845f08bc5444723863e0f4a388c05511251bee26785028d9b0c6c56042c791aa0b1c3d4467187ce297443f83e4803f441c00f464b8b022a72321c46b15fd185e193881a84ff119c13f43bd877a31ca013c0270c8515860498d2e8a6b089c29a444385da394221ec4670e5a3cc21edc35517190a1e325918e84cf0a1c5d441bd85761da2051c2c50f0901d6132826710bd015602a8039014601d451490f7033a0adc1ed8a7d0946110c38540758146015487b807500aa10f4051819d056e0f6c2518e3d0e16033c7d3843114e101d6051805521ee185c21e80a300aa296c0ce82b714ca0c7c0de84bd0d961a642d6863b0ac209cc7e480cf00ea3bea30bc0a300aa157616284f1856e1f8221ec0a300aa00e45144197856e21c2051c197087a028c30b443d887a015401c82871d061b4c34586d10cba1b2c3358691058a0adc60187cf09e21f3221ece830d961a4402a8039087a0a1c2ae8671056e06747ca8a568ce33a0c36885d5114641fc450455d9d061b442ea86cb058a1574338907f0ef919c6348819d0c5612f418d87fa8abb16243bf8cd7104106f634881bc8a5b0adc16287ce887b015430b85170a5a1574772858914a610f406a82b70b5e0674438455d8a5a185c02a85171dca2b645fa452d80aa00e4143c2b7058a1f5a080ce3f1f3d015608080391396266c02a89c3088616c43658691018635fc4c540558a5a040401c89cb133611c40618ad913560a1c2c3858d136e111c02a88988a5b0404124c2490f6d0a1e7b8831b1315092615d8960820304040cbc03906c9040630b8101032e028e4b882570df20be411982df0145065e74186c91be61b442ea86cb0d4a1a442c481ed0ce215740618f9504621bec42587230f4a263c4cb819705761b341438f1b0a5a092237dc691018635fc83f8986849311fc12487568abb19c42948be10aba300a338ce830da2175433880c320fe2752338c5171dca14a45f086710e5514a63d282bb129d040630b80391d061b442ea85290202030c83f8231138d0a2618c8d66820300e474186cb0ce604044e38d370185040601c89911342214c12b8741205e0cbc4c0843d05160a2418c806103c604041ea45298c2e00e437c89c70a52030a37cc5a9227118be16182b71211185e73986170c5e0b0c47b82c31d061b2c34886f9105e35fc41d46f985863a0c3658691056e067425e831b11e918be30b862f10563a0c36586911f42030a278cb4709e118be46888291d061b4432e88cf088a1d8a30bc0391db113c621f848f063635fc23d837506d60d6a198c19d11bd06f618f81bc838716a487e4169854e0bd2091c1cd046e0bd202cc19f107100e62d481690072048c30b84a700b213dc04e833116aa0c9468185a5094e0aac0e18c7a8663048c253861700b2146c27b803902d241f42d28a89008618bc1988ae304160c1c03e825f09e2071427a46f38de60eec696461780720afa091c6170b52048a311c2b512c908be01f822e8c2f00e444945ab8af21f948d540718af2276201cc0710072448c8ca403980e21c4412a85a904ae146c8248f0102d2188c01c80710e22095c11e8ac521a23c6c564432d87720c9472a8223865a0c943f540718df601c40b485a90df2048a038c6fb02d216a4388851b0416185c03884a70b4a16ac1114711987e00e237dc7110072434456486fb1a6e2b12388c0390b521c444fb841f05f22014165847918122b22388c7ab0071188e3118504819711d406d81468073032c2c180390a3640121edca8f018500e60659123007208f475a8e73217e07ae1ed80c2819700e40b480cb094e2e7412a80591e0207ac311c51b041e01c425380590b4a16ae5aa83250e2107ae5ce851b0196129c02c803904aa3c04107825120fa07aa065c0390b522e7412b8504807300e427b86230b56032a317c5a520fa0cc41838e89197213d2065c2fb02d200e431780ca8e23340c63f46f985f618be17c828307763d82065c6230b5205a401c862f09ee41241d585bf094e160c17d82f905063d84065909d08b63b0c318c453100918be17d86230b0605a401c84f70816129c5168ff30b4a22a40218ef506623b7c183828509e9188e0b4803909ee129c5ce851b0416084402c8fab1e02010c31183251a063a242d28ef509ea26941a54623a0fa309a30bc5050a36084442b88dd161d00e62d480390a09149e1dc8f1d14ba149a01cc513176a00e2293c1751cc1093e37c8eb48073149c01c81e9a2460eaa0d2d0e723de0a6201cc5a900721bec28240398b5214142d4852708ae32840f482ed0a8a000c07084b3192e1e3c0008cd119ba338c01c8179042a02a412786310c5e183430b8e930349149e63485268343068415b86228db71b6c83f45ab8a3616aa37dcca110ad1be637c82b7058624048e189028df3030c8e18e808d7f2d5475745ab99820eba293c5a90a090f6e1618e8c84f741fc4cd416982d2029c2d491951b4d05a68918168803f007c46b416982d209ec1ed8ca10b56149c27b88930d7e1dd2293c2c50a4d1afe12b86be8b5709ec1ed87a68a4f05a413d83db1942224c42686f90f4d0f6e293827b07b605a427b8ca10396224c2d485ab04ae0b143c1876a8b57149c1ed886e8a4f0f6c0b4884304f6328444986f918510f6e2c7889304f605a465083db0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc5b78fbf0db20e2c40c400b9b1e019c6c089d7023e3ae42f9800d0016194c31381e1068207b436c8fbe829b057401f80bb04d6190c06e41218562019c09081530c0a12020a5c03f00da15ec2bb80a90a8602ec5b7890b18de0a4413582a107de101c6c58fe101c60bf46c787eb1a720f840338fbf0682194c75c8e771b02089c65c8d96815335140a58c0a81272e9c6c6407b8c42364201bc0371b2e302c02680b3193200c40328d45016a361404b809316de044c2a1810d1216364c66a8c7101760fbc2038405080210246c787eb1b2a05440a6807b0bba1784327821f01523b441a08d8b1b02363417e82970322011c017414d981635140898d930a86025c0868cd518e2101c05d80a5974e3efa03dc04d016a029404980631ff6154439883cf05fa08fc7c840379816351403d8d93006e36540a5c543021a10147588cd4806f01ec6c98037016a36142908c0b009a02cc64c8d45012e0e840a887130ca6052c7df80971d92150a0a5cc0b1a8a150c0868cd518e20fbc20383451b1d01ee6a28113181500de6058d45122624746c7839f016a361410d8c0b009a02cc64c80651a8a02940a585ed0bca0534024803109960f7c0d781ed00f600dc1b88cd507c223420a6c06518160134330862d0bda17946c28ffb02da35820a5cd4502a2052c0a68d951a7212dc68643df866618241b883df19a92476781891d080e150a48ecc0b1a8a244e0898d92921735146058543021a185466a405189460142484c58320c124163ba80d110990a8668182a091ef11dc8e848db91b62a1a2b1c4bb0cf2158a478c47112b63a7435848db856e2742443cdd5110e348246bc5830afd1b7e36f81ac91a3132c19747f78fee1e8c069897a8fef3c5c06887f687e30fc449346cf88f61b3c4d6423986020dcc11c864d8c9a01e240cc3ad012a464a1b3c27501de16dc1a7836722fe31446ae810d19e10d9e2db8d2a80030d9c0008818917700648d1400788ae001a1a2ced1068a371c2688d8c907f22ec41f41ab9d3a06aa45dc8bb1392414447048bb917a272449648b59eae030a0b3c16719a522a62dc859d0a010dfe1bf8ef088b3112c22c48a79dae0be2451c47507fd0c961dc84490b3e19a485b83251c1a17ba450c19500a922264be82b714851f963f28aab111a090c487487f885e42f2438d123173921b60d481a7005d198e49f893b038224f21f9c88110b5074662883f317b506e610b81d10371092e2bf84c3150505b605781f91d8205b412541bb82ee198c0e881ba90c304d40b987ef8ee63c244b68199121d110e3f7844302de2a8242bc40701f521260248043151120f63de8da08383108423d83b70381207e6a1834a9037160c40f4459890a31d21face711ec902a6054845886ff0dfc86743f190360fc441e81d117e20fd45e7483d980a0fd45e643f187e2075c0ea8d00905b0284416483ba27e320441d8105021e2f2a41dcc81157e2eda41bc837048e090c4854837923a090454c4833884e10b4453481b90360fd46828c2f17a520be5818d22905b025c12f4829988e249a38dc86110d90b5616a88331112091445a42d58e360b5454d482584b602d4066482383122dcc1044821802e2eb240fc5191bf1206e5f88d6e8e37091c38d48178b4216e23fec04d00a630d23fcc3a1073e37323f5cd8f073a36523f4c157101a14ac14647e58fca090449547e5906e091445d47e1a28e3e7a3cbc0f50f2e2a5c0e444ab8a3612ac0d384cc8fbf11a444b47d988f2389a3cbc5a70f2d1f5e756857e86f316841bc47cf8b2640dc5d8900a8f9b0eec2c2903f20c51f2623d848f1e8a2c1a3e3c4c10b550c8e191832b1a051df62d2877c8f7b06740cd88ce8f5706748e440518c8a014428544b9978612e433b47a5848e090446f43318f4a0cc441e47a58336067c42c46bb9dba1aec7c3829d014203e23cdc5a10b0238ac14c400180022d2c0fc8cda852f100414b475d82ea1d723ccc0d10f351e5e13691548f270c744c6478d8876361a2c5c31b0b162d1a194c3bd1a160ca406d83ec8f173b1419983e88f0f2c944af82c50fbd14ce29988e10572257a299c2c30a651e0e8e1908518d91b362598ab5063e1b323bfcf8b15c51df680480bb1db91dce259882c8ecb33ec061472d8196029a0f5c335147a02020e1c9131469060e22b89f71709032e09285a909661cb40e181eb0a0e021412b895b1f86060c06581b08d5706fc0ce8e128a530e2457a450d93ce0eca0f5c1c30e5a1aac3be81ea8387049439681c30b521d940428477028a095c3a082c99c7e3f0a0e1c77303d6070c3bf8e731d6a143429482c911c91dfe3b981c30e5a1454092877308ee16a4153845722b91df67398d371d690f6e1ed8b928ee71d8c1d1872c8ee300b466347658966141a396c72d0ec712cc1b246df8dbe453a140ce9b0502050a3abc1951c8d1cb62d484b3227206b402a4125824a224a351c55d0491049635181250ab91be616287c88d470494124452d858623c2092c751173a3a0c36881250a3a1a8c4ea86f9173914a674186d10baa41fc482450d9d061b2c34882c30186128c7ca8e8f0b121494286412589660492013c02b004d049629481250a5914a62948125824a0b1409282bb0e2206543968dfd0946030a396c58f1265049638881950e5a1ee42c781248e5b1e742c78711032a) (q (ReplayFast.packedGroup 6 0xa221e1c3c3173d01c62b680708c2b01244b54561812e1582244c4710b0a111c16684891132185429482a70b3e39bc60c84c71351193e1a78dca8c8711c44534627854639122f6c2e509ef0adc0ec42e589ee26ec17289c30bcb14c406142e5803e3bfc2ee89bf0bc227044e182e505961d0227bc5dd137e13dc2f089c11dfe17744df89c31d061b2c3488589003e26e42f280c31f2a25fc0ca91b112b62bdc37a45e18bc2007c77f85dd137e17b471c86270c7f1dec0e789708c4f17744df801f1dfe17844bf885100c217b471c89bb127e06dc313862d1386303416981d88c5b1a9c5f58c13021e04245dd8e9b179d189e07686a7001517b62ee89bf003e3bfc2db902e8bc3177427d89be8bbb030c4e185250bda26e425185e10bba263a2f0c01f138617b42f089b88bdb15142f6801e8c0f0e1c44b4605856a07622f9c2bb03b117b60ec8bf90bd323dc1d545e59382270c74186cb0d22263c4e0897f0636228425e45dda2e625fa2e7c19d097a3ea413944ef8b6e308a0ecc1d90bca25520ecc4ef14f629142228a7303b225542d886cb0d2219cc2ee847310ee067425e8e3d182a0c5c0678dec89df07644aa8a730b9e13bc53c8f5314ee29f42f0c05118051776889831d0f1913be53985e112aa0a8c817910683b321dc4aa84ef14fa177453d8a4514e6295418d819d22be1adc2f481d914f113be53e85dd14f629145398a550636255443b819d097a1a5c348865f0d6e17a453c84fb14ea13bc71c82a3083e3f5c030911306ba391419f8a668bd341fc53b45dd948a29544aa8a73063611142d886cb0d22177425e45e5858623f438e8c148bc321dc3968a7b03b3076427d8a748bbb067443b45cf92aa13be15e8a3083b329144f481b712aa43840ce874d076a018430f81d9019e0354068861d22261f54277915e8aef06dc2a7c00b02472dcc0914543a2fe3492290c4fd075512de8538548824b16640928fdc89031d6c3d044098a4a1b3a1efc69b00710f263ec8804878f1cec7a39030874345ec17c4373951a030a1a2c5750afa0efc35d4341833235da158c2c50ff50a861508df71c190a867068e030626133214bc55102b9096612c8c30852b160c3034291908222fc4978199139508fe1de8c7c846b0a540c640518a4a014210fca11141e1f2450541a981a6034449d4145828a08d4052c0b3014904e64a381b710b1009e1b28583004e26fc4a888090a36237a01ac1390929009e01a89a7086a0d9410f8039091a3ad42d886cb0d4a1cd40d381a9078e030c2c185a913aa3a2c43689dd0dc626d411f847921c60d8c7ba8feb139e009c8a591d4847f00d44d38435208108e623485191e55089e167895c806b087c1d58035088a261a01ac21f044e00e401a8239207e11b42c284a70de647446fb423993ba38dc36586a50d9237cc4e78239128a41ec061423986c63fac061403593ba0acc4da8947006a2572113d0d313ba16244e3821f00aa3bac061421f93aa277474186cb0d4a1a442c480c3043e271c7ca87b30661087e47b8eb48433149483540bd807e02f409e80dc83c306dc00541af8aae39ba0c8ca271446148c512418f8152230a0b6cc3d03aa36c20aed1671879054e346918b2122117a0a6c84f033623520a5d0c3106104be6838c01020e34fa090cccf19be075c5df411f9a5a3fa208ec2fb13120bda06fc2b713d902a62958525118102961c780cd1e65024e1c383ad08da0cba03dc55b1ff5019e3b88e0c806f130405f400b80163512006c0e101ba03041f2400b98160434089854319aa364c05d800d0016101c42b877d069d002e0898d930152043466a8543012600dc005863f01c1002e0b1812b014236540a880bb01562e9c00580fb197a4462005cfbf1b1a362c69c87eb1b1e01345b783ef0802102406f8c991f02002a01bc0930226364c054800d021a33542a180bb16de03e4200910b006e3264036803f0bd2345c84d8db70a0500de69c87eb1b1e36540a880ab025e00c405d80f907de019c0268037174e047c6c68ed10472194c03d8d908127044c6c980a90fd636540a8810d19aa150c05d80ab02ba3f8464c91f7228e0fbc6c780bb0062024c6c88ba7023e36348b683731889024e032914707de057405d804d006e2e9c08f8d8d1da2194c03dce77042634ea006c1131b2602a46ca8151021a33542a180bb0156013401b8b6f0aee15ec0068c9900ca00c40528275052209ac5d38d8d023e01ec6c787eb023a024c69c8ef902ba451c69d90e2812736540a880ab025e024a08ec0a1042631bc73b83ef0ca63b42049c11d1b1600c46ca804d0126052c6c089d70241052e03281e7197207b46cb8077044e173a03dc407228e34e4097823900f5047e05d8ba71b1a00c47df84070c420d2c6c88175025608e2052c00d1932044c6c980a91b2a05440868cd50a8602ec055890b1d2e1a348bf8857014234e41f78d8f0fd604bc05280938126037e6c5803100ca3654026803704723b446c886510ca6179475c8e7700ee360410c822703da36146cb854f04b900362bd85770226364c0548d9502a2043466a8543017602ac026803716de00fc0a5816302ba34e40a6917f10ae00340448e1b01be1a6c1f08db71f7e0f22006c7eb1b1e0fbc0338d8b014200fc036812b0016063c01782fd001a0d043298e77043236140ff81e6801b) (ReplayFast.packedGroup 6 0x6b458488b31d462482076c0b7004a037c06985d91f2638e40f28a1f143203b426383cf218e0dbc44c8ee501c240b20f2c02501be176471c81af8aee1072076c0b7004a17647c98e39143e23bc26583cf218e107439a8340816f009405b8e390daa27ba05bc0d3062e099406f84a1096600942dc8587058a0adc36090310d1e1a646f9863d0c76391c0ce80b7059609f40768a93108220745ab91d281db0b2c2dc85871f2617241fc8874816f009420e82f501da06bc5ab8766804b00942ec8f930852431c05b80df1c72048c00581b716123232012c4291f2602dc2ec85450a6e037c2dc8e39058a048c012800b070e06dc1d588990eed02de1868429062e037c05b8e391f2616e406980df0852176486384b91c4a226424682c50ae61f143e0851b03ca3b94217833f22c233c225cc30d0852151406f85b91f2638e42f284c71c4a0b1401290dd0f821c743e1430d8a8a10a418683ab09720e1c73744b987120eaa186c30d1f26034c71c8ceb22fe017a186c4290a8a16047038f93098e0c34568442989723e4c71c85431436037c2dc85750bb2389419f864f0852108c50e8f411425150e25c8e391c4a150c06f852b097217647c98e390be639d450545f39c4a15142f98a070632371c4f383ae8be70b0c3ef88e88bcb15144544573858621bc44c88ea8a8712e406f871d1c720adc3dc889903b112e671c85d901be15dc0a443fd9d4a20aa0e0c96715aa0d641ab8d9882e305c46f08357189d05c61a9835918a905262ec8f9307fa323206fc5d91f2605c40a480df07fa2b4a06fcf930bb205241fe8e391f26176406981c10292037c25c85b90ae615d450088890a860b4c52445439cfa19d43708ac10c6a1d5c5d244b995b60ff61a783fc81bf070415b80df0bb221ea06fc1c10bb238e406f8171038213dc0e084b9033a034c72386370d2a3e542a1842d0bb23e4c58c45439af22a0c0698ceb008a05242dc85751fdd12e60a4817101a617647c98b1b16262ca473a8f4f15f905260a481c10bb224021b7c607075505262c0836f097205246f283371d4a03820a4c4b906de3e4c71c87df1d7e052225cc17109fa12e21b7c76f205e22a20b8c89903821764162817083bf0dbc09441c18bca07042ec89a30b7215d44948e391286077c7c989830a8621522f2c5d903be38e44a189d30bc211ec34241df8bb23e4c4d841c18bb23e4c4d88e391f2617642dc857501a6274c4a181c10f5e250c1e580e101de1b142138cb108f211ec7af8c2105c907061db80d31132178423d867d1e91034e2ec80d303be198c2f289d3134617cc32888990bc21d940e0465181a61764331828c8be7034c2ec8663051a17642f280d31306198c4d189d303be226485685e10ca2264a2f2c66301a617642c0828d0bca3a9448045e58cc6034c2ec828d1132077c7c985e501aa2c14889847b085a3e146e845e589fa184c19780d515fa1b346e241df81a616e406785750bb23e4c4d881df15da42dc10fc2c51025077e7c985d901a603544d840d3843e17647c98e3901a6077c2f285f309fa16e406787d48be73e4c2ec80cf0b7215d471c821f01a6077c2f289291d8a0eaa2f2c5771149077e0ef821f0b72033c2ba85d91f2638e42f289291d8a0fa4091800b036e1be42f984fd0f9117ce20e85f30e3a323237cc21f1c721764091800b036e329c0ef45e583be034c10f8e390bb2048c00581b70a9f0b1442641df8bb238e4091854f03be034c10f80cf001606dc798877483bf034c10f85b9019e15d42ec8f931c72226485b911308f6048c00581b710ca10b40ef454f81a6087c2dc80cf0aea153c85b8421115d153e10f85d91c7215dc3c040d381aa034c10f885d084306dc1e3c5d91c72153a069c21f0b720f1c21080d501a6109c07781e1132a3472069c89901a61da2210c0d5078e22647c980d30f510f1e10f8f930842035442786f909fa22244d7831d135e17941e346f9884203547c984b90b17235415c895289731f7c1d5442181aa087c7c98e390bc2108423d80ef03bf077c6e8421f8b16035410f86630b1638e4648421f8cc612e437c85d91f2638e444c875d1416444c216821e8ebb03542c54663819e3cc22c5c0cf1e621d7433144b98b72033c2c385d91f2638e427e858b127a250c421893712820cfc3ec84b912751f6627e85b90fab15d47c98e390fa9162e27e80cf0b7215d47c98e390b161f5676283e90f9343bc0a4458b9c7203542c590ad1921162e27e8e3901aa28344ff85d9141e3e4c5058a050b16444c44c875d0f7d12e6211831d09711be671c89490df216e40678e39129215d485b80d51425198e2ec8f931c7224f43ce8949128622642f087a1128e14ac33147a189fa42b449b89410b1624e23aece3903511d6e3ae834a858f0b1c1618b4c8e9b06644904431888a10c4444473b98c6247c0eb81d519911cd6510833f14311cc61dc85ee822335045f4811119750fd682583f51e3d1c7621487c88d0b0b94216848f0d0a37cc4e989bd12b11c4e7ca80c287db2c8458f400d864e1bc458e8045001a0fb2379c2471e35171e16985c68dc7110421d91128d9f241406980d50ed100de023817501ba00dc7f14367908e2154151833f06ce210a35dc56f164d15662ac88248d371dec41146518632387a194c475065101c62b980708adb009c4ed42898882))) (q (q (ReplayFast.packedGroup 6 0x4c71c8061006e02440db80cf1c7203240e5802901f620ea064cc13021e2faa048c93d01a21f0201bc88900c2020400980251c720244064817506a222ec0e58037036e03b449e40379176038444485810382304c2da9053088200dc5fd82e5163a22c2064c0610b022f1c22085b5142a06dc5dd91891075024604080251c72024449e81b71112018431680c917823bdc4db40c99112018471c8081127a06dc00980c911aa2d444d78c69136a090c0ed861b0d06428c06140c981c211b48e891d30a01024644480610102004c71c82c50f8206dc132861f033a066440887910a36024477280e081232f1c21d8ee5100102064d88013043d00860ce831f04e618dc31c86950ac5004e009802109f63aec2c080158a2e4012009c021004a38e408980130122040400a82f301020b2450140818b0200942cf84770502020471c8e6f04520324865845b0829032601284f908ee0bcc14081ad09da20a2040c477078a032427482ae802b13e408081d1035a38e400a84770b020be472f81e101ee020400c81eb0cd2038c3598985118a064c0f241eb8b3e0d2427c81eb0772385413181f0845311dc84e8f9f072619a20f8d0cb03ca0c5c36b904b019e173c76c41e59fde20ea040c59f0692160423b81e1005e020413783c117ed07860148017078a03245fb8be309d2050c3469058829b249c087873a828b0314679409182260244080c459075502464848500802738e400989830a02018419289a3087624244c9831906c21964335837506c63bc41d5401389f2004c1e789c700c20244451832f134e124c21d8c4a8123271c1e78e390b02024421d8441028a269a048cea5035a0cc4603401389f2004c56380610202024471c843b088226840a2c2e50912412a048c477158e01842c08ea51cde06b446c838f180e090c5d78c2b03ea02441148c1c820313e456388a313220cbc4d0843b0632312a009c4f91c72160400988a3075611c436f83af016a02cc17c85c10202147a009c58106fe030c27c85810bc2004c4cf8ea5035a05140308c070e9e1eaa0a2c98b03e2233a009c0c3094638e400a859f0cd20ee482586e5062e17bc25a84e50d1e37cc0098441126e262c4a685250b8d004e1de8581002a0ca423b8ea51cde004c7c583851afa248c030883c82470adc53441139112044c09191770a3a14640d68061003e11046038145029a26ba0a2c19d0e99048e0898de3022616042948477100a38e40128ba10b6a222428e8519028a0e3c1c081ad0a023bec469845b1cea3fbc40f8e3300322b3413781c115ae048c1798b0100c237d4476827718be2f445774123835a20a2089ce390b020eac238880501a73b5c1d782f901323f62010c4cf02261404010811303c100860f28113099e38e42c0802121221404484812308e239bc76b80d3099220a2091c113099e048c280402183ca38e4012802104f20b0c85b8889099e1604474891b036e10ec06a8cd90b6a45c213cc1e5111238e401280210226018426780cf058623a413281b70c5a187c0ce89211212160432183aa83cb044c267850107822424267859f0a0238e42c09005097e235c74590cb23aa38320f0c8f717fa0eaa080c211020208220e8c5811d4906be70681398b3e38e42c085fb1dd9044e23580df8b023aa2010c113215a133c01080df022613f44518139133e44c401282f3124e2a0c7b48e53107504e62c084711d51044e0898020824724241d541138186133c06f80251c7214e4091811305960bcc09c81d1035e251a0e8c1b7159e351c350810904f106be71c89490b220f242f08441126d04e66cf8db903aa3172089c123099e14e406f8e3905f208f40898d9f027206dc4a484b70d6e1ad43528df31fd62c1c1b1847921c5044e17c823d0246133c29c80df1c7206bc4028479022604e40db89490b2240e2089cd470226305a0d7c1230bc2110421b898b079e12942a486b90d6a1a4c6f987150f122c1c19d8c2d1275048e26785231791037e71c80d38d4e2c2a010ce39127a06dc06989b5136e3bdc01040d39c7224f40db84cf0b0213f444489af00c22d4446a85170c7e304c8398af505c9009671c8f930bb2037c01280d305ea24f2069c02501be034c2ec8f931c72048c4218149816e3232091c1af09fa009406f80d30bb238e409182e5113240bc0d6814903c224dc476887e8293072c45d81488247176471c8123035e009406f8e3903c21e843ce902f18c106be0d7802501be3e4c71c81e5127a252449b81d10f9e030a0e8c0251f2638e449e894901be24dc38e85dd067e210c2ec8465069e054c03081d083cb38e47c985d901a6037c01281e5035d0bd62bb884e83cb079405b89b7109e3bdc63240b781de02da0f2c98b191a3194169894c835f009406f85d91c7206bc4a340b7867e10bc1a78d2b22fe33c2012c0b7004a037c71c841d078e06dc4f741498ef62dcc09040b7816e16e42ba85d91f2638e427e814905ea079430983e91fda1abc091807a83cb07940a4819d09fa02dc06985b90aea22647a0902f01c206b466742f583ca052427e80b701a606746758d791cea09f65418f68829302dc0a441e589fa037c2ec8f93158e079413e88b283cb13f456380df0bb23e4c71c81e5142e09f619f842f0c9d079621080de81db0b143e040b781da13f405b8ac71f26176486380df205e) (ReplayFast.packedGroup 6 0x226c06a814880b302340438091065e039471c802500020fbc043808b09f6032417682eb035a3cc468480cf191a0fbc05b836700b222e2048c08d01ca38e400083ef010e022c2c08d2722020a3a045c0fb1546022a046c08700020fbc71c808d17420e842388f82811b039409580251c720bb467f80ed05e6345405780f3012234240808bdf011a08040d08d1281230bb471c802501ca0bcc68a81ed025639246878bdf011a085c10380908203320c68a81950d8e2e8c10440f381ca009407682f31a2a04ac71c82ed035a342407980b319061b0c36382151a1e062468940f3810e0ec404385810a3e2bd2076c2f9010e4652046c83b01ca021c7718de5066e0232045c0170115039600080ef019338e48a8884281231af4641408d851e349a000c001002600de42782b710e9004e00080130146004c01b845909ed00de00980011c7200dc046809109f20c9473d4091991a11042468e3911460cbc14783ab0aa2450c27d81391bce07344558e0d1b3613446ee408d8002021e2c083fc806f0004009858107fa065c1e58c8d088212341b883191b0e19dc32e835b056e00dc040c521065d00de646831906e211042468e39075615448a184fb1bce073443d84d11b35004e0008581002600dc080846b1d5100de000858107fa004e2cf8e390b02004c0708091022613ec0438cab003b3adc1d540138026167c71c801d0d9e412c7d38081075613ec701401d8026237464687690b3e38e400e80370102213421d826081030ee4865808d0831007618b8c8d0676380c27d84f910a600740c5884c803b10ec3f3865906b5004e6468e390b023c7c42686cf08762f1c677831d06320d54429884b19e213e427e851905420b84064883a8003004c00080ed003a167427c84fb1c72043c0408fa70e560184079880d02ae03942bc84df09ba432c06188210a4a05c462e40e5821e009427d8e390b0220ec072814501ee394c73540f38e56018408780811f4e2f1c21d8be081cb13ec71c8581028a03dc04b82e08103043c71c84f909f6020454181108103043c71c859d09f603cc2bc857b09be13848658081133e0392079c10f1c7203cc2ce8581107605141e090ca8223174c0f240f38bc213ec27680f3021e178427d87a302de04444cf87f71989044682583aa821f38e42ce84f909f6160407087310d5e13b4043872b0bc203ce22080e5811e249a043c4df01c224648d0401d81da000400980870b3a13ec2c0801d13ea03941dc883b2342011c48c86110755039607984f9158e03840308bc70876200a00ec0f309f22b1c71c85810d1a043c0708111032611bc44b81ad093a3b6c00b8145003a1384099806101ca2ee20c9ce3901e6043c27c84fb0b0203840d481931db62a0c0a284e1011e1cea0c9cddf078a064a0d4c4df028a064e2e980f6822313ec1d5859d069213e427d85810222103c76d81e115060ebc27080b50e7504462c0919301ee0f140628e111b91043e2338e1881e7167427c8e390b02033c7ee904b1e3e0ee473890ef219609bc27440879c7200042ce80ed09f6004c2c08111010e1fdc079831d01a20adc3e840f38026000407680870b3a13e471c83490b0213ec0798111032640ec625810f17e5064e0ce8193180d05f61978335008605f20c9c19d021e2fa2043c013000203b407980250b0238e42ce84fb09f20444070819d037e1874043883a8223062c39884df017e037408889190755062e8258fa7075504461dc904b08e61cc452e84df234103ce0ce8e390b3a0d2427c858100c2062c07983b920963c7c1fa90ef062e432c70882630b9e043408840f3833a38e43fb87bb01e5062e0ce8349019e038439883b91c22098c079c2730c6e1a5431582b081db004c4d940e381f60e8400b9042810f2ee40ee8a83047a06ba01bc68d0d121052000c0131c72160401b859f01da033c000808701e6053478f828d0fee035c0db80e3038105362658049035a1ac428040f3810e076c0598fb5071a39ba06bc1a90f7e03543ce40878002033c71c818b010e053411e80b104ae09440ff80f3051a055c743853d0a46203460885910a921ae435a86931be6428c79e82ad01ad03ce8278be51e3d02360628080810f062c00080f31c721604058808d010e005c0c980f70dea397a0c9c0cf1075062e5ce814d12b609542c082e0829b0004079c0cf01e502061e2802b002e020478f40f3829a078a000c0cf004a38e40e7818b03961dec0e68b73003200a40168099014203cc07b869b0e3200043c740ed802638e407681cf03961dec0e68b7300320264079869b173903ce0438e6d011103b601b859f002638e42c080ed03a203cc0ed81eb21961064062819283d7080c1e280251cde06bc24b841481e7074471c859f01221cec07990cb0af220ec39d8e3901ee02840f58257173907ae058850104ba474428d8be5099903ce058806d0b3e005c157808701e634420e8c1d103d6156c28041eb89fa074422c808e83cb03dc41d41e1878a3b1a0e8ce390b3e024439d81e1082a104c2be81d083c3167c0ed8e390122079478281e083cb38e410682f904663f620f0cedb1075076e2648f37035907462c0859f1c7200940c983c5035f394c17c41938496432a089c1751c1903b60d7803681c717ec70640c9812e0d3407b40918e620382040cc9509821e2a01bc8890102)) (q (ReplayFast.packedGroup 6 0xee42c285cb0a0500665708019007d011e3888d5a807f00fc5444043808e146c0218449005e0ee43868295098a1f2c1964047808e413c021844907722974017808300c6169c2c2830b23a6467c04e8d0b1f1631e47f1408381220372023c043089200bc2d383b90b0a16fc239847507c61c3418580470ec221243c5404789622f6400c877e8087112401783b920ce19a43088f1f0b7e1c3445d8187045d00be0218047005e0b341d54047808e01b481782830e8101b68918892808f011c017804304da09ac1dc844901a63fbc78f4047805e01b402182cd01c500be021826d04d600bc023406d84d6020c0ca81b101a6107c06f83b9010609ac0d88ff11f2e010c166806d0ffd020e02182cd04d60ee404183eb045e145c1d5408380860b3438887ff0b7e1f2c036c06d0106025c155408381061fcc81783aa81072ba48a186a880db16fc02182cd04d6169c1dc858515e6450c7c0402f88e614748ab8083013e00bc06e830f0ea5011e021826d04d615ec239851d22ae020c017836d0629010e021826b04da011c036802f04461dc406483210756049c175808881c70bac1d540c9808609ac136804700da00bc190822307721614223846d0ce2025403e83ae808f0acc023826b04da038c06483aa81c709ac12984cb04d6094c02181b081930ee4239851d047e32dc7cb8a88808f16141ee804308920f840a3826b008e03242e040df84ce37ec3a840c984d61c9a023ca890a3a0322021c26b0106011c02480431092034c2df8449028e0322041c3b90a3a020c02580451511034e1dc8a5d0b7e11d44248f1f1c3608ba064c7110f0d02de0568217049a06e204bc257075502460158091147a43bc304858501ea169c15784730a4e0f1413684e88123160c00b80f50b4e2b9c25491a0811b03543234075a2163c8202cc79911c100ce0c08bdc800301d40004025833a45d2000c08d09fa018c012805900020fbc71c809100662a0c7b4883a806738e400083ef00b20094048834f22860734019855b07e102468a080fc80c7160403184751d52023603a850100b20094290406380c610f203ac059004a13ec1d5406388ce0eec031805904fe0f92031c45b14ba3de41f3402580c60094236800107de38e402c85811dae01d41d78099011a02cc2b091d1234e19c428086bb0312323a046c02508da016403a83af0132160400083ef1c721d2c031875b1dae00cc001808d09f207341f88f051d42053416d408d804a11b402c80750b0242ea03ac063004a11b402c8c69077619c2012c02500c711c471c880500b2160406f80d2804b016400083ef004a38e403a8ca901fa025c89883ae80b338e400083ef011a11bc04887df00c601640198cf5103623b46928dff119d023600083ef1c7202348c5883b016e11dc23980e0816f02dc484800d01c102de02c82e500020fbc71c808d231602da046c00100b20b941f78e3908d2054c0468909016f1f7c02c80011c7202dc46588c90dee238a05bc7df035a000402c80331c7233d44768291033603bc26d8956811b11a471c800107de054c21e807581c220ea02cc05908de225c71c800107de0164237809100c601d404680328123462c24e407590360162031c81b035901663ef806300b201d4019800107de184c04880b70192038c668828d0fee0cfc1a78d7a81c706643c78ce303ae2f1a064c4fb09f2046c6688d710f1e090c0ab40b7811e11a482d4091835a024427e808e812300041f78df7035a13e41a88e390ef63c1407d80330c2a184c0488969178e04145ef40918fee28ac5e3408b884e10b4889406380b23d6c0198075121238e4000805908ee0fbc5d0806301aa444c216902080c706b41f780630c26334202cc07501c224242c0807708ee00041f78e3922fe00cc30988970116016203bc0e11ed23a94782407580ea01dc45d80910c2e011458e409180ea01dc00083ef1c7245fc23980330d5e225c046ccf5011706644768d250bd5021e04c83b280ef11cc1f3800107de38e4848883a80eb01d485b883509ce0e4c700407588e6000403a842f112e37aa03ac0751c7211cc00083ef174224240198eb71a4a06b4563883d00b101d671c8eb711c9018e0ce8ed880b300041f78e3922fe409a019c00100b2018c04580331d6e01da019c07500c600cc00083ef1c7220ec8488ec5010d022e0198caa80ef00cc0ba8e2300c501d601987850ed1018e01980011c72018c03a876b0ed21de43ba8e290f0101d60318001106600cc36780e1058a0b940b78cc480c700cc36780e100020fbc71c807500c6022c421876901de1b14658847901f601dc07e408b8066028a043c00107de38e407d80e30e4101de390849d002e025c237808880eb00cc000842700c7153c3ba4033800200cc02cc42f191900ce00083ef1c72016427c803308ea2e846468ee31f5a107403180ef10ce1e0c434406397be0d3c6958355098e349a019c05909f2021c0008e39011600cc4218855109a03bc1f78c8d06320d3c19f8ddd1a56102c07d40339cf600040458e3900b213e403180750065018e2cb859b10cd00ce06a86ad0cf618ec1398679056e0edc259812b0ad205ec01980ef10bd00ce16180d50d5a19ec31d82730c0219dc3368115022e02ac01981a30c1a182c2f385df00ee44ac031408b80b213e4043800107de38e44258863113e) (ReplayFast.packedGroup 6 0x16142c181250b02476c7314125807e01740298e63024a0cf401085830b0a0e8c44241258b02161422b8b63091a049409b810716b504965b1815100ca2dec056804d171615441ce8b91043603bc340813916c605442de85830b02161422983ef0906170c5c38e9b05160a040928b4e80bb00840298e630b0616042c2805d16be05245cc813708ae05145ca41498042014c73185830b0a0d645c7832f07461b8a02ec10716cd00fe0328b79007e014c73185830b0a00840a4805d07460cbc5c083551706101c7558acb001501762c0805c829316f42c0849d00b905161aa83a3065e2e3a029c56b0ade014c0a48b41082e05120a4c5810b0a114c20f80531cc6160c2c08585044a0cec010833d07460cbc59e8b3b13e60a9c035905506bd014e5a185810b0a051c5a0845307de101c22b8b3f073a014c0328b391cc6160c2c0858507460cbc5998b3d02a20bfc2a88b450012194c37d8346828f019459c85810b0a16ec8e58b2f0176426c7b48b2d04222cd40fc8915004105162c085850c3104ee2c0858513ed04e62c0858508ae114c24c8224826f16042c2840708a504ce0328b3906b22dea06fc021088a202a032c5830b02473201fcb591676041c5b04035863200fc1ea86770ce619b43438034807f04dc09d84951e4a0dea010ce59004245dc06f40258002160474c40218e5e037c000802500ca146c28e80c3156e2b1c646803f089a0084561403f81be16fc03291d3007d01960128065122d008606a802080cb0b0c642894c804b16fc06f8133004a0f3c8e98c84804b04cc0328c8d02720ae415b898b119e24dc28e8269004904e609985bf158e4744642413381be000409983cf0b6e155c17d413394a225340998ac70b7e4744333413380ca278c64681330a4a14743de8f950d221adc84788f4826732344f880258b2a16fc0128139026611e481c413989461494285413386c611744a283b501ba1c22032cc8d1926146c56380df0b7e474c28e8065116a0f3c06f8001083e04cc15b898b05ca191420480dd0c4e2222099c3cf129a0094528406581be000420f844b089a222445a84a3026618ac15b86971482019451f413381be000420f89790e0a25ea06fc0df0272396206fca4f02661cb403586cb0d22262c56e80df1f2904e609c8133149e1cb403586cb0d2222d47e885890da217543528c930f66037483f82eb079d04e60998a4f116a128c2c485f1191904ce45a8a4f19262b1c3978041079e1b6c74a4127a14a009a080c101057a1cca04bcc9b012e180c64f4123a07605f208dc0cb04cd041616281370209024623383bb0121026e04d848a8167224c020c0b3023612ac12b851b0b061bd44ad8041041902ce12b8c690a360eb43a080b31cb9046e89184cb0d3d045622880008227048c4d8411194ca41fc52f410fa0fe238a082c49505c90406311894e80d701ac08080191d0639ca080ce83159216c2031c063060903ce03185348013018c004401180c60042077c0630be903b6031866081cb018c31940e380c6393a06fc19d1919008618f819d004215942b384bb1b6a1c8a06ec34301b70c6c3c940d9889a0002069c5b70001033606a85ae819313bc615409f8802424204bcc9b03e607d46b640919bee3c140ef4083894a148c28540658cf23872031c06300ca3a0c041406b886216c2032c06501221b2c03580968123160c04f8583056e0ce4048409f8e8a144c802871680cb1b2c032806b8d4a3c1c04f406981c216148d0406580ca01a406140658d96025c15b86290dfe01ac387819900c901ae15b866b00d60b14376406b91ee3c3439e406980d6020a032c06500d207ea035c06300d601a42878e82813f31dc3a140978e7e0adc3944083812e1d22031c06301050246802809080c7018c38b4097856e1ce2048c2bb0dd1020e39b82b70e8d018e2c08377200901762c2818280b70b7436e404b80ba016c646401d85d611d400e858521ae0b82021c5950c49007623a8043009604f406c80db00de00641dc858500c6168c25689a504de06147c583f7041e146c40a801c80c7018c00ec2cd05d60072031c2eb00960064346858507c2018c7018415011e02d40668e0480c7012c1f082eb027a0064346806f09fe12a48dc81a70d7d012e1188fa7009619fc1d5404b877246ac7d38063009607a4199404b8032012c0318083077211d4827807f1fe2082471f816881073e9c04b4063809611d482788f701120ee4789808511ee147474f8bfe8097006423a904f05521a346d140499c6a082a021ceb723a20ffa020c1fd226900be68882fa803300640ca876f008600bc1dc870d00c6246402480451fe2010478f804b235616fc04183ab04ae39743a04083883e127c6ad870b0fd9018e1dc85850ede169c75e8018808f3fc40d840198ede010c3af8063005e0ee42c28f6300321dbc0218083041e082c0448eb7008e10ac8d5408984ae141a041c063005e1c3427083b90b0a1d843b780432266169c14d82ab0e82141a031c76f0086140a00cc0190a2e14743b7802f077216140318f63149a0eaa031c76f0032010c28b84fe807f14741d54019807e00bc386876f07721614031801909d212c200cc019005e1c3401f8585095e403c55e40638032169c1dc8585201e106201fc02f0032169c2c2900f0785006600c80db01ea1f2c3b78043005e)))) (q (q (ReplayFast.packedGroup 6 0x1ac365867300422f0c0bd8691030a033c2ed8181856e297c0be818118b106160c1872d00d61b2c3398021178616340bd86d10baa1a943488171037e0adc0be87b320fe1f741188bf483070b140bd4181862e457a0bec19d10f902767cb809c82f71cb403586cb0d2205c4389819502f605f4085895a82fb1cb406181710a3a009c787806b018605c436586911fa20c5c38981950d4a128c288824882f71cb403586cb0d221c4c0ca86a5018605c42518fd1062e1444449417182e205ac73c81718ec60afc065806b0d961a447ca819500aa14540928b9c82bf145437782f705f6057c11683a481130c64010407d875600be23891d100fa00bc069817080fb00bc0b8807d0dde0a9c044805b05f105c623882fb040a01fa017c0b70dde23c48c9802f01a623c4283416f884600820b4c51500fd059e76c806b0da217540b3907f1509059e00c82b7190e0adc10c89ca82a72c542188219162d053628e846f00fd029627084eb014905260308020828f13040524145898e01fa03bc001112500160028076809300140244075800a01d209fc0050bf5047e002811e8277001411a4139800a1f5a09bc005031904ce0028baa825300146074125800a4012091c0052215046e0028ed6821f00146374095800a0252085c0050de90426002919e820b00148cb4103800a467207fc005231103ce00287b081d7001476140bf800a02fa071c0051d31037e0028fe8819b001475440ad800a383a052c0050afd01b654887d101aa1e7a031cc7101f20efc1f5401f800a3fe2003c5a9001a0084003806d00c60a9c01a80610992007a036c4450041001e0108445001a018c0ca806d006a16a401080ad014a001c0668646800f23dc40d82a701c21b3c00340cd819a16242c7852c814b10740ca85b10d9618d405280df0b12033444d40df94123b5457240a5832a16c43658635056e1b442ea86730cd602944358ed5115d02962c4907f20ca21cc18c9083014a0dac16c40ad80da029c2d4856d0b621b246f982a7108621742c780c322ca3c6a052c31906e900b606a81b50b5d007e0028c391d32115a006c01f173a0034036802d0069003600f806300da00d42d484730de2003470d83d91036115414a850480ff00142e0401f803e01b401a807f005b00b41d5407f804201fc05280c3088a16c436885d5021e0864844885c814b01fc472858f056e16b416186d10baa39cc83f890280ff01b475a401f800a00d428c8063032a01b40108af5064e23dc73988e5003e3ad4741843f0d96086431a8c590186033c7234063806a00e403f806307be32dc3e34063806a00e403f88f700da16a401080a50bae11142d886cb0c8e1b4c34586d10baa197433983cd0abe39cc00f8eb50c821f8c2a3854d06b6420423f852f015e018a052c0050072146457a407f806a00e403f87070b5201b4282407f806a00e401080a5087201b42d4851920920c5c03f85b10d9619cc369868b015a0f544ea81050b621b442ea85470a4a15743db40ad903600e2052c021088a01b42d480a51ab215b2052c035004201b42d480390a32412418b807f043233f44d5407f8186201c82f85ad0d9619cc3c6406d806a21c401a804100d900d605380cb00fe3acc01a407f823601fc05b8015075501fe002811b015a033c77d807f014a2bd2056c11b015a3a0c3658635016e00d406582b713d6228472340b7800a3a92056c035019628a201ac005019600841b28035023602547674035800a0b9421f80ad0f5a02dc28b82310b8226842348035132102de3ca80ad9d9e0056002801480cb1c6c332405d98a20d44863831080a702bc071403f800a04fa018c31d004100b628d8ee48037066c8a24005807e398c2a285830b020084002805d06b200c40328165081e3bbc1a58eab026600b4015801b16e23bf421880ff03aa2dac42d88bd04ea067c05b40318062017473183a300a50196002802100ba0d642c185850062398c1d1832f02162d6a02ec00500ba051c598405d800a042459940318276001600280eb1681001601f85830b0a00c4002805d171a0c1c7778a3d16ba040c5a9405d81be00fa002c031007e01942c08585000a2dfc2018499089d0016018803f1cc601942c1805d074603cc091840f000a3ce41c184cf09da2d245ba81bb16da138c022883a800b00fc0188e6300ba0e8c0798123081e2d741f785511736086c1d38371015a160c2c08b970602140c1cd803f1cc6151426784ed0e4a2dd4284800516ee059c5c441239cc600fc1d185bd0ade18840b040f38b021614201844e80bb00fc01880df00ba2d94207810716b9037e2de856f237e100c24c8160806300c4029c0210b061614197805301bd00c6018802101be03ae2c28053807e16040294031807e16042c280311726014e24c84568063398c1d185850b062084075837100ca16f42b78b7f06fa0e2c0568b97169200c409483970256193201fc5bd0b0616142b780530042049401f80df065e0df422e40df87b60d641ab8b8a807f04942de849d007d01762c18585065e2e347558acb16e900fe06f812500ba00fc0298e630b7a15bc2a880f3061e1172079c5450ad616042c2856f0696383420b84cf13ee02b40268581173603cc5c4828b054d037e092802100a6398c03285830b0a2dfc1ab813316fa0cbc1838aa516d20e8c09180de824b) (q (ReplayFast.packedGroup 6 0xf54035867b04c613ca068c16b00b615140b8802f0bd205ea065c4fb1bde0002058c02519cd01ce232848708bd01ae1e08294803336ec0cf8dbc8027004c00c8166803b3f8c1f24019802600740b540138892004c00c82a51c89006600c806b0892004c15f406b803205aa02cc07308c5014e1dd846320da3d02021c02f02cd00d661e8dc7033e373a012cbbf033e33a2001c00300b2145c0124003806a000c0ab880d00a6035c03682d300863a1a029c003006a044415182f7000600d402986eb05be344402cc0351739014e17d80350006034c0884035819e00d402984711df6201405885b700a6033c01a8059000618c202cc4711df6314c02ac3c108b9014e067849908e2050c41d8485228d00d623880cc8007033c06c8003006a014c77d86d9034d014e00180d9006a049a001c00301b2033c0c581a3019605340684003819e062c0d180d91f4e040402a806b000601640678da3228e3224161805281630bec03f80b1040a04720d1cfa708da050c8a38da28317033c06c818b1f4e0a9c0d483d71e06141c28281a31e4e169469e853f09ea0a147b041a9819e069e1dd91e283471304283418b88da12748cd883a81a30b0c02c406b81b200b423683bb23a20fac0c583170c89015603580d100a905ee0c5819d003e05ea010c35d004106861b08020833f0d54010419b86ae00820ccc3590041065e21d802083270d4c010418d885e00820c1c33f004104ee2198020804b009401a40db81b61a9a02dc05b0305004e1f78012823f047c09b413987720d1206dc237027501f61368138803f007c02d856c803f01f400f80da80fb01f40c5818d004101f60c9805b02ce01f40b8419391ee032e0658052831b01ac18d8645005906066a685b71ab9054e27e805a80c302b4023405b82e2010601a816a807300e427d816a807300e427d8034807313ec0b840358e8200d47cc83a900b644e201ac231004201040c5851708ae27dc03f8153022203845e38061007200d4591831d032a33bc4ad8391065d054e28b823113ee115c03f8021008202dc5ab8153189601840c040cb8576032a003c0071de5062e00384d2830f001c4404185800e408a02cc00700b1060e003840c8303001c1f9417d800e236a0bdc007107d05c6003897482d7001c2994167800e1e1a0aac00717ad054e00389f2824f001c3aa4111800e1662080c00702a903ae0038a6e81b7001c4cc40cb800e257a059c0071529029e0038a588123001c531406b800e277a02ac007104d014e00387b48073001c42d4035800e22b2016c00706e5009e0138931048e2442013c24104862aba006c24113f5001e00380350ede001c0068e72800f001c01386a300aa009c03586d10baa275483f8750804f009c02a803500a6029c0598647005a032c172402d806a014c0138055014e02cc0358647005a065401c8e730da217540cc8271056e093c64588fb094e0244075402d80d61b2c2f6802d019716a42b680cb018502ce2d4806b0da2175436588f7007206542f680b30ada030c06d827b0cba0a2401040dba0fe43b2059c2b7005a044453040a7804e252a051c029002e00ac3cb409184d611ac0138461006a16a428c88f7064606ac824405580aa00d4020887080ab015401a912300aa00d405982be80ab28e4053806b0da2175402a80c320fe32ba02ac0a700d61b442ea8caf20fe28da013c055004e1a8c013802f195d01567398027806a0154634802701221d42013c9cd004d024669b889300ab00d46348055005e28e401786db18cd015602a8e830da21754029809120fe39e2048d07902d5015601a8c691ac6009a006c00d047200d2006c467006a474401a80391d061b442ea805522461f3400685a5049d015601a8091007100d601a805504cd00d602a803501860adc53f403580a6028c06d8127006a040474186c91be601542d48167056e2a040a981d882cf3a0c3648df300aa16a42b682e502a73b340b3815282030154017810118ee34dc4e2412780aa291a080c05514fe2a0483c88fe81b7015455680530146036c02a81270de63a4206dc0a3014e01ac36885d500aa2aa483f8aaa8147005402a8ed880a7015408084110202028c0109123088a107406d81010b621b4436985d50d160adc37e88830586151c2a68495091e11f423f852f057a014a080c10118ae448c20e885d1d061b442ea907f1cfd040602a885281b7433406d82e51056211401781bc81b7433415b882b014600bc0ec40cb886a0864739405580aa0eec06d4055896600d4080805500d61b2c34880cb02e2030c6bf802082e30674866410180d61b2c34884bd062e036c7ca80550e2606fc21287f080ab05c402a80cb00d61b2c3488195097a0c6c01040cb8202032c03586cb0d2205c402a81951f2a05ea06dc72d02fa2b6406d810182e204020bec0db196505ee63b8a5681b7008403586cb02e201540ca915f01b60adc7854171804205ec396806b0d9605c40c0818503060adc535801d02fa297c18e915e8307060c0c287db02f506160bd82c50e5a01ac36586a5094605c43488f95032a3f4418b851100423f4c0c081850fa200643e94185856e05ea0c0c17b0e5a01ac36586a50d2205c40c181850302128c7e88f95062e065428884f0830305ec396806b0d961aac396806b0d9619cc0108bc302f6033c0c041858e5a) (ReplayFast.packedGroup 6 0x46c04b8183027a054c1d4802f0126033209ec02710720554122841c812f00cc0e78097043d046e08d8dae812f073c019808b027a15d404d834f040a054c0d6802f0db2025c41540db8136073c1a782331b99022e2ad816680670814019406b87da14ac56f40478016096406d81f28067026c01981cf069e00bc03581530ab604f400083a90aea0e8c049832f1ce2011c06c8ffb046101ae04d81cf069e00bc01980d10a02132c09e85390aea022c10691951eb246dc035816103b207fc0b78afa8117026c0e7834f005e022c280890711ba132c29b82108067026c0198165040a05b40e786a70ef60d3c8be818902c236b46bb81d7186906260b081cf044a01620b0c0d1031e0582019c165040a05b40c48153006646020b6c22b16e600e410b4165840a026c34d4161841e3702017c193005d04ee8ee81ae8237066c61140db801605b40ae84d11fed0006000811b02a600e409e8575069e064c06d8043228239c4877804114ba122c64e845c81b7046c01c8001069e064c1c38168812f06ac7fd8f8f01b61a6c04b806b11d20b44492411b8136022e000834f075604ec045811b022614e443c85231b9e066c61e413b83260c9c280411b81162bc409d8b108003000404dc1b902790006000855b0aa204f42ba834f005e026c1c3837d02c2117204dc34f005e04f40de809b0ae2450c021914118d6010444e81a117da219a04dd1290ef63102000c0011ba206646e98491003e068c04d848b149605948798203039a2fb40ea819080030004089811b05ca0af40da411b88f6274c15e811a8003193c11a82370016106c6d7813d037a08e405981b7000108e609e81bd047203640ff8dbe847306f42ba847907f611ec68e82e51ebe117c2358c14846f0814181423588f20d3c63580d1223e0814353423388f231d20ccc01f0a81064e0c98c350332370a0c9c193033630ca118c20f00d501de26581088003000403b400d80020032037c00100dd08be0008480813b000404e40278002009a032c00100c908a60008860844b000411d42238002110a003c80f000d03260648006843f000416a421d80023d420e1c0010385086600087e4842f00046af4215800220da107c0010e350836000882c840f0de40034205902e001a101c79b000d0806000877283ff000410e41fd8c96001a0fdc0011c8107e60008a3883eb000415f41f3800223ca0f8c00111cd07ae00090f083d300043f741e580021fd20f1c00118910786000910c83bf000479141dda1d6001a0ecc00113c9075600089f883a33ecc00341cf9f26001a0e0c44b000d06fe2d98006837b168400341bb8b3e001a0dcc59d000d06d60008aa08363000455441af800222320d5c0011cad06a600082e6834f000454f41a38002097a0d0c00105d1062e000896e830f00044b941858002211a0c0c00112d905f6000897682f70004553417180022aba0b5c0011269059e000825a82bf000444541558002223a0a6c5b7000d04f62dc80068253000446641278002243a092c001122104760008ab2823700045584117889a001a08ac0011465044600090cc8203132c8e340eb832e00c40d040d980020b8a00ec0410776007479840d7869e38340098de4817f2e9c1b480070b66130405f40d3800e107c2db8181101e067c6a540d1800232ba029c46700a6474405b846707760f94009904702c22512029c00708ce474c1dd844d1e822ff473780b700a604f408d8d3d0a6e3f8c2ce8771025102ce0008a3a81430004449409180020a92001ccb30003001c00085b70005022628d80e280db0d3c01fcd771aea067c600400380060b14044803f01c2024403680d30ed9024615b8002807f024417d803f2329024605982fb011e00fe17d85570249000e00380010b6e001c044809101c20284000845100060344673803f01a705245df403f807e02246b440d1800e022404880e1014200042288003007e0cbc5df84f902922154863884f0197060c6744091800e0284044800108a200fc238809102360bea01fc00701420224000803f08a216dc059c00702be378a01fc0b3007e02045d440b38166053400380a101120452059ccab01420b1c0a49015000e0284044800108a2000c0708183069e2f1201fc007016602840448001007e1142059c00701420224000845108de034c05980cb00620342069c897000d034604487a68197001c050808900021144001841f01863f4434786971be617fc32f867907aa21344ce89ab0292164c292811700420fec2e240b3800e0284044800108a2000c4da89a7076e00c485080c2814f148c06140a1800e000422585b71d4e0bea048c0d3000d022600380010b6e036406586d50a0222441d5408189f2001a03bc9fd048e289a006c243001901be2ac80e280d730c46df819b033236f48638dba80b7052461a4059986235cc0eb8da8808702040034041800e11d403b4007800e05c2016c06f00b1001e0b5804300820eac003802c805f30e46e2819f1b95001e003801308aa0eec8db402d8082141a00fc0a10915001e0b5801f02ce001c15b80d50121001e0c3817102d600bc15b800703b202cc0168155030a03ac7188f48805b05ac02d8545056e02cc00380d10a0e05c401781d900b623dc053806b02fa14ac2c88e270a8e11e435b846b07821a9422e83631f8a00b2035c13b0112))) (q (q (ReplayFast.packedGroup 6 0x421c05f80330756021c2e980b703ce399c2a081a91836308c61e8c31184a05e40f780af073e053c178860f01ca04942848082805f007c017850080771fa42868c3c805f00945df801f004a001c009803b005e0eaa01dc539187a1d9406a8a2e8023009400380010806101c1f78c011c06004200fc0250002001c1f781530076007c203840300ce3004008c00504ea035c70682fd18662f5461d8bbf007a013c0ac80b901e217dc008817702f2002c7c78c1a803f00ec0028153004a000400383ef037a010c0ed81ad0ffa30d461985510ab630f4611801f17de0e7c057821b080a100461d804902a23e3c077800b0cae3e6a021c03b02a600940038013008630cc600828f0aaa156c7fd8bef1f1e082c1144043804a14540a98c010ab62fbc114810b042100ee0038153004a004c8e38c01007608a45f7403b8026054c4f08132804b0524012401f800a06f400f81ad015a00ec5794025804a00040038e0d002637942039018804b012c0038013000a00940cf8047020e04340218d19016203d40708f69213635d402683ab02a615542ad82110451013605b81f4808700040098042808b011400040478002004c069804380860df41c380bf1b4601162028054804b001c0008025080a400468d4025808a054c012850d1b9d00960228153000e00146768dcd0002004c3fc8025174e33a43f49153008600140008ba719d20c8c1958d1702462be2012c1530026370c019802507550116003800519da373400980471b9e1fe46a680571b860a3c012c025008a426c08680b0804b05440558013021a00940709087025601341b880b700f2178c07682130442079c6d240579a9a00041b4810d19d1011e2a8850c808b328c0cf8ca4807700140de8e89053e23e414c401f800a2ae47c386e6800f001c000845108ce0332003c007003312cc28040078002001c0a9801f08a200641a783ab0ba6021c2a0890d08e6018c2458887008a00ec0f2852b044500ee65b8005037a16ac01d88f71f0e37dc09c91bd1e26340a022cd4d1aa20fec67b4019808a007c003815300320474595817303060d3c6a64019808a007c0038153008e060c0b8817300321072023c01f008a11ec0038153069e196c6e64045800e054c29c806b0c0a057c0a48c3c803f001c02b81ab2206054c08981ab02e629b429580870a82354a003c0d10002011400381af0356069c0a4818308f630ec7ae8c34800f00042288005037a001c00f83bb026e38ec0d2400780021144022841f008e016c4598b0d029205cc003405b830611ec4a288b71e72016a023cd5102e622dc0a48c3a808b2c6c0bd8173117200660a48bee800b00040028045007219240a98061037603fc2a8855b00e603dc0b1804700d20da400c4047808a00e40234073808a01840dd855b000a000401c80ff00260e54324815301762a0c4108ffb01623cec3674061800a011401c815322fe45ec07d91851506156c7fd8068808b00040308045000a100420381c10376004c2e980870756023c07b80df10422a0c0198ffb007e07ac036c0b7045101160308005000207042e980f7018a048c2008295011e021c01481c70756004c2618ffb011602dc06c80448033083c00c4069841e30c4672810d1a9101162808f050089018600280fd0002027c7af80730ba501160408001000a14e40df80ff1ff60582019c0d3000100be73988f70d4500362c582c1026611ac3d44005805e00140068039037200cc1d5808f08ee0204022851d010a2ffc44a83bb00c101160d68135025d00160068039006600bc002811100d2004c0228039075611dc047808105ae01b2034c00d007200bc1d58001005e0034002811108a200e404080691d6e01b60d6828702e634fa034c02f001a00140888039008b091c0478149184500160028003000200cc23a800d007206e401783ab0102368c1ec8061016e0112002c3cb001a00e4019802f0756368c04080b7000a01160f4812e801b00cc017800d07560114415815305d60cbc147870318650116017800d0756054c2b880450ee2156c0179143228238342a881a1008d0116017800d075615c403d400d801a00cc23b8168801b00bc019800d011e258c0228087039a150400580b7041e1c7c09e8da8808b38341a7831323aa07f2006c033005e003404381cc801b02dc00580d90002107c0b382591ff607cc0f885011bee132c0db8e0d001a03246d6819f1b5500ce04980010cde00bc009809b013207341a780331b460f8404b80d3011e07ac7fd8045098606fc03440338cde024c04d8099039a002c017801302a612447268da3002600041a783e10d5e034c0368019016a07ac0e980328137024c000866f005e004c04d81531b4622ec0ba83e10d5e072c1a880d300da002c0f5822303a60a5a04dc02f0765024e337802f0072024c0408da3012f0004009817507c21abc1a580d3011e3fec0f54093807200bc6d188bb010e071a035c06b21fd022e07086cf03d632fa032c77102020d2c0584019803230c202fc1d10002034c0a4803397aa30ec6118c3505e20fec0d5402f805e000408b81d1093200cc02f81ff0292368c68f8bd51bca0fec1a58c3480bf03640e88001186236ec0cf8dbd069606fc09f40339b4602fc000402f81b20192000c1cf000200bc10281cf2316017a017c0330116026c0e7834f01b6) (ReplayFast.packedGroup 6 0x1c00e801302a600040b384cf002a06540cb8149001631744939087212d005600981530002059c0cb81490016301c8438f051f3a06ca008c00d000e0b0c093400f8026191a006c0130006001c06a8007022206747a586970d3219e431d82730ace00c41e940078222001c00680098102070a003c001000e005400480051396054c01340098022133c004800f0292317429d80251885003e0098019002a090400782e50012001c0a988d9029202547ee80e1178d00560048007002a054c4e580050292005c2a88db8802f154c62e40158022133c00489dd000a0524064841b18b9004605385450002006412384cf0012140400885391b71004605385450032091c00782e502ce241c2a486b5058237cc3db90d90f3d003e00780a7001a054c00b400f801a054c00880090032003c4ee4011801a054c0048019000a0ad44ae800f848e152c78a400d800e330c00c400980260022003c1f5000e07e400680c3001e0144050400f802603740068019018614947e88fbd03ed0036009800f002626ac00084b30292065c35180111895001e0098039000e26ac4e98031094200340cb8701002626ac8bc8014801b004c00389ab0062006447181491f762cdc00d40078072070c01180050b22001c0a481bd00320bbc00f8031032e40c40148f2f0d2e17f432c86e10cf2046401085c5079a03a419d84790eb20032011c013000a12847bb86e10d22003c25a4015802a1eda00cc013003200ac0c08153030e059c0018197004500ae0098185000600c400c8201097a1a5c32f814901d500a62508005030612d47a384d4803306140f6817d003200a40a98187000202040c58591000a030c25285490d6e1ae435a85d50d4a1a4c6f98d3509ae1c5462d85c502d60cec0c1815b08f206ac0bf8fc7076a1732014c17d005e00e40c58005002600040c28003005a154c0144019805600640c58039005600be0be81870186004c00181810062191200cc181047a00640c3802d8026145c0c08185000600040188149032e312c03f91c7065e0e44704402b830a054c0c380810056062a00cc545003100ae00985450002133c001817d000a14e4014c149032e317200cc4cf0031009e4ee824702f900964ee8227030d008e094818504860524064401f8026000a00ec08d0027001c0de801308ce0eec000801f1e620f947588077003a118c07380bd00a601fc0668145020a0e241d78d3d004607840818cf5105e307c8d982cf1ce5008e23383bb00020f947988007037a01dc0098eb1004633d200ec4670776000452e83e5005a06f4184837d1a06051c00e40238776119c00083e51e62039c029814503d1007e23383bb00020f944a28309028a01fc1c2801c802f257415a8186800b000429884cf1cfe005c00f8023002601045358149031a0012011c15301863a440d880030062065c7c48bb2803f14ac2988a8a802f14c463b400f8062000a005c149178e2ef40cb82148013065c0014001829a0002003c091000100160c1805c8003000400380050aaa038a002c00f00160024003801703a2451c07c820d019e001410384d902ae05246118bef17ce091c096822e802f002c0678da2801f002c0678009000a001c10381d10002003c040801f00e2005c8a387e90936050a00fc029000a06f4079912500f9005e015800703a20024005800f01020d4426085390069003e0028a83001e3fec0ee822d03c5003e0028501002e00ac01180cf037a0714270811f018e368a005c009000a001c0e8800f003e140404e800b004a09b406080a50ef900960008007000a081c004801f001e0274005827d01c211c403f8de506d2074484d87e1004a1264037909d00be082410e8058804b07441a5400b800a081c0e88065199e2efc09081d3041a231c005401f801e00240028007040e07440008081120e03841a780b1099601bc090400f80120014003820703a200040b38025001e020400f80bf210e174434e84cd1ff6146469e81c8804b059c25981ad029230040f4819d0f4a308a008c0b7065d00260028007040e002428080110d9e241c6aa80d502950046002800703a20004059841d001214041038011003e02fc6f283510a7202a401a401f82ce074466f834f027a032c10f4011800e022400040098102002409d400f800a081c0e8800102ce086466f80bf1bca308c6d5819f069636b2004c005040e000c00483b7001e0004018841f1f9a030a007c0010062107c06a83d10cee1a547e88e128013074401b40078142002400280070072004400f85d3001e0a4c2708005037a000403a810e801f00140de8001001e13d4203810e803f00240038005037a0a741368131053200046d18ba7000a00e40de8001010213b408480d3007e01b41d54011800e00e47324009800e00e404385d30351001e00f8025000e004c0178bbf00760094002802f177e007c000800707de09d4008840708063ce45ea8c3b186e013c05c815901e20e642fc808f010e15046118bef001230f2008c025005e2efc00f800707562fbc23b801118660df4022901c802300940038bef003e021c01783ab1eb6399c61180af0a8230f410d8c35073e00cc00883ef1f0e002c0ae81df1f36009c618814f0ca900ce017801f20de0502017c007000a004400980a31ed100460128c01002230d43fe801f0002001c009802f01c2)) (q (ReplayFast.packedGroup 1 0x173a002c013000e03540014001800e00340028001056e0452000c1530002028447b89070755001615e80068003001c317882b000e0af4008800f000a) (ReplayFast.packedGroup 0 0x10012004c0fd80030062001c088819d097a1a5c33c80051f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24799 : (runProg 6 (evenMask 217) (s24799,get4 s24799 0) p24799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h68 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24799 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,(R Z5449 u100 100),Z1112,Z1112⟩,⟨Z2219,(R (R Z6796 u28 28) u68 68),Z2219,Z2219⟩,Z3439⟩,⟨⟨Z291,(R (R Z5113 u84 84) u93 93),Z291,Z291⟩,⟨(R Z1366 u28 28),(R Z5574 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2418,Z6906,Z2418,Z2418⟩,Z3756⟩,⟨⟨(R u12 Z547 12),(R Z5230 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1666 1),(R Z5779 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7202,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5357 u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1953 104),(R Z6538 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5051 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,(R Z6828 u68 68),Z2243,Z2243⟩,Z3517⟩,⟨⟨(R u71 Z330 71),(R (R Z5144 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,Z5633,Z1392,Z1392⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3792⟩,⟨⟨(R Z623 u45 45),Z5279,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1743,Z5844,Z1743,Z1743⟩,⟨Z2825,(R Z7256 u28 28),Z2825,Z2825⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z885,(R Z5376 u90 90),Z885,Z885⟩,⟨(R u7 Z1997 7),(R (R Z6716 u68 68) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R Z7633 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5072 u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5522 u93 93) u100 100),Z1193,Z1193⟩,⟨(R u12 Z2260 12),(R Z6849 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3579⟩,⟨⟨(R u65 Z422 65),(R (R Z5183 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5667 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2589 116),(R Z7074 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3833⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5321 u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1787,(R Z6014 u68 68),Z1787,Z1787⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7407 u80 80),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4403 u93 93)⟩,⟨⟨Z956,(R Z5401 u90 90),Z956,Z956⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6739 u68 68),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7740 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,Z4957⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5089 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1234 u84 84),(R Z5548 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6885,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3661⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5206 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),Z5714,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2643 116),Z7121,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3882⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z6310 u28 28) u80 80),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4666⟩,⟨⟨Z1044,(R Z5418 u93 93),Z1044,Z1044⟩,⟨Z2177,(R Z6761 u68 68),Z2177,Z2177⟩,⟨Z3353,Z7802,Z3353,Z3353⟩,(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5018,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),(R Z5463 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,(R Z6806 u68 68),Z2225,Z2225⟩,Z3472⟩,⟨⟨Z295,(R Z5118 u84 84),Z295,Z295⟩,⟨Z1372,(R (R Z5580 u93 93) u127 127),Z1372,Z1372⟩,⟨Z2434,(R Z6922 u28 28),Z2434,Z2434⟩,Z3760⟩,⟨⟨(R u12 Z553 12),(R (R Z5234 u93 93) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7211,Z2735,Z2735⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5361 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1962 104),Z6586,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),Z7584,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4924⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5057 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z5509 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z6832 u68 68),Z2247,Z2247⟩,Z3528⟩,⟨⟨(R u7 Z337 7),(R Z5151 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5639 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2541 121),(R Z7038 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨(R Z646 u93 93),Z5296,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1756,(R Z5856 u127 127),Z1756,Z1756⟩,⟨Z2829,Z7269,Z2829,Z2829⟩,(R Z4291 u90 90)⟩,⟨⟨Z909,(R Z5380 u90 90),Z909,Z909⟩,⟨(R u104 Z2076 104),(R (R Z6721 u28 28) u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3071,(R Z7688 u28 28),Z3071,Z3071⟩,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R (R Z5527 u93 93) u100 100),Z1201,Z1201⟩,⟨Z2271,(R Z6857 u68 68),Z2271,Z2271⟩,Z3610⟩,⟨⟨(R u65 Z430 65),(R Z5193 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1521 30),(R (R Z5671 u100 100) u127 127),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u116 Z2599 116),Z7082,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3858⟩,⟨⟨Z705,(R (R Z5326 u90 90) u127 127),Z705,Z705⟩,⟨Z1805,Z6086,Z1805,Z1805⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7444 u28 28) u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5406 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6745 u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7748 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5098 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5554 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6889,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3671⟩,⟨⟨Z493,Z5213,Z493,Z493⟩,⟨(R Z1604 u127 127),Z5741,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2647 116),(R Z7130 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4059 u90 90)⟩,⟨⟨Z762,(R Z5343 u90 90),Z762,Z762⟩,⟨(R Z1895 u45 45),Z6358,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5424 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2186,(R (R Z6779 u68 68) u80 80),Z2186,Z2186⟩,⟨Z3380,Z7827,Z3380,Z3380⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5023,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u94 94),Z5470,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2234,(R Z6811 u68 68),Z2234,Z2234⟩,Z3500⟩,⟨⟨(R u7 Z317 7),(R (R Z5126 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,(R Z5584 u93 93),Z1379,Z1379⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u12 Z561 12),Z5242,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1700 65),Z5799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7227,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R u65 Z856 65),(R Z5367 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z6626,Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4928⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5063 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R Z5514 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2252 12),(R (R Z6839 u28 28) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3547⟩,⟨⟨(R u71 Z363 71),(R Z5158 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z5646 u127 127),Z1461,Z1461⟩,⟨(R Z2556 u117 117),Z7049,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3824⟩,⟨⟨(R u30 Z655 30),Z5304,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1760 u100 100),(R Z5962 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2836,(R Z7293 u80 80),Z2836,Z2836⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5385 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6728 u68 68),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7696 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5081 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1210,Z1210⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6865 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3644⟩,⟨⟨(R u12 Z452 12),(R Z5197 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1560,(R (R Z5679 u100 100) u127 127),Z1560,Z1560⟩,⟨Z2632,Z7091,Z2632,Z2632⟩,Z3862⟩,⟨⟨(R u7 Z714 7),(R (R Z5330 u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u103 103),Z6142,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z7450 u28 28) u80 80),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4531⟩,⟨⟨Z971,(R Z5410 u90 90),Z971,Z971⟩,⟨(R Z2160 u58 58),(R Z6752 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3328,(R Z7763 u28 28),Z3328,Z3328⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5104 u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1305 30),(R (R Z5558 u93 93) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2390 126),Z6893,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707⟩,⟨⟨Z519,(R Z5221 u127 127),Z519,Z519⟩,⟨Z1614,Z5758,Z1614,Z1614⟩,⟨Z2656,Z7154,Z2656,Z2656⟩,Z4071⟩,⟨⟨Z773,(R (R Z5348 u90 90) u117 117),Z773,Z773⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u30 Z1078 30),(R Z5431 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2194,(R (R Z6784 u68 68) u80 80),Z2194,Z2194⟩,Z3386,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z5478,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2239,(R Z6818 u68 68),Z2239,Z2239⟩,Z3506⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,Z5614,Z1388,Z1388⟩,⟨(R u104 Z2485 104),(R Z6961 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3783⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5256 u100 100),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1723,(R Z5807 u117 117),Z1723,Z1723⟩,⟨(R u126 Z2815 126),(R Z7249 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z875,(R Z5371 u90 90),Z875,Z875⟩,⟨(R u7 Z1992 7),Z6690,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4934⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5068 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R Z5518 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R (R Z6844 u28 28) u68 68),Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u1 Z389 1),(R Z5178 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5660 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7064,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3828⟩,⟨⟨(R u30 Z666 30),(R Z5316 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1764 u100 100),(R Z5986 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7322 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z938,(R Z5397 u90 90),Z938,Z938⟩,⟨(R u121 Z2112 121),(R Z6734 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),Z7729,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5085 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1224,(R Z5540 u93 93),Z1224,Z1224⟩,⟨(R u109 Z2325 109),(R Z6871 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3653⟩,⟨⟨Z473,(R Z5202 u90 90),Z473,Z473⟩,⟨Z1574,(R Z5696 u100 100),Z1574,Z1574⟩,⟨(R Z2637 u52 52),Z7103,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R (R Z5335 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z6194 u28 28),Z1833,Z1833⟩,⟨(R u104 Z2920 104),(R Z7464 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4594⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2166,(R Z6756 u68 68),Z2166,Z2166⟩,⟨Z3339,Z7772,Z3339,Z3339⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z5109 u84 84) u93 93),Z269,Z269⟩,⟨(R Z1362 u28 28),(R Z5569 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,Z3713⟩,⟨⟨(R Z541 u76 76),(R Z5225 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5770 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2694 116),(R Z7193 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5352 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6494 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7527 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4914 u84 84)⟩,⟨⟨Z1088,(R Z5439 u117 117),Z1088,Z1088⟩,⟨Z2202,(R (R Z6790 u68 68) u80 80),Z2202,Z2202⟩,Z3425,(R Z4995 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5015,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R (R Z5453 u100 100) u127 127),Z1114,Z1114⟩,⟨Z2220,(R Z6798 u68 68),Z2220,Z2220⟩,Z3443⟩,⟨⟨Z292,(R (R (R Z5114 u84 84) u93 93) u127 127),Z292,Z292⟩,⟨Z1368,(R Z5575 u93 93),Z1368,Z1368⟩,⟨Z2426,Z6913,Z2426,Z2426⟩,Z3757⟩,⟨⟨(R u12 Z548 12),(R (R Z5231 u93 93) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),Z5780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7203,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5358 u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1954 104),(R Z6542 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7577,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R Z5502 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,(R (R Z6829 u28 28) u68 68),Z2244,Z2244⟩,Z3519⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5145 u84 84),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1427,Z5636,Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩,⟨⟨(R Z625 u45 45),Z5282,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1744,(R Z5846 u127 127),Z1744,Z1744⟩,⟨Z2826,Z7261,Z2826,Z2826⟩,(R Z4269 u90 90)⟩,⟨⟨Z887,(R Z5377 u90 90),Z887,Z887⟩,⟨(R u104 Z2070 104),(R Z6717 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3058 121),Z7639,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5073 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R (R Z5523 u93 93) u100 100),Z1195,Z1195⟩,⟨(R u12 Z2261 12),(R Z6852 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3591⟩,⟨⟨(R u65 Z424 65),(R Z5184 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5668 u100 100) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2590 116),(R Z7075 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3839⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5322 u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1788,(R Z6018 u68 68),Z1788,Z1788⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7412 u80 80),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z958,(R (R Z5402 u90 90) u127 127),Z958,Z958⟩,⟨(R u121 Z2123 121),(R Z6740 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z7741 u28 28),Z3231,Z3231⟩,Z4959⟩⟩,⟨⟨⟨Z164,(R Z5091 u84 84),Z164,Z164⟩,⟨Z1235,(R Z5549 u93 93),Z1235,Z1235⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6886 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3663⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5207 u90 90) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5715,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2644 116),Z7124,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3883⟩,⟨⟨(R u71 Z748 71),(R (R Z5340 u90 90) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z6318 u80 80),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4670 u127 127)⟩,⟨⟨Z1046,(R (R Z5419 u93 93) u100 100),Z1046,Z1046⟩,⟨Z2180,(R Z6763 u68 68),Z2180,Z2180⟩,⟨Z3372,Z7804,Z3372,Z3372⟩,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5019,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),Z5464,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2226,(R (R Z6808 u28 28) u68 68),Z2226,Z2226⟩,Z3489⟩,⟨⟨Z296,(R Z5120 u84 84),Z296,Z296⟩,⟨Z1373,(R (R Z5581 u93 93) u117 117),Z1373,Z1373⟩,⟨(R (R Z2452 u103 103) u127 127),Z6928,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3762⟩,⟨⟨(R u12 Z555 12),Z5237,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R Z5787 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7216,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1963 104),Z6602,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5059 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z6835 u68 68),Z2248,Z2248⟩,Z3534⟩,⟨⟨(R u7 Z339 7),(R Z5152 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5640,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z7043 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3808⟩,⟨⟨Z652,Z5300,Z652,Z652⟩,⟨Z1757,(R Z5867 u127 127),Z1757,Z1757⟩,⟨Z2830,Z7274,Z2830,Z2830⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5381 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6723 u68 68),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7689 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4945 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5077 u84 84) u90 90),Z88,Z88⟩,⟨Z1203,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1203,Z1203⟩,⟨Z2274,(R Z6859 u68 68),Z2274,Z2274⟩,Z3613⟩,⟨⟨(R u65 Z431 65),(R (R Z5194 u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5673 u100 100),Z1553,Z1553⟩,⟨(R u116 Z2602 116),Z7083,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859⟩,⟨⟨(R u7 Z707 7),(R (R Z5327 u90 90) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6130 u28 28),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z7445 u28 28) u80 80),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,(R Z4478 u100 100)⟩,⟨⟨(R Z967 u84 84),(R (R Z5407 u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,(R (R Z6749 u68 68) u80 80),Z2136,Z2136⟩,⟨Z3318,(R Z7750 u28 28),Z3318,Z3318⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5101 u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6890,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3672⟩,⟨⟨(R u12 Z499 12),Z5215,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5754,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2648 116),(R Z7133 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u12 Z765 12),(R Z5345 u90 90),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1897 u45 45),Z6370,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2949 121),Z7511,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4906 u84 84)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5425 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2187,(R (R Z6780 u68 68) u80 80),Z2187,Z2187⟩,Z3382,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5024,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z5472 u127 127),Z1129,Z1129⟩,⟨Z2236,(R Z6814 u68 68),Z2236,Z2236⟩,Z3501⟩,⟨⟨(R u71 Z318 71),(R (R Z5127 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,(R (R Z5585 u93 93) u127 127),Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6942 u80 80),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3778⟩,⟨⟨(R u12 Z564 12),(R Z5246 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1701 65),Z5802,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),Z7234,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4231⟩,⟨⟨Z859,(R Z5368 u90 90),Z859,Z859⟩,⟨Z1969,Z6638,Z1969,Z1969⟩,⟨(R u57 Z3030 57),(R Z7593 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4930⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5064 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),(R Z5515 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R (R Z6840 u28 28) u68 68),Z2253,Z2253⟩,Z3550⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5159 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1473 u61 61),(R Z5651 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,Z7050,Z2560,Z2560⟩,Z3825⟩,⟨⟨Z657,(R (R Z5313 u90 90) u93 93),Z657,Z657⟩,⟨(R Z1761 u100 100),(R (R Z5970 u68 68) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2848,(R Z7294 u80 80),Z2848,Z2848⟩,(R Z4303 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z5386 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6731 u68 68),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u116 Z3105 116),Z7705,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4949 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5082 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1212,(R Z5532 u93 93),Z1212,Z1212⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6866 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3645⟩,⟨⟨(R u12 Z453 12),(R Z5198 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1566,(R Z5688 u100 100),Z1566,Z1566⟩,⟨Z2633,Z7096,Z2633,Z2633⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R (R Z5331 u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z6154,Z1820,Z1820⟩,⟨(R u116 Z2911 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4539 u117 117)⟩,⟨⟨Z973,(R (R Z5411 u90 90) u127 127),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6753 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,(R Z7765 u28 28),Z3333,Z3333⟩,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5105 u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5566 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2391 126),Z6894,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨Z532,(R Z5222 u93 93),Z532,Z532⟩,⟨Z1637,Z5759,Z1637,Z1637⟩,⟨Z2657,Z7155,Z2657,Z2657⟩,Z4084⟩,⟨⟨(R u12 Z777 12),(R Z5349 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z7522 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4910 u84 84)⟩,⟨⟨Z1079,Z5433,Z1079,Z1079⟩,⟨Z2196,(R (R Z6785 u68 68) u80 80),Z2196,Z2196⟩,Z3388,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5041 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),(R Z5480 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,(R (R Z6819 u28 28) u68 68),Z2240,Z2240⟩,Z3508⟩,⟨⟨(R u71 Z324 71),(R Z5138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,Z5622,Z1389,Z1389⟩,⟨(R u104 Z2491 104),(R Z6972 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3784⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5268,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1724,Z5838,Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z7250 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4261 u90 90)⟩,⟨⟨Z877,(R (R Z5372 u90 90) u127 127),Z877,Z877⟩,⟨(R u7 Z1993 7),Z6698,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7608,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5069 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5519 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2257 12),(R (R Z6845 u28 28) u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3570⟩,⟨⟨(R u65 Z415 65),(R Z5180 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5661 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7068 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u30 Z669 30),(R Z5317 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,(R (R Z5990 u28 28) u68 68),Z1765,Z1765⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7398 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z940,(R Z5398 u90 90),Z940,Z940⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6735 u68 68),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3204 126),(R Z7733 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5086 u84 84) u90 90),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1230 u84 84),(R (R Z5541 u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u109 Z2334 109),(R Z6878 u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3654⟩,⟨⟨Z484,(R Z5203 u90 90),Z484,Z484⟩,⟨Z1579,(R (R Z5701 u100 100) u127 127),Z1579,Z1579⟩,⟨(R Z2638 u52 52),Z7107,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6202,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7465 u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4614⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5415 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2171,(R Z6757 u68 68),Z2171,Z2171⟩,⟨Z3341,Z7778,Z3341,Z3341⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5110 u84 84) u93 93),Z270,Z270⟩,⟨(R Z1363 u28 28),(R Z5570 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,Z6900,Z2407,Z2407⟩,Z3715⟩,⟨⟨(R Z543 u76 76),(R Z5226 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5772,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2697 116),(R Z7194 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u1 Z821 1),(R (R Z5353 u90 90) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6502,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7548,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4915 u84 84)⟩,⟨⟨(R Z1099 u54 54),Z5440,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2207,(R Z6793 u68 68),Z2207,Z2207⟩,Z3427,(R (R Z4998 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5016,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1118,Z5454,Z1118,Z1118⟩,⟨Z2222,(R Z6799 u68 68),Z2222,Z2222⟩,Z3446⟩,⟨⟨Z293,(R (R Z5115 u84 84) u100 100),Z293,Z293⟩,⟨Z1369,(R (R Z5576 u93 93) u127 127),Z1369,Z1369⟩,⟨(R u109 Z2428 109),Z6918,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3758⟩,⟨⟨(R u12 Z550 12),(R Z5232 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1674 1),(R Z5782 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7204,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1956,(R Z6554 u28 28),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4922⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5055 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,(R Z6830 u68 68),Z2245,Z2245⟩,Z3522⟩,⟨⟨Z334,(R Z5148 u84 84),Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5637 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6994 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨(R u109 Z629 109),(R Z5284 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1746,(R Z5847 u117 117),Z1746,Z1746⟩,⟨Z2827,Z7265,Z2827,Z2827⟩,(R Z4271 u90 90)⟩,⟨⟨Z889,(R (R Z5378 u90 90) u117 117),Z889,Z889⟩,⟨(R u104 Z2071 104),(R Z6719 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3059 121),(R Z7645 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,(R (R Z5525 u93 93) u100 100),Z1197,Z1197⟩,⟨(R u12 Z2262 12),(R Z6855 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3603⟩,⟨⟨(R u65 Z427 65),(R (R Z5187 u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5669 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2596,(R Z7078 u80 80),Z2596,Z2596⟩,Z3840⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5323 u90 90) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1790,(R Z6026 u68 68),Z1790,Z1790⟩,⟨Z2878,(R (R Z7413 u28 28) u80 80),Z2878,Z2878⟩,(R Z4411 u93 93)⟩,⟨⟨Z961,(R (R Z5404 u90 90) u117 117),Z961,Z961⟩,⟨(R u121 Z2125 121),(R Z6741 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7744 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5092 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5550 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6887,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3665⟩,⟨⟨(R Z491 u90 90),(R Z5208 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5716 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),(R Z7128 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3884⟩,⟨⟨(R u71 Z749 71),(R Z5341 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u45 45),(R Z6334 u80 80),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4702⟩,⟨⟨Z1049,(R Z5421 u93 93),Z1049,Z1049⟩,⟨Z2183,(R (R Z6764 u68 68) u80 80),Z2183,Z2183⟩,⟨Z3373,Z7812,Z3373,Z3373⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5020 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u94 94),Z5467,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2230,(R Z6809 u68 68),Z2230,Z2230⟩,Z3491⟩,⟨⟨Z297,(R Z5121 u84 84),Z297,Z297⟩,⟨Z1375,(R (R Z5582 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2454,(R Z6932 u80 80),Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u12 Z557 12),Z5238,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1695 65),Z5796,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5363 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1965 104),Z6614,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),(R Z7589 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5060 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R Z5511 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2249 12),(R Z6836 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5155 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1449 30),(R Z5642 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2547 121),Z7045,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨Z653,Z5301,Z653,Z653⟩,⟨Z1758,(R Z5954 u68 68),Z1758,Z1758⟩,⟨Z2833,Z7275,Z2833,Z2833⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5383 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6724 u68 68),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7690 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1205,(R (R Z5529 u93 93) u100 100),Z1205,Z1205⟩,⟨Z2280,(R Z6860 u68 68),Z2280,Z2280⟩,Z3620⟩,⟨⟨Z436,(R Z5195 u90 90),Z436,Z436⟩,⟨Z1554,(R (R Z5676 u100 100) u117 117),Z1554,Z1554⟩,⟨Z2611,Z7084,Z2611,Z2611⟩,Z3860⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6134,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7446 u28 28) u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4486 u100 100)⟩,⟨⟨(R Z968 u84 84),(R (R Z5408 u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6750 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z7751 u28 28),Z3319,Z3319⟩,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5102 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5556 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),(R Z6891 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R u12 Z500 12),Z5216,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1606,Z5756,Z1606,Z1606⟩,⟨(R u116 Z2649 116),Z7145,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u12 Z770 12),(R Z5346 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u109 Z1902 109),Z6386,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2951 121),(R Z7512 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z1076,(R Z5426 u93 93),Z1076,Z1076⟩,⟨Z2188,(R (R Z6782 u68 68) u80 80),Z2188,Z2188⟩,Z3384,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5037,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),Z5474,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2237,(R Z6815 u68 68),Z2237,Z2237⟩,Z3503⟩,⟨⟨(R u71 Z319 71),(R (R Z5128 u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,(R (R Z5586 u93 93) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6949 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5248 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1706,Z5805,Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z7244,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4239 u117 117)⟩,⟨⟨Z864,(R (R Z5369 u90 90) u117 117),Z864,Z864⟩,⟨Z1975,Z6642,Z1975,Z1975⟩,⟨(R u57 Z3031 57),(R Z7594 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5066 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R Z5516 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R (R Z6841 u28 28) u68 68),Z2254,Z2254⟩,Z3564⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5162 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5658 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7054,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨Z663,(R Z5314 u90 90),Z663,Z663⟩,⟨(R Z1762 u100 100),(R Z5974 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2850,(R (R Z7297 u28 28) u80 80),Z2850,Z2850⟩,(R Z4304 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5387 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R Z6732 u68 68),Z2083,Z2083⟩,⟨(R u116 Z3106 116),Z7708,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5083 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R Z5535 u93 93),Z1222,Z1222⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6868 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3649⟩,⟨⟨(R u12 Z456 12),(R Z5199 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1571,(R (R Z5689 u100 100) u117 117),Z1571,Z1571⟩,⟨(R Z2634 u52 52),(R Z7097 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R (R Z5333 u90 90) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z6158,Z1822,Z1822⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7457 u80 80),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4562⟩,⟨⟨Z976,(R (R Z5412 u90 90) u117 117),Z976,Z976⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6754 u28 28) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3335,(R Z7767 u28 28),Z3335,Z3335⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5106 u84 84) u93 93),Z247,Z247⟩,⟨Z1341,(R Z5567 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z6895,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z535,(R (R Z5223 u93 93) u100 100),Z535,Z535⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5760 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2665,(R Z7188 u80 80),Z2665,Z2665⟩,(R Z4122 u84 84)⟩,⟨⟨Z782,(R Z5350 u90 90),Z782,Z782⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6434,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7523 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4911 u84 84)⟩,⟨⟨Z1082,Z5434,Z1082,Z1082⟩,⟨Z2198,(R (R Z6786 u68 68) u80 80),Z2198,Z2198⟩,Z3390,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5046 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R Z5493 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,(R Z6825 u68 68),Z2241,Z2241⟩,Z3509⟩,⟨⟨(R u71 Z325 71),(R Z5142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,(R Z5624 u127 127),Z1390,Z1390⟩,⟨(R (R Z2503 u80 80) u128 128),Z6978,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3787⟩,⟨⟨Z599,Z5274,Z599,Z599⟩,⟨Z1726,Z5841,Z1726,Z1726⟩,⟨(R u126 Z2818 126),(R Z7253 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4263 u90 90)⟩,⟨⟨Z879,(R Z5373 u90 90),Z879,Z879⟩,⟨(R u7 Z1995 7),(R Z6713 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7614,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5070 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R (R Z5520 u93 93) u127 127),Z1182,Z1182⟩,⟨(R u12 Z2258 12),(R (R Z6847 u28 28) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R Z5181 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5663 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7069 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z683,(R Z5318 u90 90),Z683,Z683⟩,⟨Z1771,(R Z5998 u68 68),Z1771,Z1771⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z7400 u80 80),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R Z4379 u93 93)⟩,⟨⟨Z942,(R (R Z5399 u90 90) u117 117),Z942,Z942⟩,⟨(R u121 Z2117 121),(R Z6737 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7734 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4955⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1231 u84 84),(R Z5544 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6880 u68 68),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3656⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1584,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1584,Z1584⟩,⟨(R u116 Z2640 116),Z7114,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3880⟩,⟨⟨(R u71 Z742 71),(R (R Z5337 u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1842 u52 52),Z6218,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2939 57),(R Z7470 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4650⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5416 u90 90) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2173,(R Z6758 u68 68),Z2173,Z2173⟩,⟨Z3351,Z7799,Z3351,Z3351⟩,(R Z4976 u93 93)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5111 u84 84) u93 93) u117 117),Z287,Z287⟩,⟨(R Z1364 u28 28),(R (R Z5571 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,Z6903,Z2409,Z2409⟩,Z3716⟩,⟨⟨(R Z544 u76 76),(R Z5228 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,Z5774,Z1659,Z1659⟩,⟨(R u116 Z2703 116),(R Z7195 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5354 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),Z6506,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z7553,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z1103,(R Z5442 u127 127),Z1103,Z1103⟩,⟨Z2209,(R Z6794 u68 68),Z2209,Z2209⟩,Z3433,(R Z4999 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5017 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,Z5455,Z1121,Z1121⟩,⟨Z2224,(R Z6802 u68 68),Z2224,Z2224⟩,Z3447⟩,⟨⟨Z294,(R Z5116 u84 84),Z294,Z294⟩,⟨Z1370,(R Z5579 u93 93),Z1370,Z1370⟩,⟨(R u109 Z2431 109),Z6919,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3759⟩,⟨⟨(R u12 Z551 12),(R Z5233 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1689 65),(R Z5783 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7205 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5360 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1961 104),Z6570,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3018,Z7581,Z3018,Z3018⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5056 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R Z5507 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2246 12),(R Z6831 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3524⟩,⟨⟨(R u7 Z336 7),(R Z5150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5638,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),Z7012,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩,⟨⟨(R u109 Z632 109),Z5292,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1755,(R Z5851 u127 127),Z1755,Z1755⟩,⟨Z2828,Z7268,Z2828,Z2828⟩,(R Z4276 u90 90)⟩,⟨⟨Z897,(R Z5379 u90 90),Z897,Z897⟩,⟨(R u104 Z2072 104),(R Z6720 u68 68),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3060 121),Z7663,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5075 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z5526 u93 93) u100 100),Z1200,Z1200⟩,⟨Z2269,(R Z6856 u68 68),Z2269,Z2269⟩,Z3608⟩,⟨⟨(R u65 Z428 65),(R (R Z5191 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5670 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2598 116),(R Z7079 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3854⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5324 u90 90),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7422 u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z5405 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6744 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7747 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4963⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5552 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6888,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3668⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5209,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5738,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2646 116),(R Z7129 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3885⟩,⟨⟨(R u71 Z751 71),(R Z5342 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z6338 u80 80),Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z7502 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z5422 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2185,(R (R Z6769 u28 28) u68 68),Z2185,Z2185⟩,⟨Z3375,Z7814,Z3375,Z3375⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5022,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u94 94),Z5468,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2233,(R Z6810 u68 68),Z2233,Z2233⟩,Z3498⟩,⟨⟨(R u7 Z315 7),(R Z5122 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1376,Z1376⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6933 u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u12 Z559 12),Z5241,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1698 65),(R Z5798 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7223,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5366 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1966 104),Z6618,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3022 57),(R Z7590 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4927⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5061 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),(R Z5512 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2251 12),(R Z6838 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3546⟩,⟨⟨(R u7 Z342 7),(R (R Z5156 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1458,Z5644,Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨Z654,(R Z5302 u127 127),Z654,Z654⟩,⟨(R Z1759 u100 100),(R Z5958 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2834,Z7287,Z2834,Z2834⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5384 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6727 u68 68),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7693 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5079 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,(R (R Z5530 u93 93) u100 100),Z1206,Z1206⟩,⟨(R Z2289 u100 100),(R Z6862 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3642⟩,⟨⟨Z440,(R (R Z5196 u90 90) u100 100),Z440,Z440⟩,⟨Z1557,(R Z5678 u100 100),Z1557,Z1557⟩,⟨Z2613,(R Z7085 u28 28),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u7 Z713 7),(R (R Z5329 u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6138,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2908,(R (R Z7449 u28 28) u80 80),Z2908,Z2908⟩,Z4526⟩,⟨⟨Z969,(R Z5409 u90 90),Z969,Z969⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6751 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,(R Z7753 u28 28),Z3326,Z3326⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5557 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2388 126),Z6892,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R u12 Z503 12),Z5219,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u30 Z1609 30),(R Z5757 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2651,Z7148,Z2651,Z2651⟩,(R Z4068 u93 93)⟩,⟨⟨(R u12 Z771 12),(R Z5347 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6410 u28 28),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2952 121),Z7515,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4908 u84 84)⟩,⟨⟨Z1077,(R Z5428 u93 93),Z1077,Z1077⟩,⟨Z2189,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2189,Z2189⟩,Z3385,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5039,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),Z5475,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,(R Z6817 u68 68),Z2238,Z2238⟩,Z3505⟩,⟨⟨(R u71 Z320 71),(R (R Z5132 u84 84) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1386,(R (R Z5597 u100 100) u127 127),Z1386,Z1386⟩,⟨(R u104 Z2482 104),Z6955,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3782⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5254 u100 100) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1712,(R Z5806 u127 127),Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z7248 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z868,(R Z5370 u90 90),Z868,Z868⟩,⟨(R u7 Z1990 7),Z6658,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7596 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5067 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2255 12),(R (R Z6842 u28 28) u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3568⟩,⟨⟨Z387,(R Z5172 u84 84),Z387,Z387⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5659 u100 100) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7055,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u30 Z664 30),(R (R Z5315 u90 90) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1763,(R Z5978 u68 68),Z1763,Z1763⟩,⟨Z2851,(R Z7303 u80 80),Z2851,Z2851⟩,(R Z4307 u90 90)⟩,⟨⟨Z926,(R (R Z5389 u90 90) u127 127),Z926,Z926⟩,⟨(R u57 Z2086 57),(R (R Z6733 u68 68) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),Z7714,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4951 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,(R (R Z5538 u93 93) u117 117),Z1223,Z1223⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6870 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3651⟩,⟨⟨Z459,(R Z5201 u90 90),Z459,Z459⟩,⟨Z1572,(R Z5691 u100 100),Z1572,Z1572⟩,⟨(R Z2635 u52 52),Z7100,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R Z5334 u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z6166,Z1827,Z1827⟩,⟨(R u116 Z2917 116),(R Z7461 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4582⟩,⟨⟨Z982,(R (R Z5413 u90 90) u117 117),Z982,Z982⟩,⟨Z2164,(R Z6755 u68 68),Z2164,Z2164⟩,⟨Z3337,Z7769,Z3337,Z3337⟩,(R Z4973 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R Z5108 u84 84) u93 93),Z268,Z268⟩,⟨Z1358,(R (R Z5568 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6897,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨(R Z540 u76 76),(R Z5224 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5768,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2693 116),(R (R Z7192 u28 28) u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5351 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6478,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4912 u84 84)⟩,⟨⟨(R u30 Z1087 30),Z5438,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2200,(R (R Z6789 u68 68) u80 80),Z2200,Z2200⟩,Z3424,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),Z5496,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z6826 u68 68),Z2242,Z2242⟩,Z3512⟩,⟨⟨(R u71 Z328 71),(R Z5143 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z5632,Z1391,Z1391⟩,⟨Z2507,(R Z6982 u28 28),Z2507,Z2507⟩,Z3789⟩,⟨⟨Z620,Z5275,Z620,Z620⟩,⟨Z1729,(R Z5843 u117 117),Z1729,Z1729⟩,⟨(R Z2821 u117 117),(R Z7254 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z882,(R Z5375 u90 90),Z882,Z882⟩,⟨(R u7 Z1996 7),(R Z6715 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z7629,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5071 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1189,(R (R Z5521 u93 93) u100 100),Z1189,Z1189⟩,⟨Z2259,(R Z6848 u68 68),Z2259,Z2259⟩,Z3575⟩,⟨⟨(R u65 Z421 65),(R (R Z5182 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5665 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 Z2587 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3831⟩,⟨⟨Z696,(R Z5320 u90 90),Z696,Z696⟩,⟨Z1773,(R Z6002 u68 68),Z1773,Z1773⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R Z7401 u28 28) u80 80),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4399 u93 93)⟩,⟨⟨Z943,(R Z5400 u90 90),Z943,Z943⟩,⟨(R u121 Z2119 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z7737 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4956⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5088 u84 84) u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1233 u84 84),(R (R Z5547 u93 93) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6884,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3658⟩,⟨⟨(R Z488 u76 76),(R Z5205 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1585,Z5712,Z1585,Z1585⟩,⟨(R u116 Z2642 116),(R Z7118 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),(R (R Z5338 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6222,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2940 57),(R Z7471 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4654⟩,⟨⟨Z1023,(R (R Z5417 u90 90) u127 127),Z1023,Z1023⟩,⟨Z2175,(R Z6760 u68 68),Z2175,Z2175⟩,⟨Z3352,Z7800,Z3352,Z3352⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z290,(R (R Z5112 u84 84) u93 93),Z290,Z290⟩,⟨(R Z1365 u28 28),(R (R Z5573 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z6905,Z2411,Z2411⟩,Z3722⟩,⟨⟨Z545,(R Z5229 u93 93),Z545,Z545⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7198 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5356 u90 90) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1952 104),Z6518,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7563,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4918 u84 84)⟩,⟨⟨Z1105,(R Z5444 u100 100),Z1105,Z1105⟩,⟨Z2212,(R Z6795 u68 68),Z2212,Z2212⟩,Z3437,(R Z5000 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24799 ok24799)
